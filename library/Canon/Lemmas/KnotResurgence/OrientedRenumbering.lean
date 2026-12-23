/-
Ideal triangulations of oriented 3-manifolds with renumbered vertices.
-/
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamOrientable
import Canon.Lemmas.KnotResurgence.OrientedGluing
import Canon.Lemmas.NormalSurfaces.Orientation.AffineClass
import Canon.Lemmas.PL.LocalHomology
import Canon.Lemmas.ThreeDIndex.Relabelling

/-!
# Ideal triangulations of oriented 3-manifolds

An oriented ideal triangulation is one whose gluing maps are odd.  On an orientable 3-manifold this
asks nothing of an ideal triangulation but a suitable numbering of the vertices of its tetrahedra.

## Main results

* `TuraevViro.GluedTetrahedra.exists_isOrientedIdeal_relabel`: every ideal triangulation of an
  orientable 3-manifold is an oriented one after the vertices are renumbered.
-/

noncomputable section

open AlgebraicTopology FiniteTypeFoundations FurtherTheory.TriangulationSigns Module Ptolemy Set
  TopManifold Topology

namespace TuraevViro.GluedTetrahedra

variable {M : Type} [TopologicalSpace M]

/-- A map that is continuous and injective on an open set of coordinates goes to the interior of
the 3-manifold, and it is open there. -/
theorem exists_map_interior (hM : IsTopologicalManifold 3 M) {D : Set (EuclideanSpace ℝ (Fin 3))}
    (hD : IsOpen D) (hne : D.Nonempty) {g : EuclideanSpace ℝ (Fin 3) → M} (hg : ContinuousOn g D)
    (hi : InjOn g D) : ∃ G : EuclideanSpace ℝ (Fin 3) → ↥(manifoldInterior 3 M),
      (∀ y ∈ D, (G y : M) = g y) ∧ ContinuousOn G D ∧ InjOn G D ∧
        ∀ U ⊆ D, IsOpen U → IsOpen (G '' U) := by
  classical
  have : Nonempty D := hne.to_subtype
  obtain ⟨hge, hgi⟩ := isOpenEmbedding_interior_of_injective hM (X := D)
    (fun x => ⟨hD.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph, by simp⟩)
    (continuousOn_iff_continuous_domRestrict.1 hg) (injOn_iff_injective.1 hi)
  obtain ⟨y₀, hy₀⟩ := hne
  let G : EuclideanSpace ℝ (Fin 3) → ↥(manifoldInterior 3 M) := fun y =>
    if h : y ∈ D then ⟨g y, hgi ⟨y, h⟩⟩ else ⟨g y₀, hgi ⟨y₀, hy₀⟩⟩
  have hG : ∀ y ∈ D, (G y : M) = g y := fun y hy => by simp [G, hy]
  refine ⟨G, hG, ?_, fun y hy z hz e => hi hy hz ?_, fun U hU hUo => ?_⟩
  · rw [IsInducing.subtypeVal.continuousOn_iff]
    exact hg.congr hG
  · rw [← hG y hy, ← hG z hz, e]
  · have h := (hge.isOpenMap _ (hUo.preimage continuous_subtype_val)).preimage
      (continuous_subtype_val (p := fun x => x ∈ manifoldInterior 3 M))
    convert h using 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hU hy⟩, hy, (hG y (hU hy)).symm⟩
    · rintro ⟨y, hy, e⟩
      exact ⟨y, hy, Subtype.ext ((hG y y.2).trans e)⟩

/-- **Every ideal triangulation of an orientable 3-manifold is an oriented one after the vertices of
its tetrahedra are renumbered.** -/
theorem exists_isOrientedIdeal_relabel (T : GluedTetrahedra M) (hM : IsTopologicalManifold 3 M)
    (o : Orientation 3 M) (hT : ∀ t a, T.ideal t a) :
    ∃ σ : T.Tet → Equiv.Perm (Fin 4), (T.relabel 1 σ).IsOrientedIdeal := by
  classical
  have := hM.t2Space
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  -- the classes of the orientation at the points of the interior
  let μ : ∀ x : ↥(manifoldInterior 3 M), homologyAlong ℤ ({x} : Set ↥(manifoldInterior 3 M)) 3 :=
    fun x => (o.toFun x).val
  have hgen : ∀ x, Submodule.span ℤ {μ x} = ⊤ := fun x => (o.toFun x).span_eq_top
  have hμ : IsLocallyConsistent ℤ 3 μ := LocalDegree.isLocallyConsistent_orientation o
  have hchart : ∀ x : ↥(manifoldInterior 3 M), ∃ e : OpenPartialHomeomorph ↥(manifoldInterior 3 M)
      (EuclideanSpace ℝ (Fin 3)), x ∈ e.source := fun x =>
    let ⟨e, he, _⟩ := o.locally_consistent x
    ⟨e, he⟩
  -- the tetrahedra as maps of coordinates, and the sign of each
  let T' : GluedTetrahedra ↥(univ : Set M) :=
    { T with homeo := T.homeo.trans (Homeomorph.Set.univ M).symm }
  choose G hG hGc hGi hGo using fun t => exists_map_interior hM isOpen_coreNhd ⟨centre, centre_mem⟩
    ((continuousOn_pieceMap T' t).mono (coreNhd_subset T' t)) (injOn_pieceMap T' t)
  let ω : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3)) (Fin 3) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation
  have hsign := fun t => NormalSurfaces.exists_sign_hasSimplexClass (hg := hGc t) hfin
    isOpen_coreNhd convex_coreNhd.isPreconnected (hGi t) (hGo t) hchart hgen hμ ω
  let P : T.Tet → Prop := fun t => ∀ u ∈ coreNhd, HasSimplexClass (hGc t) (G t u) ω (μ (G t u))
  have hne : ∀ t u, ¬(HasSimplexClass (hGc t) (G t u) ω (μ (G t u)) ∧
      HasSimplexClass (hGc t) (G t u) (-ω) (μ (G t u))) := by
    rintro t u ⟨h1, h2⟩
    exact NormalSurfaces.ne_neg_of_span_eq_top hchart (hgen _)
      (h2.unique (h1.neg hfin three_ne_zero isOpen_coreNhd (hGi t)) isOpen_coreNhd (hGi t))
  have hP : ∀ t, ∀ u ∈ coreNhd, ∀ s : ℤˣ, HasSimplexClass (hGc t) (G t u)
      (if s = 1 then ω else -ω) (μ (G t u)) → (P t ↔ s = 1) := by
    intro t u hu s h
    split_ifs at h with hs
    · exact iff_of_true ((hsign t).resolve_right fun h' => hne t u ⟨h, h' u hu⟩) hs
    · exact iff_of_false (fun h' => hne t u ⟨h' u hu, h⟩) hs
  refine ⟨fun t => if P t then 1 else Equiv.swap 0 1, fun t a => hT _ _, fun f => ?_⟩
  -- the two tetrahedra at a face, fitted together
  set a := (T.side (f, false)).2
  set σ := T.perm f
  have hp : nearFacePoint a (1 / 96) ∈ sideNhd a :=
    nearFacePoint_mem_sideNhd (by norm_num) (by norm_num)
  obtain ⟨K, hK, hKc, hKi, hKo⟩ := exists_map_interior hM (isOpen_sideNhd (a := a)) ⟨_, hp⟩
    (continuousOn_crossMap T' f) (injOn_crossMap T' f)
  obtain ⟨s, hs⟩ : ∃ s : ℤˣ, ∀ u ∈ sideNhd a,
      HasSimplexClass hKc (K u) (if s = 1 then ω else -ω) (μ (K u)) :=
    (NormalSurfaces.exists_sign_hasSimplexClass (hg := hKc) hfin isOpen_sideNhd
      convex_sideNhd.isPreconnected hKi hKo hchart hgen hμ ω).elim
      (fun h => ⟨1, by simpa using h⟩) fun h => ⟨-1, by simpa using h⟩
  have hnear : P (T.side (f, false)).1 ↔ s = 1 := by
    have hp' : nearFacePoint a (1 / 96) ∈ coreNhd := fun i => by
      rw [simplexPoint_nearFacePoint]
      dsimp only
      split_ifs <;> norm_num
    have hev : ∀ w ∈ sideNhd a ∩ coreNhd, K w = G (T.side (f, false)).1 w := fun w hw =>
      Subtype.ext ((hK w hw.1).trans ((if_pos (hw.2 a).1.le).trans (hG _ w hw.2).symm))
    refine hP _ _ hp' s ?_
    have h := (hs _ hp).of_eventually_eq_affine (hg' := hGc (T.side (f, false)).1) hfin
      three_ne_zero isOpen_sideNhd hKi isOpen_coreNhd hp rfl (AffineMap.id ℝ _)
      (LinearEquiv.refl ℝ _) rfl hp' (Filter.eventually_of_mem
        ((isOpen_sideNhd.inter isOpen_coreNhd).mem_nhds ⟨hp, hp'⟩) hev)
    rwa [hev _ ⟨hp, hp'⟩, _root_.Orientation.map_refl] at h
  have hfar : P (T.side (f, true)).1 ↔ s * -Equiv.Perm.sign σ = 1 := by
    set q := nearFacePoint a (-(1 / 96))
    have hq : q ∈ sideNhd a := nearFacePoint_mem_sideNhd (by norm_num) (by norm_num)
    have hqa : simplexPoint q a < 0 := by simp [q, simplexPoint_nearFacePoint]
    let A : EuclideanSpace ℝ (Fin 3) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      ⟨reflectThrough σ a, reflectLinear σ a, fun y v => by
        rw [vadd_eq_add, reflectThrough_eq, reflectThrough_eq y, map_add]
        exact add_assoc _ _ _⟩
    have hdet : (reflectLinear σ a).det = ((-Equiv.Perm.sign σ : ℤˣ) : ℤ) := by
      rw [det_reflectLinear, HTriangulation.det_reflectMatrix_eq_sign]
      simp
    let L := ((reflectLinear σ a).toContinuousLinearEquivOfDetNeZero (by
      rw [hdet]
      exact_mod_cast (-Equiv.Perm.sign σ).ne_zero)).toLinearEquiv
    have hev : ∀ w ∈ sideNhd a ∩ {w | simplexPoint w a < 0},
        K w = G (T.side (f, true)).1 (A w) := fun w hw =>
      Subtype.ext ((hK w hw.1).trans ((if_neg hw.2.not_ge).trans
        (hG _ _ (reflectThrough_mem_coreNhd hw.1 hw.2)).symm))
    have ho : IsOpen {w | simplexPoint w a < 0} :=
      isOpen_lt ((continuous_apply a).comp continuous_simplexPoint) continuous_const
    have hAq : A q ∈ coreNhd := reflectThrough_mem_coreNhd hq hqa
    refine hP _ _ hAq _ ?_
    have h := (hs _ hq).of_eventually_eq_affine (hg' := hGc (T.side (f, true)).1) hfin
      three_ne_zero isOpen_sideNhd hKi isOpen_coreNhd hq rfl A L rfl hAq
      (Filter.eventually_of_mem ((isOpen_sideNhd.inter ho).mem_nhds ⟨hq, hqa⟩) hev)
    rw [hev _ ⟨hq, hqa⟩] at h
    convert h using 1
    have hL : LinearMap.det (L : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      ((-Equiv.Perm.sign σ : ℤˣ) : ℤ) := hdet
    rcases Int.units_eq_one_or (-Equiv.Perm.sign σ) with h1 | h1 <;> rw [h1] at hL ⊢
    · rw [mul_one, (_root_.Orientation.map_eq_iff_det_pos _ L (by simp)).2 (by rw [hL]; simp)]
    · rw [(_root_.Orientation.map_eq_neg_iff_det_neg _ L (by simp)).2 (by rw [hL]; simp)]
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp
      · rw [if_pos (by decide), if_neg (by decide)]
        exact (neg_neg ω).symm
  have hσ : ∀ {p : Prop} [Decidable p] {s : ℤˣ}, (p ↔ s = 1) →
      Equiv.Perm.sign (if p then 1 else Equiv.swap (0 : Fin 4) 1) = s := by
    intro p _ s h
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp [h.2 rfl]
    · rw [if_neg fun hp => absurd (h.1 hp) (by decide)]
      simp
  rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, hσ hnear, hσ hfar]
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [σ, h]

end TuraevViro.GluedTetrahedra

end
