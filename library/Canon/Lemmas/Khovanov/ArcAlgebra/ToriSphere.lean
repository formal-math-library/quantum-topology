import Canon.Lemmas.Khovanov.ArcAlgebra.CentreFamilies
import Canon.Lemmas.Khovanov.ArcAlgebra.ToriEqualiser
import Canon.Lemmas.Khovanov.SpringerFibre.Bridge
import Canon.Lemmas.Khovanov.SpringerFibre.LineCube
import Canon.Lemmas.SingularCohomology.SphereClass

/-!
# The cohomology ring of the `(n, n)` Springer fibre

The boundary of a cube is a two-sphere.  The union of the tori of the crossingless matchings in
its `2 n`-th power is the Springer fibre, the torus of `a` is the power over the arcs of `a`, and
the cohomology of the union is the equaliser of that of the tori.  So the cohomology ring of the
Springer fibre is the ring of compatible families.
-/

open scoped Classical

noncomputable section

namespace Khovanov.SpringerFibre

open AlgebraicTopology DiagonalCollapse NoncrossingMatching CrossinglessMatching

variable {n : ℕ}

/-- The boundary of the cube has a sphere class of degree two. -/
theorem exists_isSphereClass_cubeBoundary :
    ∃ (x : singularCohomologyB ℤ CubeBoundary ℤ 2) (e : CubeBoundary),
      IsSphereClass ℤ 2 x e := by
  obtain ⟨x, e, hx⟩ := exists_isSphereClass_sphere.{0} ℤ 2
  obtain ⟨y, hy⟩ := hx.exists_of_homotopyEquiv
    (cubeBoundaryHomeomorphLine.trans lineHomeomorphSphere).symm.toHomotopyEquiv
  exact ⟨y, _, hy⟩

/-- The configurations of `2 n` points of the boundary of the cube. -/
def cubeConfigs (n : ℕ) : Set (Fin (2 * n) × Fin 3 → ℝ) :=
  {x | ∀ i, (fun k => x (i, k)) ∈ CubeBoundary}

/-- The configurations on the boundary of the cube form an invariant set. -/
theorem invariant_cubeConfigs : Invariant (cubeConfigs n) where
  comp_mem x hx f hf h0 h1 i := by
    obtain ⟨hb, k, hk⟩ := hx i
    refine ⟨fun j => ⟨?_, ?_⟩, k, hk.imp (fun h => ?_) fun h => ?_⟩
    · have := hf (hb j).1
      rwa [h0] at this
    · have := hf (hb j).2
      rwa [h1] at this
    · simp only [h, h0]
    · simp only [h, h1]

/-- Reindexing the points keeps a configuration on the boundary of the cube. -/
theorem reindex_mem_cubeConfigs (x : Fin (2 * n) × Fin 3 → ℝ) (hx : x ∈ cubeConfigs n)
    (φ : Fin (2 * n) → Fin (2 * n)) : (fun p => x (φ p.1, p.2)) ∈ cubeConfigs n :=
  fun i => hx (φ i)

/-- The union of the tori of the crossingless matchings. -/
abbrev allTori (n : ℕ) : Set (Fin (2 * n) × Fin 3 → ℝ) :=
  toriUnion (cubeConfigs n) {g | IsNoncrossing g}

/-- The pairing of a crossingless matching is noncrossing. -/
theorem isNoncrossing_pair (a : CrossinglessMatching n) : IsNoncrossing a.pair :=
  ⟨a.involutive, a.pair_ne, fun i j h1 h2 h3 => a.noncrossing i j h1 h2 h3⟩

/-- A noncrossing involution as a crossingless matching. -/
def ofNoncrossing (g : Fin (2 * n) → Fin (2 * n)) (h : IsNoncrossing g) :
    CrossinglessMatching n :=
  ⟨g, h.1, h.2.1, fun i j h1 h2 h3 => h.2.2 i j h1 h2 h3⟩

/-- A function of the arcs as a configuration on the torus. -/
def toTorus (a : CrossinglessMatching n) :
    C(Quotient (a.circles a) → CubeBoundary, torus (cubeConfigs n) a.pair) where
  toFun y := ⟨fun p => (y (Quotient.mk _ p.1)).1 p.2, mem_torus.2 ⟨fun i => (y (Quotient.mk _ i)).2, fun i k => by
    simp only [(Quotient.sound (circles_pair_left a a i) :
      Quotient.mk (a.circles a) i = Quotient.mk _ (a.pair i))]⟩⟩
  continuous_toFun := Continuous.subtype_mk (continuous_pi fun p => (continuous_apply p.2).comp
    (continuous_subtype_val.comp (continuous_apply (Quotient.mk (a.circles a) p.1)))) _

/-- A configuration on the torus as a function of the arcs. -/
def fromTorus (a : CrossinglessMatching n) :
    C(torus (cubeConfigs n) a.pair, Quotient (a.circles a) → CubeBoundary) where
  toFun x q := ⟨fun k => x.1 (q.out, k), x.2.1 q.out⟩
  continuous_toFun := continuous_pi fun q => by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun k => (continuous_apply (q.out, k)).comp continuous_subtype_val

/-- A configuration on two tori is constant on their circles. -/
theorem apply_eq_of_circles {a b : CrossinglessMatching n} {x : Fin (2 * n) × Fin 3 → ℝ}
    (ha : x ∈ torus (cubeConfigs n) a.pair) (hb : x ∈ torus (cubeConfigs n) b.pair)
    {i j : Fin (2 * n)} (h : (a.circles b) i j) (k : Fin 3) : x (i, k) = x (j, k) := by
  induction h with
  | rel i j h =>
    rcases h with rfl | rfl
    · exact ((mem_torus.1 ha).2 i k).symm
    · exact ((mem_torus.1 hb).2 i k).symm
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Reading a configuration on the arcs and back gives the configuration. -/
theorem toTorus_comp_fromTorus (a : CrossinglessMatching n) :
    (toTorus a).comp (fromTorus a) = ContinuousMap.id _ := by
  exact ContinuousMap.ext fun x => Subtype.ext (funext fun p =>
    apply_eq_of_circles x.2 x.2 (Quotient.mk_out (s := a.circles a) p.1) p.2)

/-- A function of the arcs is recovered from its configuration. -/
theorem fromTorus_comp_toTorus (a : CrossinglessMatching n) :
    (fromTorus a).comp (toTorus a) = ContinuousMap.id _ := by
  refine ContinuousMap.ext fun y => funext fun q => Subtype.ext (funext fun k => ?_)
  show (y (Quotient.mk _ q.out)).1 k = (y q).1 k
  rw [Quotient.out_eq]

/-- A configuration on two tori as a function of the circles. -/
def fromInter (a b : CrossinglessMatching n) :
    C(↥(torus (cubeConfigs n) a.pair ∩ torus (cubeConfigs n) b.pair),
      Quotient (a.circles b) → CubeBoundary) where
  toFun x q := ⟨fun k => x.1 (q.out, k), x.2.1.1 q.out⟩
  continuous_toFun := continuous_pi fun q => by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun k => (continuous_apply (q.out, k)).comp continuous_subtype_val

/-- On the intersection of two tori the arcs of the first read the values on their circles. -/
theorem fromTorus_comp_inclusion_left (a b : CrossinglessMatching n) :
    (fromTorus a).comp (inclusionMap Set.inter_subset_left) =
      (precompMap CubeBoundary (arcCircleLeft a b)).comp (fromInter a b) := by
  ext x q k
  induction q using Quotient.inductionOn with
  | h i =>
    show x.1 ((Quotient.mk (a.circles a) i).out, k) = x.1 ((Quotient.mk (a.circles b) i).out, k)
    rw [apply_eq_of_circles x.2.1 x.2.1 (Quotient.mk_out (s := a.circles a) i) k,
      apply_eq_of_circles x.2.1 x.2.2 (Quotient.mk_out (s := a.circles b) i) k]

/-- On the intersection of two tori the arcs of the second read the values on their circles. -/
theorem fromTorus_comp_inclusion_right (a b : CrossinglessMatching n) :
    (fromTorus b).comp (inclusionMap Set.inter_subset_right) =
      (precompMap CubeBoundary (arcCircleRight a b)).comp (fromInter a b) := by
  ext x q k
  induction q using Quotient.inductionOn with
  | h i =>
    show x.1 ((Quotient.mk (b.circles b) i).out, k) = x.1 ((Quotient.mk (a.circles b) i).out, k)
    rw [apply_eq_of_circles x.2.2 x.2.2 (Quotient.mk_out (s := b.circles b) i) k,
      apply_eq_of_circles x.2.1 x.2.2 (Quotient.mk_out (s := a.circles b) i) k]

/-- The torus of a matching in the union of all of them. -/
def toriInclusion (a : CrossinglessMatching n) :
    C(Quotient (a.circles a) → CubeBoundary, allTori n) :=
  (inclusionMap (torus_subset_toriUnion (isNoncrossing_pair a))).comp (toTorus a)

/-- The two tori glue along the functions of their common circles. -/
theorem toriInclusion_comp_precompMap (a b : CrossinglessMatching n) :
    (toriInclusion a).comp (precompMap CubeBoundary (arcCircleLeft a b)) =
      (toriInclusion b).comp (precompMap CubeBoundary (arcCircleRight a b)) :=
  ContinuousMap.ext fun _ => Subtype.ext (funext fun _ => rfl)

/-- A class killed by the inclusion of a torus restricts to zero on that torus. -/
theorem map_restrict_eq_zero {i : ℕ} (a : CrossinglessMatching n)
    (γ : singularCohomologyB ℤ (allTori n) ℤ i)
    (h : singularCohomologyB.map ℤ ℤ i (toriInclusion a) γ = 0) :
    restrictClass (torus_subset_toriUnion (isNoncrossing_pair a)) γ = 0 := by
  have e : inclusionMap (torus_subset_toriUnion (isNoncrossing_pair a)) =
      (toriInclusion a).comp (fromTorus a) := by
    rw [toriInclusion, ContinuousMap.comp_assoc, toTorus_comp_fromTorus, ContinuousMap.comp_id]
  unfold restrictClass
  rw [e, ← singularCohomologyB.map_map, h, map_zero]

/-- A class of the union is determined by its restrictions to the tori. -/
theorem eq_zero_of_toriInclusion
    (γ : DirectSum ℕ fun i => singularCohomologyB ℤ (allTori n) ℤ i)
    (h : ∀ a, singularCohomologyRingMap ℤ (toriInclusion a) γ = 0) : γ = 0 := by
  refine DFinsupp.ext fun i => eq_zero_of_restrict_torus invariant_cubeConfigs
    reindex_mem_cubeConfigs (γ i) fun g hg => ?_
  exact map_restrict_eq_zero (ofNoncrossing g hg) (γ i) (by
    rw [← singularCohomologyRingMap_apply, h (ofNoncrossing g hg)]
    rfl)

/-- Classes of the tori that agree on the circles come from the union, in each degree. -/
theorem exists_map_toriInclusion {i : ℕ}
    (f : (a : CrossinglessMatching n) →
      singularCohomologyB ℤ (Quotient (a.circles a) → CubeBoundary) ℤ i)
    (hf : ∀ a b,
      singularCohomologyB.map ℤ ℤ i (precompMap CubeBoundary (arcCircleLeft a b)) (f a) =
        singularCohomologyB.map ℤ ℤ i (precompMap CubeBoundary (arcCircleRight a b)) (f b)) :
    ∃ γ : singularCohomologyB ℤ (allTori n) ℤ i,
      ∀ a, singularCohomologyB.map ℤ ℤ i (toriInclusion a) γ = f a := by
  have key : ∀ a b : CrossinglessMatching n,
      restrictClass (Set.inter_subset_left :
          torus (cubeConfigs n) a.pair ∩ torus (cubeConfigs n) b.pair ⊆ _)
        (singularCohomologyB.map ℤ ℤ i (fromTorus a) (f a)) =
      restrictClass Set.inter_subset_right
        (singularCohomologyB.map ℤ ℤ i (fromTorus b) (f b)) := fun a b => by
    unfold restrictClass
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map, fromTorus_comp_inclusion_left,
      fromTorus_comp_inclusion_right, ← singularCohomologyB.map_map, hf,
      singularCohomologyB.map_map]
  let u : (g : Fin (2 * n) → Fin (2 * n)) → singularCohomologyB ℤ (torus (cubeConfigs n) g) ℤ i :=
    fun g => if h : IsNoncrossing g then
      singularCohomologyB.map ℤ ℤ i (fromTorus (ofNoncrossing g h)) (f (ofNoncrossing g h))
    else 0
  obtain ⟨γ, hγ⟩ := exists_restrict_torus_eq (R := ℤ) invariant_cubeConfigs
    reindex_mem_cubeConfigs u fun g b hg hb => by
      rw [show u g = _ from dif_pos hg, show u b = _ from dif_pos hb]
      exact key (ofNoncrossing g hg) (ofNoncrossing b hb)
  refine ⟨γ, fun a => ?_⟩
  have h := hγ a.pair (isNoncrossing_pair a)
  rw [show u a.pair = _ from dif_pos (isNoncrossing_pair a)] at h
  have h' : singularCohomologyB.map ℤ ℤ i
      (inclusionMap (torus_subset_toriUnion (isNoncrossing_pair a))) γ =
      singularCohomologyB.map ℤ ℤ i (fromTorus a) (f a) := h
  rw [toriInclusion, ← singularCohomologyB.map_map, h', singularCohomologyB.map_map]
  refine Eq.trans (congrArg (fun φ => singularCohomologyB.map ℤ ℤ i φ (f a))
    (fromTorus_comp_toTorus a)) ?_
  exact LinearMap.congr_fun (singularCohomologyB.map_id ℤ ℤ i) (f a)

/-- The restrictions to the tori are the families that agree on the circles. -/
theorem exists_restrict_iff [Fintype (CrossinglessMatching n)]
    (f : (a : CrossinglessMatching n) →
      DirectSum ℕ fun i => singularCohomologyB ℤ (Quotient (a.circles a) → CubeBoundary) ℤ i) :
    (∃ γ, ∀ a, singularCohomologyRingMap ℤ (toriInclusion a) γ = f a) ↔ ∀ a b,
      singularCohomologyRingMap ℤ (precompMap CubeBoundary (arcCircleLeft a b)) (f a) =
        singularCohomologyRingMap ℤ (precompMap CubeBoundary (arcCircleRight a b)) (f b) := by
  constructor
  · rintro ⟨γ, hγ⟩ a b
    rw [← hγ a, ← hγ b, singularCohomologyRingMap_map, singularCohomologyRingMap_map,
      toriInclusion_comp_precompMap]
  · intro hf
    have hi : ∀ i, ∃ γ : singularCohomologyB ℤ (allTori n) ℤ i,
        ∀ a, singularCohomologyB.map ℤ ℤ i (toriInclusion a) γ = f a i := fun i =>
      exists_map_toriInclusion (fun a => f a i) fun a b => by
        rw [← singularCohomologyRingMap_apply, hf a b, singularCohomologyRingMap_apply]
    choose g hg using hi
    let s := Finset.univ.biUnion fun a : CrossinglessMatching n => DFinsupp.support (f a)
    refine ⟨∑ i ∈ s, DirectSum.of (fun i => singularCohomologyB ℤ (allTori n) ℤ i) i (g i),
      fun a => DFinsupp.ext fun j => ?_⟩
    rw [map_sum, DFinsupp.finsetSum_apply]
    by_cases hj : j ∈ s
    · rw [Finset.sum_eq_single j]
      · rw [singularCohomologyRingMap_of]
        exact (DirectSum.of_eq_same _ _).trans (hg j a)
      · intro i _ hij
        rw [singularCohomologyRingMap_of]
        exact DirectSum.of_eq_of_ne _ _ _ hij.symm
      · exact fun h => absurd hj h
    · have h0 : f a j = 0 := by
        by_contra h
        exact hj (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, DFinsupp.mem_support_iff.2 h⟩)
      rw [h0]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [singularCohomologyRingMap_of]
      exact DirectSum.of_eq_of_ne _ _ _ fun e => hj (e ▸ hi)

/-- The union of the tori of configurations is that of the lines. -/
def homeomorphAllTori (n : ℕ) : DiagonalTori n ≃ₜ allTori n where
  toFun x := ⟨fun p => (cubeBoundaryHomeomorphLine.symm (x.1 p.1)).1 p.2, by
    obtain ⟨a, ha⟩ := x.2
    exact ⟨a.pair, isNoncrossing_pair a,
      mem_torus.2 ⟨fun i => (cubeBoundaryHomeomorphLine.symm (x.1 i)).2, fun i k => by
        simp only [ha i]⟩⟩⟩
  invFun y := ⟨fun i => cubeBoundaryHomeomorphLine ⟨fun k => y.1 (i, k),
      let ⟨_, _, hy⟩ := y.2; hy.1 i⟩, by
    obtain ⟨g, hg, hy⟩ := y.2
    exact ⟨ofNoncrossing g hg, fun i => congrArg _ (Subtype.ext (funext fun k =>
      (mem_torus.1 hy).2 i k))⟩⟩
  left_inv x := Subtype.ext (funext fun i => cubeBoundaryHomeomorphLine.apply_symm_apply (x.1 i))
  right_inv y := Subtype.ext (funext fun p => by
    simp only [Homeomorph.symm_apply_apply])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun p => (continuous_apply p.2).comp (continuous_subtype_val.comp
      (cubeBoundaryHomeomorphLine.symm.continuous.comp
        ((continuous_apply p.1).comp continuous_subtype_val)))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => cubeBoundaryHomeomorphLine.continuous.comp
      (Continuous.subtype_mk ?_ _)
    exact continuous_pi fun k => (continuous_apply (i, k)).comp continuous_subtype_val

/-- The cohomology ring of the Springer fibre is the ring of compatible families, and an element
of the arc algebra with a given family is homogeneous when the class is. -/
theorem exists_algEquiv_springerFibre [Fintype (CrossinglessMatching n)] :
    ∃ e : ArcAlgebra.compatibleFamilies ℤ (DualNumber ℤ) n ≃ₐ[ℤ]
        DirectSum ℕ fun i => singularCohomologyB ℤ (SpringerFibre (twoBlockNilpotent n)) ℤ i,
      ∀ (u : ArcAlgebra.compatibleFamilies ℤ (DualNumber ℤ) n)
        (z : KhovanovArc.Generator (KhovanovArc.vertical n) (KhovanovArc.verticalState n) → ℤ),
        ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u.1 = KhovanovArc.toArc z →
          ∀ k : ℤ, (∀ g, z g ≠ 0 → KhovanovArc.Generator.degree g = k) ↔
            ∀ i : ℕ, (i : ℤ) ≠ k → e u i = 0 := by
  obtain ⟨x, p, hx⟩ := exists_isSphereClass_cubeBoundary
  obtain ⟨e₀, he₀⟩ := ArcAlgebra.exists_algEquiv_compatibleFamilies hx even_two two_ne_zero
    (toriInclusion (n := n)) eq_zero_of_toriInclusion exists_restrict_iff
  let Ψ := ((homeomorphTori n).trans (homeomorphAllTori n)).toHomotopyEquiv
  let T := AlgEquiv.ofBijective (singularCohomologyRingMap ℤ Ψ.toFun)
    (singularCohomologyRingMap_bijective ℤ Ψ)
  refine ⟨e₀.symm.trans T, fun u z hz k => ?_⟩
  have hu : ∀ a, hx.torusHom even_two two_ne_zero _ (u.1 a) =
      singularCohomologyRingMap ℤ (toriInclusion a) (e₀.symm u) := fun a => by
    rw [← he₀ (e₀.symm u) a, e₀.apply_symm_apply]
  rw [KhovanovArc.isHomogeneous_iff_torusHom hx even_two two_ne_zero hz k]
  simp only [hu]
  rw [← ArcAlgebra.isHomogeneous_iff_forall_restrict toriInclusion eq_zero_of_toriInclusion]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [AlgEquiv.trans_apply]
  change _ ↔ singularCohomologyRingMap ℤ Ψ.toFun (e₀.symm u) i = 0
  rw [singularCohomologyRingMap_apply]
  exact ((singularCohomologyB.bijective_map_of_homotopyEquiv Ψ _ rfl i).1.eq_iff'
    (map_zero _)).symm

end Khovanov.SpringerFibre
