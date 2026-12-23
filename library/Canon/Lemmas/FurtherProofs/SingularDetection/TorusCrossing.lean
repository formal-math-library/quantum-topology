/-
Excisions along tori, as three-manifolds glued crosswise.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardPieces
import Canon.Lemmas.Manifold.FlatTorusPiCircle
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.Manifold.Orientation.SphereFrame.Basic
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold.Surgery.LocalDiffeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Join.Crossing
import Canon.Lemmas.FurtherProofs.SingularDetection.ExcisionCut
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType

/-!
# Excisions along tori as crossings

An excision along tori cuts a closed oriented three-manifold along two tori and glues it again
crosswise.  The gluing map is a bijection of the two manifolds: on the complement of the tori it is
the identification that belongs to the excision, and the tori go to those of the same number.

## Main definitions

* `FarTopology.Excision.torusAngles`: the torus as a product of two circles.
* `FarTopology.Excision.TorusExcision.reglue`: the gluing map.

## Main result

* `FarTopology.Excision.TorusExcision.exists_isCrossing`: the new manifold is glued crosswise.
-/

open scoped Manifold ContDiff
open Set Topology Manifold Function Module
open Manifold3 (realLine)

noncomputable section

namespace FarTopology.Excision

open FurtherProofs.InstantonKnot.Join (IsCrossing)

/-! ### The torus -/

/-- The two angles of the torus. -/
def torusAngles : FlatTorus 2 ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ Circle × Circle where
  toEquiv := FlatTorus.piCircle.toEquiv.trans (finTwoArrowEquiv Circle)
  contMDiff_toFun := ((contMDiff_pi_apply _ 0).comp FlatTorus.piCircle.contMDiff).prodMk
    ((contMDiff_pi_apply _ 1).comp FlatTorus.piCircle.contMDiff)
  contMDiff_invFun := FlatTorus.piCircle.symm.contMDiff.comp <| contMDiff_pi _ fun i => by
    fin_cases i
    · exact contMDiff_fst
    · exact contMDiff_snd

/-- A positive collar, read in the angles and the height, keeps the orientation of space. -/
theorem IsPositiveCollar.preservesAt {X : TwistedLink} {c : TorusLine → X.Y}
    (h : IsPositiveCollar X c) (q : EuclideanSpace ℝ (Fin 3)) :
    (Orientation.euclidean 3).PreservesAt X.orientation (c ∘ torusCoord) q := by
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have he (i) : e i = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1 := by
    simp [e]
  have h1 := h q
  rw [frameSign] at h1
  split_ifs at h1 with h2
  · obtain ⟨b, hb, hbo⟩ := h2
    exact Orientation.preservesAt_of_basis rfl e (Basis.orientation_reindex _ _) b hbo fun i =>
      (congrArg _ (he i)).trans (congrFun hb i).symm
  · norm_num at h1

/-- The torus has an orientation which all positive collars keep. -/
theorem exists_preserves_collar : ∃ o : Orientation (𝓡 2) (FlatTorus 2), ∀ {X : TwistedLink}
    {c : TorusLine → X.Y}, IsLocalDiffeomorph (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ c →
      IsPositiveCollar X c →
        (o.prod realLine).Preserves X.orientation fun p => c (torusAngles p.1, p.2) := by
  let G := torusAngles.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  have h1 : IsLocalDiffeomorph (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (G.symm ∘ torusCoord) := fun q =>
    (isLocalDiffeomorph_torusCoord q).comp _ _ (G.symm.isLocalDiffeomorph _)
  obtain ⟨o, ho⟩ : ∃ o : Orientation (𝓡 2) (FlatTorus 2),
      (Orientation.euclidean 3).Preserves (o.prod realLine) (G.symm ∘ torusCoord) := by
    rcases (Orientation.euclidean 3).forall_preservesAt_or_forall_neg
      ((FlatTorus.orientation 2).prod realLine) (n := ∞) (by simp) isPreconnected_univ
        fun q _ => h1 q with h | h
    · exact ⟨_, fun q => h q trivial⟩
    · refine ⟨-FlatTorus.orientation 2, fun q => ?_⟩
      rw [Orientation.neg_prod]
      exact h q trivial
  refine ⟨o, fun {X c} hc hX p => ?_⟩
  obtain ⟨u, hu⟩ := Circle.exp_surjective (torusAngles p.1).1
  obtain ⟨v, hv⟩ := Circle.exp_surjective (torusAngles p.1).2
  have hq : torusCoord (WithLp.toLp 2 ![u, v, p.2]) = G p := Prod.ext (Prod.ext hu hv) rfl
  have h2 : (c ∘ G) ∘ (G.symm ∘ torusCoord) = c ∘ torusCoord := funext fun q =>
    congrArg c (G.apply_symm_apply _)
  have h3 := (ho (WithLp.toLp 2 ![u, v, p.2])).of_comp_right (h2 ▸ hX.preservesAt _)
    (((G.isLocalDiffeomorph _).comp _ _ (hc _)).mdifferentiableAt (by simp))
    ((h1 _).mdifferentiableAt (by simp))
  rw [comp_apply, hq, G.symm_apply_apply] at h3
  exact h3

/-! ### The two collars -/

section Collars

variable {X : TwistedLink} {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}

/-- A point lies in one of the two collars at most, at one place. -/
theorem IsCollarPair.eq_and_eq (h : IsCollarPair X F c) {i j : Fin 2} {a b : TorusLine}
    (hab : c i a = c j b) : i = j ∧ a = b := by
  obtain rfl : i = j := by
    by_contra hij
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact disjoint_left.1 h.2 ⟨a, rfl⟩ ⟨b, hab.symm⟩
    · exact disjoint_left.1 h.2 ⟨b, rfl⟩ ⟨a, hab⟩
    · exact hij rfl
  exact ⟨rfl, (h.1 i).1.injective hab⟩

/-- The two collars together are embedded. -/
theorem IsCollarPair.isOpenEmbedding_elim (h : IsCollarPair X F c) {S : Type} [TopologicalSpace S]
    (g : S ≃ₜ Circle × Circle) : IsOpenEmbedding fun p : (S ⊕ S) × ℝ =>
      p.1.elim (fun s => c 1 (g s, p.2)) fun s => c 0 (g s, p.2) := by
  have h1 (i) : IsOpenEmbedding fun p : S × ℝ => c i (g p.1, p.2) :=
    (h.1 i).1.comp (g.prodCongr (.refl ℝ)).isOpenEmbedding
  convert ((h1 1).sumElim (h1 0) (Injective.sumElim (h1 1).injective (h1 0).injective
    fun a b hab => absurd (h.eq_and_eq hab).1 (by decide))).comp
      (Homeomorph.sumProdDistrib (X := S) (Y := S) (Z := ℝ)).isOpenEmbedding using 1
  funext p
  obtain ⟨s | s, t⟩ := p <;> rfl

/-- The middles of the two collars. -/
theorem range_elim_eq {Y S : Type} (c : Fin 2 → TorusLine → Y) (g : S ≃ Circle × Circle) :
    range (fun p : S ⊕ S => p.elim (fun s => c 1 (g s, 0)) fun s => c 0 (g s, 0)) =
      coreTori c := by
  ext y
  constructor
  · rintro ⟨s | s, rfl⟩
    exacts [mem_iUnion.2 ⟨1, g s, rfl⟩, mem_iUnion.2 ⟨0, g s, rfl⟩]
  · intro h
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 h
    fin_cases i
    exacts [⟨.inr (g.symm p), by simp⟩, ⟨.inl (g.symm p), by simp⟩]

end Collars

/-! ### The gluing map -/

namespace TorusExcision

variable {X X' : TwistedLink} (D : TorusExcision X X')

open Classical in
/-- The gluing map, which keeps the tori. -/
def reglue (y : X.Y) : X'.Y :=
  if h : ∃ a : Fin 2 × Circle × Circle, D.collar a.1 (a.2, 0) = y then
    D.collar' h.choose.1 (h.choose.2, 0) else D.cut y

theorem reglue_collar (i : Fin 2) (p : Circle × Circle) :
    D.reglue (D.collar i (p, 0)) = D.collar' i (p, 0) := by
  have h : ∃ a : Fin 2 × Circle × Circle, D.collar a.1 (a.2, 0) = D.collar i (p, 0) :=
    ⟨(i, p), rfl⟩
  obtain ⟨h1, h2⟩ := D.isCollarPair.eq_and_eq h.choose_spec
  rw [reglue, dif_pos h, h1, h2]

theorem reglue_of_notMem {y : X.Y} (hy : y ∉ coreTori D.collar) : D.reglue y = D.cut y :=
  dif_neg fun ⟨a, ha⟩ => hy (mem_iUnion.2 ⟨a.1, a.2, ha⟩)

theorem reglue_of_nonpos (i : Fin 2) (p : Circle × Circle) {t : ℝ} (ht : t ≤ 0) :
    D.reglue (D.collar i (p, t)) = D.collar' i (p, t) := by
  rcases ht.lt_or_eq with ht | rfl
  · rw [D.reglue_of_notMem (D.isCollarPair.notMem_coreTori i p ht.ne), D.cut_neg i p t ht]
  · exact D.reglue_collar i p

theorem reglue_of_pos (i : Fin 2) (p : Circle × Circle) {t : ℝ} (ht : 0 < t) :
    D.reglue (D.collar i (p, t)) = D.collar' i.rev (p, t) := by
  rw [D.reglue_of_notMem (D.isCollarPair.notMem_coreTori i p ht.ne'), D.cut_pos i p t ht]

/-- The gluing map of the excision back is the inverse. -/
theorem symm_reglue_reglue (y : X.Y) : D.symm.reglue (D.reglue y) = y := by
  by_cases hy : y ∈ coreTori D.collar
  · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hy
    exact (congrArg _ (D.reglue_collar i p)).trans (D.symm.reglue_collar i p)
  · rw [D.reglue_of_notMem hy]
    exact (D.symm.reglue_of_notMem (D.mapsTo_cut hy)).trans (D.uncut_cut y hy)

/-- Off the tori the gluing map is smooth and keeps orientations. -/
theorem isLocalDiffeomorphAt_reglue {y : X.Y} (hy : y ∉ coreTori D.collar) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.reglue y ∧
      X.orientation.PreservesAt X'.orientation D.reglue y := by
  have hO := D.isCollarPair.isClosed_coreTori.isOpen_compl
  have h1 {z : X.Y} (hz : z ∉ coreTori D.collar) : D.cut =ᶠ[𝓝 z] D.reglue :=
    Filter.mem_of_superset (hO.mem_nhds hz) fun _ h => (D.reglue_of_notMem h).symm
  have h2 := (D.preserves_cut y hy).congr_of_eventuallyEq (h1 hy)
  refine ⟨h2.isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint ?_, h2⟩
  filter_upwards [hO.mem_nhds hy] with z hz
  exact (D.contMDiffOn_cut.contMDiffAt (hO.mem_nhds hz)).congr_of_eventuallyEq (h1 hz).symm

/-- **Excisions along tori** glue crosswise. -/
theorem exists_isCrossing :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S)
      (_ : IsManifold (𝓡 2) ∞ S) (g : S ≃ₜ Circle × Circle) (o : Manifold.Orientation (𝓡 2) S)
      (Ψ : X.Y ≃ X'.Y), Surface.IsOfType S 1 0 0 ∧ ContMDiff (𝓡 2) ((𝓡 1).prod (𝓡 1)) ∞ g ∧
        IsCrossing o X.orientation X'.orientation
          (fun p => p.1.elim (fun s => D.collar 1 (g s, p.2)) fun s => D.collar 0 (g s, p.2))
          (fun p => p.1.elim (fun s => D.collar' 1 (g s, p.2)) fun s => D.collar' 0 (g s, p.2)) Ψ ∧
        ∀ y ∉ coreTori D.collar, Ψ y = D.cut y := by
  obtain ⟨o, ho⟩ := exists_preserves_collar
  let G := torusAngles.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)
  let g := torusAngles.toHomeomorph
  have h1 {X : TwistedLink} {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y}
      (h : IsCollarPair X F c) (i : Fin 2) : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        fun p : FlatTorus 2 × ℝ => c i (torusAngles p.1, p.2) := fun p =>
    (G.isLocalDiffeomorph p).comp _ _ (h.isLocalDiffeomorph i _)
  have h2 {X X' : TwistedLink} (E : TorusExcision X X') (y) (hy : y ∉ range fun p =>
      Sum.elim (fun s => E.collar 1 (g s, 0)) (fun s => E.collar 0 (g s, 0)) p) :=
    E.isLocalDiffeomorphAt_reglue (range_elim_eq E.collar g.toEquiv ▸ hy)
  refine ⟨FlatTorus 2, inferInstance, inferInstance, inferInstance, g, o,
    ⟨D.reglue, D.symm.reglue, D.symm_reglue_reglue, D.symm.symm_reglue_reglue⟩,
    Surface.isOfType_torus.of_homeomorph g.symm, torusAngles.contMDiff,
    ⟨⟨D.isCollarPair.isOpenEmbedding_elim g, D.isCollarPair'.isOpenEmbedding_elim g, ?_, ?_,
      fun y hy => (h2 D y hy).1.contMDiffAt.continuousAt,
      fun y hy => (h2 D.symm y hy).1.contMDiffAt.continuousAt⟩,
      h1 D.isCollarPair 1, h1 D.isCollarPair 0, h1 D.isCollarPair' 1, h1 D.isCollarPair' 0,
      fun y hy => (h2 D y hy).1,
      ho (D.isCollarPair.isLocalDiffeomorph 1) (D.isCollarPair.1 1).2.2.1,
      ho (D.isCollarPair.isLocalDiffeomorph 0) (D.isCollarPair.1 0).2.2.1,
      fun y hy => (h2 D y hy).2⟩, fun y hy => D.reglue_of_notMem hy⟩
  · rintro (s | s) t ht
    exacts [D.reglue_of_nonpos 1 _ ht, D.reglue_of_nonpos 0 _ ht]
  · rintro (s | s) t ht
    exacts [D.reglue_of_pos 1 _ ht, D.reglue_of_pos 0 _ ht]

end TorusExcision

end FarTopology.Excision
