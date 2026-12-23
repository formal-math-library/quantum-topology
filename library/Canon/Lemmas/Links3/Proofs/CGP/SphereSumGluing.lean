/-
How the connected sums of triples of the proofs differ from the official ones.
-/
import Canon.Lemmas.Links3.Proofs.CGP.SphereSums
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft

/-!
# The manifolds of a connected sum of triples

In the proofs two manifolds are summed by gluing the exteriors of two closed unit balls along a
shell about them.  Officially the exteriors of the centres of two balls are glued, along all of the
two punctured balls, by the inversion.  These are the same sums: the maps of the exteriors extend
over the punctured balls in one way.  So the connected sums of triples of the proofs and the
official ones differ in one respect alone, in how the balls meet the graphs.

## Main definitions

* `Published3.Links.SphereSums.IsShellGluing`: the conditions of the proofs on the manifolds.
* `Published3.Links.SphereSums.IsSphereGluing`: the official conditions on the manifolds.

## Main results

* `Published3.Links.SphereSums.isShellGluing_iff`: the two agree.
* `Published3.Links.SphereSums.isSphereSum_iff`: the official sums of triples.
* `Published3.Links.SphereSums.isSphereSum_other_iff`: the sums of triples of the proofs, by the
  official gluing of the manifolds.
-/

open Canon (sphereTurn collarShell standardOrientation PreservesOrientationAt)
open Canon.ModifiedStrand (mirror)
open BordismB Function Metric Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.SphereSums

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Multiplication by two. -/
def double : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)

/-- The values of the multiplication by two. -/
theorem double_apply (v : E) : double v = (2 : ℝ) • v := rfl

/-- The inversion of the smaller balls is the turn of the larger ones. -/
theorem double_mirror_inversion (v : E) :
    double (mirror (EuclideanGeometry.inversion 0 1 v)) = sphereTurn (double v) := by
  rw [double_apply, double_apply, EuclideanGeometry.inversion, sphereTurn, norm_smul, map_smul,
    vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, map_smul, smul_smul, smul_smul, dist_zero_right]
  congr 1
  simp only [Real.norm_ofNat]
  ring

/-- A linear map of positive determinant preserves orientation. -/
theorem preservesOrientationAt_of_det_pos (A : E ≃L[ℝ] E)
    (hA : 0 < LinearMap.det (A : E →L[ℝ] E).toLinearMap) (v : E) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) A v := by
  refine (Canon.preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [Canon.differential, mfderiv_eq_fderiv, show fderiv ℝ A v = _ from A.fderiv]
  exact hA

/-- A linear map of negative determinant reverses orientation. -/
theorem preservesOrientationAt_of_det_neg (A : E ≃L[ℝ] E)
    (hA : LinearMap.det (A : E →L[ℝ] E).toLinearMap < 0) (v : E) :
    PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3) A v := by
  have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ A v := A.toDiffeomorph.isLocalDiffeomorph v
  refine (Canon.preservesOrientationAt_or_neg
    (Canon.bijective_differential hl (by simp))).resolve_left fun h => ?_
  have hdet := (Canon.preservesOrientation_self_iff_det_pos _ _).1 h
  rw [Canon.differential, mfderiv_eq_fderiv, show fderiv ℝ A v = _ from A.fderiv] at hdet
  exact lt_asymm hA hdet

/-- Multiplication by two multiplies volumes by eight. -/
theorem det_double : LinearMap.det (double : E →L[ℝ] E).toLinearMap = 8 := by
  have h : (double : E →L[ℝ] E).toLinearMap = (2 : ℝ) • LinearMap.id := rfl
  rw [h, LinearMap.det_smul, LinearMap.det_id, finrank_euclideanSpace_fin]
  norm_num

/-- The doubled mirror reverses orientation. -/
theorem det_double_mirror : LinearMap.det (mirror.trans double : E →L[ℝ] E).toLinearMap < 0 := by
  have h : (mirror.trans double : E →L[ℝ] E).toLinearMap =
      (double : E →L[ℝ] E).toLinearMap ∘ₗ (mirror : E →L[ℝ] E).toLinearMap := rfl
  rw [h, LinearMap.det_comp, det_double, Canon.ModifiedStrand.det_mirror]
  norm_num

/-- The turn in terms of the inversion. -/
theorem sphereTurn_eq :
    sphereTurn = mirror.trans double ∘ EuclideanGeometry.inversion 0 1 ∘ double.symm := by
  funext v
  have h := double_mirror_inversion (double.symm v)
  rw [double.apply_symm_apply] at h
  exact h.symm

/-- The inversion is an orientation-reversing local diffeomorphism off the centre. -/
theorem inversion_spec {v : E} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (EuclideanGeometry.inversion 0 1) v ∧
      PreservesOrientationAt (standardOrientation 3) (-standardOrientation 3)
        (EuclideanGeometry.inversion 0 1) v := by
  obtain ⟨i, i', h1, -, h3, -, -, -, -, h8⟩ := exists_sphere_charts
  refine ⟨.of_comp_left (Manifold.mdifferentiableAt_inversion hv).continuousAt (h3 _)
    (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (h1 v) ?_), ?_⟩
  · filter_upwards [isOpen_ne.mem_nhds hv] with u hu using h8 u hu
  · have h : (Manifold.Orientation.euclidean 3).PreservesAt (-(Manifold.Orientation.euclidean 3))
        (EuclideanGeometry.inversion 0 1) v := Manifold.Orientation.preservesAt_neg_inversion _ hv
    rw [Manifold.Orientation.preservesAt_iff_other] at h
    rw [← Manifold.Orientation.toOther_euclidean]
    exact h

/-- The turn of the shell is a positive local diffeomorphism off the centre. -/
theorem sphereTurn_spec {v : E} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ sphereTurn v ∧
      PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) sphereTurn v := by
  have hd : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ double.symm v :=
    double.symm.toDiffeomorph.isLocalDiffeomorph v
  obtain ⟨h1, h2⟩ := inversion_spec ((map_ne_zero_iff _ double.symm.injective).2 hv)
  have hm : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (mirror.trans double)
      (EuclideanGeometry.inversion 0 1 (double.symm v)) :=
    (mirror.trans double).toDiffeomorph.isLocalDiffeomorph _
  have h3 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      (EuclideanGeometry.inversion 0 1 ∘ double.symm) v := hd.comp _ _ h1
  have hp : 0 < LinearMap.det (double.symm : E →L[ℝ] E).toLinearMap := by
    have h : LinearMap.det (double.symm : E →L[ℝ] E).toLinearMap *
        LinearMap.det (double : E →L[ℝ] E).toLinearMap = 1 := by
      rw [← LinearMap.det_comp, ← LinearMap.det_id (M := E) (A := ℝ)]
      exact congrArg _ (LinearMap.ext double.symm_apply_apply)
    rw [det_double] at h
    linarith
  rw [sphereTurn_eq]
  refine ⟨h3.comp _ _ hm, PreservesOrientationAt.comp (o' := -standardOrientation 3)
    (Canon.preservesOrientationAt_neg_left_iff.2
      (preservesOrientationAt_of_det_neg (mirror.trans double) det_double_mirror _))
    (PreservesOrientationAt.comp h2 (preservesOrientationAt_of_det_pos double.symm hp v)
      (h1.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp)))
    (hm.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp))⟩

/-- The turn is injective. -/
theorem sphereTurn_injective : Injective sphereTurn :=
  (show Involutive sphereTurn from Canon.sphereTurn_sphereTurn).injective

/-- The turn keeps off the centre. -/
theorem sphereTurn_ne_zero {v : E} (hv : v ≠ 0) : sphereTurn v ≠ 0 := fun h => hv <|
  sphereTurn_injective (h.trans (show sphereTurn 0 = 0 by simp [sphereTurn]).symm)

section Shell

variable {M₁ M₂ P : Canon.ClosedOrientedManifold 3} {φ₁ : E → M₁.carrier} {φ₂ : E → M₂.carrier}
  {e₁ : M₁.carrier → P.carrier} {e₂ : M₂.carrier → P.carrier}

variable (M₁) in
/-- A positive ball chart of a manifold. -/
structure IsPositiveChart (φ : E → M₁.carrier) : Prop where
  /-- The chart is a local diffeomorphism. -/
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ
  /-- The chart is injective. -/
  injective : Injective φ
  /-- The chart preserves orientation. -/
  positive : Canon.IsOrientationPreserving (standardOrientation 3) M₁.orientation φ

variable (M₁ P) in
/-- A map is a positive local diffeomorphism at every point of a set. -/
def IsPositiveOn (U : Set M₁.carrier) (e : M₁.carrier → P.carrier) : Prop :=
  ∀ p ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ e p ∧
    PreservesOrientationAt M₁.orientation P.orientation e p

variable (M₁ M₂ P φ₁ φ₂ e₁ e₂) in
/-- The conditions of a sum of the proofs on the manifolds alone: `P` is covered by the exteriors of
the unit balls of two charts, which meet in the shell between the radii one and four, where the
charts differ by the turn. -/
structure IsShellGluing : Prop where
  /-- The first chart. -/
  chart₁ : IsPositiveChart M₁ φ₁
  /-- The second chart. -/
  chart₂ : IsPositiveChart M₂ φ₂
  /-- The map of the first exterior. -/
  exterior₁ : IsPositiveOn M₁ P (φ₁ '' closedBall 0 1)ᶜ e₁
  /-- The map of the second exterior. -/
  exterior₂ : IsPositiveOn M₂ P (φ₂ '' closedBall 0 1)ᶜ e₂
  /-- The first exterior is embedded. -/
  injOn₁ : InjOn e₁ (φ₁ '' closedBall 0 1)ᶜ
  /-- The second exterior is embedded. -/
  injOn₂ : InjOn e₂ (φ₂ '' closedBall 0 1)ᶜ
  /-- The charts differ by the turn. -/
  turn : ∀ v ∈ collarShell, e₁ (φ₁ v) = e₂ (φ₂ (sphereTurn v))
  /-- The exteriors cover the manifold. -/
  cover : e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∪ e₂ '' (φ₂ '' closedBall 0 1)ᶜ = univ
  /-- The exteriors meet in the shell alone. -/
  overlap : e₁ '' (φ₁ '' closedBall 0 1)ᶜ ∩ e₂ '' (φ₂ '' closedBall 0 1)ᶜ ⊆
    e₁ '' (φ₁ '' collarShell)

/-- A point of a chart lies off the closed unit ball exactly when its norm is greater than one. -/
theorem IsPositiveChart.notMem_iff (h : IsPositiveChart M₁ φ₁) {v : E} :
    φ₁ v ∈ (φ₁ '' closedBall 0 1)ᶜ ↔ 1 < ‖v‖ := by
  rw [mem_compl_iff, h.injective.mem_set_image, mem_closedBall_zero_iff, not_le]

/-- The exterior of the closed unit ball is open. -/
theorem IsPositiveChart.isOpen_compl (h : IsPositiveChart M₁ φ₁) :
    IsOpen (φ₁ '' closedBall 0 1)ᶜ :=
  ((isCompact_closedBall _ _).image h.isLocalDiffeomorph.contMDiff.continuous).isClosed.isOpen_compl

/-- The conditions are symmetric in the two manifolds. -/
theorem IsShellGluing.symm (h : IsShellGluing M₁ M₂ P φ₁ φ₂ e₁ e₂) :
    IsShellGluing M₂ M₁ P φ₂ φ₁ e₂ e₁ := by
  have ht : ∀ v ∈ collarShell, e₂ (φ₂ v) = e₁ (φ₁ (sphereTurn v)) := fun v hv => by
    rw [h.turn _ (Canon.sphereTurn_mem_collarShell hv), Canon.sphereTurn_sphereTurn]
  refine ⟨h.chart₂, h.chart₁, h.exterior₂, h.exterior₁, h.injOn₂, h.injOn₁, ht,
    (union_comm _ _).trans h.cover, ?_⟩
  rw [inter_comm]
  refine h.overlap.trans ?_
  rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, Canon.sphereTurn_mem_collarShell hv, rfl⟩, (h.turn v hv).symm⟩

/-- The map `j` continues the map of the first exterior over the punctured ball, by the turn. -/
def Continues (φ₁ : E → M₁.carrier) (φ₂ : E → M₂.carrier) (e₁ : M₁.carrier → P.carrier)
    (e₂ : M₂.carrier → P.carrier) (j : M₁.carrier → P.carrier) : Prop :=
  EqOn e₁ j (φ₁ '' closedBall 0 1)ᶜ ∧ ∀ v ≠ 0, ‖v‖ < 4 → j (φ₁ v) = e₂ (φ₂ (sphereTurn v))

namespace IsShellGluing

variable (h : IsShellGluing M₁ M₂ P φ₁ φ₂ e₁ e₂)
include h

/-- The map of the first exterior can be continued. -/
theorem exists_continues : ∃ j, Continues φ₁ φ₂ e₁ e₂ j := by
  classical
  refine ⟨fun p => if hp : ∃ v, ‖v‖ ≤ 1 ∧ φ₁ v = p then e₂ (φ₂ (sphereTurn hp.choose)) else e₁ p,
    fun p hp => ?_, fun v _ hv => ?_⟩
  · have hn : ¬ ∃ v, ‖v‖ ≤ 1 ∧ φ₁ v = p := fun ⟨v, hv, e⟩ =>
      hp ⟨v, mem_closedBall_zero_iff.2 hv, e⟩
    beta_reduce
    rw [dif_neg hn]
  · by_cases h1 : ‖v‖ ≤ 1
    · have hp : ∃ u, ‖u‖ ≤ 1 ∧ φ₁ u = φ₁ v := ⟨v, h1, rfl⟩
      exact (dif_pos hp).trans (by rw [h.chart₁.injective hp.choose_spec.2])
    · refine (dif_neg ?_).trans (h.turn v ⟨not_le.1 h1, hv⟩)
      rintro ⟨u, hu, e⟩
      exact h1 (h.chart₁.injective e ▸ hu)

variable {j : M₁.carrier → P.carrier} (hj : Continues φ₁ φ₂ e₁ e₂ j)
include hj

/-- The continued map is a positive local diffeomorphism off the centre of the ball. -/
theorem isPositiveOn_continued : IsPositiveOn M₁ P {φ₁ 0}ᶜ j := by
  intro p hp
  by_cases hpb : p ∈ φ₁ '' closedBall 0 1
  · obtain ⟨v, hv, rfl⟩ := hpb
    have hv0 : v ≠ 0 := fun e => hp (congrArg φ₁ e)
    have hv1 : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    have ht : φ₂ (sphereTurn v) ∈ (φ₂ '' closedBall 0 1)ᶜ := h.chart₂.notMem_iff.2 <| by
      rw [Canon.norm_sphereTurn, lt_div_iff₀ (norm_pos_iff.2 hv0)]
      linarith
    have hev : ∀ᶠ u in 𝓝 v, j (φ₁ u) = (e₂ ∘ φ₂ ∘ sphereTurn) u := by
      filter_upwards [isOpen_ne.mem_nhds hv0, (isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖v‖ < 4 by linarith)] with u hu hu4 using hj.2 u hu hu4
    obtain ⟨t1, t2⟩ := sphereTurn_spec hv0
    obtain ⟨s1, s2⟩ := h.exterior₂ _ ht
    have hφ := h.chart₂.isLocalDiffeomorph (sphereTurn v)
    have h1 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (φ₂ ∘ sphereTurn) v := t1.comp _ _ hφ
    have h2 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (e₂ ∘ φ₂ ∘ sphereTurn) v := h1.comp _ _ s1
    have h3 : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ j (φ₁ v) :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (h.chart₁.isLocalDiffeomorph v) h2 hev
    refine ⟨h3, PreservesOrientationAt.of_comp_right (h.chart₁.positive v) ?_
      (h3.mdifferentiableAt (by simp))
      ((h.chart₁.isLocalDiffeomorph v).mdifferentiableAt (by simp))⟩
    have h4 : PreservesOrientationAt (standardOrientation 3) M₂.orientation (φ₂ ∘ sphereTurn) v :=
      PreservesOrientationAt.comp (h.chart₂.positive _) t2 (hφ.mdifferentiableAt (by simp))
        (t1.mdifferentiableAt (by simp))
    have h5 : PreservesOrientationAt (standardOrientation 3) P.orientation
        (e₂ ∘ φ₂ ∘ sphereTurn) v :=
      PreservesOrientationAt.comp s2 h4 (s1.mdifferentiableAt (by simp))
        (h1.mdifferentiableAt (by simp))
    exact h5.congr hev
  · have hev : e₁ =ᶠ[𝓝 p] j := by
      filter_upwards [h.chart₁.isOpen_compl.mem_nhds hpb] with q hq using hj.1 hq
    obtain ⟨h1, h2⟩ := h.exterior₁ p hpb
    exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 hev, h2.congr hev.symm⟩

/-- The continued map is injective off the centre of the ball. -/
theorem injOn_continued : InjOn j {φ₁ 0}ᶜ := by
  have key : ∀ v : E, φ₁ v ≠ φ₁ 0 → ‖v‖ ≤ 1 → 1 < ‖sphereTurn v‖ ∧
      j (φ₁ v) = e₂ (φ₂ (sphereTurn v)) := fun v hv h1 => by
    have hv0 : v ≠ 0 := fun e => hv (congrArg φ₁ e)
    refine ⟨?_, hj.2 v hv0 (by linarith)⟩
    rw [Canon.norm_sphereTurn, lt_div_iff₀ (norm_pos_iff.2 hv0)]
    linarith
  have hmix : ∀ v : E, φ₁ v ≠ φ₁ 0 → ‖v‖ ≤ 1 → ∀ q ∉ φ₁ '' closedBall 0 1, j (φ₁ v) ≠ j q := by
    intro v hv h1 q hq e
    obtain ⟨h2, h3⟩ := key v hv h1
    have h4 : e₁ q = e₂ (φ₂ (sphereTurn v)) := (hj.1 hq).trans (e.symm.trans h3)
    obtain ⟨_, ⟨u, hu, rfl⟩, h5⟩ := h.overlap ⟨⟨q, hq, h4⟩, ⟨_, h.chart₂.notMem_iff.2 h2, rfl⟩⟩
    have h6 := h.injOn₂ (h.chart₂.notMem_iff.2 (Canon.sphereTurn_mem_collarShell hu).1)
      (h.chart₂.notMem_iff.2 h2) ((h.turn u hu).symm.trans h5)
    rw [sphereTurn_injective (h.chart₂.injective h6)] at hu
    exact absurd hu.1 (not_lt.2 h1)
  intro p hp q hq e
  by_cases hpb : p ∈ φ₁ '' closedBall 0 1 <;> by_cases hqb : q ∈ φ₁ '' closedBall 0 1
  · obtain ⟨v, hv, rfl⟩ := hpb
    obtain ⟨w, hw, rfl⟩ := hqb
    obtain ⟨h1, h2⟩ := key v hp (mem_closedBall_zero_iff.1 hv)
    obtain ⟨h3, h4⟩ := key w hq (mem_closedBall_zero_iff.1 hw)
    rw [sphereTurn_injective (h.chart₂.injective (h.injOn₂ (h.chart₂.notMem_iff.2 h1)
      (h.chart₂.notMem_iff.2 h3) (h2.symm.trans (e.trans h4))))]
  · obtain ⟨v, hv, rfl⟩ := hpb
    exact absurd e (hmix v hp (mem_closedBall_zero_iff.1 hv) q hqb)
  · obtain ⟨w, hw, rfl⟩ := hqb
    exact absurd e.symm (hmix w hq (mem_closedBall_zero_iff.1 hw) p hpb)
  · exact h.injOn₁ hpb hqb ((hj.1 hpb).trans (e.trans (hj.1 hqb).symm))

end IsShellGluing

end Shell

section Official

variable {M₁ M₂ P : ClosedOrientedManifold 3}

variable (M₁ M₂ P) in
/-- The official conditions of a connected sum on the manifolds: `P` is covered by copies of the two
manifolds without the centres of two balls, which overlap in the punctured balls, matched by the
inversion. -/
structure IsSphereGluing (i₁ : E → M₁.carrier) (i₂ : E → M₂.carrier) (j₁ : M₁.carrier → P.carrier)
    (j₂ : M₂.carrier → P.carrier) : Prop where
  /-- The first ball is a local diffeomorphism. -/
  isLocalDiffeomorph₁ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₁
  /-- The first ball is embedded. -/
  injective₁ : Injective i₁
  /-- The second ball is a local diffeomorphism. -/
  isLocalDiffeomorph₂ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ i₂
  /-- The second ball is embedded. -/
  injective₂ : Injective i₂
  /-- The balls have opposite orientations. -/
  exists_orientation : ∃ o : Orientation ℝ E (Fin (Module.finrank ℝ _)),
    (Manifold.Orientation.ofModel (𝓡 3) o).Preserves M₁.orientation i₁ ∧
      (Manifold.Orientation.ofModel (𝓡 3) o).Reverses M₂.orientation i₂
  /-- The first copy is a local diffeomorphism. -/
  isLocalDiffeomorphOn₁ : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₁ {i₁ 0}ᶜ
  /-- The first copy is embedded. -/
  injOn₁ : InjOn j₁ {i₁ 0}ᶜ
  /-- The second copy is a local diffeomorphism. -/
  isLocalDiffeomorphOn₂ : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j₂ {i₂ 0}ᶜ
  /-- The second copy is embedded. -/
  injOn₂ : InjOn j₂ {i₂ 0}ᶜ
  /-- The first copy keeps the orientation. -/
  preservesAt₁ : ∀ x, x ≠ i₁ 0 → M₁.orientation.PreservesAt P.orientation j₁ x
  /-- The second copy keeps the orientation. -/
  preservesAt₂ : ∀ x, x ≠ i₂ 0 → M₂.orientation.PreservesAt P.orientation j₂ x
  /-- The copies cover the sum. -/
  cover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  /-- The copies overlap in the punctured balls. -/
  overlap : j₁ '' {i₁ 0}ᶜ ∩ j₂ '' {i₂ 0}ᶜ = j₁ '' (i₁ '' {0}ᶜ)
  /-- The punctured balls are matched by the inversion. -/
  inversion : ∀ v, v ≠ 0 → j₁ (i₁ v) = j₂ (i₂ (EuclideanGeometry.inversion 0 1 v))

end Official

section Agreement

variable {M₁ M₂ P : Canon.ClosedOrientedManifold 3} {φ₁ : E → M₁.carrier} {φ₂ : E → M₂.carrier}
  {e₁ : M₁.carrier → P.carrier} {e₂ : M₂.carrier → P.carrier}

/-- **The sums of the proofs glue the manifolds officially**: the exteriors of two balls are glued
along a shell exactly when their maps are parts of those of an official gluing, for the balls with
twice the radius, the second one mirrored. -/
theorem isShellGluing_iff :
    IsShellGluing M₁ M₂ P φ₁ φ₂ e₁ e₂ ↔ IsPositiveChart M₁ φ₁ ∧ IsPositiveChart M₂ φ₂ ∧
      ∃ j₁ j₂, IsSphereGluing (.ofOther M₁) (.ofOther M₂) (.ofOther P) (φ₁ ∘ double)
        (φ₂ ∘ double ∘ mirror) j₁ j₂ ∧
          EqOn e₁ j₁ (φ₁ '' closedBall 0 1)ᶜ ∧ EqOn e₂ j₂ (φ₂ '' closedBall 0 1)ᶜ := by
  have h01 : (φ₁ ∘ double) 0 = φ₁ 0 := congrArg φ₁ (map_zero double)
  have h02 : (φ₂ ∘ double ∘ mirror) 0 = φ₂ 0 :=
    congrArg φ₂ ((congrArg double (map_zero mirror)).trans (map_zero double))
  constructor
  · intro h
    obtain ⟨j₁, hj₁⟩ := h.exists_continues
    obtain ⟨j₂, hj₂⟩ := h.symm.exists_continues
    -- the two continued maps differ by the turn on all of the punctured balls
    have hR : ∀ w : E, w ≠ 0 → j₁ (φ₁ w) = j₂ (φ₂ (sphereTurn w)) := fun w hw => by
      have h0 := norm_pos_iff.2 hw
      by_cases h4 : ‖w‖ < 4
      · refine (hj₁.2 w hw h4).trans (hj₂.1 (h.chart₂.notMem_iff.2 ?_))
        rwa [Canon.norm_sphereTurn, lt_div_iff₀ h0, one_mul]
      · refine (hj₁.1 (h.chart₁.notMem_iff.2 (by linarith))).symm.trans ?_
        rw [hj₂.2 _ (sphereTurn_ne_zero hw) ?_, Canon.sphereTurn_sphereTurn]
        rw [Canon.norm_sphereTurn, div_lt_iff₀ h0]
        linarith
    have hRi : ∀ v : E, v ≠ 0 → (j₁ ∘ φ₁ ∘ double) v =
        (j₂ ∘ φ₂ ∘ double ∘ mirror) (EuclideanGeometry.inversion 0 1 v) := fun v hv => by
      refine (hR _ ((map_ne_zero_iff _ double.injective).2 hv)).trans ?_
      exact congrArg (j₂ ∘ φ₂) (double_mirror_inversion v).symm
    have hp₁ := h.isPositiveOn_continued hj₁
    have hp₂ := h.symm.isPositiveOn_continued hj₂
    have hmem₁ : ∀ p ∈ (φ₁ '' closedBall 0 1)ᶜ, p ∈ ({φ₁ 0}ᶜ : Set M₁.carrier) := fun p hp e =>
      hp ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
    have hmem₂ : ∀ p ∈ (φ₂ '' closedBall 0 1)ᶜ, p ∈ ({φ₂ 0}ᶜ : Set M₂.carrier) := fun p hp e =>
      hp ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
    refine ⟨h.chart₁, h.chart₂, j₁, j₂, ⟨fun v => ?_, h.chart₁.injective.comp double.injective,
      fun v => ?_, h.chart₂.injective.comp (double.injective.comp mirror.injective), ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, hRi⟩, hj₁.1, hj₂.1⟩
    · exact (double.toDiffeomorph.isLocalDiffeomorph v).comp _ _ (h.chart₁.isLocalDiffeomorph _)
    · exact ((mirror.trans double).toDiffeomorph.isLocalDiffeomorph v).comp _ _
        (h.chart₂.isLocalDiffeomorph _)
    · refine ⟨_, (Manifold.Orientation.preserves_toOther_iff (Manifold.Orientation.euclidean 3)
        (BordismB.ClosedOrientedManifold.ofOther M₁).orientation (φ₁ ∘ double)).1 ?_,
        (Manifold.Orientation.reverses_toOther_iff (Manifold.Orientation.euclidean 3)
          (BordismB.ClosedOrientedManifold.ofOther M₂).orientation (φ₂ ∘ double ∘ mirror)).1 ?_⟩
      · rw [Manifold.Orientation.toOther_euclidean]
        exact fun v => PreservesOrientationAt.comp (h.chart₁.positive _)
          (preservesOrientationAt_of_det_pos double (by rw [det_double]; norm_num) v)
          ((h.chart₁.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          double.differentiableAt.mdifferentiableAt
      · rw [Manifold.Orientation.toOther_euclidean]
        exact fun v => PreservesOrientationAt.comp (o' := -standardOrientation 3)
          (Canon.preservesOrientationAt_neg_neg_iff.2 (h.chart₂.positive _))
          (preservesOrientationAt_of_det_neg (mirror.trans double) det_double_mirror v)
          ((h.chart₂.isLocalDiffeomorph _).mdifferentiableAt (by simp))
          (mirror.trans double).differentiableAt.mdifferentiableAt
    · rw [h01]
      exact fun p => (hp₁ p.1 p.2).1
    · rw [h01]
      exact h.injOn_continued hj₁
    · rw [h02]
      exact fun p => (hp₂ p.1 p.2).1
    · rw [h02]
      exact h.symm.injOn_continued hj₂
    · rw [h01]
      exact fun x hx => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (hp₁ x hx).2
    · rw [h02]
      exact fun x hx => (Manifold.Orientation.preservesAt_iff_other _ _ _ _).2 (hp₂ x hx).2
    · rw [h01, h02]
      refine eq_univ_of_forall fun y => ?_
      rcases h.cover.symm ▸ mem_univ y with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · exact Or.inl ⟨p, hmem₁ p hp, (hj₁.1 hp).symm⟩
      · exact Or.inr ⟨p, hmem₂ p hp, (hj₂.1 hp).symm⟩
    · rw [h01, h02]
      have hmk : ∀ w : E, w ≠ 0 → j₁ (φ₁ w) ∈ j₁ '' ((φ₁ ∘ double) '' {0}ᶜ) := fun w hw =>
        ⟨φ₁ w, ⟨double.symm w, (map_ne_zero_iff _ double.symm.injective).2 hw,
          congrArg φ₁ (double.apply_symm_apply w)⟩, rfl⟩
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨p, hp, rfl⟩, q, hq, e⟩
        by_cases hpr : p ∈ range φ₁
        · obtain ⟨w, rfl⟩ := hpr
          exact hmk w fun e => hp (congrArg φ₁ e)
        by_cases hqr : q ∈ range φ₂
        · obtain ⟨w, rfl⟩ := hqr
          have hw : w ≠ 0 := fun e => hq (congrArg φ₂ e)
          rw [← e, ← Canon.sphereTurn_sphereTurn w, ← hR _ (sphereTurn_ne_zero hw)]
          exact hmk _ (sphereTurn_ne_zero hw)
        have hp' : p ∈ (φ₁ '' closedBall 0 1)ᶜ := fun h => hpr (image_subset_range _ _ h)
        have hq' : q ∈ (φ₂ '' closedBall 0 1)ᶜ := fun h => hqr (image_subset_range _ _ h)
        obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := h.overlap ⟨⟨p, hp', hj₁.1 hp'⟩, q, hq', (hj₂.1 hq').trans e⟩
        rw [← he, hj₁.1 (h.chart₁.notMem_iff.2 hu.1)]
        exact hmk u (norm_pos_iff.1 (zero_lt_one.trans hu.1))
      · rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        have hw : double v ≠ 0 := (map_ne_zero_iff _ double.injective).2 hv
        exact ⟨⟨_, fun e => hw (h.chart₁.injective e), rfl⟩, φ₂ (sphereTurn (double v)),
          fun e => sphereTurn_ne_zero hw (h.chart₂.injective e), (hR _ hw).symm⟩
  · rintro ⟨h1, h2, j₁, j₂, h, he₁, he₂⟩
    have hR : ∀ w : E, w ≠ 0 → j₁ (φ₁ w) = j₂ (φ₂ (sphereTurn w)) := fun w hw => by
      have := h.inversion (double.symm w) ((map_ne_zero_iff _ double.symm.injective).2 hw)
      refine (congrArg (j₁ ∘ φ₁) (double.apply_symm_apply w).symm).trans (this.trans ?_)
      refine congrArg (j₂ ∘ φ₂) ((double_mirror_inversion _).trans ?_)
      rw [double.apply_symm_apply]
    have hinj₁ := h.injOn₁
    have hinj₂ := h.injOn₂
    have hcov := h.cover
    have hover := h.overlap
    rw [h01] at hinj₁ hcov hover
    rw [h02] at hinj₂ hcov hover
    have hmem₁ : ∀ p ∈ (φ₁ '' closedBall 0 1)ᶜ, p ∈ ({φ₁ 0}ᶜ : Set M₁.carrier) := fun p hp e =>
      hp ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
    have hmem₂ : ∀ p ∈ (φ₂ '' closedBall 0 1)ᶜ, p ∈ ({φ₂ 0}ᶜ : Set M₂.carrier) := fun p hp e =>
      hp ⟨0, mem_closedBall_self zero_le_one, e.symm⟩
    have hturn : ∀ w : E, w ≠ 0 → ‖w‖ ≤ 1 → 1 < ‖sphereTurn w‖ := fun w hw h1 => by
      rw [Canon.norm_sphereTurn, lt_div_iff₀ (norm_pos_iff.2 hw)]
      linarith
    refine ⟨h1, h2, fun p hp => ?_, fun p hp => ?_, fun p hp q hq e => ?_, fun p hp q hq e => ?_,
      fun v hv => ?_, eq_univ_of_forall fun y => ?_, ?_⟩
    · have hev : j₁ =ᶠ[𝓝 p] e₁ := by
        filter_upwards [h1.isOpen_compl.mem_nhds hp] with q hq using (he₁ hq).symm
      have hl := h.isLocalDiffeomorphOn₁ ⟨p, by rw [h01]; exact hmem₁ p hp⟩
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl hev,
        PreservesOrientationAt.congr (f := j₁)
          ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
            (h.preservesAt₁ p (by rw [h01]; exact hmem₁ p hp))) hev.symm⟩
    · have hev : j₂ =ᶠ[𝓝 p] e₂ := by
        filter_upwards [h2.isOpen_compl.mem_nhds hp] with q hq using (he₂ hq).symm
      have hl := h.isLocalDiffeomorphOn₂ ⟨p, by rw [h02]; exact hmem₂ p hp⟩
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hl hev,
        PreservesOrientationAt.congr (f := j₂)
          ((Manifold.Orientation.preservesAt_iff_other _ _ _ _).1
            (h.preservesAt₂ p (by rw [h02]; exact hmem₂ p hp))) hev.symm⟩
    · exact hinj₁ (hmem₁ p hp) (hmem₁ q hq) ((he₁ hp).symm.trans (e.trans (he₁ hq)))
    · exact hinj₂ (hmem₂ p hp) (hmem₂ q hq) ((he₂ hp).symm.trans (e.trans (he₂ hq)))
    · rw [he₁ (h1.notMem_iff.2 hv.1), he₂ (h2.notMem_iff.2 (Canon.sphereTurn_mem_collarShell hv).1)]
      exact hR v (norm_pos_iff.1 (zero_lt_one.trans hv.1))
    · rcases hcov.symm ▸ mem_univ y with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · by_cases hpb : p ∈ φ₁ '' closedBall 0 1
        · obtain ⟨w, hw, rfl⟩ := hpb
          have hw0 : w ≠ 0 := fun e => hp (congrArg φ₁ e)
          have hn := h2.notMem_iff.2 (hturn w hw0 (mem_closedBall_zero_iff.1 hw))
          exact Or.inr ⟨_, hn, (he₂ hn).trans (hR w hw0).symm⟩
        · exact Or.inl ⟨p, hpb, he₁ hpb⟩
      · by_cases hpb : p ∈ φ₂ '' closedBall 0 1
        · obtain ⟨w, hw, rfl⟩ := hpb
          have hw0 : w ≠ 0 := fun e => hp (congrArg φ₂ e)
          have hn := h1.notMem_iff.2 (hturn w hw0 (mem_closedBall_zero_iff.1 hw))
          refine Or.inl ⟨_, hn, (he₁ hn).trans ((hR _ (sphereTurn_ne_zero hw0)).trans ?_)⟩
          rw [Canon.sphereTurn_sphereTurn]
        · exact Or.inr ⟨p, hpb, he₂ hpb⟩
    · rintro _ ⟨⟨p, hp, rfl⟩, q, hq, e⟩
      obtain ⟨_, ⟨v, hv, rfl⟩, hy⟩ := hover.subset
        ⟨⟨p, hmem₁ p hp, (he₁ hp).symm⟩, q, hmem₂ q hq, (he₂ hq).symm.trans e⟩
      have hw0 : double v ≠ 0 := (map_ne_zero_iff _ double.injective).2 hv
      have hpv : φ₁ (double v) = p := hinj₁ (fun e => hw0 (h1.injective e)) (hmem₁ p hp)
        (hy.trans (he₁ hp))
      have hqv : φ₂ (sphereTurn (double v)) = q := hinj₂
        (fun e => sphereTurn_ne_zero hw0 (h2.injective e)) (hmem₂ q hq)
        ((hR _ hw0).symm.trans (hy.trans (e.symm.trans (he₂ hq))))
      have h3 : 1 < ‖double v‖ := h1.notMem_iff.1 (hpv ▸ hp)
      have h4 : 1 < ‖sphereTurn (double v)‖ := h2.notMem_iff.1 (hqv ▸ hq)
      rw [Canon.norm_sphereTurn, lt_div_iff₀ (norm_pos_iff.2 hw0), one_mul] at h4
      exact ⟨p, ⟨double v, ⟨h3, h4⟩, hpv⟩, rfl⟩

end Agreement

section Triples

open QuantumGroup.UnrolledSl2 (WeightModuleB)

variable {r : ℕ} [NeZero r]

/-- **The official connected sums of triples**: the manifolds are glued officially, the balls miss
the graphs or meet each in a diameter, and the graphs and classes are carried along outside. -/
theorem isSphereSum_iff {e : Option (WeightModuleB r)} {X₁ X₂ Y : Published3.ColouredTriple r} :
    Published3.ColouredTriple.IsSphereSum e X₁ X₂ Y ↔ ∃ i₁ i₂ j₁ j₂,
      IsSphereGluing X₁.manifold X₂.manifold Y.manifold i₁ i₂ j₁ j₂ ∧
        RibbonGraph.MeetsBall X₁.graph i₁ e ∧ RibbonGraph.MeetsBall X₂.graph i₂ e ∧
          X₁.CarriesPart Y (i₁ '' ball 0 1)ᶜ j₁ ∧ X₂.CarriesPart Y (i₂ '' ball 0 1)ᶜ j₂ := by
  constructor
  · rintro ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h⟩
    exact ⟨i₁, i₂, j₁, j₂, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h⟩
  · rintro ⟨i₁, i₂, j₁, j₂, ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩, h⟩
    exact ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h⟩

variable [r.AtLeastTwo] {X Y₁ Y₂ : Canon.ColouredTriple r} {φ₁ : E → Y₁.manifold.carrier}
  {φ₂ : E → Y₂.manifold.carrier} {e₁ : Y₁.manifold.carrier → X.manifold.carrier}
  {e₂ : Y₂.manifold.carrier → X.manifold.carrier}
  {t : List (Canon.TangleEnd (Canon.UnrolledWeightModule r))} {x : Fin t.length → ℝ}

omit [NeZero r] in
/-- **The sums of triples of the proofs**: the manifolds are glued officially, for the balls with
twice the radius, the second one mirrored.  Only the conditions on the graphs are others: they are
star-shaped about the centres of the balls, meet the shell in a row of segments, and are carried
along outside the smaller balls. -/
theorem isSphereSum_other_iff :
    Canon.ColouredTriple.IsSphereSum X Y₁ Y₂ φ₁ φ₂ e₁ e₂ t x ↔
      (∃ j₁ j₂, IsSphereGluing (.ofOther Y₁.manifold) (.ofOther Y₂.manifold) (.ofOther X.manifold)
        (φ₁ ∘ double) (φ₂ ∘ double ∘ mirror) j₁ j₂ ∧
          EqOn e₁ j₁ (φ₁ '' closedBall 0 1)ᶜ ∧ EqOn e₂ j₂ (φ₂ '' closedBall 0 1)ᶜ) ∧
      Y₁.IsBallChart φ₁ ∧ Y₂.IsBallChart φ₂ ∧ Y₁.ShowsRowInCollar φ₁ t x ∧
        Canon.ColouredTriple.IsExteriorMap X Y₁ (φ₁ '' closedBall 0 1) e₁ ∧
          Canon.ColouredTriple.IsExteriorMap X Y₂ (φ₂ '' closedBall 0 1) e₂ := by
  have hc : ∀ {Y : Canon.ColouredTriple r} {φ : E → Y.manifold.carrier}, Y.IsBallChart φ →
      IsPositiveChart Y.manifold φ := fun h => ⟨h.isLocalDiffeomorph, h.injective, h.positive⟩
  constructor
  · intro h
    exact ⟨(isShellGluing_iff.1 ⟨hc h.chart₁, hc h.chart₂,
      fun p hp => ⟨h.exterior₁.isLocalDiffeomorphAt p hp, h.exterior₁.positive p hp⟩,
      fun p hp => ⟨h.exterior₂.isLocalDiffeomorphAt p hp, h.exterior₂.positive p hp⟩, h.injOn₁,
      h.injOn₂, h.turn, h.cover, h.overlap⟩).2.2, h.chart₁, h.chart₂, h.row, h.exterior₁,
      h.exterior₂⟩
  · rintro ⟨h, h1, h2, h3, h4, h5⟩
    have h := isShellGluing_iff.2 ⟨hc h1, hc h2, h⟩
    exact ⟨h1, h2, h3, h4, h5, h.injOn₁, h.injOn₂, h.turn, h.cover, h.overlap⟩

end Triples

end Published3.Links.SphereSums

end
