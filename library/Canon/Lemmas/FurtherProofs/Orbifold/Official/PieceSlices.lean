/-
Slices of forms and of connections on the product pieces of a bifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Official.PieceForms

/-!
# Slices of a product piece

On a product piece of a bifold of dimension four the slices of forms and of connections are forms
and connections over the bifold of dimension three.

## Main results

* `FurtherProofs.Orbifold.Official.IsPiece.isFrameChange`: products of changes of frames.
* `FurtherProofs.Orbifold.Official.IsPiece.isOneForm_slicePart`: one-forms.
* `FurtherProofs.Orbifold.Official.IsPiece.isConnection_slicePart`: connections.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb InstantonWeb.CylinderModel GaugeAnalysis

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W] {R : Set W}
  {A : BifoldAtlas 4 I W R} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H' M] {S : Set M} {A' : BifoldAtlas 3 J M S}

/-- One-forms in the directions of time and space are carried by a map of space. -/
theorem sum_jacobian {ψ : Coord 3 → Coord 3} {r : Coord 3} (hψ : DifferentiableAt ℝ ψ r)
    (b : Fin 4 → End3) (t : ℝ) :
    (∑ ν, jacobian (fun z => timeCons (z 0) (ψ (spacePart z))) (timeCons t r) ν 0 • b ν) = b 0 ∧
      ∀ μ : Fin 3, (∑ ν, jacobian (fun z => timeCons (z 0) (ψ (spacePart z)))
        (timeCons t r) ν μ.succ • b ν) = ∑ ν, jacobian ψ r ν μ • b ν.succ := by
  have h1 : jacobian (fun z => timeCons (z 0) (ψ (spacePart z))) (timeCons t r) =
    blockOne (jacobian ψ r) := WebProductCylinder.jacobian_joinTime hψ
  rw [h1]
  have h2 (B : End3) : (0 : ℝ) • B = 0 := zero_smul ℝ B
  constructor <;> simp [Fin.sum_univ_succ, blockOne, h2]

/-- The partial derivatives of a function which does not depend on the time. -/
theorem pderiv_comp_spacePart {f : Coord 3 → End3} {r : Coord 3}
    (hf : DifferentiableAt ℝ f r) (t : ℝ) : pderiv 0 (fun z => f (spacePart z)) (timeCons t r) = 0 ∧
      ∀ μ : Fin 3, pderiv μ.succ (fun z => f (spacePart z)) (timeCons t r) = pderiv μ f r := by
  have h1 : fderiv ℝ (fun z => f (spacePart z)) (timeCons t r) = (fderiv ℝ f r).comp spaceProj :=
    (hf.hasFDerivAt.comp (timeCons t r) spaceProj.hasFDerivAt).fderiv
  have h2 (μ : Fin 3) : spaceProj (EuclideanSpace.single μ.succ 1) = EuclideanSpace.single μ 1 := by
    ext i
    simp [spaceProj_apply]
  have h3 : spaceProj (EuclideanSpace.single 0 1) = 0 := by
    ext i
    simp [spaceProj_apply]
  simp only [pderiv, h1, ContinuousLinearMap.comp_apply, h2, h3, map_zero, true_and, implies_true]

private theorem contDiff_timeCons (t : ℝ) : ContDiff ℝ ∞ (timeCons t) :=
  timeEquiv.contDiff.comp (contDiff_const.prodMk contDiff_id)

variable {g : BifoldMetric A} {g' : BifoldMetric A'} {T : Set ℝ} {c : ℝ × M → W}
  {k : A'.Index → A.Index} {P : BifoldBundle A} {Q : BifoldBundle A'} {t : ℝ}

namespace IsPiece

variable (h : IsPiece g g' T c k)
include h

/-- The free points of the piece. -/
theorem isFree_iff {i : A'.Index} {z : Coord 4} :
    IsFree (A.axes (k i)) z ↔ IsFree (A'.axes i) (spacePart z) := by
  rw [h.axes_eq]
  exact WebProductCylinder.isFree_map

variable (hPQ : IsPullBack P Q T k)
include hPQ

/-- Changes of frames of the slice are changes of frames of the piece. -/
theorem isFrameChange {i j : A'.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    {f : Coord 3 → End3} (hf : IsFrameChange Q i j U ψ f) :
    IsFrameChange P (k i) (k j) {z | z 0 ∈ T ∧ spacePart z ∈ U}
      (fun z => timeCons (z 0) (ψ (spacePart z))) fun z => f (spacePart z) where
  isLift := h.isLift hf.isLift
  contDiffOn := hf.contDiffOn.comp spaceProj.contDiff.contDiffOn fun z hz => hz.2
  apply_eq {z} hz hfree := by
    have h1 := h.isFree_iff.1 hfree
    rw [hf.apply_eq hz.2 h1, ← hPQ i j _ _ ⟨hf.isLift.2.1 hz.2, h1⟩
      ⟨hf.isLift.2.2.1 hz.2, (isFree_iff_of_isLift hf.isLift hz.2).2 h1⟩
      (hf.isLift.2.2.2.2 _ hz.2).symm _ hz.1]
    exact congrArg (fun w => P.transition (k i) (k j) w _) (timeEquiv.apply_symm_apply z)

variable (ht : t ∈ T)
include ht

omit hPQ in
/-- Components of one-forms on the slice. -/
private theorem slice_component {b : FrameOneForm A} (hs : ∀ i μ, ContDiffOn ℝ ∞ (fun x => b i x μ)
    (A.domain i)) (h0 : ∀ i, ∀ x ∉ A.domain i, b i x = 0) (i : A'.Index) (μ : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => b (k i) (timeCons t x) μ) (A'.domain i) ∧
      ∀ x ∉ A'.domain i, b (k i) (timeCons t x) μ = 0 :=
  ⟨(hs (k i) μ).comp (contDiff_timeCons t).contDiffOn fun _ hx => h.timeCons_mem ht hx,
    fun _ hx => congrFun (h0 _ _ fun h1 => hx ((h.domain_eq i ▸ h1).2)) μ⟩

/-- **Slices of one-forms.** -/
theorem isOneForm_slicePart {b : FrameOneForm A} (hb : P.IsOneForm b) :
    Q.IsZeroForm (timePart k b t) ∧ Q.IsOneForm (slicePart k b t) := by
  have hs := h.slice_component ht hb.1 hb.2.1
  refine ⟨⟨fun i => (hs i 0).1, fun i => (hs i 0).2, fun i x => hb.2.2.1 _ _ _,
    fun i j U ψ hψ r hr hf => ?_⟩, fun i μ => (hs i μ.succ).1, fun i x hx => funext fun μ =>
      (hs i μ.succ).2 x hx, fun i x μ => hb.2.2.1 _ _ _, fun i j U ψ hψ r hr hf μ => ?_⟩
  all_goals
    obtain ⟨f, hf'⟩ := exists_isFrameChange Q hψ
    have h1 := sum_jacobian ((hf'.contDiffAt hr).differentiableAt (by simp))
      (b (k j) (timeCons t (ψ r))) t
    rw [← hf'.apply_eq hr hf]
  · rw [timePart, ← h1.1]
    exact (h.isFrameChange hPQ hf').mul_oneForm hb (r := timeCons t r) ⟨ht, hr⟩ 0
  · simp only [slicePart]
    rw [← h1.2]
    exact (h.isFrameChange hPQ hf').mul_oneForm hb (r := timeCons t r) ⟨ht, hr⟩ μ.succ

/-- **Slices of connections.** -/
theorem isConnection_slicePart {B : FrameOneForm A} (hB : P.IsConnection B) :
    Q.IsZeroForm (timePart k B t) ∧ Q.IsConnection (slicePart k B t) := by
  have hs := h.slice_component ht hB.1 hB.2.1
  refine ⟨⟨fun i => (hs i 0).1, fun i => (hs i 0).2, fun i x => hB.2.2.1 _ _ _,
    fun i j U ψ hψ r hr hf => ?_⟩, fun i μ => (hs i μ.succ).1, fun i x hx => funext fun μ =>
      (hs i μ.succ).2 x hx, fun i x μ => hB.2.2.1 _ _ _, fun i j U ψ hψ r hr hf μ => ?_⟩
  all_goals
    obtain ⟨f, hf'⟩ := exists_isFrameChange Q hψ
    have h1 := sum_jacobian ((hf'.contDiffAt hr).differentiableAt (by simp))
      (B (k j) (timeCons t (ψ r))) t
    have h2 := pderiv_comp_spacePart ((hf'.contDiffOn.contDiffAt
      (hψ.1.mem_nhds hr)).differentiableAt (by simp)) t
    have h3 := (h.isFrameChange hPQ hf').mul_connection hB (r := timeCons t r) ⟨ht, hr⟩
    rw [← hf'.apply_eq hr hf]
  · rw [timePart, ← h1.1]
    exact (h3 0).trans (by rw [h2.1, sub_zero]; rfl)
  · have h4 : (fun t => Q.transition i j t (ψ t)) =ᶠ[𝓝 r] f := by
      filter_upwards [hψ.1.mem_nhds hr,
        (isOpen_setOf_isFree (A'.axes i)).mem_nhds hf] with x hx hxf
      exact (hf'.apply_eq hx hxf).symm
    simp only [slicePart]
    rw [← h1.2, pderiv, h4.fderiv_eq]
    exact (h3 μ.succ).trans (by rw [h2.2]; rfl)

end IsPiece

end FurtherProofs.Orbifold.Official
