/-
Lines in the coordinates of a layer of loops.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedReducing
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Coordinates
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Lines in coordinates

In the coordinates of a layer of loops the fields of the frame are constant, so the lines are the
integral curves of their combinations.  If two lines in the same direction begin at points with the
same image, up to an element of the group, this is true of all their points.

## Main results

* `FurtherProofs.PropertyP.IsLoopCoordinates.translate`: the translates of coordinates.
* `FurtherProofs.PropertyP.IsLoopCoordinates.smul_add_sum`: lines with the same beginning.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP.IsLoopCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {G : Type*} [Group G] [MulAction G N]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {q : G → ℍ[ℝ]} {e : Fin 3 → (x : N) → TangentSpace I x} {c : F → N} {D : Set F}
  {b : Fin 3 → F} {k : Fin 3} {r : ℝ} (h : IsLoopCoordinates q e c D b k r)
include h

/-- **Translates of coordinates** by the elements of the group. -/
theorem translate (ht : IsTwist e q) (g : G) :
    IsLoopCoordinates q e (fun x => g • c x) D b k r where
  isOpen := h.isOpen
  isLocalDiffeomorphAt x hx :=
    (h.isLocalDiffeomorphAt x hx).comp I N ((ht.diffeomorph g).isLocalDiffeomorph (c x))
  mfderiv_eq x i hx := by
    have h1 := (h.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp)
    have h2 := ((ht.contMDiff_smul g) (c x)).mdifferentiableAt (by simp)
    refine (congrArg (fun T : F →L[ℝ] E => T (b i)) (mfderiv_comp x h2 h1)).trans ?_
    exact (congrArg (mfderiv I I (fun p : N => g • p) (c x)) (h.mfderiv_eq x i hx)).trans
      (ht.mfderiv_smul g i (c x))
  add_mem := h.add_mem
  smul_add g' x y s hx hy hxy := by
    rw [← mul_smul] at hxy ⊢
    exact h.smul_add_eq hx hy hxy s
  exists_add_period x hx := by
    obtain ⟨g', hg', hc⟩ := h.exists_add_period x hx
    exact ⟨g * g' * g⁻¹, by rw [hg', mul_smul, inv_smul_smul, mul_smul], ht.commute_conj hc g⟩

/-- The differential of the coordinates on a combination of the constant vectors. -/
theorem mfderiv_sum {x : F} (hx : x ∈ D) (v : Fin 3 → ℝ) :
    mfderiv 𝓘(ℝ, F) I c x (∑ i, v i • b i) = ∑ i, v i • e i (c x) := by
  let L : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) I c x
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun i _ => (map_smul L _ _).trans
    (congrArg (v i • ·) (h.mfderiv_eq x i hx)))

/-- The constant vectors are independent. -/
theorem injective_sum [IsManifold I ∞ N] (he : IsLocalFrameOn I E ∞ e univ) {x : F} (hx : x ∈ D) :
    Function.Injective fun v : Fin 3 → ℝ => ∑ i, v i • b i := fun v w hvw => by
  have h1 := (h.mfderiv_sum hx v).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ, F) I c x) hvw).trans (h.mfderiv_sum hx w))
  have h2 : ∑ i, (v i - w i) • e i (c x) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h1, sub_self]
  exact funext fun i => sub_eq_zero.1
    (Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ (c x))) _ h2 i)

/-- The lines are integral curves. -/
theorem isMIntegralCurveOn {x : F} {v : Fin 3 → ℝ} {S : Set ℝ}
    (hx : ∀ s ∈ S, x + s • ∑ i, v i • b i ∈ D) :
    IsMIntegralCurveOn (fun s => c (x + s • ∑ i, v i • b i)) (fun p => ∑ i, v i • e i p) S :=
  fun s hs => by
    have h1 := (h.isLocalDiffeomorphAt _ (hx s hs)).mdifferentiableAt (by simp)
    have h2 : HasFDerivAt (fun s : ℝ => x + s • ∑ i, v i • b i)
        (ContinuousLinearMap.toSpanSingleton ℝ (∑ i, v i • b i)) s :=
      (ContinuousLinearMap.toSpanSingleton ℝ (∑ i, v i • b i)).hasFDerivAt.const_add x
    refine ((h1.hasMFDerivAt.comp s h2.hasMFDerivAt).congr_mfderiv ?_).hasMFDerivWithinAt
    refine ContinuousLinearMap.ext_ring ?_
    refine (congrArg (mfderiv 𝓘(ℝ, F) I c _) (one_smul ℝ (∑ i, v i • b i))).trans ?_
    exact (h.mfderiv_sum (hx s hs) v).trans (one_smul ℝ _).symm

/-- **Lines with the same beginning**, up to an element of the group, have the same points. -/
theorem smul_add_sum [IsManifold I ∞ N] [FiniteDimensional ℝ E] [BoundarylessManifold I N]
    [T2Space N] (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {g : G} {x y : F}
    (hxy : g • c x = c y) {v : Fin 3 → ℝ} (hx : ∀ s ∈ Ioo (-1 : ℝ) 2, x + s • ∑ i, v i • b i ∈ D)
    (hy : ∀ s ∈ Ioo (-1 : ℝ) 2, y + s • ∑ i, v i • b i ∈ D) :
    g • c (x + ∑ i, v i • b i) = c (y + ∑ i, v i • b i) := by
  have := FiniteDimensional.complete ℝ E
  have h1 : ContMDiff I I.tangent 1 fun p => (⟨p, ∑ i, v i • e i p⟩ : TangentBundle I N) :=
    (contMDiffOn_univ.1 (ContMDiffOn.sum_section fun i _ =>
      contMDiffOn_const.smul_section (he.contMDiffOn i))).of_le (by simp)
  have h2 := isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0) (by norm_num) h1
    ((h.translate ht g).isMIntegralCurveOn hx) (h.isMIntegralCurveOn hy)
    (by simpa only [zero_smul, add_zero] using hxy)
  simpa only [one_smul] using h2 (show (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 by norm_num)

end FurtherProofs.PropertyP.IsLoopCoordinates
