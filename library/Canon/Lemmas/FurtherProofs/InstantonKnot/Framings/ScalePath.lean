/-
Paths of smooth vectors with exponential weights, for a solvable operator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.WeightFactor
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.SectionTransfer
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.StrongLift

/-!
# Weighted paths of smooth vectors

Let `T` be a solvable operator on an inner product space `S` such that the points of every order
of its scale are vectors of `S`.  On the paths in `S` which are, after an exponential weight, bounded
with all derivatives in every order, the equation `p' - T p + K(t) p = f` with a term `K(t)` of order
zero makes sense, and weighted weak solutions in the completion are such paths.

## Main definitions

* `FurtherProofs.InstantonKnot.HasSmoothCore hT`: the points of every order are vectors.
* `FurtherProofs.InstantonKnot.weightedPaths hT a b`: the paths, bounded after the weight with the
  rates `a` early and `b` late.
* `FurtherProofs.InstantonKnot.SolvesPath T K f p`: the equation.
* `FurtherProofs.InstantonKnot.IsOrderZero hT K B`: terms of order zero.

## Main results

* `FurtherProofs.InstantonKnot.exists_derivative`: the derivative of a weighted path.
* `FurtherProofs.InstantonKnot.IsOrderZero.exists_solvesPath`: the operator on weighted paths.
* `FurtherProofs.InstantonKnot.IsOrderZero.exists_mem_weightedPaths`: weak solutions.
-/

open Set Module Filter Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  (hT : SolvableOperator T)

/-- The points of every order of the scale are the vectors. -/
def HasSmoothCore : Prop :=
  ∀ x : Completion S, (∀ n, x ∈ (hT.inclusion ^ n).range) → ∃ s : S, (s : Completion S) = x

/-- The path zero is bounded with all derivatives. -/
theorem isBddSmooth_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (j : ℕ) :
    IsBddSmooth j fun _ : ℝ => (0 : X) := by
  simpa using (isBddSmooth_of_eventually_const (p := 0) (q := 0) (contDiff_const (c := (0 : ℝ)))
    (fun _ _ => rfl) (fun _ _ => rfl) j).map (ContinuousLinearMap.toSpanSingleton ℝ (0 : X))

/-- The paths which are bounded with all derivatives in every order after the exponential weight
with the rates `a` early and `b` late. -/
def weightedPaths (a b : ℝ) : Submodule ℝ (ℝ → S) where
  carrier := {p | IsBddFieldPath hT fun t => Real.exp (weightExponent a b t) • p t}
  zero_mem' n j := by simpa using isBddSmooth_zero j
  add_mem' hp hq n j := by
    simpa only [Pi.add_apply, smul_add, map_add] using (hp n j).add (hq n j)
  smul_mem' c p hp n j := by
    have h := (hp n j).map (c • ContinuousLinearMap.id ℝ (Completion S))
    simp only [smul_apply, ContinuousLinearMap.id_apply, ← map_smul] at h
    simpa only [Pi.smul_apply, smul_comm _ c] using h

/-- The equation `p' - T p + K(t) p = f` on paths of vectors. -/
def SolvesPath (T : End ℝ S) (K : ℝ → End ℝ S) (f p : ℝ → S) : Prop :=
  ∀ t, HasDerivAt (fun s => (p s : Completion S))
    ((f t + T (p t) - K t (p t) : S) : Completion S) t

variable {hT} {a b : ℝ} {p q f : ℝ → S} {K : ℝ → End ℝ S}

theorem mem_weightedPaths :
    p ∈ weightedPaths hT a b ↔ IsBddFieldPath hT fun t => Real.exp (weightExponent a b t) • p t :=
  Iff.rfl

/-- Smooth functions of compact support times a vector have every weight. -/
theorem smul_mem_weightedPaths {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (s : S) (a b : ℝ) : (fun t => χ t • s) ∈ weightedPaths hT a b := fun n k => by
  simp only [map_smul]
  exact isBddSmooth_of_hasCompactSupport ((contDiff_weightExponent a b).exp.smul
    (hχ.smul contDiff_const)) (hχc.mono' fun t ht => subset_closure fun h0 => ht (by simp [h0])) k

/-- The weight as a function of the time. -/
theorem hasDerivAt_weightExponent (a b t : ℝ) :
    HasDerivAt (weightExponent a b) (deriv (weightExponent a b) t) t :=
  ((contDiff_weightExponent a b).differentiable (by simp) t).hasDerivAt

/-- The right hand side of the equation is determined by the path. -/
theorem SolvesPath.unique {g : ℝ → S} (h : SolvesPath T K f p) (h' : SolvesPath T K g p) :
    f = g := funext fun t => by
  have e := Completion.coe_injective S ((h t).unique (h' t))
  simpa using e

theorem SolvesPath.add {g : ℝ → S} (h : SolvesPath T K f p) (h' : SolvesPath T K g q) :
    SolvesPath T K (f + g) (p + q) := fun t => by
  refine ((h t).add (h' t)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
  · rw [← Completion.coe_add]
    congr 1
    simp only [Pi.add_apply, map_add]
    abel
  · exact Completion.coe_add _ _

theorem SolvesPath.smul (h : SolvesPath T K f p) (c : ℝ) : SolvesPath T K (c • f) (c • p) :=
  fun t => by
  refine ((h t).const_smul c).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
  · rw [← Completion.coe_smul]
    congr 1
    simp only [Pi.smul_apply, map_smul, smul_sub, smul_add]
  · exact Completion.coe_smul _ _

/-- The derivative of a path which is smooth in every order is a path of vectors. -/
theorem exists_derivative_of_contDiff (hc : HasSmoothCore hT)
    (hp : ∀ n, ContDiff ℝ ∞ fun t => hT.embed n (p t)) :
    ∃ q : ℝ → S, ∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n (q t)) t := by
  have hd : ∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (deriv (fun s => hT.embed n (p s)) t) t :=
    fun n t => ((hp n).differentiable (by simp) t).hasDerivAt
  have hdown : ∀ n t, (hT.inclusion ^ n) (deriv (fun s => hT.embed n (p s)) t) =
      deriv (fun s => (p s : Completion S)) t := fun n t =>
    (((hT.inclusion ^ n).hasFDerivAt.comp_hasDerivAt t (hd n t)).congr_of_eventuallyEq
      (.of_forall fun s => (inclusion_pow_embed_self hT n (p s)).symm)).deriv.symm
  choose q hq using fun t => hc _ fun n => ⟨_, hdown n t⟩
  refine ⟨q, fun n t => ?_⟩
  rw [← show deriv (fun s => hT.embed n (p s)) t = hT.embed n (q t) from
    hT.injective_inclusion_pow n
      (((hdown n t).trans (hq t).symm).trans (inclusion_pow_embed_self hT n (q t)).symm)]
  exact hd n t

/-- The derivative of a bounded path is one. -/
theorem exists_derivative_of_isBddFieldPath (hc : HasSmoothCore hT) (hp : IsBddFieldPath hT p) :
    ∃ q : ℝ → S, IsBddFieldPath hT q ∧
      ∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n (q t)) t := by
  obtain ⟨q, hq⟩ := exists_derivative_of_contDiff hc fun n => contDiff_of_forall_isBddSmooth (hp n)
  refine ⟨q, fun n => ?_, hq⟩
  rw [← show deriv (fun s => hT.embed n (p s)) = fun t => hT.embed n (q t) from
    funext fun t => (hq n t).deriv]
  exact forall_isBddSmooth_deriv (hp n)

/-- **The derivative of a weighted path** has the same weights. -/
theorem exists_derivative (hc : HasSmoothCore hT) (hp : p ∈ weightedPaths hT a b) :
    ∃ q ∈ weightedPaths hT a b,
      ∀ n t, HasDerivAt (fun s => hT.embed n (p s)) (hT.embed n (q t)) t := by
  obtain ⟨Q, hQ, hd⟩ := exists_derivative_of_isBddFieldPath hc hp
  set φ := weightExponent a b
  have hexp : ∀ t (s : S), Real.exp (φ t) • Real.exp (-φ t) • s = s := fun t s => by
    rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  have hexp' : ∀ t (s : S), Real.exp (-φ t) • Real.exp (φ t) • s = s := fun t s => by
    rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
  refine ⟨fun t => Real.exp (-φ t) • (Q t - deriv φ t • Real.exp (φ t) • p t), fun n j => ?_,
    fun n t => ?_⟩
  · simp only [φ, hexp, map_sub, map_smul]
    exact (hQ n j).sub ((isBddSmooth_deriv_weightExponent a b j).bilinear
      (by simpa only [map_smul] using hp n j) (ContinuousLinearMap.lsmul ℝ ℝ))
  · have hφ : HasDerivAt (fun s => Real.exp (-φ s)) (Real.exp (-φ t) * -deriv φ t) t :=
      (hasDerivAt_weightExponent a b t).neg.exp
    refine (hφ.smul (hd n t)).congr_deriv ?_ |>.congr_of_eventuallyEq (.of_forall fun s => ?_)
    · simp only [map_sub, map_smul, smul_sub, smul_smul]
      rw [sub_eq_add_neg, ← neg_smul]
      congr 2
      ring
    · exact (congrArg _ (hexp' s (p s)).symm).trans (map_smul _ _ _)

/-- The value of the operator on a weighted path. -/
theorem apply_mem_weightedPaths (hp : p ∈ weightedPaths hT a b) :
    (fun t => T (p t)) ∈ weightedPaths hT a b := fun n j => by
  have h := (hp (n + 1) j).map (SolvableOperator.scaleMap (hT.isScaleBounded_self n))
  simpa only [SolvableOperator.scaleMap_embed, map_smul] using h

variable (hT) in
/-- The path `K` of operators has order zero: it has continuous and bounded extensions `B` to the
completion, with lifts to all high orders which are bounded in the time.  The derivatives in time of
the lifts may lose orders, as they do for the derivative of a perturbation along a path. -/
structure IsOrderZero (K : ℝ → End ℝ S) (B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)) : Prop where
  apply_coe (t : ℝ) (u : S) : B t (u : Completion S) = (K t u : Completion S)
  exists_lifts : ∃ (k : ℕ) (L : ℕ → ℝ → Completion S →L[ℝ] Completion S),
    (∀ n, k ≤ n → ∃ C, ∀ t, ‖L n t‖ ≤ C) ∧
      (∀ n, k ≤ n → ∀ j, IsBddSmooth j fun t => L n t ∘L hT.inclusion ^ (j + 1)) ∧
      ∀ n, k ≤ n → ∀ t x, (hT.inclusion ^ n) (L n t x) = B t ((hT.inclusion ^ n) x)

/-- Paths of operators whose lifts are bounded with all derivatives in time. -/
theorem isOrderZero_of_isBddSmooth {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} {k : ℕ}
    {L : ℕ → ℝ → Completion S →L[ℝ] Completion S}
    (hB : ∀ t (u : S), B t (u : Completion S) = (K t u : Completion S))
    (hL : ∀ n, k ≤ n → ∀ j, IsBddSmooth j (L n))
    (hLB : ∀ n, k ≤ n → ∀ t x, (hT.inclusion ^ n) (L n t x) = B t ((hT.inclusion ^ n) x)) :
    IsOrderZero hT K B :=
  ⟨hB, k, L, fun n hn => (hL n hn 0).exists_bound, fun n hn j => (hL n hn j).map
    ((ContinuousLinearMap.compL ℝ (Completion S) (Completion S) (Completion S)).flip
      (hT.inclusion ^ (j + 1))), hLB⟩

namespace IsOrderZero

variable {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hK : IsOrderZero hT K B)

include hK

/-- A term of order zero keeps the weights. -/
theorem apply_mem (hp : p ∈ weightedPaths hT a b) :
    (fun t => K t (p t)) ∈ weightedPaths hT a b := fun n j => by
  obtain ⟨k, L, -, hL, hB⟩ := hK.exists_lifts
  have hemb : ∀ t u, L (n + k) t (hT.embed (n + k) u) = hT.embed (n + k) (K t u) := fun t u =>
    hT.injective_inclusion_pow (n + k) (by
      rw [hB _ (by omega), inclusion_pow_embed_self, inclusion_pow_embed_self, hK.apply_coe])
  have h := ((hL (n + k) (by omega) j).clmApply (hp (n + k + (j + 1)) j)).map (hT.inclusion ^ k)
  simpa only [ContinuousLinearMap.comp_apply, hemb, hT.inclusion_pow_embed, map_smul] using h

/-- **The operator on weighted paths.** -/
theorem exists_solvesPath (hc : HasSmoothCore hT) (hp : p ∈ weightedPaths hT a b) :
    ∃ f ∈ weightedPaths hT a b, SolvesPath T K f p := by
  obtain ⟨q, hq, hd⟩ := exists_derivative hc hp
  refine ⟨q - (fun t => T (p t)) + fun t => K t (p t),
    add_mem (sub_mem hq (apply_mem_weightedPaths hp)) (hK.apply_mem hp), fun t => ?_⟩
  have h := hd 0 t
  simp only [SolvableOperator.embed_zero] at h
  rwa [show (q - (fun t => T (p t)) + fun t => K t (p t)) t + T (p t) - K t (p t) = q t by
    simp only [Pi.add_apply, Pi.sub_apply]
    abel]

/-- A solution solves weakly in the completion. -/
theorem isWeak (h : SolvesPath T K f p) :
    IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (f t : Completion S))
      fun t => (p t : Completion S) := fun φ t => by
  refine ((h t).inner ℝ (hasDerivAt_const t (φ : Completion S))).congr_deriv ?_
  simp only [inner_zero_right, zero_add, LinearMap.neg_apply, LinearMap.comp_apply,
    toCompletion_apply, inner_neg_right, hK.apply_coe, Completion.inner_coe, inner_sub_left,
    inner_add_left, hT.isSymmetric (p t) φ]
  ring

end IsOrderZero

/-- The vectors of a weighted path, in the completion. -/
theorem coe_mem_weightedBounded (hp : p ∈ weightedPaths hT a b) :
    (fun t => (p t : Completion S)) ∈ weightedBounded (weightExponent a b) := by
  obtain ⟨C, hC⟩ := (hp 0 0).exists_bound
  have h := (hp 0 0).continuous
  simp only [SolvableOperator.embed_zero, Completion.coe_smul] at h hC
  refine ⟨?_, C, hC⟩
  refine ((contDiff_weightExponent a b).continuous.neg.rexp.smul h).congr fun t => ?_
  simp [smul_smul, ← Real.exp_add]

/-- A weight which decays at both ends is bounded with all derivatives. -/
theorem isBddSmooth_exp_weightExponent (ha : 0 ≤ a) (hb : b ≤ 0) (j : ℕ) :
    IsBddSmooth j fun t => Real.exp (weightExponent a b t) := by
  have hbd : ∀ t, ‖Real.exp (weightExponent a b t)‖ ≤ 1 := fun t => by
    have h := weightExponent_sub_le a b 0 0 t
    rw [max_eq_right (max_le (by linarith) (by linarith)), zero_mul] at h
    have h0 : weightExponent 0 0 t = 0 := by simp [weightExponent]
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_one_iff.2 (by linarith)
  induction j with
  | zero => exact ⟨(contDiff_weightExponent a b).continuous.rexp, 1, hbd⟩
  | succ j ih => exact ⟨⟨1, hbd⟩, _, fun t => (hasDerivAt_weightExponent a b t).exp,
      ih.bilinear (isBddSmooth_deriv_weightExponent a b j) (ContinuousLinearMap.mul ℝ ℝ)⟩

/-- Stronger weights bound more. -/
theorem weightedPaths_mono {c d : ℝ} (hca : c ≤ a) (hbd : b ≤ d) :
    weightedPaths hT c d ≤ weightedPaths hT a b := fun p hp n j => by
  have h := (isBddSmooth_exp_weightExponent (sub_nonneg.2 hca) (sub_nonpos.2 hbd) j).bilinear
    (hp n j) (ContinuousLinearMap.lsmul ℝ ℝ)
  refine Eq.mp (congrArg _ (funext fun t => ?_)) h
  have e := weightExponent_add (a - c) (b - d) c d t
  rw [sub_add_cancel, sub_add_cancel] at e
  show Real.exp _ • hT.embed n (Real.exp (weightExponent c d t) • p t) =
    hT.embed n (Real.exp _ • p t)
  rw [e, Real.exp_add, mul_smul, ← map_smul]

namespace IsOrderZero

variable {B : ℝ →ᵇ (Completion S →L[ℝ] Completion S)} (hK : IsOrderZero hT K B)
  (hc : HasSmoothCore hT)

include hK hc

/-- A weighted path which solves weakly is a solution. -/
theorem solvesPath_of_isWeak (hp : p ∈ weightedPaths hT a b)
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (f t : Completion S))
      fun t => (p t : Completion S)) : SolvesPath T K f p := by
  obtain ⟨g, -, hg⟩ := hK.exists_solvesPath hc hp
  convert hg using 1
  funext t
  refine ext_inner_right ℝ fun φ => ?_
  have h := (hw φ t).unique (hK.isWeak hg φ t)
  simp only [toCompletion_apply, Completion.inner_coe] at h
  linarith

/-- **Weighted weak solutions are weighted paths of vectors.** -/
theorem exists_mem_weightedPaths (hf : f ∈ weightedPaths hT a b) {x : ℝ → Completion S}
    (hx : x ∈ weightedBounded (weightExponent a b))
    (hw : IsWeak toCompletion (-(toCompletion ∘ₗ T)) B (fun t => (f t : Completion S)) x) :
    ∃ p ∈ weightedPaths hT a b, SolvesPath T K f p ∧ ∀ t, (p t : Completion S) = x t := by
  obtain ⟨k, L, hL, hLs, hLB⟩ := hK.exists_lifts
  obtain ⟨hxc, C, hC⟩ := hx
  set φ := weightExponent a b
  have hd := isBddSmooth_deriv_weightExponent a b
  obtain ⟨Cd, hCd⟩ := (hd 0).exists_bound
  set J := ContinuousLinearMap.id ℝ (Completion S)
  set D : ℝ →ᵇ (Completion S →L[ℝ] Completion S) :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun t => deriv φ t • J)
      ((hd 0).continuous.smul continuous_const) Cd fun t =>
        ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hCd 0)) fun x => by
          rw [smul_apply, norm_smul, ContinuousLinearMap.id_apply]
          exact mul_le_mul_of_nonneg_right (hCd t) (norm_nonneg x)
  set w : ℝ →ᵇ Completion S := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => Real.exp (φ t) • x t) ((contDiff_weightExponent a b).continuous.rexp.smul hxc) C hC
  have hww : IsWeak toCompletion (-(toCompletion ∘ₗ T)) ⇑(B - D)
      (fun t => ((Real.exp (φ t) • f t : S) : Completion S)) w := by
    have h := hw.expSmul (hasDerivAt_weightExponent a b)
    simp only [← Completion.coe_smul] at h
    exact h
  choose u hu hub using exists_smooth_lift_of_lossy hT (k := k)
    (L := fun n t => L n t - deriv φ t • J)
    (fun n hn => by
      obtain ⟨C', hC'⟩ := hL n hn
      refine ⟨C' + Cd * ‖J‖, fun t => (norm_sub_le _ _).trans (add_le_add (hC' t) ?_)⟩
      exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hCd t) (norm_nonneg J)))
    (fun n hn j => by
      have h := (hLs n hn j).sub ((hd j).map ((1 : ℝ →L[ℝ] ℝ).smulRight (hT.inclusion ^ (j + 1))))
      exact h)
    (fun n hn t y => by
      show (hT.inclusion ^ n) (L n t y - deriv φ t • y) = B t _ - deriv φ t • _
      rw [map_sub, map_smul, hLB n hn t y]
      rfl) hf hww
  choose P hP using fun t => hc (w t) fun n => ⟨u n t, hu n t⟩
  have hue : ∀ n, u n = fun t => hT.embed n (P t) := fun n => funext fun t =>
    hT.injective_inclusion_pow n
      (((hu n t).trans (hP t).symm).trans (inclusion_pow_embed_self hT n (P t)).symm)
  have hPx : ∀ t, ((Real.exp (-φ t) • P t : S) : Completion S) = x t := fun t => by
    rw [Completion.coe_smul, hP]
    simp [w, smul_smul, ← Real.exp_add]
  have hp : (fun t => Real.exp (-φ t) • P t) ∈ weightedPaths hT a b := fun n => by
    have h := hub n
    rw [hue] at h
    simpa [smul_smul, ← Real.exp_add, φ] using h
  exact ⟨_, hp, hK.solvesPath_of_isWeak hc hp (by simpa only [hPx] using hw), hPx⟩

end IsOrderZero

end FurtherProofs.InstantonKnot
