/-
Spaces of slow paths which are moved in time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlowSpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SwitchedPaths

/-!
# Slow paths at other times

Slow paths stay slow when they are moved in time, and faster ones become small far away even after a
small exponential weight.  Equations on them whose terms depend on two times are realised over the
cylinder, and they look like each other where their times are near.

## Main results

* `FurtherProofs.InstantonKnot.IsSlowSpace.arePaths`: moved paths.
* `FurtherProofs.InstantonKnot.IsSlowSpace.tendsto_exp_mul`: faster paths far away.
* `FurtherProofs.InstantonKnot.IsSlidingTerm.eventually_isSwitched`: switched equations.
* `FurtherProofs.InstantonKnot.IsSlidingTerm.eventually_isFredholm`: their operators.
* `FurtherProofs.InstantonKnot.IsSlidingTerm.eventually_gains`: solutions gain decay.
-/

open Filter Manifold Module Set Topology UniformSpace
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped BoundedContinuousFunction ContDiff Manifold RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Paths

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}
  {hT : SolvableOperator T} {a b : ℝ} {p : ℝ → S}

/-- A factor which is bounded with all derivatives. -/
private theorem isBddSmooth_exp {g g' : ℝ → ℝ} {K : ℝ} (hg : ∀ t, HasDerivAt g (g' t) t)
    (hK : ∀ t, g t ≤ K) (hg' : ∀ j, IsBddSmooth j g') (j : ℕ) :
    IsBddSmooth j fun t => Real.exp (g t) := by
  have hb : ∀ t, ‖Real.exp (g t)‖ ≤ Real.exp K := fun t => by
    rw [Real.norm_eq_abs, Real.abs_exp]
    exact Real.exp_le_exp.2 (hK t)
  induction j with
  | zero => exact ⟨Real.continuous_exp.comp (continuous_iff_continuousAt.2 fun t =>
      (hg t).continuousAt), _, hb⟩
  | succ j ih => exact ⟨⟨_, hb⟩, _, fun t => (hg t).exp,
      ih.bilinear (hg' j) (ContinuousLinearMap.mul ℝ ℝ)⟩

/-- **Weighted paths at other times** have the same weights. -/
private theorem comp_sub_mem_weightedPaths (hp : p ∈ weightedPaths hT a b) (c : ℝ) :
    (fun t => p (t - c)) ∈ weightedPaths hT a b := fun n j => by
  have hd := isBddSmooth_deriv_weightExponent a b
  obtain ⟨L, hL⟩ := (hd 0).exists_bound
  have h1 (t : ℝ) : weightExponent a b t - weightExponent a b (t - c) ≤ L * ‖t - (t - c)‖ :=
    (le_abs_self _).trans (convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hasDerivAt_weightExponent a b t).differentiableAt) (fun t _ => hL t) trivial
        trivial)
  have h2 := (isBddSmooth_exp (fun t => (hasDerivAt_weightExponent a b t).sub
    ((hasDerivAt_weightExponent a b (t - c)).comp_sub_const t c)) (K := L * ‖c‖)
      (fun t => by simpa using h1 t) (fun j => (hd j).sub ((hd j).comp_sub_const c)) j).bilinear
        ((hp n j).comp_sub_const c) (ContinuousLinearMap.lsmul ℝ ℝ)
  refine Eq.mp (congrArg _ (funext fun t => ?_)) h2
  show Real.exp _ • hT.embed n (Real.exp (weightExponent a b (t - c)) • p (t - c)) =
    hT.embed n (Real.exp _ • p (t - c))
  rw [← map_smul, smul_smul, Pi.sub_apply, ← Real.exp_add, sub_add_cancel]

variable {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X} {Φ : U →ₗ[ℝ] ℝ → S} {δ : ℝ}

namespace IsSlowSpace

variable (h : IsSlowSpace hT Φ δ)

include h

/-- Slow paths are smooth in every order. -/
theorem contDiff_embed (u : U) (n : ℕ) : ContDiff ℝ ∞ fun t => hT.embed n (Φ u t) := by
  obtain ⟨r, hr⟩ := (h.mem_range_iff _).1 ⟨u, rfl⟩
  refine (congrArg (ContDiff ℝ ∞) (funext fun t => ?_)).mp
    ((contDiff_weightExponent 1 r).neg.exp.smul
      (contDiff_of_forall_isBddSmooth (hr ⟨1, mem_Ioi.2 one_pos⟩ n)))
  show Real.exp (-weightExponent 1 r t) • hT.embed n (Real.exp (weightExponent 1 r t) • Φ u t) = _
  rw [← map_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Slow paths are moved in time.** -/
theorem arePaths {τ : ℝ → X → X}
    (hτ : ∀ c (v w : U), (∀ t, Φ v t = Φ w (t - c)) → v = τ c w) (n : ℕ) :
    ArePaths τ Φ (orderSize hT n) where
  injective := h.injective
  exists_move c w := by
    obtain ⟨r, hr⟩ := (h.mem_range_iff _).1 ⟨w, rfl⟩
    obtain ⟨v, hv⟩ := (h.mem_range_iff _).2 ⟨r, fun j => comp_sub_mem_weightedPaths (hr j) c⟩
    exact ⟨v, hτ c v w (congrFun hv), congrFun hv⟩
  continuous_size w := (h.contDiff_embed w n).continuous.norm

/-- **Faster paths become small** far away, even after a small exponential weight. -/
theorem tendsto_exp_mul (hδ : 0 < δ) (n : ℕ) (w : U) :
    Tendsto (fun t => Real.exp (δ * t) * orderSize hT n (Φ w t)) (Bornology.cobounded ℝ) (𝓝 0) := by
  obtain ⟨r, hr⟩ := (h.mem_range_iff _).1 ⟨w, rfl⟩
  obtain ⟨C, hC⟩ := (hr ⟨δ / 2, half_pos hδ⟩ n 0).exists_bound
  have h1 (t : ℝ) : Real.exp (δ * t) * orderSize hT n (Φ w t) ≤
      C * Real.exp (δ * t - weightExponent (δ / 2) r t) := by
    rw [Real.exp_sub, mul_div_assoc', le_div_iff₀ (Real.exp_pos _)]
    have h2 := mul_le_mul_of_nonneg_left (hC t) (Real.exp_pos (δ * t)).le
    rw [map_smul, norm_smul, Real.norm_eq_abs, Real.abs_exp] at h2
    refine (le_of_eq ?_).trans (h2.trans_eq (mul_comm _ _))
    rw [mul_assoc, mul_comm (Real.exp (weightExponent _ _ _))]
    rfl
  have h2 {l : Filter ℝ} (hl : Tendsto (fun t => δ * t - weightExponent (δ / 2) r t) l atBot) :
      Tendsto (fun t => C * Real.exp (δ * t - weightExponent (δ / 2) r t)) l (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp hl).const_mul C
  obtain ⟨c, hc⟩ := (hasRates_weightExponent (δ / 2) r).eventuallyEq_atBot
  obtain ⟨d, hd⟩ := (hasRates_weightExponent (δ / 2) r).eventuallyEq_atTop
  refine squeeze_zero (fun t => by positivity) h1 ?_
  rw [IsOrderBornology.cobounded_eq, tendsto_sup]
  have hr' : δ < r := r.2
  constructor <;> refine h2 ?_
  · refine (tendsto_atBot_add_const_right _ (-c)
      (tendsto_id.const_mul_atBot (half_pos hδ))).congr' ?_
    filter_upwards [hc] with t ht
    rw [ht, id]
    ring
  · refine (tendsto_atBot_add_const_right _ (-d)
      (tendsto_id.const_mul_atTop_of_neg (sub_neg.2 hr'))).congr' ?_
    filter_upwards [hd] with t ht
    rw [ht, id]
    ring

end IsSlowSpace

/-- Each time ends in a limit at both ends. -/
theorem exists_tendsto_coe_add (p : EReal) :
    ∃ a ∈ ({⊥, ⊤} : Set EReal), ∃ b ∈ ({⊥, ⊤} : Set EReal),
      Tendsto (fun t : ℝ => (t : EReal) + p) atBot (𝓝 a) ∧
        Tendsto (fun t : ℝ => (t : EReal) + p) atTop (𝓝 b) := by
  induction p with
  | bot => exact ⟨⊥, by simp, ⊥, by simp, by simp, by simp⟩
  | coe p => exact ⟨⊥, by simp, ⊤, by simp, tendsto_coe_add_atBot (EReal.coe_ne_top p),
      tendsto_coe_add_atTop (EReal.coe_ne_bot p)⟩
  | top => exact ⟨⊤, by simp, ⊤, by simp, by simp, by simp⟩

namespace IsSlidingTerm

variable {k k' : EReal → EReal → End ℝ S}
  {B : C(EReal × EReal, Completion S →L[ℝ] Completion S)} {Φ : U →ₗ[ℝ] ℝ → S}
  {D : EReal → EReal → X → X} (h : IsSlidingTerm hT k B)
  (h' : ∀ p q (v : S), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
  (hc : HasSmoothCore hT) (hΦ : IsSlowSpace hT Φ 0)
  (hD : ∀ p q, IsPathOperator T (fun t => k (t + p) (t + q)) Φ (D p q))

include h h' hc hΦ hD

/-- **Solutions gain decay** after each small exponential weight, and none of the limits has an
eigenvalue with this real part. -/
theorem eventually_gap : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q, Gains U (fasterPart hT Φ δ) (D p q) ∧
    ∃ z, Tendsto (diagonal B p q) atTop (𝓝 (B z)) ∧
      ∀ τ x y, IsWeakEigenvector (-T + k' z.1 z.2) δ τ x y → x = 0 ∧ y = 0 := by
  choose δ₀ hδ₀ h1 using fun z : EReal × EReal => hΦ.exists_gains hc (h' z.1 z.2)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)), δ < δ₀ z :=
    (eventually_all_finite (Set.toFinite _)).2 fun z _ => by
      filter_upwards [Ioo_mem_nhdsGT (hδ₀ z)] with δ hδ using hδ.2
  filter_upwards [h2, self_mem_nhdsWithin] with δ h2 hδ p q
  obtain ⟨-, -, a, ha, -, hp⟩ := exists_tendsto_coe_add p
  obtain ⟨-, -, b, hb, -, hq⟩ := exists_tendsto_coe_add q
  obtain ⟨h3, h4⟩ := h1 (a, b) δ hδ (h2 _ ⟨ha, hb⟩)
  exact ⟨h4 (h.isOrderZero p q) (tendsto_diagonal hp hq) (hD p q), (a, b),
    tendsto_diagonal hp hq, h3⟩

/-- **Solutions gain decay** after each small exponential weight. -/
theorem eventually_gains : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q, Gains U (fasterPart hT Φ δ) (D p q) :=
  (h.eventually_gap h' hc hΦ hD).mono fun _ h p q => (h p q).1

end IsSlidingTerm

end Paths

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [T2Space N] [CompactSpace N]

/-- The slices of the cylinder carry the Borel sets. -/
local instance : MeasurableSpace N := borel N

/-- The slices of the cylinder carry the Borel sets. -/
local instance : BorelSpace N := ⟨rfl⟩

variable {n : ℕ} {T : MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {β : Fin n → V →L[ℝ] V} {A : End ℝ (SmoothSection F)}
  {hA : SolvableOperator A} {k k' : EReal → EReal → End ℝ (SmoothSection F)}
  {B : C(EReal × EReal, Completion (SmoothSection F) →L[ℝ] Completion (SmoothSection F))}
  {X : Type*} [AddCommGroup X] [Module ℝ X] {U : Submodule ℝ X}
  {Φ : U →ₗ[ℝ] ℝ → SmoothSection F} {D : EReal → EReal → X → X}

namespace IsSlidingTerm

variable (h : IsSlidingTerm hA k B)
  (h' : ∀ p q (v : SmoothSection F), ContinuousLinearMap.adjoint (B (p, q)) v = k' p q v)
  (hc : HasSmoothCore hA) (hΦ : IsSlowSpace hA Φ 0)
  (hD : ∀ p q, IsPathOperator A (fun t => k (t + p) (t + q)) Φ (D p q))

include h h' hc hΦ hD

/-- **Equations whose terms depend on two times are switched** after each small exponential
weight. -/
theorem eventually_isSwitched
    (hL : IsTimeOperator A (F.cylinder.diracOperator (cylinderSymbol β) 0)) (m : ℕ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      IsSwitched (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β)
        (weightedTerms (.refl ℝ (SmoothSection F)) B δ)
        ((hΦ.faster hδ.le).isSquareSpace hδ (hasRates_mul δ)) (hasRates_mul δ).contDiff
          (orderSize (S := SmoothSection F) hA m) D := by
  choose η hη h1 using fun z : EReal × EReal => exists_realises_evolution (X := X) hA hc hL (B z)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)), δ ≤ η z :=
    (eventually_all_finite (Set.toFinite _)).2 fun z _ => by
      filter_upwards [Ioo_mem_nhdsGT (hη z)] with δ hδ using hδ.2.le
  filter_upwards [h2, h.eventually_gap h' hc hΦ hD] with δ h2 h3 hδ
  have hD' (p q) : IsPathOperator A (fun t => k (t + p) (t + q)) (fasterPaths hA Φ δ) (D p q) :=
    fun u w => hD p q (Submodule.inclusion fasterPart_le u) (Submodule.inclusion fasterPart_le w)
  refine isSwitched_earlyEnd (fun p q => ?_) fun r hp hq => ?_
  · obtain ⟨a, ha, -, -, hp, -⟩ := exists_tendsto_coe_add p
    obtain ⟨b, hb, -, -, hq, -⟩ := exists_tendsto_coe_add q
    obtain ⟨-, z, hz, h4⟩ := h3 p q
    exact h1 (a, b) (hΦ.faster hδ.le) hδ (hasRates_mul δ) (h2 _ ⟨ha, hb⟩) (h.isOrderZero p q)
      (tendsto_diagonal hp hq) hz (h' z.1 z.2) h4 (hD' p q)
  · exact h.looksLike hc m (hΦ.faster hδ.le).contDiff_embed (fun p q v w =>
      ((hΦ.faster hδ.le).solvesPath_iff hc (h.isOrderZero p q) (hD' p q)).2) r hp hq

/-- **The operators over the cylinder are Fredholm** after each small exponential weight. -/
theorem eventually_isFredholm [Nonempty N] (hβ : IsParallelSymbol F F β)
    (hs : ∀ i p q, ⟪β i p, q⟫ = -⟪p, β i q⟫)
    (hcl : ∀ i j p, β i (β j p) + β j (β i p) = (if i = j then (-2 : ℝ) else 0) • p)
    (hβA : -hβ.operator = A) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q,
      (diagonalOperator (Ψ := T.earlyEnd) (F := F) (cylinderSymbol β)
        (weightedTerms (.refl ℝ (SmoothSection F)) B δ) p q).IsFredholm := by
  have h0 (z : EReal × EReal) (v : SmoothSection F) : B z v = (k z.1 z.2 v : SmoothSection F) := by
    simpa [diagonal_apply] using (h.isOrderZero z.1 z.2).apply_coe 0 v
  choose η hη h1 using fun z : EReal × EReal =>
    exists_isHyperbolic_sub_smul hA.toRegularOperator.neg (h0 z) (h' z.1 z.2)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z ∈ ({⊥, ⊤} ×ˢ {⊥, ⊤} : Set (EReal × EReal)), δ ≤ η z :=
    (eventually_all_finite (Set.toFinite _)).2 fun z _ => by
      filter_upwards [Ioo_mem_nhdsGT (hη z)] with δ hδ using hδ.2.le
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ p q, ∃ B₀ c, 0 < c ∧ IsGappedTerm hA δ B₀
      (fun t => k (t + p) (t + q)) (diagonal B p q) ∧
        IsHyperbolic (-A) (B₀ - δ • ContinuousLinearMap.id ℝ _) c := by
    filter_upwards [h2, h.eventually_gap h' hc hΦ hD, self_mem_nhdsWithin] with δ h2 h3 hδ p q
    obtain ⟨a, ha, -, -, hp, -⟩ := exists_tendsto_coe_add p
    obtain ⟨b, hb, -, -, hq, -⟩ := exists_tendsto_coe_add q
    obtain ⟨-, z, hz, h4⟩ := h3 p q
    obtain ⟨c, hc, h5⟩ := h1 (a, b) δ hδ (h2 _ ⟨ha, hb⟩)
    exact ⟨_, c, hc, ⟨h.isOrderZero p q, tendsto_diagonal hp hq, B z, k z.1 z.2, k' z.1 z.2, hz,
      h0 z, h' z.1 z.2, h4⟩, h5⟩
  filter_upwards [h3] with δ h3 p q
  obtain ⟨B₀, c, hc, h4, h5⟩ := h3 p q
  exact evolution_weightedTerm (Ψ := T.earlyEnd) (F := F) (U := .refl ℝ (SmoothSection F))
    (B := B) β δ p q ▸ h4.isFredholm_evolution hβ hs hcl (fun v => by rw [hβA]; rfl) hc h5
      (hasRates_mul δ)

end IsSlidingTerm

end FurtherProofs.InstantonKnot
