/-
Terms of order zero on the extended line which are moved by a switch.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.RangeDense
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.LateKernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SlidingTerms

/-!
# Terms which are moved by a switch

## Main results

* `FurtherProofs.InstantonKnot.continuous_of_tendsto`: a function on the extended line is
  continuous if it is so on the line and tends to its values at the ends.
* `FurtherProofs.InstantonKnot.IsSwitch`: a real function on the extended line which is constant
  early and late.
* `FurtherProofs.InstantonKnot.IsOrderZero.isBoundedTerm`: terms of order zero which do not depend
  on the time are bounded in every order.
* `FurtherProofs.InstantonKnot.exists_isSlidingTerm_path`: terms along a path slide.
* `FurtherProofs.InstantonKnot.IsSlidingTerm.exists_smul_comp`: so do their products with a switch
  and constant terms.
* `FurtherProofs.InstantonKnot.exists_isSlidingTerm_switch`: terms which are moved by a switch
  slide along a path.
* `FurtherProofs.InstantonKnot.withEnds`: a path of connections with its limits.
-/

open Set Module Filter Topology UniformSpace Manifold
open FarTopology.InstantonClosed.Cylinder
open SpectralFlow (SolvableOperator)
open scoped ContDiff Manifold BoundedContinuousFunction RealInnerProductSpace Quaternion NNReal

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

/-- A function on the extended line is continuous if it is so on the line and tends to its values at
the ends. -/
theorem continuous_of_tendsto {X : Type*} [TopologicalSpace X] {f : EReal → X}
    (h : Continuous fun t : ℝ => f t) (h₀ : Tendsto (fun t : ℝ => f t) atBot (𝓝 (f ⊥)))
    (h₁ : Tendsto (fun t : ℝ => f t) atTop (𝓝 (f ⊤))) : Continuous f :=
  continuous_iff_continuousAt.2 fun t => by
    induction t with
    | bot =>
      refine continuousAt_iff_punctured_nhds.2 ?_
      rw [EReal.nhdsWithin_bot]
      exact tendsto_map'_iff.2 h₀
    | coe t => exact EReal.isOpenEmbedding_coe.continuousAt_iff.1 h.continuousAt
    | top =>
      refine continuousAt_iff_punctured_nhds.2 ?_
      rw [EReal.nhdsWithin_top]
      exact tendsto_map'_iff.2 h₁

section Abstract

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- A real function on the extended line which is constant early and late. -/
structure IsSwitch (θ : EReal → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ fun t : ℝ => θ t
  exists_eq : ∃ R : ℝ, (∀ t : ℝ, t ≤ -R → θ t = θ ⊥) ∧ ∀ t : ℝ, R ≤ t → θ t = θ ⊤

private theorem isBddSmooth_const (c : ℝ) (j : ℕ) : IsBddSmooth j fun _ : ℝ => c :=
  isBddSmooth_of_eventually_const contDiff_const (fun _ _ => rfl) (fun _ _ => rfl) j

namespace IsSwitch

variable {θ : EReal → ℝ} (hθ : IsSwitch θ)

include hθ

theorem continuous : Continuous θ := by
  obtain ⟨R, h₀, h₁⟩ := hθ.exists_eq
  exact continuous_of_tendsto hθ.contDiff.continuous
    (tendsto_const_nhds.congr' ((eventually_le_atBot (-R)).mono fun t ht => (h₀ t ht).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop R).mono fun t ht => (h₁ t ht).symm))

/-- Affine functions of a switch. -/
theorem const_add_mul (a b : ℝ) : IsSwitch fun p => a + b * θ p :=
  ⟨contDiff_const.add (contDiff_const.mul hθ.contDiff), hθ.exists_eq.imp fun R hR =>
    ⟨fun t ht => by rw [hR.1 t ht], fun t ht => by rw [hR.2 t ht]⟩⟩

theorem exists_norm_le : ∃ C, ∀ p, ‖θ p‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hθ.continuous.continuousOn
  exact ⟨C, fun p => hC p (mem_univ p)⟩

private theorem isBddSmooth (j : ℕ) : IsBddSmooth j fun t : ℝ => θ t := by
  obtain ⟨C, hC⟩ := hθ.exists_norm_le
  obtain ⟨R, h₀, h₁⟩ := hθ.exists_eq
  cases j with
  | zero => exact ⟨hθ.contDiff.continuous, C, fun t => hC t⟩
  | succ j =>
    refine ⟨⟨C, fun t => hC t⟩, _, fun t => (hθ.contDiff.differentiable (by simp) t).hasDerivAt,
      isBddSmooth_of_hasCompactSupport (contDiff_infty_iff_deriv.1 hθ.contDiff).2
        (HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) fun t ht => ?_) j⟩
    rw [mem_Icc, not_and_or, not_le, not_le] at ht
    obtain ht | ht := ht
    · exact (EventuallyEq.deriv_eq ((eventually_lt_nhds ht).mono fun s hs => h₀ s hs.le)).trans
        (deriv_const t (θ ⊥))
    · exact (EventuallyEq.deriv_eq ((eventually_gt_nhds ht).mono fun s hs => h₁ s hs.le)).trans
        (deriv_const t (θ ⊤))

private theorem isBddSmooth_add (p : EReal) (j : ℕ) : IsBddSmooth j fun t : ℝ => θ (t + p) := by
  induction p with
  | bot => simpa using isBddSmooth_const (θ ⊥) j
  | coe r => simpa [← EReal.coe_add] using (hθ.isBddSmooth j).comp_sub_const (-r)
  | top => simpa using isBddSmooth_const (θ ⊤) j

end IsSwitch

variable {hT : SolvableOperator T} {K : ℝ → End ℝ S}
  {B : ℝ →ᵇ Completion S →L[ℝ] Completion S}

/-- The extension of a term of order zero is determined by the term. -/
private theorem IsOrderZero.congr (hK : IsOrderZero hT K B)
    {C : ℝ →ᵇ Completion S →L[ℝ] Completion S} (hC : ∀ t (v : S), C t v = K t v) :
    IsOrderZero hT K C := by
  refine (congrArg (IsOrderZero hT K) (BoundedContinuousFunction.ext fun t =>
    ContinuousLinearMap.ext fun x => ?_)).mp hK
  refine Completion.induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) fun v => ?_
  rw [hK.apply_coe, hC]

/-- The lifts of a bounded term to the high orders. -/
private theorem IsBoundedTerm.exists_lifts {U : End ℝ S} (hU : IsBoundedTerm hT U) :
    ∃ (k : ℕ) (L : ℕ → Completion S →L[ℝ] Completion S),
      (∀ n, k ≤ n → ∀ x, (hT.inclusion ^ n) (L n x) = hU.extension ((hT.inclusion ^ n) x)) ∧
        ∀ n, k ≤ n → ∀ j, L n ∘L hT.inclusion ^ j = (hT.inclusion ^ j) ∘L L (n + j) := by
  obtain ⟨k, hk⟩ := hU.exists_isScaleBounded
  have h (n : ℕ) : ∃ L : Completion S →L[ℝ] Completion S,
      k ≤ n → ∀ u, L (hT.embed n u) = hT.embed n (U u) :=
    (le_or_gt k n).elim (fun hn => ⟨_, fun _ => SolvableOperator.scaleMap_embed (hk n hn)⟩)
      fun hn => ⟨0, fun h => absurd h hn.not_ge⟩
  choose L hL using h
  refine ⟨k, L, fun n hn => DFunLike.congr_fun (SolvableOperator.ext_embed (hT := hT) (m := n)
    (f := (hT.inclusion ^ n) ∘L L n) (f' := hU.extension ∘L hT.inclusion ^ n) fun u => ?_),
      fun n hn j => SolvableOperator.ext_embed (hT := hT) (m := n + j) fun u => ?_⟩
  · simp only [ContinuousLinearMap.comp_apply, hL n hn, inclusion_pow_embed_self, extension_coe]
  · simp only [ContinuousLinearMap.comp_apply, hT.inclusion_pow_embed, hL n hn,
      hL (n + j) (hn.trans (Nat.le_add_right n j))]

/-- **Products** of a term of order zero with a function and with constant terms. -/
private theorem IsOrderZero.exists_smul_comp (hK : IsOrderZero hT K B) {U V : End ℝ S}
    (hU : IsBoundedTerm hT U) (hV : IsBoundedTerm hT V) {s : ℝ → ℝ}
    (hs : ∀ j, IsBddSmooth j s) :
    ∃ C, IsOrderZero hT (fun t => s t • (U ∘ₗ K t ∘ₗ V)) C := by
  obtain ⟨c, hc⟩ := (hs 0).exists_bound
  obtain ⟨k, L, hL, hLs, hLB⟩ := hK.exists_lifts
  obtain ⟨l, M, hM, -⟩ := hU.exists_lifts
  obtain ⟨m, W, hW, hW'⟩ := hV.exists_lifts
  have h (X Y Z : Completion S →L[ℝ] Completion S) {b : ℝ} (hY : ‖Y‖ ≤ b) (t : ℝ) :
      ‖s t • (X ∘L Y ∘L Z)‖ ≤ c * (‖X‖ * (b * ‖Z‖)) := by
    have := hc t
    have h1 := X.opNorm_comp_le (Y ∘L Z)
    have h2 := Y.opNorm_comp_le Z
    rw [norm_smul]
    gcongr
    · exact (norm_nonneg _).trans this
    · exact h1.trans (by gcongr; exact h2.trans (by gcongr))
  refine ⟨.ofNormedAddCommGroup (fun t => s t • (hU.extension ∘L B t ∘L hV.extension))
    ((hs 0).continuous.smul (continuous_const.clm_comp (B.continuous.clm_comp continuous_const)))
    _ fun t => h _ _ _ (B.norm_coe_le_norm t) t, fun t v => ?_, max k (max l m),
    fun n t => s t • (M n ∘L L n t ∘L W n), fun n hn => ?_, fun n hn j => ?_, fun n hn t x => ?_⟩
  · simp [hK.apply_coe]
  · obtain ⟨b, hb⟩ := hL n (le_of_max_le_left hn)
    exact ⟨_, fun t => h (M n) _ (W n) (hb t) t⟩
  · have h1 := (hs j).bilinear (((hLs n (le_of_max_le_left hn) j).map
      ((ContinuousLinearMap.compL ℝ (Completion S) (Completion S) (Completion S)).flip
        (W (n + (j + 1))))).map (ContinuousLinearMap.compL ℝ (Completion S) (Completion S)
          (Completion S) (M n))) (ContinuousLinearMap.lsmul ℝ ℝ)
    refine (congrArg (IsBddSmooth j) (funext fun t => ContinuousLinearMap.ext fun x => ?_)).mp h1
    exact congrArg (fun y => s t • M n (L n t y))
      (DFunLike.congr_fun (hW' n (le_of_max_le_right (le_of_max_le_right hn)) (j + 1)) x).symm
  · refine ((hT.inclusion ^ n).map_smul (s t) _).trans (congrArg (s t • ·) ?_)
    exact (hM n (le_of_max_le_left (le_of_max_le_right hn)) _).trans (congrArg hU.extension
      ((hLB n (le_of_max_le_left hn) t _).trans (congrArg (B t)
        (hW n (le_of_max_le_right (le_of_max_le_right hn)) x))))

private theorem isBoundedTerm_id : IsBoundedTerm hT LinearMap.id :=
  have h (n : ℕ) : hT.IsScaleBounded n n LinearMap.id := ⟨1, fun u => by rw [one_mul]; rfl⟩
  ⟨h 0, 0, fun n _ => h n⟩

/-- Constant terms times a function. -/
private theorem IsBoundedTerm.exists_isOrderZero_smul {U : End ℝ S} (hU : IsBoundedTerm hT U)
    {s : ℝ → ℝ} (hs : ∀ j, IsBddSmooth j s) : ∃ C, IsOrderZero hT (fun t => s t • U) C := by
  simpa using exists_isOrderZero_sum (fun _ : Unit => hU) (c := fun _ => s) fun _ => hs

/-- Terms of order zero which do not depend on the time are bounded in every order. -/
theorem IsOrderZero.isBoundedTerm {U : End ℝ S} (h : IsOrderZero hT (fun _ => U) B) :
    IsBoundedTerm hT U := by
  have h1 (n : ℕ) : hT.IsScaleBounded n n U := by
    obtain ⟨C, -, hC⟩ := h.exists_norm_embed_le n
    exact ⟨C, fun u => by simpa [SolvableOperator.embed_apply] using hC 0 u⟩
  exact ⟨h1 0, 0, fun n _ => h1 n⟩

/-- Bounded terms are bounded in every order. -/
private theorem IsBoundedTerm.exists_norm_embed_le {U : End ℝ S} (hU : IsBoundedTerm hT U) (n : ℕ) :
    ∃ C > 0, ∀ v, ‖hT.embed n (U v)‖ ≤ C * ‖hT.embed n v‖ := by
  obtain ⟨C, hC, h⟩ := (hU.exists_isOrderZero_smul (isBddSmooth_const 1)).choose_spec
    |>.exists_norm_embed_le n
  exact ⟨C, hC, by simpa using h 0⟩

section Switched

variable {Q : EReal → End ℝ S}
  (hQ : ∃ B : ℝ →ᵇ Completion S →L[ℝ] Completion S, IsOrderZero hT (fun t : ℝ => Q t) B)
  (hQ₀ : IsBoundedTerm hT (Q ⊥)) (hQ₁ : IsBoundedTerm hT (Q ⊤))

include hQ hQ₀ hQ₁

/-- Terms along a path with its ends slide. -/
theorem exists_isSlidingTerm_path {b : C(EReal, Completion S →L[ℝ] Completion S)}
    (hb : ∀ q (v : S), b q v = Q q v) : ∃ B : C(EReal × EReal, Completion S →L[ℝ] Completion S),
      IsSlidingTerm hT (fun _ q => Q q) B := by
  refine ⟨b.comp .snd, fun p q => ?_, fun n => ?_⟩
  · suffices h : ∃ C, IsOrderZero hT (fun t : ℝ => Q (t + q)) C from
      h.elim fun C hC => hC.congr fun t v => hb _ _
    induction q with
    | bot => simpa using hQ₀.exists_isOrderZero_smul (isBddSmooth_const 1)
    | coe r =>
      obtain ⟨C, h, k, L, hL, hLs, hLC⟩ := hQ
      refine ⟨C.compContinuous ⟨fun t => t + r, by fun_prop⟩, fun t => h (t + r), k,
        fun n t => L n (t + r), fun n hn => (hL n hn).imp fun D hD t => hD (t + r),
        fun n hn j => ?_, fun n hn t => hLC n hn (t + r)⟩
      simpa using (hLs n hn j).comp_sub_const (-r)
    | top => simpa using hQ₁.exists_isOrderZero_smul (isBddSmooth_const 1)
  · obtain ⟨_, h⟩ := hQ
    obtain ⟨C, hC, h⟩ := h.exists_norm_embed_le n
    obtain ⟨C₀, hC₀, h₀⟩ := hQ₀.exists_norm_embed_le n
    obtain ⟨C₁, hC₁, h₁⟩ := hQ₁.exists_norm_embed_le n
    refine ⟨C + (C₀ + C₁), fun _ q v => ?_⟩
    have hv := norm_nonneg (hT.embed n v)
    induction q with
    | bot => exact (h₀ v).trans (mul_le_mul_of_nonneg_right (by linarith) hv)
    | coe t => exact (h t v).trans (mul_le_mul_of_nonneg_right (by linarith) hv)
    | top => exact (h₁ v).trans (mul_le_mul_of_nonneg_right (by linarith) hv)

end Switched

namespace IsSlidingTerm

variable {k k' : EReal → EReal → End ℝ S}
  {B B' : C(EReal × EReal, Completion S →L[ℝ] Completion S)} (h : IsSlidingTerm hT k B)

include h

/-- The extensions on the vectors. -/
theorem apply_eq (p q : EReal) (v : S) : B (p, q) v = (k p q v : S) := by
  simpa [diagonal_apply] using (h.isOrderZero p q).apply_coe 0 v

/-- **Sums** of terms which slide. -/
theorem add (h' : IsSlidingTerm hT k' B') : IsSlidingTerm hT (fun p q => k p q + k' p q) (B + B') :=
  ⟨fun p q => ((h.isOrderZero p q).add (h'.isOrderZero p q)).congr fun t v => by
    simp [diagonal_apply, h.apply_eq, h'.apply_eq, Completion.coe_add], fun n => by
    obtain ⟨C, hC⟩ := h.exists_norm_embed_le n
    obtain ⟨D, hD⟩ := h'.exists_norm_embed_le n
    refine ⟨C + D, fun p q v => ?_⟩
    rw [LinearMap.add_apply, map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hC p q v) (hD p q v))⟩

/-- **Products** of terms which slide with a switch and with constant terms. -/
theorem exists_smul_comp {U V : End ℝ S} (hU : IsBoundedTerm hT U) (hV : IsBoundedTerm hT V)
    {θ : EReal → ℝ} (hθ : IsSwitch θ) : ∃ C : C(EReal × EReal, Completion S →L[ℝ] Completion S),
      IsSlidingTerm hT (fun p q => θ p • (U ∘ₗ k p q ∘ₗ V)) C := by
  have hθc := hθ.continuous
  refine ⟨⟨fun z => θ z.1 • (hU.extension ∘L B z ∘L hV.extension), by fun_prop⟩, fun p q => ?_,
    fun n => ?_⟩
  · obtain ⟨_, h1⟩ := (h.isOrderZero p q).exists_smul_comp hU hV (hθ.isBddSmooth_add p)
    exact h1.congr fun t v => by simp [diagonal_apply, h.apply_eq, Completion.coe_smul]
  · obtain ⟨M, hM⟩ := hθ.exists_norm_le
    obtain ⟨C, hC⟩ := h.exists_norm_embed_le n
    obtain ⟨D, hD, h1⟩ := hU.exists_norm_embed_le n
    obtain ⟨G, hG, h2⟩ := hV.exists_norm_embed_le n
    refine ⟨M * (D * (|C| * G)), fun p q v => ?_⟩
    have h3 : ‖hT.embed n (k p q (V v))‖ ≤ |C| * (G * ‖hT.embed n v‖) :=
      (hC p q _).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (h2 v) (abs_nonneg C)))
    rw [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc, mul_assoc, mul_assoc]
    exact mul_le_mul (hM p) ((h1 _).trans (mul_le_mul_of_nonneg_left h3 hD.le)) (norm_nonneg _)
      ((norm_nonneg _).trans (hM p))

end IsSlidingTerm

/-- **Terms which are moved by a switch** slide along a path. -/
theorem exists_isSlidingTerm_switch {Q : EReal → End ℝ S}
    {b : C(EReal, Completion S →L[ℝ] Completion S)} (hb : ∀ q (v : S), b q v = Q q v)
    (hQ : ∃ B, IsOrderZero hT (fun t : ℝ => Q t) B) (hQ₀ : IsBoundedTerm hT (Q ⊥))
    (hQ₁ : IsBoundedTerm hT (Q ⊤)) {J R : End ℝ S} (hJ : IsBoundedTerm hT J)
    (hR : IsBoundedTerm hT R) {θ : EReal → ℝ} (hθ : IsSwitch θ) :
    ∃ B : C(EReal × EReal, Completion S →L[ℝ] Completion S), IsSlidingTerm hT (fun p q =>
      (1 - θ p / 2) • Q q - (θ p / 2) • (J ∘ₗ Q q ∘ₗ J) + θ p • R) B := by
  obtain ⟨_, h⟩ := exists_isSlidingTerm_path hQ hQ₀ hQ₁ hb
  obtain ⟨_, h1⟩ := h.exists_smul_comp isBoundedTerm_id isBoundedTerm_id
    (hθ.const_add_mul 1 (-(1 / 2)))
  obtain ⟨_, h2⟩ := h.exists_smul_comp hJ hJ (hθ.const_add_mul 0 (-(1 / 2)))
  obtain ⟨_, h3⟩ := (exists_isSlidingTerm_path (Q := fun _ => R) (b := .const _ hR.extension)
    (by simpa using hR.exists_isOrderZero_smul (isBddSmooth_const 1)) hR hR
      fun _ => hR.extension_coe).choose_spec.exists_smul_comp isBoundedTerm_id isBoundedTerm_id hθ
  refine ⟨_, (congrArg (IsSlidingTerm hT · _) (funext fun p => funext fun q => ?_)).mp
    ((h1.add h2).add h3)⟩
  simp only [LinearMap.id_comp, LinearMap.comp_id]
  module

end Abstract

section Slice

variable {N : Type*} [TopologicalSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- A path of connections with its limits. -/
def withEnds (X Y : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (a : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
    EReal → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
  EReal.rec (motive := fun _ => N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) X a Y

end Slice

end FurtherProofs.InstantonKnot
