/-
The kernel of the Hessian for split circles where some of the discs have no weight.
-/
import Canon.Lemmas.FurtherProofs.SplitCircles.Areas
import Canon.Lemmas.FurtherProofs.SplitCircles.CriticalClasses
import Canon.Lemmas.FurtherProofs.SplitCircles.ExistsHalfTurn
import Canon.Lemmas.FurtherProofs.SplitCircles.Regular
import Canon.Lemmas.FurtherProofs.SplitCircles.TurnWeights
import Canon.Lemmas.FurtherProofs.SplitCircles.TurnedConnection

/-!
# The kernel when some discs have no weight

Let an orbifold have split coordinates, and let a Chern-Simons function be perturbed by the
holonomies through some of the discs.  At the connection of the coordinates a pair in the kernel of
the Hessian is determined by the integrals of its one-form along the loops through the other discs.
These integrals have no part in the direction of `i`, and half turns give pairs with given
integrals.  So the kernel has two dimensions for each disc without weight.

## Main definition

* `FurtherProofs.Orbifold.discPeriod q U u c`: the integral along the loop through a disc.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.eq_zero_of_discPeriod_eq_zero`: pairs in the
  kernel are determined by their periods.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.exists_discPeriod_eq`: pairs with given
  periods.
* `FurtherProofs.Orbifold.QuaternionBundle.IsSplit.finrank_ker_hessian`: the dimension.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs

namespace SplitCircles

/-- The constant frame is flat for the form zero. -/
theorem isFlatFrame_one (D : Set (ℝ × ℝ)) : IsFlatFrame D 0 fun _ => 1 where
  continuousOn := continuousOn_const
  norm _ _ := norm_one
  hasDerivAt _ _ := (hasDerivAt_const _ _).congr_deriv (by simp)
  intertwines _ _ := ⟨differentiableAt_const _, by simp⟩
  twistedHolonomy_eq _ := by
    show star 1 * unitI * 1 = unitI
    rw [star_one, one_mul, mul_one]
  turn _ _ _ := (by rw [mul_one]; exact star_unitJ_mul.symm)

/-- Half turns about the units `j` and `k` which are not trivial at one disc only, up to turns. -/
private theorem IsRow.exists_isTurnWeight_eq_zero {K L : Set ℝ} {r R : ℝ} (hK : IsRow K r R)
    (hL : L ⊆ K) (hL' : ∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) {c : ℝ}
    (hc : c ∈ L ∩ Ico 0 (2 * Real.pi)) {e : ℍ[ℝ]} (he : e = unitJ ∨ e = ⟨0, 0, 0, 1⟩) :
    ∃ χ, IsTurnWeight (discs K r) e χ ∧ χ (c, 0) = 1 ∧ EqOn χ 0 (discs (K \ L) r) ∧
      ∀ c' ∈ L ∩ Ico 0 (2 * Real.pi), c' ≠ c → χ (c', 0) = 0 := by
  have hπ : Function.Periodic (· ∈ L) (2 * Real.pi) := fun c => propext (hL' c)
  obtain ⟨χ, hχ, hχ1, hχ0⟩ : ∃ χ, IsTurnWeight (discs K r) e χ ∧ EqOn χ 1 (disc c r) ∧
      ∀ c' ∈ K, (∀ k : ℤ, c' ≠ c + k * (2 * Real.pi)) → EqOn χ 0 (disc c' r) := by
    obtain rfl | rfl := he
    · obtain ⟨χ, hχ, h1, h0⟩ := hK.exists_isTurnWeight_unitJ
        (L := {c' | ∃ k : ℤ, c' = c + k * (2 * Real.pi)}) (by
          rintro _ ⟨k, rfl⟩
          exact hL ((hπ.int_mul k c).mpr hc.1)) fun c =>
            ⟨fun ⟨k, hk⟩ => ⟨k - 1, by push_cast; linarith⟩,
              fun ⟨k, hk⟩ => ⟨k + 1, by push_cast; linarith⟩⟩
      exact ⟨χ, hχ, fun x hx => h1 (mem_iUnion₂.2 ⟨c, ⟨0, by simp⟩, hx⟩), fun c hc hk x hx =>
        h0 (mem_iUnion₂.2 ⟨c, ⟨hc, fun ⟨k, h⟩ => hk k h⟩, hx⟩)⟩
    · exact hK.exists_isTurnWeight_unitK (hL hc.1)
  have hcr (c : ℝ) : (c, 0) ∈ disc c r := by simpa [disc] using pow_pos hK.pos 2
  refine ⟨χ, hχ, hχ1 (hcr c), fun x hx => ?_, fun c' hc' h => hχ0 c' (hL hc'.1) (fun k hk => ?_)
    (hcr c')⟩
  · obtain ⟨c', hc', hx⟩ := mem_iUnion₂.1 hx
    refine hχ0 c' hc'.1 (fun k hk => hc'.2 ?_) hx
    rw [hk]
    exact (hπ.int_mul k c).mpr hc.1
  · have h1 : (k : ℝ) < 1 := by nlinarith [hc'.2.2, hc.2.1, Real.two_pi_pos]
    have h2 : (-1 : ℝ) < k := by nlinarith [hc'.2.1, hc.2.2, Real.two_pi_pos]
    have h3 : k < 1 := by exact_mod_cast h1
    have h4 : -1 < k := by exact_mod_cast h2
    obtain rfl : k = 0 := by omega
    exact h (by simpa using hk)

end SplitCircles

namespace Orbifold

open OrbifoldSpace SplitCircles
open RegularPart (val)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X 3} {F : QuaternionBundle T} {K L : Set ℝ} {r R : ℝ}
  {q : ℝ × ℝ × ℝ → RegularPart I X} {U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {e : ℍ[ℝ]} {χ : ℝ × ℝ → ℝ}
  {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace QuaternionBundle.IsHalfTurn

variable (hV : F.IsHalfTurn q U e χ V b)
include hV

/-- The form of a half turn is closed. -/
private theorem curvatureDeriv_pullForm {D : Set (ℝ × ℝ)} (hχ : IsTurnWeight D e χ)
    {p : ℝ × ℝ × ℝ} (hp : p ∈ slab) (u v : ℝ × ℝ × ℝ) :
    curvatureDeriv 0 (T.onRegular.pullForm q U (b ∘ val)) p u v = 0 := by
  have h1 := hV.curvature_eq_zero hχ hp u v
  simp only [SplitCircles.curvature, hV.pullForm_eq hp, smul_mul_smul_comm, mul_comm, sub_self,
    add_zero] at h1
  simp [curvatureDeriv, h1]

/-- The periods of the form of a half turn. -/
theorem integral_pullForm (hχ : ContDiff ℝ ∞ χ) (x : ℝ × ℝ) :
    ∫ t in 0..2 * Real.pi, T.onRegular.pullForm q U (b ∘ val) (t, x) (1, 0) =
      (Real.pi * χ x) • e := by
  have hθ := contDiff_turnAngle hχ
  have h1 (t : ℝ) : HasDerivAt (turnAngle χ ∘ fun t => (t, x))
      (fderiv ℝ (turnAngle χ) (t, x) (1, 0)) t :=
    (hθ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  rw [intervalIntegral.integral_congr_Ioo_of_le Real.two_pi_pos.le
    fun t ht => hV.pullForm_eq ⟨ht, mem_univ _⟩ (1, 0), intervalIntegral.integral_smul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t)]
  · rw [Function.comp_apply, Function.comp_apply, turnAngle, turnAngle,
      halfAngle_of_ge (by linarith [Real.pi_pos]), halfAngle_of_le (by positivity)]
    congr 1
    ring
  · exact (((hθ.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply
      continuous_const).intervalIntegrable _ _

end QuaternionBundle.IsHalfTurn

/-- The integral of the one-form of a pair along the loop through the middle of a disc. -/
def discPeriod (q : ℝ × ℝ × ℝ → RegularPart I X) (U : ℝ × ℝ × ℝ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (u : SmoothSection F.imaginaryPairs) (c : ℝ) : ℍ[ℝ] :=
  ∫ t in 0..2 * Real.pi, T.onRegular.pullForm q U ((fun x => (u x).1.snd) ∘ val) (t, c, 0) (1, 0)

variable (hK : IsRow K r R)
include hK

/-- The middle of a disc. -/
private theorem mem_discs {c : ℝ} (hc : c ∈ K) : (c, 0) ∈ discs K r :=
  mem_iUnion₂.2 ⟨c, hc, by simpa [disc] using pow_pos hK.pos 2⟩

variable [I.Boundaryless] [CompactSpace X] (h : F.IsSplit (discs K r) q U)
include h

/-- One-forms are continuous along the loops through the discs. -/
private theorem continuous_pullForm (hb : F.IsConnection b) {c : ℝ} (hc : c ∈ K) :
    Continuous fun t => T.onRegular.pullForm q U (b ∘ val) (t, c, 0) (1, 0) :=
  ((h.isConnection (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff) hb).isImaginaryPath
    (isOpen_discs K r) (mem_discs hK hc)).continuous

/-- The periods repeat up to `j` after a turn of the second angle. -/
private theorem discPeriod_add (u : SmoothSection F.imaginaryPairs) {c : ℝ} (hc : c ∈ K) :
    discPeriod q U u (c + 2 * Real.pi) = star unitJ * discPeriod q U u c * unitJ := by
  have hD := isOpen_discs K r
  have ha := h.isConnection hD (fun y z => hK.add_mem_discs_iff) (isConnection_snd u)
  refine Eq.trans ?_ ((ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (star unitJ)
    unitJ).intervalIntegral_comp_comm ((continuous_pullForm hK h (isConnection_snd u)
      hc).intervalIntegrable _ _))
  exact intervalIntegral.integral_congr fun t _ => (ha.isTwisted (1, 0)).turn
    (.inr fun h => (hD.frontier_eq ▸ h).2 (mem_discs hK hc))

/-- The covariant derivatives of sections have no periods. -/
private theorem integral_covForm {f : X → ℍ[ℝ]} (hf : F.IsSmooth f) (hf0 : ∀ x, (f x).re = 0)
    {c : ℝ} (hc : c ∈ K) :
    ∫ t in 0..2 * Real.pi, T.onRegular.pullForm q U (F.covForm 0 f ∘ val) (t, c, 0) (1, 0) = 0 := by
  have hD := isOpen_discs K r
  have hcD := mem_discs hK hc
  have hg := h.isTwisted hD (fun _ _ => hK.add_mem_discs_iff) (F.isBelow_onRegular.isSmooth_comp hf)
  have h1 (t : ℝ) : HasDerivAt (fun t => U (t, c, 0) (f (val (q (t, c, 0)))))
      (T.onRegular.pullForm q U (F.covForm 0 f ∘ val) (t, c, 0) (1, 0)) t := by
    have hw : (t, c, 0) ∈ wide (discs K r) := .inr fun h => (hD.frontier_eq ▸ h).2 hcD
    refine (((hg.contDiffOn.contDiffAt (h.isOpen.mem_nhds hw)).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (c, (0 : ℝ))))).congr_deriv ?_
    have h1 : F.onRegular.covForm 0 (f ∘ val) = F.covForm 0 f ∘ val := funext fun x =>
      PiLp.ext fun i => congrArg (· + ⁅(0 : ℍ[ℝ]), f (val x)⁆)
        (F.isBelow_onRegular.deriv_comp (hf.isSmoothAt _).isDiffAt i)
    have h2 := h.pullForm_covForm hw (u := f ∘ val) 0 (1, 0)
    rw [h1, T.onRegular.pullForm_zero,
      (h.isSmoothAt hw hg.contDiffOn (.of_forall fun _ => rfl)).2, Pi.zero_apply, zero_apply,
      Ring.lie_def, zero_mul, mul_zero, sub_zero, add_zero] at h2
    exact h2.symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h1 t) ((continuous_pullForm hK h
    (QuaternionBundle.isConnection_zero.covForm hf hf0) hc).intervalIntegrable _ _), sub_eq_zero]
  have h2 := hg.add_of_mem (t := 0) hcD
  rwa [zero_add] at h2

variable [MeasurableSpace E] [BorelSpace E]

/-- The periods are linear. -/
private theorem discPeriod_add_smul (u v : SmoothSection F.imaginaryPairs) {c : ℝ} (hc : c ∈ K)
    (s : ℝ) : discPeriod q U (u + s • v) c = discPeriod q U u c + s • discPeriod q U v c := by
  have h1 (u : SmoothSection F.imaginaryPairs) :=
    (continuous_pullForm hK h (isConnection_snd u) hc).intervalIntegrable (μ := volume)
      0 (2 * Real.pi)
  refine Eq.trans ?_ ((intervalIntegral.integral_add (h1 u) ((h1 v).smul s)).trans
    (congrArg (_ + ·) (intervalIntegral.integral_smul s _)))
  exact intervalIntegral.integral_congr fun t _ => DFunLike.congr_fun (pullForm_add_smul (T := T)
    (A := fun x => (u x).1.snd) (a := fun x => (v x).1.snd) s (t, c, 0)) (1, 0)

variable [T2Space X] [MeasurableSpace X] [BorelSpace X] {ψ : ℝ × ℝ → ℝ}
  (ht : InstantonKnot.IsThin T.cover (regular : Set (Cover I X))ᶜ) (hψD : tsupport ψ ⊆ discs K r)
  (hψ0 : ∀ c ∈ K, ∫ x in disc c r, ψ x ∈ Ioo 0 Real.pi) (hL : L ⊆ K)
  (hL' : ∀ c, c + 2 * Real.pi ∈ L ↔ c ∈ L) {S : SliceTerm F}
  (hS : S.IsDiscTerm q U ((discs (K \ L) r).indicator ψ))
include hψD hS

namespace QuaternionBundle.IsSplit

/-- **Pairs in the kernel with given periods** in the discs without weight. -/
theorem exists_discPeriod_eq (hχ : IsTurnWeight (discs K r) e χ)
    (hχ0 : EqOn χ 0 (discs (K \ L) r)) (hV : F.IsHalfTurn q U e χ V b) :
    ∃ u : SmoothSection F.imaginaryPairs, S.hessian isConnection_zero u = 0 ∧
      ∀ c ∈ K, discPeriod q U u c = (Real.pi * χ (c, 0)) • e := by
  have hD := isOpen_discs K r
  have hD' (y z : ℝ) := hK.add_mem_discs_iff (y := y) (z := z)
  have hψD' : tsupport ((discs (K \ L) r).indicator ψ) ⊆ discs K r :=
    (closure_mono (support_indicator.trans_subset inter_subset_right)).trans hψD
  have hA := h.isCritical_zero hD hD' hS
  have hb := hV.isConnection
  have h0 : T.onRegular.pullForm q U ((0 : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∘ val) = 0 :=
    T.onRegular.pullForm_zero q U
  -- the form of the half turn keeps the connection critical
  have h1 : (fun x => (S.hessian hA.1 (formPair hb) x).1.snd) = 0 := by
    refine h.eq_of_pullArea_eq hD hD' (isConnection_snd _) isConnection_zero fun p hp => ?_
    have h1 := h.pullArea_deriv hK hS hψD' hA.1 hb hp.1 p.2
    simp only [h0, angleTransport_zero, star_one, one_mul, mul_one] at h1
    have h2 (u v : ℝ × ℝ × ℝ) := h.pullArea_hessian (S := S) hA.1 hb (.inl hp) u v
    simp only [h0, hV.curvatureDeriv_pullForm hχ hp, zero_add] at h2
    have h3 (v w : ℝ × ℝ × ℝ) : T.onRegular.pullArea q U ((0 : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∘
        val) p v w = 0 := by
      simp [InstantonKnot.MetricFrame.pullArea]
    refine ⟨fun v => (h2 _ _).trans ((h1.1 v).trans (h3 _ _).symm),
      (h2 _ _).trans ((h1.2 fun _ => rfl).trans (Eq.trans ?_ (h3 _ _).symm))⟩
    rw [hV.integral_pullForm hχ.contDiff]
    by_cases hx : p.2 ∈ discs (K \ L) r
    · rw [hχ0 hx, Pi.zero_apply, mul_zero, zero_smul, smul_zero]
    · rw [indicator_of_notMem hx, zero_smul]
  obtain ⟨f, hf, hf0, u, hu, huf⟩ := hA.exists_hessian_eq_zero hb fun x i =>
    (S.hessian_formPair_snd hA.1 hb x i).symm.trans
      (congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i) (congrFun h1 x))
  refine ⟨u, hu, fun c hc => ?_⟩
  have h2 : (fun x => (u x).1.snd) = b + F.covForm 0 f := funext huf
  refine (intervalIntegral.integral_congr fun t _ => ?_).trans ((intervalIntegral.integral_add
    ((continuous_pullForm hK h hb hc).intervalIntegrable _ _)
    ((continuous_pullForm hK h (hA.1.covForm hf hf0) hc).intervalIntegrable _ _)).trans
      ((congrArg₂ (· + ·) (hV.integral_pullForm hχ.contDiff _)
        (integral_covForm hK h hf hf0 hc)).trans (add_zero _)))
  have h3 := pullForm_add_smul (T := T) (A := b) (a := F.covForm 0 f) (q := q) (U := U) 1 (t, c, 0)
  rw [one_smul, ← h2] at h3
  exact (DFunLike.congr_fun h3 (1, 0)).trans
    (congrArg (T.onRegular.pullForm q U (b ∘ val) (t, c, 0) (1, 0) + ·) (one_smul ℝ _))

variable [CompactSpace (Cover I X)]
include ht hψ0 hL hL'

/-- **Pairs in the kernel are determined by their periods** in the discs without weight.  These have
no part in the direction of `i`. -/
theorem eq_zero_of_discPeriod_eq_zero {u : SmoothSection F.imaginaryPairs}
    (hu : S.hessian isConnection_zero u = 0) :
    (∀ c ∈ L, (discPeriod q U u c).re = 0 ∧ (discPeriod q U u c).imI = 0) ∧
      ((∀ c ∈ L ∩ Ico 0 (2 * Real.pi), discPeriod q U u c = 0) → u = 0) := by
  have hψD' : tsupport ((discs (K \ L) r).indicator ψ) ⊆ discs K r :=
    (closure_mono (support_indicator.trans_subset inter_subset_right)).trans hψD
  have hA := h.isCritical_zero (isOpen_discs K r) (fun _ _ => hK.add_mem_discs_iff) hS
  have hw : IsFlatFrame (discs K r) (T.onRegular.pullForm q U
      ((0 : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) ∘ val)) fun _ => 1 :=
    T.onRegular.pullForm_zero q U ▸ isFlatFrame_one _
  have h1 := h.eq_zero_of_hessian_eq_zero hK ht hS hψD' hA hw (fun c _ => ⟨1, fun x _ => by
    simp [holonomy]⟩) hu
  have h2 (c : ℝ) : ∫ t in 0..2 * Real.pi, inFrame (fun _ => 1)
      (T.onRegular.pullForm q U ((fun x => (u x).1.snd) ∘ val)) (t, c, 0) (1, 0) =
        discPeriod q U u c :=
    intervalIntegral.integral_congr fun t _ => by simp [inFrame_apply]
  refine ⟨fun c hc => ?_, fun h0 => h1.2 fun c hc hc' =>
    ⟨(c, 0), by simpa [disc] using pow_pos hK.pos 2, (h2 c).trans ?_⟩⟩
  · simpa only [h2] using h1.1 (c, 0) (mem_discs hK (hL hc))
  have h3 (c : ℝ) (hc : c ∈ L) :
      discPeriod q U u (c + 2 * Real.pi) = 0 ↔ discPeriod q U u c = 0 := by
    rw [discPeriod_add hK h u (hL hc), ← conjEquiv_apply star_unitJ_mul unitJ_mul_star]
    exact (conjEquiv star_unitJ_mul unitJ_mul_star).map_eq_zero_iff
  have h4 : Function.Periodic (fun c => c ∈ L → discPeriod q U u c = 0) (2 * Real.pi) := fun c =>
    propext ((imp_congr_left (hL' c)).trans (imp_congr_right (h3 c)))
  have hcL : c ∈ L := by
    by_contra hcL
    have h5 : EqOn ((discs (K \ L) r).indicator ψ) ψ (disc c r) := fun x hx =>
      indicator_of_mem (mem_iUnion₂.2 ⟨c, ⟨hc, hcL⟩, hx⟩) ψ
    rw [setIntegral_congr_fun (isOpen_disc c r).measurableSet h5] at hc'
    exact (hψ0 c hc).1.ne' hc'
  obtain ⟨c', h5, h6⟩ := h4.exists_mem_Ico₀ Real.two_pi_pos c
  exact h6.mpr (fun hc => h0 c' ⟨hc, h5⟩) hcL

/-- **The kernel has two dimensions for each disc without weight.** -/
theorem finrank_ker_hessian :
    Module.finrank ℝ (LinearMap.ker (S.hessian isConnection_zero)) =
      2 * (L ∩ Ico 0 (2 * Real.pi)).ncard := by
  set ι := ↥(L ∩ Ico 0 (2 * Real.pi))
  have hι : Finite ι := (hK.finite_inter_Ico 0 (2 * Real.pi)).subset (inter_subset_inter_left _ hL)
  have hlin (u v : SmoothSection F.imaginaryPairs) (c : ι) :=
    discPeriod_add_smul hK h u v (hL c.2.1)
  have hadd (u v : SmoothSection F.imaginaryPairs) (c : ι) :
      discPeriod q U (u + v) c = discPeriod q U u c + discPeriod q U v c := by
    simpa using hlin u v c 1
  have hsmul (s : ℝ) (u : SmoothSection F.imaginaryPairs) (c : ι) :
      discPeriod q U (s • u) c = s • discPeriod q U u c := by
    have h0 := hlin 0 0 c 1
    have h1 := hlin 0 u c s
    simp only [smul_zero, zero_add, one_smul, left_eq_add] at h0 h1
    rw [h1, h0, zero_add]
  let Φ : LinearMap.ker (S.hessian isConnection_zero) →ₗ[ℝ] ι ⊕ ι → ℝ :=
    { toFun := fun u => Sum.elim (fun c => (discPeriod q U u.1 c).imJ)
        fun c => (discPeriod q U u.1 c).imK
      map_add' := fun u v => by
        ext (c | c) <;> simp [hadd]
      map_smul' := fun s u => by
        ext (c | c) <;> simp [hsmul] }
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun u hu => by
    have h1 := h.eq_zero_of_discPeriod_eq_zero hK ht hψD hψ0 hL hL' hS u.2
    refine Subtype.ext (h1.2 fun c hc => ?_)
    exact QuaternionAlgebra.ext (h1.1 c hc.1).1 (h1.1 c hc.1).2 (congrFun hu (.inl ⟨c, hc⟩))
      (congrFun hu (.inr ⟨c, hc⟩))
  have hker {e : ℍ[ℝ]} (he : e = unitJ ∨ e = ⟨0, 0, 0, 1⟩) (c₀ : ι) :
      ∃ u : LinearMap.ker (S.hessian isConnection_zero),
        discPeriod q U u.1 c₀ = e ∧ ∀ c : ι, c ≠ c₀ → discPeriod q U u.1 c = 0 := by
    obtain ⟨χ, hχ, hχ1, hχ0⟩ := hK.exists_isTurnWeight_eq_zero hL hL' c₀.2 he
    obtain ⟨V, b, hV⟩ := h.exists_isHalfTurn hK ht hχ
    obtain ⟨u, hu, huc⟩ := h.exists_discPeriod_eq hK hψD hS hχ hχ0.1 hV
    refine ⟨⟨Real.pi⁻¹ • u, by rw [LinearMap.mem_ker, map_smul, hu, smul_zero]⟩, ?_, fun c hc => ?_⟩
    · rw [hsmul, huc c₀ (hL c₀.2.1), hχ1, mul_one, smul_smul, inv_mul_cancel₀ Real.pi_ne_zero,
        one_smul]
    · rw [hsmul, huc c (hL c.2.1), hχ0.2 c c.2 fun h => hc (Subtype.ext h), mul_zero, zero_smul,
        smul_zero]
  have hsurj : Function.Surjective Φ := by
    refine LinearMap.range_eq_top.1 (top_le_iff.1 ((Pi.basisFun ℝ (ι ⊕ ι)).span_eq.ge.trans
      (Submodule.span_le.2 ?_)))
    rintro _ ⟨c₀ | c₀, rfl⟩
    · obtain ⟨u, hu, hu0⟩ := hker (.inl rfl) c₀
      refine ⟨u, funext ?_⟩
      rintro (c | c) <;> obtain rfl | hc := eq_or_ne c c₀ <;> simp [Φ, *]
    · obtain ⟨u, hu, hu0⟩ := hker (.inr rfl) c₀
      refine ⟨u, funext ?_⟩
      rintro (c | c) <;> obtain rfl | hc := eq_or_ne c c₀ <;> simp [Φ, *]
  have := Fintype.ofFinite ι
  rw [(LinearEquiv.ofBijective Φ ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_sum, ← two_mul, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

end QuaternionBundle.IsSplit

end Orbifold

end FurtherProofs
