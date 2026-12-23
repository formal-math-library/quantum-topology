/-
The critical points on the product of a circle and a surface of genus two are regular.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Multiplier
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Rigidity
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Variation

/-!
# Regularity of the critical points

The critical points on the product of a circle and a surface of genus two are regular: the part of
a solution of the linearised equation along a parallel function gives a line of critical points,
with frames of the same signs, so it does not leave the class.

## Main results

* `FurtherProofs.PropertyP.IsFramedNeck.isRegular`.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold MeasureTheory FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Coordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {A a : ι → N → ℍ[ℝ]} {n : N → ℍ[ℝ]}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {p : P → N} {y : P}

/-- A parallel function in coordinates. -/
theorem IsParallelFunction.fderiv_comp (hn : IsParallelFunction e A n)
    (hp : MDifferentiableAt 𝓘(ℝ, P) I p y) (v : P) : fderiv ℝ (n ∘ p) y v =
      n (p y) * formPullback he p A y v - formPullback he p A y v * n (p y) := by
  have h := mfderiv_comp y (hn.contMDiff.mdifferentiable (by simp) (p y)) hp
  rw [mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h v).trans ?_
  refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) n (p y)) (eq_sum_coeff he _)).trans ?_
  rw [map_sum, formPullback_apply, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← hn.frameDeriv_eq]
  rfl

/-- The pull-back of a connection plus a multiple of the part of a form along a function. -/
theorem formPullback_add_partAlong (r : ℝ) (v : P) :
    formPullback he p (A + r • partAlong n a) y v = formPullback he p A y v +
      (r * (formPullback he p (factorAlong n a) y v).re) • n (p y) := by
  have h1 : (formPullback he p (factorAlong n a) y v).re =
      ∑ i, he.coeff i (p y) (mfderiv 𝓘(ℝ, P) I p y v) * (a i (p y) * n (p y)).re := by
    rw [formPullback_apply, ← realPart_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [factorAlong, smul_smul, map_smul, realPart_apply, Quaternion.re_one, smul_eq_mul, mul_one]
  rw [h1, Finset.mul_sum, Finset.sum_smul, formPullback_apply, formPullback_apply,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, partAlong, smul_add, smul_smul]
  rw [mul_left_comm]

end Coordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N]
  {G : Type*} [Group G] [MulAction G N] {d d' : Fin 3 → G} {up low p : ℝ × ℂ → N}
  {e : Fin 3 → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]} {κ : Fin 2 → ℝ → ℝ → ℝ}
  {he : IsLocalFrameOn I E ∞ e univ} {A B a : Fin 3 → N → ℍ[ℝ]} {n : N → ℍ[ℝ]} {ε : G → ℝ}

/-- If the holonomies round a loop of a connection plus all multiples of the part of a form along a
parallel function are signs, then they are equal. -/
theorem loopTransport_add_partAlong (hp : IsSheet I d p) (ht : IsTwist e q)
    (hA : IsConnection I q A) (ha : IsConnection I q a) (hn : IsParallelLine e A q ε n)
    {v x : ℝ × ℂ} (hx : ∀ r : ℝ, x + r • v ∈ sheet)
    (h : ∀ r : ℝ, loopTransport (formPullback he p (A + r • partAlong n a)) v x = 1 ∨
      loopTransport (formPullback he p (A + r • partAlong n a)) v x = -1) (r : ℝ) :
    loopTransport (formPullback he p (A + r • partAlong n a)) v x =
      loopTransport (formPullback he p A) v x := by
  have hα := (hp.isSheetConnection (he := he) ht hA).isConnectionOn
  have hl : ∀ s : ℝ, HasDerivAt (fun s : ℝ => x + s • v) v s := fun s =>
    (((hasDerivAt_id s).smul_const v).const_add x).congr_deriv (one_smul ℝ v)
  have hc : Continuous fun s : ℝ => x + s • v :=
    continuous_iff_continuousAt.2 fun s => (hl s).continuousAt
  have hβ : ∀ {β : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}, ContDiffOn ℝ ∞ β sheet →
      Continuous fun s : ℝ => β (x + s • v) v := fun {β} hβ =>
    (hβ.continuousOn.comp_continuous hc hx).clm_apply continuous_const
  have hb : IsImaginaryPath fun s => formPullback he p A (x + s • v) v :=
    ⟨hβ hα.contDiffOn, fun s => hα.re _ _ (hx s)⟩
  have hf := hβ (contDiffOn_formPullback (he := he) isOpen_sheet hp.contMDiffOn
    (hn.isParallelFunction.contMDiff_factorAlong fun i => (ha i).1))
  have hn' : ∀ s, HasDerivAt (fun s : ℝ => n (p (x + s • v)))
      (n (p (x + s • v)) * formPullback he p A (x + s • v) v -
        formPullback he p A (x + s • v) v * n (p (x + s • v))) s := fun s => by
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I p (x + s • v) :=
      (hp.contMDiffOn.contMDiffAt (isOpen_sheet.mem_nhds (hx s))).mdifferentiableAt (by simp)
    rw [← hn.isParallelFunction.fderiv_comp h1]
    exact (((hn.isParallelFunction.contMDiff.mdifferentiable (by simp) _).comp _
      h1).differentiableAt.hasFDerivAt).comp_hasDerivAt s (hl s)
  have key := hb.transport_add_smul_eq hn' (fun s => hn.re_eq_zero _) (realPart.continuous.comp hf)
  simp only [loopTransport, formPullback_add_partAlong] at h ⊢
  exact key h r

/-- The loops which give the signs of a critical point. -/
def signLoop : Fin 3 → ℝ × ℂ := ![(0, 1), (0, Complex.I), (0, 1)]

theorem add_signLoop_mem_sheet (i : Fin 3) (r : ℝ) : (0, sheetCenter) + r • signLoop i ∈ sheet := by
  fin_cases i
  exacts [cross_subset_sheet (Or.inl (by norm_num [signLoop, horizontal, sheetCenter])),
    cross_subset_sheet (Or.inr (by norm_num [signLoop, vertical, sheetCenter])),
    cross_subset_sheet (Or.inl (by norm_num [signLoop, horizontal, sheetCenter]))]

variable {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- The signs of a critical point are holonomies. -/
theorem IsNeckFrame.loopTransport_eq (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hq : IsNeckTwist q d d') (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g')
    (i : Fin 3) : loopTransport (formPullback he (![up, up, low] i) A) (signLoop i)
      (0, sheetCenter) = (((s i : ℤ) : ℝ) : ℍ[ℝ]) := by
  have hc := cross_subset_sheet (center_mem_cross 0)
  have hα := hN.isSheet_up.isSheetConnection (he := he) ht hA
  have hs := add_signLoop_mem_sheet i
  fin_cases i
  exacts [h.up.loopTransport_eq hα hs hq.up_one (h.up.add_one _ hc),
    h.up.loopTransport_eq hα hs hq.up_I (h.up.add_I _ hc),
    h.low.loopTransport_eq (hN.isSheet_low.isSheetConnection (he := he) ht hA) hs hq.low_one
      (h.low.add_one _ hc)]

omit [BoundarylessManifold I N] in
/-- The frames of a conjugate connection have the same signs. -/
theorem IsNeckFrame.conj (ht : IsTwist e q) (hG : ∀ k l : G, k * l = l * k)
    (h : IsNeckFrame he q d d' up low A s g g') (k : G) :
    IsNeckFrame he q d d' up low (fun i x => (q k)⁻¹ * A i x * q k) s
      (fun x => (q k)⁻¹ * g x * q k) fun x => (q k)⁻¹ * g' x * q k := by
  have hk : ‖(q k)⁻¹‖ = 1 := by rw [norm_inv, ht.norm_eq_one, inv_one]
  have h1 : ∀ (p : ℝ × ℂ → N) x v, formPullback he p (fun i x => (q k)⁻¹ * A i x * q k) x v =
      (q k)⁻¹ * formPullback he p A x v * (q k)⁻¹⁻¹ := fun p x v => by
    simp only [formPullback_apply, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      inv_inv]
  have h2 : ∀ (l : G) (σ : ℤ) (v : ℍ[ℝ]), (q k)⁻¹ * (q l * v * (σ • (q l)⁻¹)) * q k =
      q l * ((q k)⁻¹ * v * q k) * (σ • (q l)⁻¹) := fun l σ v => by
    simp only [mul_smul_comm, smul_mul_assoc, ht.conj_comm hG]
  have h3 : ∀ (l : G) (v : ℍ[ℝ]), (q k)⁻¹ * (q l * v * (q l)⁻¹) * q k =
      q l * ((q k)⁻¹ * v * q k) * (q l)⁻¹ := ht.conj_comm hG k
  have hf : ∀ {p : ℝ × ℂ → N} {f : ℝ × ℂ → ℍ[ℝ]},
      IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ)) (formPullback he p A) sheet f →
      IsFrameAlong (ContinuousLinearMap.id ℝ (ℝ × ℂ))
        (formPullback he p fun i x => (q k)⁻¹ * A i x * q k) sheet
          fun x => (q k)⁻¹ * f x * q k := fun hf =>
    (hf.const_mul isOpen_sheet hk (h1 _)).mul_const isOpen_sheet (ht.norm_eq_one k)
  exact ⟨⟨hf h.up.isFrameAlong, fun x hx => by rw [h.up.add_time x hx]; exact h3 _ _,
      fun x hx => by rw [h.up.add_one x hx]; exact h2 _ _ _,
      fun x hx => by rw [h.up.add_I x hx]; exact h2 _ _ _⟩,
    ⟨hf h.low.isFrameAlong, fun x hx => by rw [h.low.add_time x hx]; exact h3 _ _,
      fun x hx => by rw [h.low.add_one x hx]; exact h2 _ _ _,
      fun x hx => by rw [h.low.add_I x hx]; exact h3 _ _⟩,
    fun t z hz => by rw [h.ring t z hz]⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [CompactSpace N]
  [T2Space N] [Finite G] (hN : IsFramedNeck I e q d d' up low) {hκ : IsLoopProfile κ}
  (hκ' : IsSmallProfile κ) (hA : (hN.term he hκ).IsCritical A)
include hκ' hA

/-- **Solutions of the linearised equation do not change the class.** -/
theorem IsFramedNeck.isGaugeEquivalent_add_partAlong (hn : IsParallelLine e A q ε n)
    (ha : IsConnection I q a) (h₁ : ∀ i x, covExtDeriv he A a (i + 1) (i + 2) x +
      (hN.term he hκ).deriv A a i x = 0) (r : ℝ) :
    IsGaugeEquivalent e q A (A + r • partAlong n a) := by
  obtain ⟨s, g, g', h⟩ := hN.exists_isNeckFrame hκ' hA
  have hc := hN.isCritical_add_partAlong hA.1 h hn ha h₁ hκ' hA
  choose s' k k' h' using fun r => hN.exists_isNeckFrame hκ' (hc r)
  have hs : s' r = s := funext fun i => by
    have h2 := fun r => (h' r).loopTransport_eq hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist
      (hc r).1 i
    obtain ⟨d₁, hp⟩ : ∃ d₁, IsSheet I d₁ (![up, up, low] i) := by
      fin_cases i
      exacts [⟨d, hN.isSheet_up⟩, ⟨d, hN.isSheet_up⟩, ⟨d', hN.isSheet_low⟩]
    have h3 := loopTransport_add_partAlong (he := he) hp hN.isTwist hA.1 ha hn
      (add_signLoop_mem_sheet i) (fun r => by
        rw [h2 r]
        rcases Int.units_eq_one_or (s' r i) with h | h <;> simp [h]) r
    rw [h2, h.loopTransport_eq hN.toIsGenusTwoNeck hN.isTwist hN.toIsNeckTwist hA.1] at h3
    exact Units.ext (Int.cast_injective (Quaternion.coe_injective h3))
  exact h.isGaugeEquivalent hN.toIsGenusTwoNeck hN.isTwist hA.1 (hc r).1 (hs ▸ h' r)

/-- Critical points are equivalent to their conjugates. -/
theorem IsFramedNeck.isGaugeEquivalent_conj (hG : ∀ k l : G, k * l = l * k) (k : G) :
    IsGaugeEquivalent e q A fun i x => (q k)⁻¹ * A i x * q k := by
  obtain ⟨s, g, g', h⟩ := hN.exists_isNeckFrame hκ' hA
  have hk := hN.isTwist.ne_zero k
  refine h.isGaugeEquivalent hN.toIsGenusTwoNeck hN.isTwist hA.1 (fun i => ⟨?_, fun x => ?_, ?_⟩)
    (h.conj hN.isTwist hG k)
  · exact contDiff_mul.comp_contMDiff ((contDiff_mul.comp_contMDiff
      (contMDiff_const.prodMk_space (hA.1 i).1)).prodMk_space contMDiff_const)
  · rw [re_mul_comm, ← mul_assoc, mul_inv_cancel₀ hk, one_mul, (hA.1 i).2.1]
  · exact IsTwisted.conj hN.isTwist hG (hA.1 i).2.2 k

end FurtherProofs.PropertyP

namespace FurtherProofs.PropertyP

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N]
  [ConnectedSpace N] {o : Manifold.Orientation (𝓡 3) N} {e : InstantonFloer.Closed.OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] [Finite G] {q : G → ℍ[ℝ]} {d d' : Fin 3 → G}
  {up low : ℝ × ℂ → N} {κ : Fin 2 → ℝ → ℝ → ℝ} {hκ : IsLoopProfile κ} {A : Fin 3 → N → ℍ[ℝ]}

/-- **The critical points are regular.** -/
theorem IsFramedNeck.isRegular (hN : IsFramedNeck (𝓡 3) e.toFun q d d' up low)
    (hG : ∀ k l : G, k * l = l * k) (hκ' : IsSmallProfile κ)
    (hA : (hN.term e.isFrame hκ).IsCritical A) : (hN.term e.isFrame hκ).IsRegular A := by
  intro f a hf hre hft ha hdiv heq
  have hflat := hN.curvature_eq_zero hκ' hA
  have h₁ := hN.isGaugeEquivalent_conj hκ' hA hG
  have hd := SliceTerm.covDeriv_eq_zero hN.isTwist hA.1 (fun x i => hflat _ _ x) (fun i x => by
    have := hA.2 i x
    rwa [hflat, zero_add] at this) hf hre hft ha heq
  refine ⟨IsParallelFunction.eq_zero e.isFrame hN.isTwist hG hN.anticommute h₁ ⟨hf, hd⟩ hre hft,
    eq_zero_of_isGaugeEquivalent e.isFrame hN.isTwist hA.1 hG hN.anticommute h₁ ha hdiv
      fun ε n hn _ => hN.isGaugeEquivalent_add_partAlong hκ' hA hn ha fun i x => ?_⟩
  rw [heq, hd]

end FurtherProofs.PropertyP
