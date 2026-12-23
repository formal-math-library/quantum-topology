/-
Lists of solutions between flat connections on a neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.InsertionPlace
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.NeckFamily
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PeakFrame
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.SectionChange
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ParallelFunctions
import Canon.Lemmas.FurtherProofs.PropertyP.Held.FlatEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Held.InstantonStart
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.CommonTransports
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.HeldNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.NeckLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.RegularList
import Canon.Lemmas.FurtherProofs.PropertyP.Held.WeightedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.MovedLevel

/-!
# Lists of solutions on the product of the line with a neck

On the product of the line with the neck of genus two let the insertion be one point at which the
section of the neck vanishes.  The solutions between two flat connections whose holonomies round the
loops on the upper sheet are `σ` are counted with signs.  For a generic section the sum of the signs
is not zero, and it is the same for all small perturbations which hold both ends.

## Main definition

* `FurtherProofs.PropertyP.HasSignSum`: the sum of the signs.

## Main results

* `FurtherProofs.PropertyP.IsInstantonStart.exists_finset_hasSignSum`: generic sections.
* `FurtherProofs.PropertyP.IsFramedNeck.exists_isNeckSection_hasSignSum`: one section for finitely
  many pairs of flat connections.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed Module
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] {o o' : Manifold.Orientation (𝓡 3) N} {f f₁ : OrientedFrame o}
  {f' : OrientedFrame o'} {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {σ : ℤˣ}
  {x x' : Form N} {l l' : Fin 3 → ℤˣ} {g g' k k' : ℝ × ℂ → ℍ[ℝ]}
  {ht₁ : IsTwist f₁.toFun pairTwist}

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j j' : ℝ × N → M} {A₀ : Fin 4 → M → ℍ[ℝ]}

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] in
/-- Flat connections with the holonomies `σ` are maxima for the opposite profile. -/
private theorem isFlatFamily_neg (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (ht₁ : IsTwist f₁.toFun pairTwist) {κ : Fin 2 → ℝ → ℝ → ℝ} (hκ : IsLoopProfile κ) {b : ℝ}
    (hκσ : ∀ k t r, σ • κ k t r ∈ Icc (-b) 0) (hx : IsConnection (𝓡 3) pairTwist x)
    (hxl : IsNeckFrame f₁.isFrame pairTwist d d' up low x l g g') (hl : l 0 = σ ∧ l 1 = σ) :
    IsFlatFamily (hN.layer f.isFrame (hκ.const_mul fun _ => -1)) (-(((-σ : ℤˣ) : ℤ) : ℝ))
      (matForm (f₁.transition f) x) b :=
  ((hxl.matForm f).isNeckPeak hN (hx.matForm (contMDiff_transition f₁ f)
    (ht₁.transition_smul hN.isTwist)) (hl.1.trans (neg_neg σ).symm)
      (hl.2.trans (neg_neg σ).symm)).isFlatFamily hN _
    (neg_nonpos.1 ((hκσ 0 0 0).1.trans (hκσ 0 0 0).2)) fun k t r => by
      have h1 := hκσ k t r
      simpa [Units.smul_def] using h1

/-- The terms of the neck hold both ends of a connection whose limits have the holonomies `σ`. -/
private theorem exists_isHeldEnd (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (hf' : f'.toFun = fun i y => -f₁.toFun i y) (hj' : ∀ t y, j' (t, y) = j (-t, y))
    (hx : IsConnection (𝓡 3) pairTwist x) (hx' : IsConnection (𝓡 3) pairTwist x')
    (hxl : IsNeckFrame f₁.isFrame pairTwist d d' up low x l g g') (hl : l 0 = σ ∧ l 1 = σ)
    (hxl' : IsNeckFrame f₁.isFrame pairTwist d d' up low x' l' k k') (hl' : l' 0 = σ ∧ l' 1 = σ)
    (hxA : ∀ᶠ t in atTop, IsConstantAt R j A₀ x t) (hxA' : ∀ᶠ t in atBot, IsConstantAt R j A₀ x' t)
    {κ : Fin 2 → ℝ → ℝ → ℝ} (hκ : IsLoopProfile κ) (hκ' : IsSmallProfile κ) {b : ℝ}
    (hκσ : ∀ k t r, σ • κ k t r ∈ Icc (-b) 0) {P : Perturbation (I := I) e pairTwist}
    (hP : P.IsHeldTerm ((hN.term f.isFrame (hκ.const_mul fun _ => -1)).moved hN.isTwist ht₁) τ R j
      (fun t => startCut (t - 4)) 4) :
    ∃ (S : SliceTerm f₁.isFrame pairTwist) (S' : SliceTerm f'.isFrame pairTwist),
      P.IsHeldTerm S τ R j (fun t => startCut (t - 4)) 4 ∧
      P.IsHeldTerm S' (fun x => -τ x) (fun y => -R y) j' (fun t => startCut (t - 4)) 4 ∧
      IsHeldEnd P R j S (fun t => startCut (t - 4)) A₀ x 4 ∧
      IsHeldEnd P (fun y => -R y) j' S' (fun t => startCut (t - 4)) A₀ (-x') 4 ∧
      S.IsRegular x ∧ S'.IsRegular (-x') := by
  have hκ₁ : IsSmallProfile fun k t r => -1 * κ k t r :=
    hκ'.const_mul (c := fun _ => -1) fun _ => by simp
  obtain ⟨h1, h2⟩ := hN.isHeldEnd hP zero_le_four hκ₁ hx (isFlatFamily_neg hN ht₁ hκ hκσ hx hxl hl)
  obtain ⟨S', hP', h3⟩ := hN.exists_isHeldEnd_neg hP zero_le_four hκ₁ hf' hj'
  obtain ⟨h4, h5⟩ := h3 x' _ _ hx' (isFlatFamily_neg hN ht₁ hκ hκσ hx' hxl' hl')
  exact ⟨_, S', hP, hP', h2 _ hxA, h5 _ hxA', h1, h4⟩

end Ends

/-- Exponential functions with a smaller rate. -/
private theorem exists_le_mul_exp {α : Type*} {F t : α → ℝ} {m n : ℝ} (hmn : m ≤ n)
    (h : ∃ K : ℝ, ∀ z, F z ≤ K * Real.exp (-(n * |t z|))) :
    ∃ K : ℝ, ∀ z, F z ≤ K * Real.exp (-(m * |t z|)) := by
  obtain ⟨K, hK⟩ := h
  refine ⟨|K|, fun z => (hK z).trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_)
    (Real.exp_pos _).le (abs_nonneg K))⟩
  exact neg_le_neg (mul_le_mul_of_nonneg_right hmn (abs_nonneg _))

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] in
/-- Sums of transports are bounded. -/
private theorem exists_norm_transportSum_le {ν : Type*} [Fintype ν] {y₀ : N}
    {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) y₀} {w : ν → N → ℝ} (hw : IsTransportWeight γ w)
    (ht : IsTwist f.toFun pairTwist) : ∃ C, 0 ≤ C ∧ ∀ A, IsConnection (𝓡 3) pairTwist A →
      ∀ y, ‖transportSum pairTwist γ w A y‖ ≤ C := by
  have h1 : Continuous fun y => ∑ k, |w k y| :=
    continuous_finsetSum _ fun k _ => (hw.contMDiff k).continuous.abs
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h1.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun A hA y => le_trans ?_ (((le_abs_self _).trans
    (hC y (mem_univ y))).trans (le_max_left _ _))⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_smul, PathSystem.norm_holonomy (ht.norm_eq_one _) (fun i => (hA i).2.1), mul_one]
  exact le_rfl

section Limit

variable {H : Type*} [TopologicalSpace H] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {ν ι : Type*} {y₀ : N} {γ : ν → PathSystem f₁.toFun (Fin 2 → ℤˣ) y₀} {w : ν → N → ℝ} {χ : ℝ → ℝ}

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N] in
/-- Insertions in a slice with combinations of weights. -/
private theorem weight_add_sum_smul (h : IsProductPart (Fin 2 → ℤˣ) f₁.toFun e univ τ R j)
    (O : Set M) (p : M → ℂ) {n : ℕ} (u : Fin n → ν → N → ℝ) (c : Fin n → ℝ) (i : ι) :
    (h.sliceInsertion ι γ w χ O p).weight i +
      ∑ k, c k • (h.sliceInsertion ι γ (u k) χ O p).weight i =
        (h.sliceInsertion ι γ (w + ∑ k, c k • u k) χ O p).weight i := by
  funext m x
  simp only [IsProductPart.sliceInsertion, liftWeight, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  by_cases hx : x ∈ j.target
  · simp only [indicator_of_mem hx, mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)
  · simp [indicator_of_notMem hx]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [MulAction (Fin 2 → ℤˣ) N]
  [MulAction (Fin 2 → ℤˣ) M] in
/-- The slices of a connection which does not depend on time. -/
private theorem IsConstantAt.sliceForm_eq {A : Fin 4 → M → ℍ[ℝ]} {x : Fin 3 → N → ℍ[ℝ]} {t : ℝ}
    (h : IsConstantAt R j A x t) : sliceForm R j A t = x :=
  funext₂ fun i y => (h y).2 i

end Limit

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction (Fin 2 → ℤˣ) M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ} {τ θ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {ϱ : M → ℂ} {v : Fin 4 → M → ℂ} {μ : ℂ → M → M} {s : M → ℍ[ℝ]}
  {χ : ℝ → ℝ} {ht : IsTwist e pairTwist} {hθ : IsExhaustion e θ}
  {hθG : ∀ (g : Fin 2 → ℤˣ) (x : M), θ (g • x) = θ x} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- For small multiples of every held term of the neck with the sign `-σ`, the solutions with the
insertions `C` near the connection `A₀` have signs whose sum is `a`. -/
def HasSignSum (he : IsLocalFrameOn I E₄ ∞ e univ)
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low) (ht₁ : IsTwist f₁.toFun pairTwist)
    (τ : M → ℝ) (R : N → Matrix (Fin 4) (Fin 4) ℝ) (j : ℝ × N → M) (σ : ℤˣ)
    (C : Insertions e (Fin 2 → ℤˣ) ι κ ℂ) (A₀ : Fin 4 → M → ℍ[ℝ]) (a : ℤ) : Prop :=
  ∀ (ρ : Fin 2 → ℝ → ℝ → ℝ) (hρ : IsLoopProfile ρ), IsSmallProfile ρ →
    (∃ b, ∀ k t r, σ • ρ k t r ∈ Icc (-b) 0) → ∀ P : Perturbation (I := I) e pairTwist,
      P.IsHeldTerm ((hN.term f.isFrame (hρ.const_mul fun _ => -1)).moved hN.isTwist ht₁) τ R j
        (fun t => startCut (t - 4)) 4 → ∀ᶠ c : ℝ in 𝓝[>] 0,
      ∃ (l : ℕ) (B : Fin l → Fin 4 → M → ℍ[ℝ]) (y : Fin l → ι → M) (ε : Fin l → ℤ),
        IsSignedList he (c • P) C A₀ B y ε ∧ ∑ k, ε k = a

omit [MeasurableSpace N] [BorelSpace N] [CompactSpace N] in
/-- The section has no zeros at the limits. -/
private theorem transportSum_ne_zero (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (ht₁ : IsTwist f₁.toFun pairTwist) {ν : Type*} [Fintype ν]
    {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))} {w : ν → N → ℝ}
    (hw : IsNeckSection f.isFrame σ up low d d' γ w) (hx : IsConnection (𝓡 3) pairTwist x)
    (hxl : IsNeckFrame f₁.isFrame pairTwist d d' up low x l g g') (hl : l 0 = σ) {y : N}
    (hy : y ∈ neckSlice (Fin 2 → ℤˣ) up low) :
    transportSum pairTwist (fun i => (γ i).inFrame f.isFrame f₁.isFrame) w x y ≠ 0 := by
  rw [transportSum_inFrame]
  refine hN.transportSum_ne_zero hw (hx.matForm (contMDiff_transition f₁ f)
    (ht₁.transition_smul hN.isTwist)) (hxl.matForm f) (.inl fun h => ?_) hy
  rw [hl] at h
  exact neg_units_ne_self σ h.symm

/-- **Generic sections** for one start: after a change of the section by null transports, among them
finitely many given ones, the signs of the solutions do not add up to zero. -/
theorem IsInstantonStart.exists_finset_hasSignSum
    (hA : IsInstantonStart he ht hθ hθG f₁.isFrame d d' up low τ R j σ A₀)
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (h : IsProductPart (Fin 2 → ℤˣ) f₁.toFun e univ τ R j) (ht₁ : IsTwist f₁.toFun pairTwist)
    (hθT : HasTranslations e θ) (hθt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) θ)
    (hμ : IsPlaneMotion (Fin 2 → ℤˣ) e v ϱ μ) (hμj : ∀ (t : ℝ) y, μ t (j (0, y)) = j (t, y))
    (hϱ : ∀ z, ϱ z = 1 → ∃ y ∈ neckSlice (Fin 2 → ℤˣ) up low, j (0, y) = z)
    (hs : IsComplexField he (Fin 2 → ℤˣ) s) (h0 : ∀ x, leftCommutator he s x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1) (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2))
    {ν : Type} [Fintype ν] {γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))}
    {w : ν → N → ℝ} (hw : IsNeckSection f.isFrame σ up low d d' γ w) :
    ∃ F : Finset ((Fin 3 → N → ℍ[ℝ]) → N → ℍ[ℝ]),
      (∀ s ∈ F, IsNullTransport f₁.isFrame pairTwist (up (0, ringPoint)) s) ∧
      ∀ {κ : Type} [Fintype κ] {γ' : κ → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint))}
        {w' : κ → N → ℝ} {n : ℕ} {u : Fin n → κ → N → ℝ}
        {t : Fin n → (Fin 3 → N → ℍ[ℝ]) → N → ℍ[ℝ]}, (F : Set _) ⊆ range t →
        (∀ k, IsNullTransport f₁.isFrame pairTwist (up (0, ringPoint)) (t k)) →
        (∀ k, IsTransportWeight γ' (u k)) →
        (∀ c : Fin n → ℝ, IsNeckSection f.isFrame σ up low d d' γ' (w' + ∑ k, c k • u k)) →
        (∀ A y, IsConnection (𝓡 3) pairTwist A →
          transportSum pairTwist (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) w' A y =
            transportSum pairTwist (fun i => (γ i).inFrame f.isFrame f₁.isFrame) w A y ∧
          ∀ k, transportSum pairTwist (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) (u k) A y =
            t k A y) →
        ∃ r > 0, ∀ᶠ c in residual (Fin n → ℝ), ‖c‖ < r → ∃ a ≠ 0,
          HasSignSum he hN ht₁ τ R j σ (h.sliceInsertion (Fin 1)
            (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) (w' + ∑ k, c k • u k) χ
              {z | |τ z| < 1 / 2} fun z => ϱ z - 1) A₀ a := by
  have := hN.preconnectedSpace
  have : ConnectedSpace N := ⟨⟨up 0⟩⟩
  obtain ⟨x', l', k, k', hx', hxl', hl0', hl1', hxA'⟩ := hA.exists_left
  obtain ⟨x, l, g, g', hx, hxl, hl0, hl1, hxA⟩ := hA.exists_right
  obtain ⟨j', h', hj'⟩ := h.exists_neg
  obtain ⟨o', f', hf'⟩ := exists_orientedFrame (isLocalFrameOn_neg_fun f₁.isFrame)
  rw [← hf'] at h'
  have ht' : IsTwist f'.toFun pairTwist := hf' ▸ ht₁.neg
  obtain ⟨T, hT, -⟩ := hxl.exists_isTrivialisation hN.toIsGenusTwoNeck ht₁ hx
  obtain ⟨T', hT', -⟩ := hxl'.exists_isTrivialisation hN.toIsGenusTwoNeck ht₁ hx'
  have hx0 := hT.curvature_eq_zero f₁.isFrame (fun i => (hx i).1) fun i => (hx i).2.1
  have hx0' := hT'.curvature_eq_zero f₁.isFrame (fun i => (hx' i).1) fun i => (hx' i).2.1
  have hflat := h.eventually_curvature_eq_zero he hA.isConnection hx hx' hxA hxA' hx0 hx0'
  have hb := h.exists_norm_le_of_isConstantAt he hA.isConnection hx hx' hxA hxA'
  have hi := integrable_energyDensity_of_eventually he hA.isConnection hflat
  have hd : (Nat.card (Fin 2 → ℤˣ) : ℝ) / 2 = 2 := by
    rw [Nat.card_eq_fintype_card]
    norm_num
  have hcG : charge he A₀ < Nat.card (Fin 2 → ℤˣ) := by
    rw [hA.charge_eq, Nat.card_eq_fintype_card]
    norm_num
  have hl := hN.toIsGenusTwoNeck.hasFlatLevels ht₁ hN.toIsNeckTwist
  have hl' := hN.toIsGenusTwoNeck.hasFlatLevels ht' hN.toIsNeckTwist
  have hc₁ := hN.toIsGenusTwoNeck.hasCommutingHarmonicForms ht₁ hN.toIsNeckTwist
  have hc' := hN.toIsGenusTwoNeck.hasCommutingHarmonicForms ht' hN.toIsNeckTwist
  rw [hd] at hl hl'
  -- a perturbation which holds the ends
  obtain ⟨κ₀, hκ₀, hκ₀', hκ₁⟩ := exists_isLoopProfile
  have hκ₂ : IsLoopProfile fun k t r => (σ : ℤ) * κ₀ k t r := hκ₀.const_mul fun _ => ((σ : ℤ) : ℝ)
  obtain ⟨P, hP, -⟩ := hN.exists_isHeldTerm hκ₂ h he ht ht₁ 4
  obtain ⟨S, S', hPS, hPS', hE, hE', hS, hS'⟩ := exists_isHeldEnd hN hf' hj' hx hx' hxl ⟨hl0, hl1⟩
    hxl' ⟨hl0', hl1'⟩ hxA hxA' hκ₂ (hκ₀'.const_mul (c := fun _ => ((σ : ℤ) : ℝ)) fun _ => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp) (b := 1) (fun k t r => by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa [Units.smul_def] using hκ₁ k t r) hP
  have hγ : ∀ g, IsTwistedTest (𝓡 3) pairTwist g → (∀ i y, covDeriv f₁.toFun x g i y = 0) →
      g = 0 := fun g hg hg0 => hS.eq_zero_of_covDeriv_eq_zero hx hg.contMDiff
    hg.re_eq_zero hg.isTwisted hg0
  have hγ' : ∀ g, IsTwistedTest (𝓡 3) pairTwist g → (∀ i y, covDeriv f'.toFun (-x') g i y = 0) →
      g = 0 := fun g hg hg0 => hS'.eq_zero_of_covDeriv_eq_zero hx'.neg hg.contMDiff
    hg.re_eq_zero hg.isTwisted hg0
  -- the insertions
  have hO : IsOpen {z | |τ z| < 1 / 2} := isOpen_lt h.contMDiff_time.continuous.abs continuous_const
  have hp : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun z => ϱ z - 1 := hμ.contMDiff_place.sub contMDiff_const
  have hϱτ : ∀ z, ϱ z = 1 → τ z = 0 := fun z hz => by
    obtain ⟨y, -, rfl⟩ := hϱ z hz
    exact h.height _ (mem_univ _)
  have hϱy : ∀ y, ϱ (j (0, y)) = 1 → y ∈ neckSlice (Fin 2 → ℤˣ) up low := fun y hy => by
    obtain ⟨y', hy', h1⟩ := hϱ _ hy
    have h2 := j.injOn (h.mem_source (p := (0, y')) (mem_univ _))
      (h.mem_source (p := (0, y)) (mem_univ _)) h1
    obtain rfl : y' = y := congrArg Prod.snd h2
    exact hy'
  have hL : IsCompact {z | z ∈ {z | |τ z| < 1 / 2} ∧ ϱ z - 1 = 0} := by
    convert hμ.isCompact_place using 3 with z
    refine ⟨fun h1 => sub_eq_zero.1 h1.2, fun h1 => ⟨?_, sub_eq_zero.2 h1⟩⟩
    rw [mem_ofPred_eq, hϱτ z h1, abs_zero]
    norm_num
  have hconst : ∀ X, IsConnection I pairTwist X → ((∀ t, IsConstantAt R j X x t) ∨
      ∀ t, IsConstantAt (fun y => -R y) j' X (-x') t) → sliceForm R j X 0 = x ∨
        sliceForm R j X 0 = x' := fun X _ hX => hX.imp (fun h1 => (h1 0).sliceForm_eq) fun h1 => by
    have h2 := ((h1 (-0)).neg (j' := j) fun t y => by rw [hj', neg_neg]).sliceForm_eq
    simpa only [neg_neg] using h2
  obtain ⟨F, hF, η, hη, hFη⟩ := hE.exists_finset_isNullTransport h h' hE' ht ht₁ ht' two_pos hl hl'
    hc₁ hc' hγ hγ' hA.isConnection hb hi hA.charge_eq.le hcG (by simp [hA.charge_eq])
    (Γ := fun i => (γ i).inFrame f.isFrame f₁.isFrame) (w := w) (χ := χ) (O := {z | |τ z| < 1 / 2})
    (p := fun z => ϱ z - 1) hw.isTransportWeight.inFrame hχ0
    (h.isAdmissible_sliceInsertion _ _ hw.isTransportWeight.inFrame hχ hχs hO subset_rfl hp
      (disjoint_empty _)) hL (fun z _ hz => hϱτ z (sub_eq_zero.1 hz)) (by norm_num)
    fun X hX hXc y _ hy => by
      have hy' := hϱy y (sub_eq_zero.1 hy)
      rcases hconst X hX hXc with h1 | h1 <;> rw [h1]
      exacts [transportSum_ne_zero hN ht₁ hw hx hxl hl0 hy',
        transportSum_ne_zero hN ht₁ hw hx' hxl' hl0' hy']
  refine ⟨F, hF, fun {κ _ γ' w' n u t} hFt ht₀ hu hsec hval => ?_⟩
  -- the rates
  obtain ⟨m₁, hm₁, hAm⟩ := exists_norm_sub_le_exp (he := he) h h' ht ht₁ ht' two_pos hl hc₁ hl' hc'
    hA.isConnection hx hx'.neg hxA hE'.eventually_isConstantAt hγ hγ'
  obtain ⟨m₂, hm₂, hFm⟩ := exists_norm_curvature_le_exp (he := he) h h' ht ht₁ ht' two_pos hl hc₁
    hl' hc' hA.isConnection hx hx'.neg hxA hE'.eventually_isConstantAt
  obtain ⟨μ₁, hμ₁, hgap⟩ := hT.exists_forall_injective ht₁ hx
  obtain ⟨μ₂, hμ₂, hgap'⟩ := (hf' ▸ hT'.neg :
    IsTrivialisation (𝓡 3) f'.toFun pairTwist (-x') univ T').exists_forall_injective ht' hx'.neg
  obtain ⟨μ₃, hμ₃, hker⟩ := hA.exists_forall_surjective
  have hm : 0 < min m₁ m₂ := lt_min hm₁ hm₂
  have hδ : 0 < min (min m₁ m₂ / 2) (min μ₁ (min μ₂ μ₃)) :=
    lt_min (half_pos hm) (lt_min hμ₁ (lt_min hμ₂ hμ₃))
  have hδm : min (min m₁ m₂ / 2) (min μ₁ (min μ₂ μ₃)) < min m₁ m₂ :=
    (min_le_left _ _).trans_lt (half_lt_self hm)
  have hδμ := min_le_right (min m₁ m₂ / 2) (min μ₁ (min μ₂ μ₃))
  generalize min (min m₁ m₂ / 2) (min μ₁ (min μ₂ μ₃)) = δ at hδ hδm hδμ
  have hAm' : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e pairTwist) A₀,
      ∃ g ∈ gaugeGroup I pairTwist, ∃ K : ℝ, ∀ x, ‖toForm (gaugeTransform e g A - A₀) x‖ ≤
        K * Real.exp (-(min m₁ m₂ * |τ x|)) := fun A hA => by
    obtain ⟨g, hg, hK⟩ := hAm A hA
    exact ⟨g, hg, exists_le_mul_exp (min_le_left _ _) hK⟩
  have hFm' : ∀ A ∈ solutionsNear he (0 : Perturbation (I := I) e pairTwist) A₀, ∃ K : ℝ,
      ∀ i k x, ‖curvature he A i k x‖ ≤ K * Real.exp (-(min m₁ m₂ * |τ x|)) := fun A hA => by
    obtain ⟨K, hK⟩ := hFm A hA
    obtain ⟨K', hK'⟩ := exists_le_mul_exp (F := fun z : Fin 4 × Fin 4 × M =>
      ‖curvature he A z.1 z.2.1 z.2.2‖) (t := fun z => τ z.2.2) (min_le_right m₁ m₂)
        ⟨K, fun z => hK _ _ _⟩
    exact ⟨K', fun i k x => hK' (i, k, x)⟩
  -- the weights
  have hΓu : ∀ k, IsTransportWeight (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) (u k) :=
    fun k => (hu k).inFrame
  have hΓw : ∀ c : Fin n → ℝ, IsTransportWeight (fun i => (γ' i).inFrame f.isFrame f₁.isFrame)
      (w' + ∑ k, c k • u k) := fun c => (hsec c).isTransportWeight.inFrame
  have hΓ₀ : IsTransportWeight (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) w' := by
    simpa using hΓw 0
  have hadm : ∀ (c : Fin n → ℝ) {Q : Perturbation (I := I) e pairTwist},
      Q.support ⊆ {x | 4 < |τ x|} → (h.sliceInsertion (Fin 1)
        (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) (w' + ∑ k, c k • u k) χ {z | |τ z| < 1 / 2}
          fun z => ϱ z - 1).IsAdmissible Q := fun c Q hQ =>
    h.isAdmissible_sliceInsertion _ _ (hΓw c) hχ hχs hO subset_rfl hp
      (disjoint_left.2 fun x hx hxQ => by
        have h1 : |τ x| < 1 / 2 := hx
        have h2 : 4 < |τ x| := hQ hxQ
        linarith)
  have hne : ∀ (c : Fin n → ℝ) X, IsConnection I pairTwist X → ((∀ t, IsConstantAt R j X x t) ∨
      ∀ t, IsConstantAt (fun y => -R y) j' X (-x') t) → ∀ y ∈ neckSlice (Fin 2 → ℤˣ) up low,
        transportSum pairTwist (fun i => (γ' i).inFrame f.isFrame f₁.isFrame)
          (w' + ∑ k, c k • u k) (sliceForm R j X 0) y ≠ 0 := fun c X hX hXc y hy => by
    rcases hconst X hX hXc with h1 | h1 <;> rw [h1]
    exacts [transportSum_ne_zero hN ht₁ (hsec c) hx hxl hl0 hy,
      transportSum_ne_zero hN ht₁ (hsec c) hx' hxl' hl0' hy]
  choose K hK0 hK using fun k => exists_norm_transportSum_le (hΓu k) ht₁
  have hr : 0 < η / (∑ k, K k + 1) := div_pos hη (by
    have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hK0 k
    linarith)
  have hmove : ∀ᶠ t : ℝ in cocompact ℝ, sliceForm R j (fun i z => A₀ i (μ t z)) 0 = x ∨
      sliceForm R j (fun i z => A₀ i (μ t z)) 0 = x' := by
    have h1 : ∀ t : ℝ, sliceForm R j (fun i z => A₀ i (μ t z)) 0 = sliceForm R j A₀ t := fun t =>
      funext₂ fun i y => by simp only [sliceForm, productForm, hμj]
    simp only [h1]
    rw [cocompact_eq_atBot_atTop, eventually_sup]
    exact ⟨hxA'.mono fun t h2 => .inr h2.sliceForm_eq, hxA.mono fun t h2 => .inl h2.sliceForm_eq⟩
  have hreg := hE.eventually_exists_isRegularList h h' hE' ht ht₁ ht' two_pos hl hl' hc₁ hc' hγ hγ'
    hA.isConnection hb hi hA.charge_eq.le hcG (by simp [hA.charge_eq]) hflat hA.nonempty
    (by norm_num) (hPS.isEndTerm zero_le_four zero_le_one fun _ _ => rfl)
    (hPS'.isEndTerm zero_le_four zero_le_one fun _ _ => rfl)
    (hPS.support_subset_union (by norm_num))
    (hE.isHolonomyGradient.injective ht₁ hx hS) (hE'.isHolonomyGradient.injective ht' hx'.neg hS')
    hθ hθT hθt hθG hδ hδm (fun s hs => hgap s ⟨hs.1, hs.2.trans (hδμ.trans (min_le_left _ _))⟩)
    (fun s hs => hgap' s ⟨hs.1, hs.2.trans (hδμ.trans ((min_le_right _ _).trans
      (min_le_left _ _)))⟩) hμ hs h0 hI hFm' hAm' (fun A hA => hker δ ⟨hδ, hδμ.trans
        ((min_le_right _ _).trans (min_le_right _ _))⟩ _ hδm A hA)
    (C := h.sliceInsertion (Fin 1) (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) w' χ
      {z | |τ z| < 1 / 2} fun z => ϱ z - 1)
    (u := fun k => (h.sliceInsertion (Fin 1) (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) (u k) χ
      {z | |τ z| < 1 / 2} fun z => ϱ z - 1).weight default)
    (fun k => h.isTransportWeight_sliceInsertion _ _ (hΓu k) hχ hχs _)
    (fun c => by
      rw [weight_add_sum_smul]
      exact hadm c hPS.support_subset)
    (fun z (hz : |τ z| < 1 / 2) => by linarith) (fun i k => h.runsIn_sliceInsertion i k) rfl
    (fun z hz => by
      show |τ z| < 1 / 2
      rw [hϱτ z hz, abs_zero]
      norm_num) ?_ ?_ (U := Metric.ball 0 (η / (∑ k, K k + 1))) Metric.isOpen_ball
    Metric.isBounded_ball ?_ ?_
  · refine ⟨_, hr, hreg.mono fun c hc hcr => ?_⟩
    obtain ⟨l, A, y, ε, hlist, hε⟩ := hc (mem_ball_zero_iff.2 hcr)
    rw [weight_add_sum_smul] at hlist
    have hno : ∀ X, IsConnection I pairTwist X → ((∀ t, IsConstantAt R j X x t) ∨
        ∀ t, IsConstantAt (fun y => -R y) j' X (-x') t) → ∀ z : Fin 1 → M,
          (∀ i, z i ∈ {z | |τ z| < 1 / 2}) → (h.sliceInsertion (Fin 1)
            (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) (w' + ∑ k, c k • u k) χ
              {z | |τ z| < 1 / 2} fun z => ϱ z - 1).value pairTwist X z ≠ 0 :=
      fun X hX hXc z _ h1 => by
      have h2 := congrFun h1 0
      obtain ⟨y, hy, hyz⟩ := hϱ (z 0) (sub_eq_zero.1 (congrArg Prod.snd h2))
      rw [h.value_sliceInsertion _ _ (hΓw c) hχ0 hX hyz.symm] at h2
      exact hne c X hX hXc y hy (congrArg Prod.fst h2)
    refine ⟨∑ k, ε k, hε, fun ρ hρ hρ' ⟨b, hρσ⟩ Q hQ => ?_⟩
    obtain ⟨S₁, S₁', hQS, hQS', hE₁, hE₁', hS₁, hS₁'⟩ := exists_isHeldEnd hN hf' hj' hx hx' hxl
      ⟨hl0, hl1⟩ hxl' ⟨hl0', hl1'⟩ hxA hxA' hρ hρ' hρσ hQ
    filter_upwards [hlist.eventually_exists_isSignedList (hδ := hδ) h hE₁ h' hE₁' ht₁ ht' two_pos hl
      hl' hc₁ hc' hγ hγ' hA.isConnection hb hi hA.charge_eq.le hcG (hadm c hQS.support_subset)
      (fun _ => hL)
      (fun _ z (hz : |τ z| < 1 / 2) => by linarith) (fun i k => h.runsIn_sliceInsertion i k) hno
      (by norm_num) (hQS.isEndTerm zero_le_four zero_le_one fun _ _ => rfl)
      (hQS'.isEndTerm zero_le_four zero_le_one fun _ _ => rfl)
      (hQS.support_subset_union (by norm_num))
      (hE₁.isHolonomyGradient.injective ht₁ hx hS₁)
      (hE₁'.isHolonomyGradient.injective ht' hx'.neg hS₁') hθT hθt hδm
      (fun s hs => hgap s ⟨hs.1, hs.2.trans (hδμ.trans (min_le_left _ _))⟩)
      (fun s hs => hgap' s ⟨hs.1, hs.2.trans (hδμ.trans ((min_le_right _ _).trans
        (min_le_left _ _)))⟩)] with r ⟨B, z, hB⟩
    exact ⟨l, B, z, ε, hB, rfl⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := hϱ z hz
    filter_upwards [hmove] with t ht
    rw [h.transportSum_sliceInsertion _ _ hΓ₀ hχ0 (hμ.isConnection_comp hA.isConnection t)]
    rcases ht with h1 | h1 <;> rw [h1]
    · rw [(hval x y hx).1]
      exact transportSum_ne_zero hN ht₁ hw hx hxl hl0 hy
    · rw [(hval x' y hx').1]
      exact transportSum_ne_zero hN ht₁ hw hx' hxl' hl0' hy
  · intro k z hz
    obtain ⟨y, -, rfl⟩ := hϱ z hz
    obtain ⟨B, -, hB⟩ := (ht₀ k).exists_norm_le
    filter_upwards [hmove] with t ht
    refine (h.transportSum_sliceInsertion _ _ (hΓu k) hχ0
      (hμ.isConnection_comp hA.isConnection t) default y).trans ?_
    rcases ht with h1 | h1 <;> rw [h1]
    · rw [(hval x y hx).2]
      exact norm_le_zero_iff.1 ((hB x 0 hx le_rfl (fun i k y => by simp [hx0]) y).trans_eq
        (mul_zero B))
    · rw [(hval x' y hx').2]
      exact norm_le_zero_iff.1 ((hB x' 0 hx' le_rfl (fun i k y => by simp [hx0']) y).trans_eq
        (mul_zero B))
  · intro c hc A hA' z hz hz0
    obtain ⟨y, -, rfl⟩ := hϱ z hz
    have hAc := hA'.1.isConnection
    have ha : IsConnection (𝓡 3) pairTwist (sliceForm R j A 0) :=
      ((h.isConnectionOver he ht ht₁ hAc).isConnectionPath contDiff_id
        fun _ => mem_univ _).isConnection 0
    have h1 : ∀ k, transportSum pairTwist ((h.sliceInsertion (Fin 1)
        (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) w' χ {z | |τ z| < 1 / 2}
          fun z => ϱ z - 1).path default) ((h.sliceInsertion (Fin 1)
        (fun i => (γ' i).inFrame f.isFrame f₁.isFrame) (u k) χ {z | |τ z| < 1 / 2}
          fun z => ϱ z - 1).weight default) A (j (0, y)) = t k (sliceForm R j A 0) y := fun k =>
      (h.transportSum_sliceInsertion _ _ (hΓu k) hχ0 hAc default y).trans ((hval _ y ha).2 k)
    rw [transportSum_add_sum_smul, h.transportSum_sliceInsertion _ _ hΓ₀ hχ0 hAc, (hval _ y ha).1]
      at hz0
    simp only [h1] at hz0 ⊢
    refine top_unique ((hFη A hA' y ?_ (sub_eq_zero.2 hz) ?_).symm.trans_le
      (Submodule.span_mono (image_subset_iff.2 fun s hs => ?_)))
    · show |τ (j (0, y))| < 1 / 2
      rw [h.height _ (mem_univ _), abs_zero]
      norm_num
    · rw [eq_neg_of_add_eq_zero_left hz0, norm_neg]
      have h2 : ‖c‖ * (∑ k, K k + 1) < η := by
        rw [← lt_div_iff₀ (by
          have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hK0 k
          linarith)]
        exact mem_ball_zero_iff.1 hc
      refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun k _ => ?_)
        ((Finset.mul_sum _ K ‖c‖).symm.trans_le (le_trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right zero_le_one) (norm_nonneg c)) h2.le)))
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm c k) ((hval _ y ha).2 k ▸ hK k _ ha y) (norm_nonneg _)
        (norm_nonneg c)
    · obtain ⟨k, rfl⟩ := hFt hs
      exact ⟨k, rfl⟩
  · intro c _ X hX hXc z hz
    obtain ⟨y, hy, rfl⟩ := hϱ z hz
    rw [weight_add_sum_smul]
    exact (h.transportSum_sliceInsertion _ _ (hΓw c) hχ0 hX default y).trans_ne
      (hne c X hX hXc y hy)

/-- **One section for finitely many starts**: the signs of the solutions near each of them do not
add up to zero. -/
theorem IsFramedNeck.exists_isNeckSection_hasSignSum {Θ : Type*} [Finite Θ]
    {A₀ : Θ → Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ a, IsInstantonStart he ht hθ hθG f₁.isFrame d d' up low τ R j σ (A₀ a))
    (hN : IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low)
    (h : IsProductPart (Fin 2 → ℤˣ) f₁.toFun e univ τ R j) (ht₁ : IsTwist f₁.toFun pairTwist)
    (hθT : HasTranslations e θ) (hθt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) θ)
    (hμ : IsPlaneMotion (Fin 2 → ℤˣ) e v ϱ μ) (hμj : ∀ (t : ℝ) y, μ t (j (0, y)) = j (t, y))
    (hϱ : ∀ z, ϱ z = 1 → ∃ y ∈ neckSlice (Fin 2 → ℤˣ) up low, j (0, y) = z)
    (hs : IsComplexField he (Fin 2 → ℤˣ) s) (h0 : ∀ x, leftCommutator he s x = 0)
    (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1) (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2)) :
    ∃ (ν : Type) (_ : Fintype ν) (γ : ν → PathSystem f.toFun (Fin 2 → ℤˣ) (up (0, ringPoint)))
      (w : ν → N → ℝ), IsNeckSection f.isFrame σ up low d d' γ w ∧ ∀ a, ∃ k ≠ 0,
        HasSignSum he hN ht₁ τ R j σ (h.sliceInsertion (Fin 1)
          (fun i => (γ i).inFrame f.isFrame f₁.isFrame) w χ {z | |τ z| < 1 / 2} fun z => ϱ z - 1)
            (A₀ a) k := by
  classical
  cases nonempty_fintype Θ
  obtain ⟨ν, _, γ, w, hw⟩ := hN.exists_isNeckSection f.isFrame σ
  choose F hF hFA using fun a => (hA a).exists_finset_hasSignSum hN h ht₁ hθT hθt hμ hμj hϱ hs h0 hI
    hχ hχ0 hχs hw
  set T := Finset.univ.biUnion F
  have hT : ∀ k, IsNullTransport f₁.isFrame pairTwist (up (0, ringPoint)) (T.equivFin.symm k).1 :=
    fun k => by
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 (T.equivFin.symm k).2
    exact hF a _ ha
  obtain ⟨κ, _, γ', w', u, hu, hsec, hval⟩ := hw.exists_add_sum_smul hN.isTwist ht₁ hT
  choose r hr hc using fun a => hFA a (t := fun k => (T.equivFin.symm k).1) (fun s hs =>
    ⟨T.equivFin ⟨s, Finset.mem_biUnion.2 ⟨a, Finset.mem_univ a, hs⟩⟩, by simp⟩) hT hu hsec hval
  obtain ⟨ε, hε, hεr⟩ := Pi.exists_forall_pos_add_lt hr
  obtain ⟨c, hcε, hc⟩ := (dense_of_mem_residual (eventually_all.2 hc)).exists_mem_open
    Metric.isOpen_ball ⟨0, Metric.mem_ball_self hε⟩
  exact ⟨κ, _, γ', _, hsec c, fun a => hcε a (by
    have h1 := mem_ball_zero_iff.1 hc
    have h2 := hεr a
    linarith)⟩

end FurtherProofs.PropertyP
