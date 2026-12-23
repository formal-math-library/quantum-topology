/-
Signed numbers of solutions of the equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.Linearization

/-!
# Numbers of solutions

A solution of the perturbed equation of anti-self-duality is regular if the linearised equation with
gauge fixing is an isomorphism on twisted forms.  Its sign is that of the linearised equation, which
is complex linear up to a compact operator.  The number of solutions near a connection `A₀` is the
sum of the signs of the classes of gauge equivalence.

## Main definitions

* `FurtherProofs.PropertyP.IsLinearization he P A T`: the operator `T` is the linearised equation.
* `FurtherProofs.PropertyP.IsRegularSolution he P A`: the linearised equation is an isomorphism.
* `FurtherProofs.PropertyP.solutionSign P A ht hs`: the sign of a regular solution.
* `FurtherProofs.PropertyP.solutionCount P A₀ ht hs`: the number of solutions near `A₀`.

## Main results

* `FurtherProofs.PropertyP.solutionSign_eq`: the sign in terms of the derivative of the equation.
* `FurtherProofs.PropertyP.solutionSign_eq_of_isGaugeEquivalent`: gauge invariance.
* `FurtherProofs.PropertyP.solutionCount_eq_sum`: the number as a sum over representatives.
* `FurtherProofs.PropertyP.solutionCount_eq_of_inClass`: it depends on the class of `A₀`.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {A B A₀ : Fin 4 → M → ℍ[ℝ]}
  {s : M → ℍ[ℝ]}

section Near

/-- Connections near a bounded one are bounded. -/
theorem IsNear.exists_norm_le_of_bounded (h : IsNear e A A₀) (h₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C) :
    ∃ C, ∀ i x, ‖A i x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h₀
  obtain ⟨D, hD⟩ := h.exists_norm_le
  refine ⟨D + C, fun i x => ?_⟩
  have h1 := norm_add_le (A i x - A₀ i x) (A₀ i x)
  rw [sub_add_cancel] at h1
  exact h1.trans (add_le_add ((PiLp.norm_apply_le (toForm (A - A₀) x) i).trans (hD x)) (hC i x))

variable (he P A₀) in
/-- The solutions near `A₀`. -/
def solutionsNear : Set (Fin 4 → M → ℍ[ℝ]) := {A | IsSolution he P A ∧ IsNear e A A₀}

variable (he P A₀) in
/-- Gauge equivalence of solutions near `A₀`. -/
def solutionSetoid : Setoid (solutionsNear he P A₀) where
  r A B := IsGaugeEquivalent e q A.1 B.1
  iseqv := ⟨fun _ => .refl _, .symm, .trans⟩

end Near

variable [BoundarylessManifold I M]

variable (he P A) in
/-- The operator `T` is the linearised equation at the connection `A`. -/
def IsLinearization (T : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
    TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)) : Prop :=
  ∀ J w, IsSmoothJet J w → (T J).1 =ᵐ[frameVolume e] fun x =>
    ∑ k, deformationSymbol k (frameDeriv e k w x) + deformationPotential he A x (w x) +
      selfDualForm (P.deriv A (components w)) x

variable (he P A) in
/-- The linearised equation at `A` is an isomorphism. -/
def IsRegularSolution : Prop := ∃ T, IsLinearization he P A T ∧ T.IsInvertible

/-- The linearised equation is determined by the connection. -/
theorem IsLinearization.eq (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))
    {T T' : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (h : IsLinearization he P A T) (h' : IsLinearization he P A T') : T = T' := by
  refine DFunLike.coe_injective (hd.equalizer T.continuous T'.continuous (funext fun w => ?_))
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [h _ _ (isSmoothJet_smoothJet w), h' _ _ (isSmoothJet_smoothJet w)] with x h1 h2
  exact h1.trans h2.symm

variable [T2Space M] (ht : IsTwist e q) (hs : IsComplexField he G s)

open scoped Classical in
variable (P A) in
/-- **The sign of a regular solution**: the sign of the linearised equation, for the complex
structure `s`. -/
def solutionSign : ℤ :=
  if h : IsRegularSolution he P A then complexSign (leftJets ht hs) (leftLp q hs) h.choose else 0

variable (P A₀) in
/-- **The number of solutions near `A₀`**: the sum of the signs of the classes of gauge
equivalence. -/
def solutionCount : ℤ :=
  ∑ᶠ c : Quotient (solutionSetoid he P A₀), solutionSign P c.out.1 ht hs

section Sign

variable {C : ℝ≥0} [SigmaCompactSpace M] [Fintype G] (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- The derivative of the equation is the linearised equation. -/
theorem isLinearization_sliceDeriv :
    IsLinearization he P A (sliceDeriv P ht hA hm hC hd 0) := fun J w h => by
  have h1 : sliceDeriv P ht hA hm hC hd 0 J =
      deformationOperator ht hA hm J + perturbationDeriv P hA hC ht hd 0 J := by
    simp [sliceDeriv]
  have h2 : A + components (0 : M → FormSpace) = A := add_zero A
  rw [h1]
  filter_upwards [Lp.coeFn_add (deformationOperator ht hA hm J).1
    (perturbationDeriv P hA hC ht hd 0 J).1, coeFn_deformationOperator ht hA hm J,
    coeFn_perturbationDeriv (P := P) hA hC ht hd (.zero _ _ he) h, h.ae_eq] with x h3 h4 h5 h6
  refine h3.trans ?_
  rw [Pi.add_apply, h4, h5, h6, variationDeriv, h2]

theorem isRegularSolution_iff :
    IsRegularSolution he P A ↔ (sliceDeriv P ht hA hm hC hd 0).IsInvertible :=
  ⟨fun ⟨_, h, h'⟩ => h.eq hd (isLinearization_sliceDeriv ht hA hm hC hd) ▸ h',
    fun h => ⟨_, isLinearization_sliceDeriv ht hA hm hC hd, h⟩⟩

/-- **The sign in terms of the derivative of the equation.** -/
theorem solutionSign_eq (h : IsRegularSolution he P A) : solutionSign P A ht hs =
    complexSign (leftJets ht hs) (leftLp q hs) (sliceDeriv P ht hA hm hC hd 0) := by
  rw [solutionSign, dif_pos h,
    h.choose_spec.1.eq hd (isLinearization_sliceDeriv ht hA hm hC hd)]

/-- **A gauge transformation carries the linearised equation along.** -/
theorem sliceDeriv_conjugateJets {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup I q)
    (hb : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C)
    (hA' : IsConnection I q (gaugeTransform e (fun y => (u y)⁻¹) A))
    (hm' : MemLp (deformationPotential he (gaugeTransform e (fun y => (u y)⁻¹) A)) ∞
      (frameVolume e)) :
    sliceDeriv P ht hA' hm' hC hd 0 ∘L conjugateJets he hu hb ht =
      conjugateLp hu hb ∘L sliceDeriv P ht hA hm hC hd 0 := by
  ext1 J
  have h1 := deformationOperator_conjugateJets hu hb ht hA hA' hm hm' J
  have h2 := perturbationDeriv_conjugateJets (P := P) hu hb ht hA hA' hC hd J
  simp [sliceDeriv, h1, h2]

variable (hP : P.HasCompactDomain) {N : ℝ}
  (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {τ : M → ℝ}
  (hτ : IsExhaustion e τ)

include hC hd hP hN hτ in
/-- **The sign is gauge invariant.** -/
theorem solutionSign_eq_of_isGaugeEquivalent (hA : IsConnection I q A)
    (hb : ∃ C, ∀ i x, ‖A i x‖ ≤ C) (hb' : ∃ C, ∀ i x, ‖B i x‖ ≤ C)
    (h : IsGaugeEquivalent e q A B) : solutionSign P A ht hs = solutionSign P B ht hs := by
  obtain ⟨v, hv, rfl⟩ := h
  set u : M → ℍ[ℝ] := fun x => (v x)⁻¹
  have hu : u ∈ gaugeGroup I q := inv_mem_gaugeGroup hv
  have huv : (fun x => (u x)⁻¹) = v := funext fun x => inv_inv _
  have hub : ∃ C, ∀ i x, ‖frameDeriv e i u x‖ ≤ C := by
    refine exists_norm_frameDeriv_inv_le hv ?_
    obtain ⟨C, hC⟩ := hb
    obtain ⟨D, hD⟩ := hb'
    refine ⟨D + C, fun i x => ?_⟩
    have h1 : frameDeriv e i v x = v x * gaugeTransform e v A i x - A i x * v x := by
      rw [gaugeTransform, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hv x), one_mul, one_mul, add_sub_cancel_left]
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hv.2.1, one_mul, mul_one]
    exact add_le_add (hD i x) (hC i x)
  have hB : IsConnection I q (gaugeTransform e v A) := hA.gaugeTransform ht he hv
  have hm : MemLp (deformationPotential he A) ∞ (frameVolume e) := by
    obtain ⟨C, hC⟩ := hb
    exact memLp_top_deformationPotential (fun i => (hA i).1.continuous) hN hC
  have hm' : MemLp (deformationPotential he (gaugeTransform e v A)) ∞ (frameVolume e) := by
    obtain ⟨C, hC⟩ := hb'
    exact memLp_top_deformationPotential (fun i => (hB i).1.continuous) hN hC
  have hcomp : sliceDeriv P ht hB hm' hC hd 0 ∘L conjugateJets he hu hub ht =
      conjugateLp hu hub ∘L sliceDeriv P ht hA hm hC hd 0 := by
    have h1 := sliceDeriv_conjugateJets (P := P) ht hA hm hC hd hu hub
    rw [huv] at h1
    exact h1 hB hm'
  have h1 := isComplexIso_conjugateJets hu hub ht hs
  have h2 := isComplexIso_conjugateLp hu hub hs
  have hiff : (sliceDeriv P ht hA hm hC hd 0).IsInvertible ↔
      (sliceDeriv P ht hB hm' hC hd 0).IsInvertible := by
    obtain ⟨c, hc⟩ := h1.isInvertible
    obtain ⟨d, hd'⟩ := h2.isInvertible
    rw [← hc, ← hd'] at hcomp
    rw [← ContinuousLinearMap.isInvertible_equiv_comp (e := d), ← hcomp,
      ContinuousLinearMap.isInvertible_comp_equiv]
  by_cases hreg : IsRegularSolution he P A
  · have hreg' : IsRegularSolution he P (gaugeTransform e v A) :=
      (isRegularSolution_iff ht hB hm' hC hd).2
        (hiff.1 ((isRegularSolution_iff ht hA hm hC hd).1 hreg))
    rw [solutionSign_eq ht hs hA hm hC hd hreg, solutionSign_eq ht hs hB hm' hC hd hreg']
    have hJ := leftJets_comp_self ht hs
    have hJ' := leftLp_comp_self q hs
    have hid : ∀ {X : Type _} [NormedAddCommGroup X] [NormedSpace ℝ X] (J : X →L[ℝ] X),
        IsComplexIso J J (.id ℝ X) := fun J => ⟨⟨.refl ℝ _, rfl⟩, rfl⟩
    have h3 := complexSign_comp hJ hJ' h2 (hid (leftJets ht hs))
      ((isRegularSolution_iff ht hA hm hC hd).1 hreg)
      (isAlmostComplex_sliceDeriv hA ht hC hd hP hτ hs hm 0)
    have h4 := complexSign_comp hJ hJ' (hid (leftLp q hs)) h1
      ((isRegularSolution_iff ht hB hm' hC hd).1 hreg')
      (isAlmostComplex_sliceDeriv hB ht hC hd hP hτ hs hm' 0)
    rw [← h3, ← h4, ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hcomp]
  · have hreg' : ¬IsRegularSolution he P (gaugeTransform e v A) := fun h =>
      hreg ((isRegularSolution_iff ht hA hm hC hd).2
        (hiff.2 ((isRegularSolution_iff ht hB hm' hC hd).1 h)))
    rw [solutionSign, dif_neg hreg, solutionSign, dif_neg hreg']

variable (hA₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C)

include hC hd hP hN hτ hA₀

/-- **The number of solutions as a sum over representatives** of the classes. -/
theorem solutionCount_eq_sum {κ : Type*} {R : Finset κ} {f : κ → Fin 4 → M → ℍ[ℝ]}
    (hf : ∀ k ∈ R, f k ∈ solutionsNear he P A₀)
    (hR : ∀ A ∈ solutionsNear he P A₀, ∃! k, k ∈ R ∧ IsGaugeEquivalent e q A (f k)) :
    solutionCount P A₀ ht hs = ∑ k ∈ R, solutionSign P (f k) ht hs := by
  let φ : R → Quotient (solutionSetoid he P A₀) := fun k => ⟦⟨f k, hf k k.2⟩⟧
  have hφ : Function.Bijective φ := by
    refine ⟨fun k l hkl => ?_, fun c => ?_⟩
    · have h1 : IsGaugeEquivalent e q (f k) (f l) := Quotient.exact hkl
      exact Subtype.ext ((hR _ (hf k k.2)).unique ⟨k.2, .refl _⟩ ⟨l.2, h1⟩)
    · obtain ⟨A, rfl⟩ := c.exists_rep
      obtain ⟨k, hk, -⟩ := hR A.1 A.2
      exact ⟨⟨k, hk.1⟩, Quotient.sound hk.2.symm⟩
  have h : ∑ᶠ k : R, solutionSign P (f k) ht hs = solutionCount P A₀ ht hs :=
    finsum_eq_of_bijective φ hφ fun k => by
      have h1 : IsGaugeEquivalent e q (φ k).out.1 (f k) :=
        Quotient.mk_out (s := solutionSetoid he P A₀) _
      have h2 := (φ k).out.2
      exact (solutionSign_eq_of_isGaugeEquivalent ht hs hC hd hP hN hτ h2.1.isConnection
        (h2.2.exists_norm_le_of_bounded hA₀) ((hf k k.2).2.exists_norm_le_of_bounded hA₀) h1).symm
  rw [← h, finsum_eq_sum_of_fintype, Finset.sum_coe_sort R fun k => solutionSign P (f k) ht hs]

/-- **The number of solutions only depends on the class of the connection.** -/
theorem solutionCount_eq_of_inClass (hB : ∃ C, ∀ i x, ‖B i x‖ ≤ C) (h : InClass e q A₀ B) :
    solutionCount P B ht hs = solutionCount P A₀ ht hs := by
  obtain ⟨v, hv, h⟩ := h
  have hw := inv_mem_gaugeGroup hv
  have h0 : IsNear e (gaugeTransform e (fun x => (v x)⁻¹) A₀) B := by
    have h1 := (h.gaugeTransform hw).symm
    rwa [← gaugeTransform_mul (hv.1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hv), show (v * fun x => (v x)⁻¹) = 1 from
        funext fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hv x), gaugeTransform_one] at h1
  let φ : Quotient (solutionSetoid he P B) → Quotient (solutionSetoid he P A₀) := fun c =>
    ⟦⟨gaugeTransform e v c.out.1, c.out.2.1.gaugeTransform hv ht,
      (c.out.2.2.gaugeTransform hv).trans h⟩⟧
  have hφ : ∀ c, IsGaugeEquivalent e q c.out.1 (φ c).out.1 := fun c =>
    .trans ⟨v, hv, rfl⟩ (.symm (Quotient.mk_out (s := solutionSetoid he P A₀) _))
  refine finsum_eq_of_bijective φ ⟨fun c d hcd => ?_, fun d => ?_⟩ fun c => ?_
  · refine Quotient.out_equiv_out.1 ((hφ c).trans ?_)
    rw [hcd]
    exact (hφ d).symm
  · let D : solutionsNear he P B := ⟨gaugeTransform e (fun x => (v x)⁻¹) d.out.1,
      d.out.2.1.gaugeTransform hw ht, (d.out.2.2.gaugeTransform hw).trans h0⟩
    refine ⟨⟦D⟧, Quotient.out_equiv_out.1 ((hφ _).symm.trans ?_)⟩
    exact .trans (Quotient.mk_out (s := solutionSetoid he P B) D) (.symm ⟨_, hw, rfl⟩)
  · exact solutionSign_eq_of_isGaugeEquivalent ht hs hC hd hP hN hτ c.out.2.1.isConnection
      (c.out.2.2.exists_norm_le_of_bounded hB) ((φ c).out.2.2.exists_norm_le_of_bounded hA₀) (hφ c)

end Sign

end FurtherProofs.PropertyP
