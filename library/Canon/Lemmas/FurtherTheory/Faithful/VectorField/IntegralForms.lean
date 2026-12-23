/-
Permuted forms with integral periods.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Deck
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Periods
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PermutedForms

/-!
# Permuted forms with integral periods

A group acts on a finite set through permutations `σ γ`, and the stabiliser of an element is the
group of a covering of the surface.  The translates of a differential of the covering whose periods
have integral real parts, without their mean value, are a permuted form.  Its phases are trivial up
to a coboundary and to roots of unity that do not depend on the element of the set.

## Main results

* `FurtherTheory.Faithful.exists_permutedForms_of_integral`: the permuted form.
* `FurtherTheory.Faithful.span_hasTrivialPhases`: these forms span all permuted forms over the real
  numbers.
* `FurtherTheory.Faithful.isPartner_of_phases`: two points at which all these forms have equal
  phases are partners.
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {κ : Type*} [Fintype κ]
  {σ : Γ →* Equiv.Perm κ} {i : κ} {H : Subgroup Γ}

/-- The phases of a permuted form are trivial, up to a coboundary and to roots of unity that do not
depend on the component. -/
def HasTrivialPhases (q : permutedForms ι σ) : Prop :=
  ∃ (M : Γ →* Multiplicative ℤ) (δ : κ → ℝ), ∀ γ j, ∃ m : ℤ, formPhase q γ (σ γ j) =
    2 * π * (m - (M γ).toAdd / Fintype.card κ + (δ (σ γ j) - δ j))

/-- The phases of the form zero. -/
theorem formPhase_zero (γ : Γ) (j : κ) : formPhase (0 : permutedForms ι σ) γ j = 0 := by
  have h1 := formPhase_add_smul 1 (0 : permutedForms ι σ) 0 γ j
  rwa [smul_zero, zero_add, one_mul, left_eq_add] at h1

/-- The form zero has trivial phases. -/
theorem hasTrivialPhases_zero : HasTrivialPhases (0 : permutedForms ι σ) :=
  ⟨1, 0, fun γ j => ⟨0, by simp [formPhase_zero]⟩⟩

/-- Integral combinations of forms with trivial phases have trivial phases. -/
theorem HasTrivialPhases.smul_add {p q : permutedForms ι σ} (hp : HasTrivialPhases p)
    (hq : HasTrivialPhases q) (c : ℤ) : HasTrivialPhases ((c : ℝ) • p + q) := by
  obtain ⟨M, δ, h⟩ := hp
  obtain ⟨M', δ', h'⟩ := hq
  refine ⟨M ^ c * M', fun j => c * δ j + δ' j, fun γ j => ?_⟩
  obtain ⟨m, hm⟩ := h γ j
  obtain ⟨m', hm'⟩ := h' γ j
  refine ⟨c * m + m', ?_⟩
  rw [formPhase_add_smul, hm, hm', MonoidHom.mul_apply, toAdd_mul, MonoidHom.zpow_apply, toAdd_zpow,
    smul_eq_mul]
  push_cast
  ring

/-- **The permuted form of an integral differential.**  The translates of a differential of the
covering with integral real periods form, without their mean value, a permuted form with trivial
phases, up to a coboundary and to roots of unity. -/
theorem exists_permutedForms_of_integral (hH : ∀ γ, γ ∈ H ↔ σ γ i = i)
    (htr : ∀ j, ∃ γ, σ γ i = j) (θ : differentials (ι.comp H.subtype))
    (hθ : ∀ γ, ∃ m : ℤ, (primitive θ (moebius (ι.comp H.subtype γ) I)).re = m) :
    ∃ q : permutedForms ι σ, HasTrivialPhases q ∧
      ∀ t j, σ t j = i → ∀ x ∈ upperHalfPlaneSet, ∀ y ∈ upperHalfPlaneSet,
        (potential q y i - potential q y j) - (potential q x i - potential q x j) =
          π * I * ((primitive θ y - primitive θ x) -
            (primitive θ (moebius (ι t) y) - primitive θ (moebius (ι t) x))) := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  choose r hr using htr
  choose m hm using hθ
  -- the primitives of the translates
  set A : ℂ → κ → ℂ := fun z j => primitive θ (moebius (ι (r j)⁻¹) z) with hA
  set a : ℂ → κ → ℂ := fun z j =>
    θ.1 (moebius (ι (r j)⁻¹) z) * deriv (moebius (ι (r j)⁻¹)) z with ha
  have hAd : ∀ j, ∀ z ∈ upperHalfPlaneSet, HasDerivAt (fun z => A z j) (a z j) z := fun j z hz =>
    (hasDerivAt_primitive θ (moebius_mem _ hz)).comp z (differentiableAt_moebius _ hz).hasDerivAt
  have hmem : ∀ γ j, (r (σ γ j))⁻¹ * γ * r j ∈ H := fun γ j => by
    rw [hH, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hr,
      Equiv.Perm.inv_eq_iff_eq, hr]
  -- the periods of the translates
  set c : Γ → κ → ℂ := fun γ j =>
    primitive θ (moebius (ι.comp H.subtype ⟨_, hmem γ j⟩) I) with hc
  have hAc : ∀ γ j, ∀ z ∈ upperHalfPlaneSet, A (moebius (ι γ) z) (σ γ j) = c γ j + A z j :=
    fun γ j z hz => by
      rw [hA, hc]
      simp only
      rw [← primitive_moebius θ ⟨_, hmem γ j⟩ (moebius_mem _ hz), MonoidHom.comp_apply,
        Subgroup.subtype_apply, ← moebius_mul _ _ hz, ← moebius_mul _ _ hz, ← map_mul, ← map_mul,
        mul_inv_cancel_right]
  have haγ : ∀ γ j, ∀ z ∈ upperHalfPlaneSet,
      a (moebius (ι γ) z) (σ γ j) = automorphyFactor (ι γ) z ^ 2 * a z j := fun γ j z hz => by
    have h1 := (hAd (σ γ j) _ (moebius_mem (ι γ) hz)).comp z (hasDerivAt_moebius (ι γ) hz)
    have h2 := ((hAd j z hz).const_add (c γ j)).congr_of_eventuallyEq
      (f₁ := fun z => A (moebius (ι γ) z) (σ γ j))
      (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw => hAc γ j w hw)
    have h3 : a (moebius (ι γ) z) (σ γ j) * (automorphyFactor (ι γ) z ^ 2)⁻¹ = a z j := h1.unique h2
    rw [← h3, mul_comm, inv_mul_cancel_right₀ (pow_ne_zero 2 (automorphyFactor_ne_zero (ι γ) hz))]
  set N : ℂ := (Fintype.card κ : ℂ) with hN
  have hN0 : N ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne'
  set q : ℂ → κ → ℂ := upperHalfPlaneSet.indicator fun z j =>
    π * I * (a z j - (∑ k, a z k) / N) with hq
  have hqz : ∀ z ∈ upperHalfPlaneSet, ∀ j, q z j = π * I * (a z j - (∑ k, a z k) / N) :=
    fun z hz j => congrFun (indicator_of_mem hz _) j
  have hP : ∀ j, ∀ z ∈ upperHalfPlaneSet,
      HasDerivAt (fun z => π * I * (A z j - (∑ k, A z k) / N)) (q z j) z := fun j z hz => by
    rw [hqz z hz]
    exact ((hAd j z hz).sub ((HasDerivAt.fun_sum fun k _ => hAd k z hz).div_const N)).const_mul _
  have hqm : q ∈ permutedForms ι σ := by
    refine ⟨?_, fun z => ?_, fun γ z hz j => ?_, fun z hz => indicator_of_notMem hz _⟩
    · refine differentiableOn_pi.2 fun j => ?_
      have h1 : DifferentiableOn ℂ (fun z => π * I * (A z j - (∑ k, A z k) / N))
        upperHalfPlaneSet := fun z hz => (hP j z hz).differentiableAt.differentiableWithinAt
      exact (h1.deriv isOpen_upperHalfPlaneSet).congr fun z hz => (hP j z hz).deriv.symm
    · by_cases hz : z ∈ upperHalfPlaneSet
      · simp only [hqz z hz, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        rw [mul_div_cancel₀ _ hN0, sub_self, mul_zero]
      · simp [hq, hz]
    · rw [hqz _ (moebius_mem _ hz), hqz z hz, haγ γ j z hz, ← Equiv.sum_comp (σ γ)]
      simp only [haγ γ _ z hz, ← Finset.mul_sum]
      ring
  -- the potential of the form
  have hpot : ∀ j, ∀ z ∈ upperHalfPlaneSet, potential ⟨q, hqm⟩ z j =
      π * I * (A z j - (∑ k, A z k) / N) - π * I * (A I j - (∑ k, A I k) / N) := fun j z hz =>
    eqOn_of_hasDerivAt (fun z hz => hasDerivAt_potential ⟨q, hqm⟩ hz j)
      (fun z hz => (hP j z hz).sub_const _) (by rw [potential_I, sub_self]) hz
  -- the sum of the periods
  set S : ℂ → ℝ := fun z => ∑ k, (A z k).re with hS
  have hcm : ∀ γ j, (c γ j).re = m ⟨_, hmem γ j⟩ := fun γ j => hm _
  have hSγ : ∀ γ, ∀ z ∈ upperHalfPlaneSet,
      S (moebius (ι γ) z) = ((∑ j, m ⟨_, hmem γ j⟩ : ℤ) : ℝ) + S z := fun γ z hz => by
    rw [hS]
    simp only
    rw [← Equiv.sum_comp (σ γ)]
    simp only [hAc γ _ z hz, add_re, hcm, Finset.sum_add_distrib, Int.cast_sum]
  have him : ∀ z j, (π * I * (A z j - (∑ k, A z k) / N)).im =
      π * ((A z j).re - S z / Fintype.card κ) := fun z j => by
    rw [mul_assoc, im_ofReal_mul, I_mul_im, sub_re, hN, div_natCast_re, re_sum]
  refine ⟨⟨q, hqm⟩, ⟨MonoidHom.mk' (fun γ => Multiplicative.ofAdd (∑ j, m ⟨_, hmem γ j⟩))
    fun γ δ => ?_, fun j => -(A I j).re, fun γ j => ⟨m ⟨_, hmem γ j⟩, ?_⟩⟩,
    fun t j ht x hx y hy => ?_⟩
  · rw [← ofAdd_add]
    congr 1
    have h1 := hSγ (γ * δ) I hI
    rw [map_mul, moebius_mul _ _ hI, hSγ γ _ (moebius_mem _ hI), hSγ δ _ hI, ← add_assoc] at h1
    exact_mod_cast (add_right_cancel h1).symm
  · have h1 := hSγ γ I hI
    have h2 := congrArg re (hAc γ j I hI)
    rw [add_re, hcm] at h2
    rw [formPhase, hpot _ _ (moebius_mem _ hI), sub_im, him, him, h1, h2, MonoidHom.mk'_apply,
      toAdd_ofAdd]
    ring
  · have h1 : (r i)⁻¹ ∈ H := H.inv_mem ((hH _).2 (hr i))
    have h2 : (r j)⁻¹ * t⁻¹ ∈ H := (hH _).2 (by
      rw [map_mul, map_inv, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq.2 ht.symm,
        Equiv.Perm.inv_eq_iff_eq, hr])
    have e1 : ∀ z ∈ upperHalfPlaneSet, A z i = A I i + primitive θ z := fun z hz =>
      primitive_moebius θ ⟨_, h1⟩ hz
    have e2 : ∀ z ∈ upperHalfPlaneSet, A z j = primitive θ (moebius (ι ((r j)⁻¹ * t⁻¹)) I) +
        primitive θ (moebius (ι t) z) := fun z hz => by
      refine Eq.trans ?_ (primitive_moebius θ ⟨_, h2⟩ (moebius_mem _ hz))
      rw [MonoidHom.comp_apply, Subgroup.subtype_apply, ← moebius_mul _ _ hz, ← map_mul,
        inv_mul_cancel_right]
    rw [hpot _ _ hx, hpot _ _ hx, hpot _ _ hy, hpot _ _ hy, e1 x hx, e1 y hy, e2 x hx, e2 y hy]
    ring

/-- The stabiliser of an element of a finite set has finite index. -/
theorem finiteIndex_of_stabilizer (hH : ∀ γ, γ ∈ H ↔ σ γ i = i) : H.FiniteIndex :=
  have : Finite σ.range := inferInstance
  Subgroup.finiteIndex_of_le (H := σ.ker) fun γ hγ => (hH γ).2 (by
    rw [MonoidHom.mem_ker.1 hγ, Equiv.Perm.one_apply])

/-- **The permuted forms with trivial phases** span all permuted forms over the real numbers. -/
theorem span_hasTrivialPhases [Group.FG Γ] (h : IsProperCocompact ι)
    (htr : ∀ j, ∃ γ, σ γ i = j) :
    Submodule.span ℝ {q : permutedForms ι σ | HasTrivialPhases q} = ⊤ := by
  have hI : I ∈ upperHalfPlaneSet := by simp [upperHalfPlaneSet]
  set H : Subgroup Γ := (MulAction.stabilizer (Equiv.Perm κ) i).comap σ
  have hH : ∀ γ, γ ∈ H ↔ σ γ i = i := fun γ => Iff.rfl
  have := finiteIndex_of_stabilizer hH
  refine eq_top_iff.2 fun p _ => ?_
  obtain ⟨r, g, θ, hθ, hsum⟩ := exists_integral_differentials (isProperCocompact_comp_subtype h H)
  choose q hq hqθ using fun k => exists_permutedForms_of_integral hH htr (θ k) (hθ k)
  -- a component of the form as a differential of the covering
  let φ : differentials (ι.comp H.subtype) := ⟨fun z => -I / π * p.1 z i,
    (differentiableOn_component p i).const_mul _, fun γ z hz => by
      have h1 := p.2.2.2.1 γ z hz i
      rw [(hH γ).1 γ.2] at h1
      simp only [MonoidHom.comp_apply, Subgroup.subtype_apply, h1, mul_left_comm], fun z hz => by
      simp only [p.2.2.2.2 z hz, Pi.zero_apply, mul_zero]⟩
  have hφ : ∀ z ∈ upperHalfPlaneSet, primitive φ z = -I / π * potential p z i := fun z hz =>
    eqOn_of_hasDerivAt (fun z hz => hasDerivAt_primitive φ hz)
      (fun z hz => (hasDerivAt_potential p hz i).const_mul _)
      (by rw [primitive_I, potential_I, mul_zero]) hz
  set a : Fin r → ℝ := fun k => (primitive φ (moebius (ι.comp H.subtype (g k)) I)).re with ha
  suffices hp : p - ∑ k, (a k : ℂ) • q k = 0 by
    rw [sub_eq_zero.1 hp]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [show (a k : ℂ) • q k = a k • q k from Subtype.ext (funext fun z => funext fun j => by simp)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (hq k))
  set D := p - ∑ k, (a k : ℂ) • q k with hD
  -- the differences of the components of the potentials
  have key : ∀ j, ∀ y ∈ upperHalfPlaneSet, potential D y i - potential D y j = 0 := fun j y hy => by
    obtain ⟨t, rfl⟩ := htr j
    let L : permutedForms ι σ →ₗ[ℂ] ℂ :=
      { toFun := fun p => potential p y i - potential p y (σ t i)
        map_add' := fun p p' => by
          rw [potential_add _ _ hy, potential_add _ _ hy]
          ring
        map_smul' := fun a p => by
          rw [potential_smul _ _ hy, potential_smul _ _ hy, RingHom.id_apply, smul_eq_mul]
          ring }
    have hy' := moebius_mem (ι t⁻¹) hy
    have hI' := moebius_mem (ι t⁻¹) hI
    let E : differentials (ι.comp H.subtype) →ₗ[ℂ] ℂ :=
      { toFun := fun θ => π * I * (primitive θ y -
          (primitive θ (moebius (ι t⁻¹) y) - primitive θ (moebius (ι t⁻¹) I)))
        map_add' := fun p p' => by
          rw [primitive_add _ _ hy, primitive_add _ _ hy', primitive_add _ _ hI']
          ring
        map_smul' := fun a p => by
          rw [primitive_smul _ _ hy, primitive_smul _ _ hy', primitive_smul _ _ hI',
            RingHom.id_apply, smul_eq_mul]
          ring }
    have ht : σ t⁻¹ (σ t i) = i := by rw [map_inv, Equiv.Perm.inv_eq_iff_eq]
    have h1 : ∀ k, L (q k) = E (θ k) := fun k => by
      have := hqθ k t⁻¹ _ ht I hI y hy
      rwa [potential_I, potential_I, sub_zero, sub_zero, primitive_I, sub_zero] at this
    have h2 : L p = E φ := by
      have h3 := potential_moebius p t⁻¹ hy (σ t i)
      rw [ht] at h3
      show potential p y i - potential p y (σ t i) = π * I * (primitive φ y -
        (primitive φ (moebius (ι t⁻¹) y) - primitive φ (moebius (ι t⁻¹) I)))
      rw [hφ _ hy, hφ _ hy', hφ _ hI', h3]
      have h4 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
      rw [I_sq]
      ring
    show L D = 0
    rw [hD, map_sub, map_sum, h2]
    conv_lhs => rw [hsum φ]
    simp only [map_sum, map_smul, h1]
    exact sub_self _
  have h1 : ∀ z ∈ upperHalfPlaneSet, ∀ j, D.1 z i = D.1 z j := fun z hz j =>
    sub_eq_zero.1 (((hasDerivAt_potential D hz i).sub (hasDerivAt_potential D hz j)).unique
      ((hasDerivAt_const z 0).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_upperHalfPlaneSet.mem_nhds hz) (key j))))
  refine Subtype.ext (funext fun z => ?_)
  by_cases hz : z ∈ upperHalfPlaneSet
  swap
  · exact D.2.2.2.2 z hz
  have h2 := D.2.2.1 z
  simp only [← h1 z hz, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  funext j
  rw [← h1 z hz]
  exact (mul_eq_zero.1 h2).resolve_left (Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨i⟩).ne')

/-- **Points with equal phases are partners.**  The components `i` and `j` of a permuted form are
those of a differential of the covering and of its translate under a transformation `t`.  If twice
the imaginary part of the difference of the potentials is the same at `x` and `y`, modulo `2π`, for
all permuted forms with trivial phases up to a coboundary and roots of unity, then some function on
the covering has the zeros `x` and `t y` and the poles `t x` and `y`. -/
theorem isPartner_of_phases [Group.FG Γ] (h : IsProperCocompact ι)
    (hΓ : ∀ γ : Γ, IsOfFinOrder γ → γ = 1) (hH : ∀ γ, γ ∈ H ↔ σ γ i = i)
    (htr : ∀ j, ∃ γ, σ γ i = j) {t : Γ} {j : κ} (ht : σ t j = i) {x y : ℂ}
    (hx : x ∈ upperHalfPlaneSet) (hy : y ∈ upperHalfPlaneSet)
    (hp : ∀ q : permutedForms ι σ, HasTrivialPhases q →
      ∃ m : ℤ, ((potential q y i - potential q y j) - (potential q x i - potential q x j)).im =
        π * m) :
    IsPartner (ι.comp H.subtype) (ι t) x y := by
  have := finiteIndex_of_stabilizer hH
  have hG : Group.FG H := inferInstance
  have h1 := hasMultiplier_one_of_integral (isProperCocompact_comp_subtype h H)
    (fun γ z hz hγ => Subtype.ext (eq_one_of_moebius_eq_self h hΓ hz hγ)) hy (moebius_mem (ι t) hx)
    hx (moebius_mem (ι t) hy) fun θ hθ => by
      obtain ⟨q, h1, h2⟩ := exists_permutedForms_of_integral hH htr θ hθ
      obtain ⟨m, hm⟩ := hp q h1
      rw [h2 t j ht x hx y hy, mul_assoc, im_ofReal_mul, I_mul_im] at hm
      refine ⟨-m, ?_⟩
      have h3 := mul_left_cancel₀ Real.pi_ne_zero hm
      simp only [sub_re, add_re, Int.cast_neg] at h3 ⊢
      linarith
  refine h1.congr fun z _ => ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

end FurtherTheory.Faithful
