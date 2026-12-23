/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Knot.RotationSymmetry
import Canon.Lemmas.Knot.OrientedImage
import Canon.Lemmas.Knot.PeriodicQuotientLink
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Changes of parameter of a rotation invariant link and of its quotient

A closed curve that runs forwards along a link runs along one component, after an increasing
change of parameter.  Hence a rotation invariant link comes with a permutation of its components
and changes of parameter, and so does the map to its quotient.

## Main results

* `Knot.Link.exists_forward_lift`: the change of parameter of a curve along a link.
* `Knot.axisTurnBy_eq_rotZ`, `Knot.axisPower_eq_axisPow`: the maps in the coordinates used here.
* `Knot.Link.IsRotationInvariant.exists_symmetry`: the symmetry of a rotation invariant link.
* `Knot.Link.IsRotationQuotient.exists_projection`: the projection onto the quotient.
-/

open scoped Manifold ContDiff

namespace Knot

/-- The rotation of order `p` is the rotation by the angle `2π / p`. -/
theorem axisTurnBy_eq_rotZ (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    axisTurnBy p x = rotZ (2 * Real.pi / p) x := rfl

/-- The power map in the horizontal coordinate. -/
theorem axisPower_eq_axisPow (p : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    axisPower p x = axisPow p x := by
  have h : horiz x = ⟨x 0, x 1⟩ := Complex.ext (horiz_re x) (horiz_im x)
  rw [axisPow, h]
  ext i
  fin_cases i <;> simp [axisPower]

/-- Off the axis means a nonzero horizontal coordinate. -/
theorem horiz_ne_zero_iff (x : EuclideanSpace ℝ (Fin 3)) : horiz x ≠ 0 ↔ ¬ IsOnAxis x := by
  simp [IsOnAxis, Complex.ext_iff]

/-- The rotation by `2π / p` has order `p`. -/
theorem exp_two_pi_div_pow {p : ℕ} (hp : p ≠ 0) :
    Complex.exp ((2 * Real.pi / p : ℝ) * Complex.I) ^ p = 1 := by
  push_cast
  rw [div_mul_eq_mul_div]
  exact (Complex.isPrimitiveRoot_exp p hp).pow_eq_one

/-- The rotation by `2π / p`, `p ≥ 2`, is not the identity. -/
theorem exp_two_pi_div_ne_one {p : ℕ} (hp : 1 < p) :
    Complex.exp ((2 * Real.pi / p : ℝ) * Complex.I) ≠ 1 := by
  push_cast
  rw [div_mul_eq_mul_div]
  exact (Complex.isPrimitiveRoot_exp p (by omega)).ne_one hp

namespace Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- **Forward lifts.**  A smooth closed curve that runs forwards along a link is a component of
the link after an increasing change of parameter that winds `N ≥ 1` times around it. -/
theorem exists_forward_lift (L : Link 𝓘(ℝ, F) F n) {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi))
    (h : ∀ t, ∃ (j : Fin n) (s : ℝ), γ t = L j s ∧
      ∃ r : ℝ, 0 < r ∧ deriv γ t = r • deriv (L j) s) :
    ∃ (j : Fin n) (ψ : ℝ → ℝ) (N : ℕ), 0 < N ∧ ContDiff ℝ ∞ ψ ∧ (∀ t, 0 < deriv ψ t) ∧
      (∀ t, ψ (t + 2 * Real.pi) = ψ t + N * (2 * Real.pi)) ∧ ∀ t, γ t = L j (ψ t) := by
  obtain ⟨j, s₀, hj0, -⟩ := h 0
  have hclosed : ∀ i, IsClosed (γ ⁻¹' Set.range (L i)) := fun i =>
    ((L.periodic i).compact_of_continuous (by positivity)
      (L.contDiff i).continuous).isClosed.preimage hγ.continuous
  have hcompl : (γ ⁻¹' Set.range (L j))ᶜ = ⋃ i : {i // i ≠ j}, γ ⁻¹' Set.range (L i.1) := by
    ext t
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hne
      obtain ⟨i, s, hs, -⟩ := h t
      exact ⟨⟨i, fun he => hne ⟨s, by rw [hs, he]⟩⟩, s, hs.symm⟩
    · rintro ⟨⟨i, hi⟩, s, hs⟩ ⟨s', hs'⟩
      exact hi (L.injective (hs.trans hs'.symm)).1
  have hopen : IsOpen (γ ⁻¹' Set.range (L j)) := by
    rw [← isClosed_compl_iff, hcompl]
    exact isClosed_iUnion_of_finite fun i => hclosed i.1
  have hrange : Set.range γ ⊆ Set.range (L j) := by
    rintro x ⟨t, rfl⟩
    have huniv := IsClopen.eq_univ ⟨hclosed j, hopen⟩ ⟨0, s₀, hj0.symm⟩
    exact (huniv.symm ▸ Set.mem_univ t : t ∈ γ ⁻¹' Set.range (L j))
  obtain ⟨ψ, hψ, hγψ⟩ := exists_contDiff_lift_of_range_subset (L.contDiff j) (L.periodic j)
    (L.deriv_ne_zero j) (fun s t he => (L.injective he).2) hγ hrange
  have hpos : ∀ t, 0 < deriv ψ t := by
    intro t
    obtain ⟨i, s, hs, r, hr, hd⟩ := h t
    obtain ⟨rfl, k, hk⟩ := L.injective (hs.symm.trans (hγψ t))
    have hds : deriv (L i) s = deriv (L i) (ψ t) := by
      rw [sub_eq_iff_eq_add'.1 hk, (deriv_periodic_of_periodic (L.periodic i)).int_mul k]
    have h2 : HasDerivAt (fun x => L i (ψ x)) (deriv ψ t • deriv (L i) (ψ t)) t :=
      (((L.contDiff i).differentiable (by simp)) _).hasDerivAt.scomp t
        (hψ.differentiable (by simp) t).hasDerivAt
    rw [funext hγψ, h2.deriv, hds] at hd
    have h0 : (deriv ψ t - r) • deriv (L i) (ψ t) = 0 := by rw [sub_smul, hd, sub_self]
    linarith [(smul_eq_zero.1 h0).resolve_right (L.deriv_ne_zero i (ψ t))]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ t, ψ (t + 2 * Real.pi) = ψ t + N * (2 * Real.pi) := by
    have hint : ∀ t, ∃ k : ℤ, (k : ℝ) = (ψ (t + 2 * Real.pi) - ψ t) / (2 * Real.pi) := fun t => by
      obtain ⟨-, k, hk⟩ := L.injective (show L j (ψ (t + 2 * Real.pi)) = L j (ψ t) by
        rw [← hγψ, ← hγψ, hper])
      exact ⟨k, by rw [hk, mul_div_cancel_right₀ _ (by positivity)]⟩
    choose g hg using hint
    have hgc : Continuous g := by
      rw [Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff,
        show ((↑) : ℤ → ℝ) ∘ g = _ from funext hg]
      exact ((hψ.continuous.comp (continuous_id.add continuous_const)).sub
        hψ.continuous).div_const _
    refine ⟨g 0, fun t => ?_⟩
    have hgt := hg t
    rw [PreconnectedSpace.constant inferInstance hgc (y := 0), eq_div_iff (by positivity)] at hgt
    linarith
  have hNpos : 0 < N := by
    have hlt : ψ 0 < ψ (0 + 2 * Real.pi) :=
      strictMono_of_deriv_pos hpos (by linarith [Real.pi_pos])
    rw [hN] at hlt
    have : (0 : ℝ) < N := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hNpos.le
  exact ⟨j, ψ, N, by exact_mod_cast hNpos, hψ, hpos, by exact_mod_cast hN, hγψ⟩

variable {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {p : ℕ}

/-- The symmetry of a rotation invariant link. -/
theorem IsRotationInvariant.exists_symmetry (hL : L.IsRotationInvariant p) :
    ∃ (π : Equiv.Perm (Fin n)) (φ : Fin n → ℝ → ℝ),
      (∀ i t, Knot.rotZ (2 * Real.pi / p) (L i t) = L (π i) (φ i t)) ∧
      (∀ i, ContDiff ℝ ∞ (φ i)) ∧ (∀ i t, 0 < deriv (φ i) t) ∧
      ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi := by
  have hlift := fun i => L.exists_forward_lift (γ := fun t => Knot.rotZ (2 * Real.pi / p) (L i t))
    ((Knot.rotZ _).contDiff.comp (L.contDiff i))
    (fun t => congrArg (Knot.rotZ (2 * Real.pi / p)) (L.periodic i t)) (hL.2.2 i)
  choose σ φ N hN0 hφ hpos hper hsym using hlift
  have hsurj : ∀ i, Function.Surjective (φ i) := fun i =>
    surjective_of_add_period (hφ i).continuous (hN0 i).ne' (hper i)
  have hN : ∀ i, N i = 1 := by
    intro i
    by_contra hne
    obtain ⟨t, ht⟩ := hsurj i (φ i 0 + 2 * Real.pi)
    have heq : L i t = L i 0 := Knot.rotZ_injective _ (by rw [hsym, hsym, ht, L.periodic])
    obtain ⟨-, k, hk⟩ := L.injective heq
    rw [sub_zero] at hk
    have hz := apply_add_int_period (f := φ i) (n := N i) (by exact_mod_cast hper i) k 0
    rw [zero_add, ← hk, ht] at hz
    have h1 : ((k * N i : ℤ) : ℝ) = 1 :=
      mul_right_cancel₀ (b := 2 * Real.pi) (by positivity) (by linarith)
    have h2 : (N i : ℤ) ∣ 1 := ⟨k, by rw [mul_comm]; exact_mod_cast h1.symm⟩
    exact hne (Nat.dvd_one.1 (by exact_mod_cast h2))
  have hinj : Function.Injective σ := by
    intro i i' he
    obtain ⟨t, ht⟩ := hsurj i (φ i' 0)
    exact (L.injective (Knot.rotZ_injective _ (by rw [hsym, hsym, ht, he]) : L i t = L i' 0)).1
  refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj), φ, hsym, hφ, hpos,
    fun i t => ?_⟩
  rw [hper, hN, Nat.cast_one, one_mul]

/-- The projection of a rotation invariant link onto its quotient. -/
theorem IsRotationQuotient.exists_projection {m : ℕ}
    {L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hp : p.Prime)
    (hL : L.IsRotationQuotient p L') {π : Equiv.Perm (Fin n)} {φ : Fin n → ℝ → ℝ}
    (hsym : ∀ i t, Knot.rotZ (2 * Real.pi / p) (L i t) = L (π i) (φ i t))
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hpos : ∀ i t, 0 < deriv (φ i) t)
    (hper : ∀ i t, φ i (t + 2 * Real.pi) = φ i t + 2 * Real.pi) :
    ∃ (κ : Fin n → Fin m) (ψ : Fin n → ℝ → ℝ),
      Function.Surjective κ ∧ (∀ i, κ (π i) = κ i) ∧
      (∀ i j, κ i = κ j → ∃ e, (⇑π)^[e] i = j) ∧
      (∀ i t, axisPow p (L i t) = L' (κ i) (ψ i t)) ∧
      ∀ i, ContDiff ℝ ∞ (ψ i) ∧ (∀ t, 0 < deriv (ψ i) t) ∧ Function.Surjective (ψ i) ∧
        ∃ N : ℤ, ∀ t, ψ i (t + 2 * Real.pi) = ψ i t + N * (2 * Real.pi) := by
  obtain ⟨hinv, hcar, hdir⟩ := hL
  simp only [axisPower_eq_axisPow] at hdir
  have hlift := fun i => L'.exists_forward_lift (γ := fun t => axisPow p (L i t))
    ((contDiff_axisPow p).comp (L.contDiff i))
    (fun t => congrArg (axisPow p) (L.periodic i t)) (fun t => by
      have hmem : axisPow p (L i t) ∈ L'.carrier := by
        rw [hcar]
        exact ⟨L i t, Set.mem_iUnion.2 ⟨i, t, rfl⟩, axisPower_eq_axisPow p _⟩
      obtain ⟨j, s, hs⟩ := Set.mem_iUnion.1 hmem
      exact ⟨j, s, hs.symm, hdir i t j s hs.symm⟩)
  choose κ ψ N hN0 hψ hψpos hψper hq using hlift
  have hsurj : ∀ i, Function.Surjective (ψ i) := fun i =>
    surjective_of_add_period (hψ i).continuous (hN0 i).ne' (hψper i)
  have hθ := exp_two_pi_div_pow hp.ne_zero
  have hoff : ∀ i t, horiz (L i t) ≠ 0 := fun i t => (horiz_ne_zero_iff _).2 (hinv.2.1 i t)
  refine ⟨κ, ψ, fun c => ?_, fun i => ?_, fun i j hij => ?_, hq, fun i =>
    ⟨hψ i, hψpos i, hsurj i, N i, by exact_mod_cast hψper i⟩⟩
  · obtain ⟨x, hx, hxe⟩ : L' c 0 ∈ axisPower p '' L.carrier :=
      hcar ▸ Set.mem_iUnion.2 ⟨c, 0, rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hx
    rw [axisPower_eq_axisPow, hq] at hxe
    exact ⟨i, (L'.injective hxe).1⟩
  · refine (L'.injective (?_ : L' (κ (π i)) (ψ (π i) (φ i 0)) = L' (κ i) (ψ i 0))).1
    rw [← hq, ← hq, ← hsym]
    simpa using axisPow_rotZ_iterate hθ 1 (L i 0)
  · obtain ⟨t, ht⟩ := hsurj i (ψ j 0)
    obtain ⟨e, -, he⟩ := exists_iterate_rotZ_eq hp hθ (exp_two_pi_div_ne_one hp.one_lt)
      (hoff i t) (show axisPow p (L i t) = axisPow p (L j 0) by rw [hq, hq, hij, ht])
    obtain ⟨Φ, -, -, -, -, hΦ⟩ := exists_iterate_symmetry hsym hφ hpos hper e i
    rw [hΦ] at he
    exact ⟨e, (L.injective he).1⟩

end Link

end Knot
