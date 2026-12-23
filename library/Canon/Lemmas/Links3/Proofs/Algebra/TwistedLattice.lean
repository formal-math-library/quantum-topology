/-
The two notions of a quotient of a quantum torus at roots of unity agree.
-/
import Canon.Other.Proofs.Lemmas.Algebra.TwistedLattice.Simple
import Canon.Published3.Algebra.QuantumTorusQuotient

/-!
# Quotients of quantum tori

`Canon.IsTwistedLattice k M χ N` and `Published3.IsQuantumTorusQuotient k N M` say that the elements
`M a`, indexed by a lattice, span an algebra, multiply up to scalars and commute up to `N`-th roots
of unity.  The first is stated over a field, for `N > 0` and a normalised family, `M 0 = 1`, and
names the pairing `χ` by which the elements commute.

## Main results

* `Published3.Links.TwistedLattice.isTwistedLattice_iff_of_nontrivial`: in a nontrivial algebra a
  family is of the first kind with the pairing `χ` if and only if `N > 0`, it is normalised and of
  the second kind, and its elements commute up to `χ`.
* `Published3.Links.TwistedLattice.exists_isTwistedLattice_iff`: for a normalised family and `N > 0`
  the two notions agree.
* `Published3.Links.TwistedLattice.isTwistedLattice_iff`: for `N > 0` every family of the second
  kind is a multiple of one of the first kind.
-/

open scoped Pointwise

namespace Published3.Links.TwistedLattice

variable {k B Λ : Type*} [Field k] [Ring B] [Algebra k B] [AddCommGroup Λ] {M : Λ → B} {N : ℕ}

/-- The notion with a named pairing implies the other one. -/
theorem of_isTwistedLattice {χ : Λ → Λ → k} (h : Canon.IsTwistedLattice k M χ N) :
    IsQuantumTorusQuotient k N M where
  span_eq_top := h.span_eq_top
  exists_mul_eq a b := by
    obtain ⟨c, hc, e⟩ := h.exists_mul_eq a b
    exact ⟨Units.mk0 c hc, e⟩
  exists_mul_comm a b := by
    have hχ : χ a b ≠ 0 := fun h0 => by
      have := h.pairing_pow a b
      rw [h0, zero_pow h.pos.ne'] at this
      exact zero_ne_one this
    exact ⟨Units.mk0 _ hχ, (mem_rootsOfUnity _ _).2 (Units.ext (h.pairing_pow a b)), h.comm a b⟩

/-- **In a nontrivial algebra the pairing is the one by which the elements commute.** -/
theorem isTwistedLattice_iff_of_nontrivial [Nontrivial B] {χ : Λ → Λ → k} :
    Canon.IsTwistedLattice k M χ N ↔
      0 < N ∧ M 0 = 1 ∧ IsQuantumTorusQuotient k N M ∧
        ∀ a b, M a * M b = χ a b • (M b * M a) := by
  refine ⟨fun h => ⟨h.pos, h.apply_zero, of_isTwistedLattice h, h.comm⟩,
    fun ⟨hN, h0, h, hcomm⟩ => ?_⟩
  choose c hc using h.exists_mul_eq
  have hu : ∀ a, IsUnit (M a) := fun a => isUnit_iff_exists_and_exists.2
    ⟨⟨(c a (-a))⁻¹ • M (-a), by rw [mul_smul_comm, hc, add_neg_cancel, h0, inv_smul_smul]⟩,
      (c (-a) a)⁻¹ • M (-a), by rw [smul_mul_assoc, hc, neg_add_cancel, h0, inv_smul_smul]⟩
  refine ⟨h.span_eq_top, h0, fun a b => ⟨c a b, (c a b).ne_zero, hc a b⟩,
    hcomm, fun l => ?_, fun a b l => ?_, fun a b => ?_, hN⟩
  · refine smul_left_injective k (hu l).ne_zero ?_
    have e := hcomm 0 l
    rw [h0, one_mul, mul_one] at e
    exact e.symm.trans (one_smul k _).symm
  · refine smul_left_injective k (((hu l).mul (hu a)).mul (hu b)).ne_zero ?_
    have h1 : M a * M b * M l = χ (a + b) l • (M l * M a * M b) := by
      rw [hc a b, smul_mul_assoc, hcomm (a + b) l, mul_assoc, hc a b, mul_smul_comm, smul_comm,
        Units.smul_def]
    have h2 : M a * M b * M l = (χ a l * χ b l) • (M l * M a * M b) := by
      rw [mul_assoc, hcomm b l, mul_smul_comm, ← mul_assoc, hcomm a l, smul_mul_assoc, ← mul_smul,
        mul_comm]
    exact h1.symm.trans h2
  · obtain ⟨ζ, hζ, e⟩ := h.exists_mul_comm a b
    have h1 : χ a b = ζ :=
      smul_left_injective k ((hu b).mul (hu a)).ne_zero ((hcomm a b).symm.trans e)
    rw [h1]
    exact congrArg Units.val ((mem_rootsOfUnity _ _).1 hζ)

/-- **For a normalised family and `N > 0` the two notions agree.** -/
theorem exists_isTwistedLattice_iff (hN : 0 < N) (h0 : M 0 = 1) :
    (∃ χ, Canon.IsTwistedLattice k M χ N) ↔ IsQuantumTorusQuotient k N M := by
  refine ⟨fun ⟨χ, h⟩ => of_isTwistedLattice h, fun h => ?_⟩
  rcases subsingleton_or_nontrivial B with hB | hB
  · exact ⟨fun _ _ => 1, h.span_eq_top, h0,
      fun a b => ⟨1, one_ne_zero, Subsingleton.elim _ _⟩, fun _ _ => Subsingleton.elim _ _,
      fun _ => rfl, fun _ _ _ => (one_mul 1).symm, fun _ _ => one_pow N, hN⟩
  choose χ hχ hcomm using h.exists_mul_comm
  exact ⟨fun a b => (χ a b : k), isTwistedLattice_iff_of_nontrivial.2 ⟨hN, h0, h, hcomm⟩⟩

/-- Multiples of a family of the second kind are of the second kind. -/
theorem smul_isTwistedLattice (c : kˣ) (h : IsQuantumTorusQuotient k N M) :
    IsQuantumTorusQuotient k N (c • M) where
  span_eq_top := by
    have e : Set.range (c • M) = (c : k) • Set.range M := Set.range_smul (c : k) M
    rw [e, Submodule.span_smul_eq_of_isUnit _ _ c.isUnit, h.span_eq_top]
  exists_mul_eq a b := by
    obtain ⟨d, hd⟩ := h.exists_mul_eq a b
    exact ⟨c * d, by simp only [Pi.smul_apply, smul_mul_smul_comm, hd, smul_smul, mul_right_comm]⟩
  exists_mul_comm a b := by
    obtain ⟨ζ, hζ, e⟩ := h.exists_mul_comm a b
    exact ⟨ζ, hζ, by simp only [Pi.smul_apply, smul_mul_smul_comm, e, smul_smul, mul_comm ζ]⟩

/-- In a family of the second kind the element of `0` is a multiple of `1`. -/
theorem exists_apply_zero_eq (h : IsQuantumTorusQuotient k N M) : ∃ c : kˣ, M 0 = c • 1 := by
  choose c hc using h.exists_mul_eq
  have e : ∀ a, M 0 * M a = c 0 0 • M a := fun a => by
    by_cases ha : M a = 0
    · rw [ha, mul_zero, smul_zero]
    have h1 : (c 0 0 * c 0 a : k) • M a = (c 0 a * c 0 a : k) • M a := by
      have h2 := mul_assoc (M 0) (M 0) (M a)
      simp only [hc, smul_mul_assoc, mul_smul_comm, zero_add, smul_smul] at h2
      simpa only [Units.smul_def, Units.val_mul] using h2
    have h3 := mul_right_cancel₀ (c 0 a).ne_zero (smul_left_injective k ha h1)
    rw [hc, zero_add, Units.smul_def, Units.smul_def, h3]
  have hl : LinearMap.mulLeft k (M 0) = (c 0 0 : k) • LinearMap.id :=
    LinearMap.ext_on_range h.span_eq_top e
  exact ⟨c 0 0, by simpa [Units.smul_def] using LinearMap.congr_fun hl 1⟩

/-- **For `N > 0` the families of the second kind are the multiples of those of the first kind.** -/
theorem isTwistedLattice_iff (hN : 0 < N) :
    IsQuantumTorusQuotient k N M ↔
      ∃ (c : kˣ) (χ : Λ → Λ → k), Canon.IsTwistedLattice k (c • M) χ N := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := exists_apply_zero_eq h
    exact ⟨c⁻¹, (exists_isTwistedLattice_iff hN (by rw [Pi.smul_apply, hc, inv_smul_smul])).2
      (smul_isTwistedLattice c⁻¹ h)⟩
  · rintro ⟨c, χ, h⟩
    simpa using smul_isTwistedLattice c⁻¹ (of_isTwistedLattice h)

end Published3.Links.TwistedLattice
