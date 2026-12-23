/-
Monomials that form a basis of a quantum torus over its centre.
-/
import Canon.Lemmas.QuantumTorus.RootOfUnity.Center

/-!
# Monomials over the centre of a quantum torus

Over a domain, the monomials of any set of representatives of the lattice modulo the central
exponents form a basis of the quantum torus over its centre.  In rank two, with `q²` of order `N`,
the exponents `(i, j)` with `0 ≤ i, j < N` are such a set.

## Main results

* `Published2.QuantumTorusCentre.exists_basis`: the basis attached to a set of representatives.
* `Published2.QuantumTorusCentre.mem_centralExponents_detForm`: the central exponents in rank two.
* `Published2.QuantumTorusCentre.linearIndependent_e`, `Published2.QuantumTorusCentre.span_e`: the
  monomials `e (i, j)` with `0 ≤ i, j < N` are a basis over the centre.
-/

open Skein Skein.QuantumTorus

namespace Published2.QuantumTorusCentre

variable {R : Type*} [CommRing R] {q : Rˣ} {Λ : Type*} [AddCommGroup Λ] {ω : Λ →+ Λ →+ ℤ}

/-- Monomials whose exponents differ by a central exponent differ by a central factor. -/
theorem exists_smul_eq {a b : Λ} (h : a - b ∈ centralExponents q ω) :
    ∃ z : Subring.center (Skein.QuantumTorus R q ω), z • e q ω b = e q ω a := by
  refine ⟨⟨algebraMap R _ ((q ^ (-ω (a - b) b) : Rˣ) : R) * e q ω (a - b),
    Subring.mul_mem _ (Subring.mem_center_iff.2 fun g => (Algebra.commutes _ g).symm)
      (e_mem_subringCenter h)⟩, ?_⟩
  change algebraMap R _ ((q ^ (-ω (a - b) b) : Rˣ) : R) * e q ω (a - b) * e q ω b = e q ω a
  rw [mul_assoc, e_mul_e, sub_add_cancel, ← Algebra.smul_def, zpow_smul_zpow_smul, neg_add_cancel,
    zpow_zero, Units.val_one, one_smul]

/-- The monomials of a set of representatives modulo the central exponents form a basis of the
quantum torus over its centre. -/
theorem exists_basis [IsDomain R] {ι : Type*} {s : ι → Λ}
    (hs : Function.Bijective fun i => (s i : Λ ⧸ centralExponents q ω)) :
    ∃ b : Module.Basis ι (Subring.center (Skein.QuantumTorus R q ω)) (Skein.QuantumTorus R q ω),
      ∀ i, b i = e q ω (s i) := by
  set c := (centerBasis q ω).reindex (Equiv.ofBijective _ hs).symm with hc
  have hci : ∀ i, c i = e q ω (Quotient.out (s i : Λ ⧸ centralExponents q ω)) := fun i => by
    rw [hc, Module.Basis.reindex_apply, Equiv.symm_symm, centerBasis, Module.Basis.mk_apply]
    rfl
  have h : ∀ i, ∃ z, IsUnit z ∧ z • c i = e q ω (s i) := fun i => by
    obtain ⟨z, hz⟩ := exists_smul_eq (R := R) (sub_out_mem_centralExponents (q := q) (ω := ω) (s i))
    obtain ⟨w, hw⟩ := exists_smul_eq (R := R)
      (neg_sub (s i) _ ▸ neg_mem (sub_out_mem_centralExponents (q := q) (ω := ω) (s i)))
    refine ⟨z, .of_mul_eq_one w (Subtype.ext ?_), by rw [hci, hz]⟩
    refine (isUnit_e (s i)).mul_left_injective ?_
    change (z : Skein.QuantumTorus R q ω) * w * e q ω (s i) = 1 * e q ω (s i)
    rw [mul_assoc, one_mul]
    exact (congrArg _ hw).trans hz
  choose z hz h using h
  exact ⟨c.isUnitSMul hz, fun i => (c.isUnitSMul_apply hz i).trans (h i)⟩

/-- In rank two, with `q²` of order `N`, the central exponents are the multiples of `N`. -/
theorem mem_centralExponents_detForm {N : ℕ} (hq : orderOf (q ^ 2) = N) {a : ℤ × ℤ} :
    a ∈ centralExponents q detForm ↔ (N : ℤ) ∣ a.1 ∧ (N : ℤ) ∣ a.2 := by
  have h : ∀ b, q ^ (detForm a b - detForm b a) = 1 ↔ (N : ℤ) ∣ a.1 * b.2 - a.2 * b.1 := fun b => by
    have h2 : detForm a b - detForm b a = 2 * (a.1 * b.2 - a.2 * b.1) := by
      change (a.1 * b.2 - a.2 * b.1) - (b.1 * a.2 - b.2 * a.1) = _
      ring
    rw [h2, zpow_mul, zpow_ofNat, ← orderOf_dvd_iff_zpow_eq_one, hq]
  rw [mem_centralExponents]
  refine ⟨fun ha => ⟨?_, ?_⟩, fun ha b => (h b).2 (dvd_sub (ha.1.mul_right _) (ha.2.mul_right _))⟩
  · simpa using (h (0, 1)).1 (ha (0, 1))
  · simpa using (h (1, 0)).1 (ha (1, 0))

/-- In rank two, with `q²` of order `N`, the exponents `(i, j)` with `0 ≤ i, j < N` represent the
lattice modulo the central exponents. -/
theorem bijective_mk {N : ℕ} [NeZero N] (hq : orderOf (q ^ 2) = N) :
    Function.Bijective fun p : Fin N × Fin N =>
      (((p.1 : ℤ), (p.2 : ℤ)) : (ℤ × ℤ) ⧸ centralExponents q detForm) := by
  have hN : 0 < (N : ℤ) := by exact_mod_cast NeZero.pos N
  have hr : ∀ i j : Fin N, (N : ℤ) ∣ -(i : ℤ) + j → i = j := fun i j h => by
    rw [neg_add_eq_sub] at h
    have h2 := Int.ModEq.eq (Int.modEq_iff_dvd.2 h)
    rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h2
    exact Fin.ext (by omega)
  have hs : ∀ a : ℤ, ∃ i : Fin N, (N : ℤ) ∣ -(i : ℤ) + a := fun a => by
    have h0 := Int.emod_nonneg a hN.ne'
    have h1 := Int.emod_lt_of_pos a hN
    refine ⟨⟨(a % N).toNat, by omega⟩, ?_⟩
    rw [neg_add_eq_sub, Int.toNat_of_nonneg h0]
    exact Int.dvd_self_sub_emod
  refine ⟨fun p r h => ?_, fun x => ?_⟩
  · have h2 := (mem_centralExponents_detForm hq).1 (QuotientAddGroup.eq.1 h)
    exact Prod.ext (hr _ _ h2.1) (hr _ _ h2.2)
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨i, hi⟩ := hs a.1
    obtain ⟨j, hj⟩ := hs a.2
    exact ⟨(i, j), QuotientAddGroup.eq.2 ((mem_centralExponents_detForm hq).2 ⟨hi, hj⟩)⟩

/-- With `q²` of order `N`, the monomials `e (i, j)` with `0 ≤ i, j < N` are linearly independent
over the centre of the quantum torus of rank two. -/
theorem linearIndependent_e [IsDomain R] {N : ℕ} [NeZero N] (hq : orderOf (q ^ 2) = N) :
    LinearIndependent (Subring.center (Skein.QuantumTorus R q detForm))
      fun p : Fin N × Fin N => e q detForm ((p.1 : ℤ), (p.2 : ℤ)) := by
  obtain ⟨b, hb⟩ := exists_basis (R := R) (bijective_mk hq)
  exact (funext hb) ▸ b.linearIndependent

/-- With `q²` of order `N`, the monomials `e (i, j)` with `0 ≤ i, j < N` span the quantum torus of
rank two over its centre. -/
theorem span_e [IsDomain R] {N : ℕ} [NeZero N] (hq : orderOf (q ^ 2) = N) :
    Submodule.span (Subring.center (Skein.QuantumTorus R q detForm))
      (Set.range fun p : Fin N × Fin N => e q detForm ((p.1 : ℤ), (p.2 : ℤ))) = ⊤ := by
  obtain ⟨b, hb⟩ := exists_basis (R := R) (bijective_mk hq)
  exact (funext hb) ▸ b.span_eq

end Published2.QuantumTorusCentre
