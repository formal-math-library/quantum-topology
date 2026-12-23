/-
Conjugacy classes of tensor products with a fixed representation.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Topology
import Canon.Lemmas.FurtherProofs.TwistedModuli.CommonFactor
import Canon.Lemmas.FurtherProofs.TwistedModuli.Tensor

/-!
# Tensor products with an adjoint-irreducible representation

The tensor product with an adjoint-irreducible representation of large rank is injective on the
conjugacy classes of representations in special unitary groups, and preserves and reflects
irreducibility.

## Main results

* `TwistedModuli.mk_eq_mk_iff`
* `TwistedModuli.IsAdjointIrreducible.injective_combineModuli`
* `TwistedModuli.IsAdjointIrreducible.combineModuli_mem_irreducibleModuli`
-/

open Matrix FlatConnection QuantumRep.SUn
open scoped Kronecker

namespace TwistedModuli

variable {X : Type*} {g n r p : ℕ}

/-- Two representations in special unitary groups are conjugate if a unitary matrix intertwines
them. -/
theorem mk_eq_mk_iff {z : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
    {ρ ρ' : centralHolonomyVariety g (specialUnitaryGroup (Fin n) ℂ) z} :
    (Quotient.mk'' ρ : MulAction.orbitRel.Quotient (ConjAct (specialUnitaryGroup (Fin n) ℂ))
        (centralHolonomyVariety g _ z)) = Quotient.mk'' ρ' ↔
      ∃ V ∈ unitaryGroup (Fin n) ℂ, ∀ x, (ρ.1 x).1 * V = V * (ρ'.1 x).1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Quotient.exact h
    obtain rfl : k • ρ' = ρ := hk
    refine ⟨(ConjAct.ofConjAct k).1, (ConjAct.ofConjAct k).2.1, fun x => ?_⟩
    change ((ConjAct.ofConjAct k) * ρ'.1 x * (ConjAct.ofConjAct k)⁻¹ * ConjAct.ofConjAct k).1 =
      ((ConjAct.ofConjAct k) * ρ'.1 x).1
    rw [inv_mul_cancel_right]
  · rintro ⟨V, hV, h⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · exact congrArg _ (Subtype.ext (funext fun x => Subtype.ext (Subsingleton.elim _ _)))
    obtain ⟨c, -, hc⟩ := exists_smul_mem_specialUnitaryGroup hn hV
    refine Quotient.sound ⟨ConjAct.toConjAct ⟨c • V, hc⟩, Subtype.ext (funext fun x => ?_)⟩
    change (⟨c • V, hc⟩ : specialUnitaryGroup (Fin n) ℂ) * ρ'.1 x * (⟨c • V, hc⟩)⁻¹ = ρ.1 x
    refine mul_inv_eq_of_eq_mul (Subtype.ext ?_)
    change c • V * (ρ'.1 x).1 = (ρ.1 x).1 * c • V
    rw [smul_mul_assoc, mul_smul_comm, h]

/-- A unitary matrix that intertwines two tensor products with an adjoint-irreducible family comes
from one that intertwines the factors. -/
theorem IsAdjointIrreducible.exists_intertwiner [NeZero r] {σ : X → Matrix (Fin r) (Fin r) ℂ}
    (hσ : IsAdjointIrreducible σ) (hu : ∀ x, σ x ∈ unitaryGroup (Fin r) ℂ)
    (hr : n ^ 2 + 1 < r ^ 2) (e : Fin n × Fin r ≃ Fin p) {A B : X → Matrix (Fin n) (Fin n) ℂ}
    (hB : ∀ x, IsUnit (B x)) {V : Matrix (Fin p) (Fin p) ℂ} (hV : V ∈ unitaryGroup (Fin p) ℂ)
    (h : ∀ x, reindex e e (B x ⊗ₖ σ x) * V = V * reindex e e (A x ⊗ₖ σ x)) :
    ∃ S ∈ unitaryGroup (Fin n) ℂ, V = reindex e e (S ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) ∧
      ∀ x, B x * S = S * A x := by
  have h1 : ∀ x, B x ⊗ₖ σ x * V.submatrix e e = V.submatrix e e * A x ⊗ₖ σ x := fun x => by
    have h2 := congrArg (fun M => M.submatrix e e) (h x)
    simpa [← submatrix_mul_equiv _ _ e e e] using h2
  obtain ⟨S, hS⟩ := hσ.exists_eq_kronecker_one hu (by simpa [← sq] using hr) hB h1
  refine ⟨S, mem_unitaryGroup_iff'.2 ?_, ?_, fun x => ?_⟩
  · refine eq_of_kronecker_eq (one_mem (unitaryGroup (Fin r) ℂ)) ?_
    have h2 : (V.submatrix e e)ᴴ * V.submatrix e e = 1 := by
      rw [conjTranspose_submatrix, submatrix_mul_equiv]
      exact (congrArg (fun M => M.submatrix e e) (mem_unitaryGroup_iff'.1 hV)).trans
        (submatrix_one_equiv e)
    rw [hS, conjTranspose_kronecker, ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul] at h2
    exact h2.trans one_kronecker_one.symm
  · rw [← hS]
    simp
  · have h2 := h1 x
    rw [hS, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] at h2
    exact eq_of_kronecker_eq (hu x) h2

theorem reindex_smul_one_kronecker_one (e : Fin n × Fin r ≃ Fin p) (μ : ℂ) :
    reindex e e ((μ • 1 : Matrix (Fin n) (Fin n) ℂ) ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)) = μ • 1 := by
  rw [smul_kronecker, one_kronecker_one, reindex_apply, submatrix_smul, Pi.smul_apply,
    Pi.smul_apply, submatrix_one_equiv]

theorem mem_center_of_eq_smul_one {k : specialUnitaryGroup (Fin n) ℂ} {μ : ℂ}
    (h : k.1 = μ • (1 : Matrix (Fin n) (Fin n) ℂ)) : k ∈ Subgroup.center _ :=
  Subgroup.mem_center_iff.2 fun a => Subtype.ext (by
    rw [Submonoid.coe_mul, Submonoid.coe_mul, h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul])

section Moduli

variable {z : Subgroup.center (specialUnitaryGroup (Fin n) ℂ)}
  {z' : Subgroup.center (specialUnitaryGroup (Fin r) ℂ)}
  {w : Subgroup.center (specialUnitaryGroup (Fin p) ℂ)} {e : Fin n × Fin r ≃ Fin p}
  {σ : centralHolonomyVariety g (specialUnitaryGroup (Fin r) ℂ) z'}

/-- **The tensor product with an adjoint-irreducible representation is injective on classes.** -/
theorem IsAdjointIrreducible.injective_combineModuli [NeZero r]
    (hσ : IsAdjointIrreducible fun x => (σ.1 x).1) (hr : n ^ 2 + 1 < r ^ 2)
    (h : kroneckerHom e (z, z') = w) : Function.Injective (combineModuli h σ) := by
  intro x y hxy
  induction x using Quotient.inductionOn' with | _ ρ
  induction y using Quotient.inductionOn' with | _ ρ'
  obtain ⟨V, hV, h1⟩ := mk_eq_mk_iff.1 hxy
  obtain ⟨S, hS, -, h2⟩ := hσ.exists_intertwiner (fun x => (σ.1 x).2.1) hr e
    (A := fun x => (ρ'.1 x).1) (B := fun x => (ρ.1 x).1)
    (fun x => ⟨⟨(ρ.1 x).1, star (ρ.1 x).1, mem_unitaryGroup_iff.1 (ρ.1 x).2.1,
      mem_unitaryGroup_iff'.1 (ρ.1 x).2.1⟩, rfl⟩) hV h1
  exact mk_eq_mk_iff.2 ⟨S, hS, h2⟩

/-- **The tensor product of a representation with an adjoint-irreducible one is irreducible if and
only if the representation is.** -/
theorem IsAdjointIrreducible.isIrreducible_combine [NeZero n] [NeZero r]
    (hσ : IsAdjointIrreducible fun x => (σ.1 x).1) (hr : n ^ 2 + 1 < r ^ 2)
    (h : kroneckerHom e (z, z') = w)
    {ρ : centralHolonomyVariety g (specialUnitaryGroup (Fin n) ℂ) z} :
    IsIrreducible (combine h σ ρ).1 ↔ IsIrreducible ρ.1 := by
  have hp : 0 < p := (e (0, 0)).pos
  constructor
  · intro h1
    refine ⟨Nat.pos_of_neZero n, eq_bot_or_eq_top_of_centraliser (Nat.pos_of_neZero n) _
      fun k hk => ?_⟩
    obtain ⟨μ, hμ⟩ := FurtherTheory.Faithful.exists_eq_smul_one h1 (Y := (kroneckerHom e (k, 1)).1)
      fun x => by
        change (kroneckerHom e (ρ.1 x, σ.1 x) * kroneckerHom e (k, 1)).1 =
          (kroneckerHom e (k, 1) * kroneckerHom e (ρ.1 x, σ.1 x)).1
        rw [← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, mul_one, one_mul, hk]
    refine mem_center_of_eq_smul_one (μ := μ) (eq_of_kronecker_eq (one_mem (unitaryGroup (Fin r) ℂ))
      ((reindex e e).injective (hμ.trans (reindex_smul_one_kronecker_one e μ).symm)))
  · intro h1
    refine ⟨hp, eq_bot_or_eq_top_of_centraliser hp _ fun k hk => ?_⟩
    obtain ⟨S, -, hS, h2⟩ := hσ.exists_intertwiner (fun x => (σ.1 x).2.1) hr e
      (A := fun x => (ρ.1 x).1) (B := fun x => (ρ.1 x).1)
      (fun x => ⟨⟨(ρ.1 x).1, star (ρ.1 x).1, mem_unitaryGroup_iff.1 (ρ.1 x).2.1,
        mem_unitaryGroup_iff'.1 (ρ.1 x).2.1⟩, rfl⟩) k.2.1 fun x =>
      (congrArg Subtype.val (hk x)).symm
    obtain ⟨μ, rfl⟩ := FurtherTheory.Faithful.exists_eq_smul_one h1 h2
    exact mem_center_of_eq_smul_one (hS.trans (reindex_smul_one_kronecker_one e μ))

/-- The tensor product with an adjoint-irreducible representation preserves and reflects the
irreducible classes. -/
theorem IsAdjointIrreducible.combineModuli_mem_irreducibleModuli [NeZero n] [NeZero r]
    (hσ : IsAdjointIrreducible fun x => (σ.1 x).1) (hr : n ^ 2 + 1 < r ^ 2) {d : ZMod n}
    {d' : ZMod p} (h : kroneckerHom e (specialUnitaryCentre n d, z') = specialUnitaryCentre p d')
    {x : SpecialUnitaryModuli g n d} :
    combineModuli h σ x ∈ irreducibleModuli g p d' ↔ x ∈ irreducibleModuli g n d := by
  induction x using Quotient.inductionOn' with | _ ρ
  exact ⟨fun h1 => ⟨ρ, (hσ.isIrreducible_combine hr h).1
      (FurtherTheory.Faithful.isIrreducible_of_mk_mem h1), rfl⟩,
    fun h1 => ⟨_, (hσ.isIrreducible_combine hr h).2
      (FurtherTheory.Faithful.isIrreducible_of_mk_mem h1), rfl⟩⟩

end Moduli

end TwistedModuli
