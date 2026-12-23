/-
The central character of the quantised quiver algebra.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.EdgeQDet
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.LoopQDet
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.CentralCharacter.SplitQDet

/-!
# The central character of the quantised quiver variety

The quantum determinants of the moment matrices at the vertices of a quiver have a power of `q` as
their product.  So the scalars by which the moment matrices act on a vector satisfy one equation.

* `FurtherProofs.QuiverAzumaya.hasMomentQDet`: the product of the quantum determinants.
* `FurtherProofs.QuiverAzumaya.prod_pow_eq_of_isLocalizedFamily`: the equation for the scalars.
* `FurtherProofs.QuiverAzumaya.prod_pow_eq_of_one_notMem`: the same when the left ideal of the
  reduction is not everything.
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius QuantumGroup.BraidedCopies
  FurtherTheory.QuiverAzumaya SourceTargetQuiver

namespace FurtherProofs.QuiverAzumaya

section Scalars

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {ι : Type*} {n : ι → ℕ}
  {φ : ∀ v, Matrix (Fin (n v)) (Fin (n v)) B} {ξ : ι → k} {l : List ι} {c : k}

/-- If the product of the quantum determinants of some matrices is a number, then the scalars by
which the matrices act on a vector have a product of powers equal to it. -/
theorem prod_pow_eq_of_prod_reflectionQDet {M : Type*} [AddCommGroup M] [Module k M] [Module B M]
    [IsScalarTower k B M] {w : M} (hw : w ≠ 0)
    (hφ : (l.map fun v => reflectionQDet q (φ v)).prod = algebraMap k B c)
    (h : ∀ v i j, φ v i j • w = (1 : Matrix (Fin (n v)) (Fin (n v)) k) i j • ξ v • w) :
    (l.map fun v => ξ v ^ n v).prod = c := by
  refine smul_left_injective k hw ?_
  change (l.map fun v => ξ v ^ n v).prod • w = c • w
  rw [← algebraMap_smul B c, ← hφ]
  clear hφ
  induction l with
  | nil => rw [List.map_nil, List.map_nil, List.prod_nil, List.prod_nil, one_smul, one_smul]
  | cons v l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, mul_comm, mul_smul,
      mul_smul, ← ih, smul_comm (reflectionQDet q (φ v)), reflectionQDet_smul (h v)]

/-- The same for a left ideal that contains the differences of the matrices and the scalars. -/
theorem prod_pow_eq_of_one_notMem_ideal {I : Submodule B B} (hI : 1 ∉ I)
    (hφ : (l.map fun v => reflectionQDet q (φ v)).prod = algebraMap k B c)
    (h : ∀ v i j, (φ v - ξ v • 1) i j ∈ I) : (l.map fun v => ξ v ^ n v).prod = c := by
  refine prod_pow_eq_of_prod_reflectionQDet (M := B ⧸ I) (w := Submodule.Quotient.mk 1)
    (fun e => hI ((Submodule.Quotient.mk_eq_zero _).1 e)) hφ fun v i j => ?_
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul,
    Submodule.Quotient.eq]
  convert h v i j using 1
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

end Scalars

section All

variable {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] [Fintype Q.I₀] [LinearOrder Q.I₁]
  [Fintype Q.I₁] (d : Q.I₀ → ℕ)

include hℓ hℓ1 hq

omit [Fintype Q.I₀] in
/-- **The product of the quantum determinants of the moment matrices.** -/
theorem hasMomentQDet : HasMomentQDet q Q d :=
  hasMomentQDet_of_arrows (fun _ _ => hasEdgeQDet hℓ hℓ1 hq _ _)
    fun _ _ => (hasEdgeQDet hℓ hℓ1 hq _ _).loop hℓ hℓ1 hq

/-- **The central character**: if the moment matrices of a localised family of matrices act on a
vector as scalars, then these have a power of `q` as their product. -/
theorem prod_pow_eq_of_isLocalizedFamily {B : Type} [Ring B] [Algebra ℂ B]
    {G : Q.MatrixFamily d B} {Gs Gt} (hG : IsLocalizedFamily q G Gs Gt) {M : Type*} [AddCommGroup M]
    [Module ℂ M] [Module B M] [IsScalarTower ℂ B M] {ξ : Q.I₀ → ℂ} {w : M} (hw : w ≠ 0)
    (h : ∀ v i j, momentProduct ((q : ℂ) - ↑q⁻¹) G Gs Gt v i j • w =
      (1 : Matrix (Fin (d v)) (Fin (d v)) ℂ) i j • ξ v • w) :
    ∏ v, ξ v ^ d v = (q : ℂ) ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) := by
  rw [← Finset.prod_map_toList]
  exact prod_pow_eq_of_prod_reflectionQDet hw (hasMomentQDet hℓ hℓ1 hq Q d _ _ _ _ hG
    Finset.univ.toList (Finset.nodup_toList _) fun v => Finset.mem_toList.2 (Finset.mem_univ v)) h

/-- The same when the left ideal of the quantum Hamiltonian reduction is not everything. -/
theorem prod_pow_eq_of_one_notMem {ξ : Q.I₀ → ℂ}
    (h : (1 : DetLocalizedQuantumQuiverAlgebra q Q d) ∉
      DetLocalizedQuantumQuiverAlgebra.momentIdeal q Q d ξ) :
    ∏ v, ξ v ^ d v = (q : ℂ) ^ (2 * ∑ e, d (Q.s e) * d (Q.t e)) := by
  rw [← Finset.prod_map_toList]
  exact prod_pow_eq_of_one_notMem_ideal h (hasMomentQDet hℓ hℓ1 hq Q d _ _ _ _
    DetLocalizedQuantumQuiverAlgebra.isLocalizedFamily_gen Finset.univ.toList
    (Finset.nodup_toList _) fun v => Finset.mem_toList.2 (Finset.mem_univ v))
    fun v i j => Submodule.subset_span
      ⟨v, i, j, by rw [DetLocalizedQuantumQuiverAlgebra.momentMap_eq]⟩

end All

end FurtherProofs.QuiverAzumaya

end
