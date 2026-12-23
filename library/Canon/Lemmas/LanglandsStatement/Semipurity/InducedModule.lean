import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Basic
import Canon.Lemmas.LanglandsStatement.Whittaker.RegularKoszul
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Modules induced along commuting vector fields

Let `ψ : R → D` be a ring map, seen as a right `R`-module structure on `D`, and `w_j` commuting
elements of `D` with `[w_j, ψ a] = ψ (δ_j a)`. An `R`-module `F` with commuting operators obeying
the rule of Leibniz for the `δ_j` gives commuting `D`-linear endomorphisms
`P ⊗ m ↦ P w_j ⊗ m - P ⊗ w_j m` of `D ⊗ F`. When `D` has a basis over `R` of elements `b_β w^α`,
they form a regular family.

## Main results

* `Semipurity.inducedEnd`: the endomorphisms.
* `Semipurity.isRegularFamily_inducedEnd`: their regularity.
-/

universe u

open TensorProduct

noncomputable section

namespace Semipurity

/-- Induction on exponents one step at a time. -/
theorem exponent_induction {e : ℕ} {P : (Fin e →₀ ℕ) → Prop} (h0 : P 0)
    (hsucc : ∀ α j, P α → P (α + Finsupp.single j 1)) (α : Fin e →₀ ℕ) : P α := by
  induction α using Finsupp.induction with
  | zero => exact h0
  | single_add i m α _ hm ih =>
    clear hm
    induction m with
    | zero => rwa [Finsupp.single_zero, zero_add]
    | succ m ihm =>
      have := hsucc _ i ihm
      rwa [add_assoc, add_comm α, ← add_assoc, ← Finsupp.single_add] at this

/-- The monomial of exponent one is the operator. -/
theorem monomialHom_single {D : Type*} [Ring D] {e : ℕ} (op : Fin e → D)
    (h : ∀ i j, Commute (op i) (op j)) (j : Fin e) :
    DifferentialFrame.monomialHom op h (Multiplicative.ofAdd (Finsupp.single j 1)) = op j := by
  show DifferentialFrame.evalCommuting op h
    (MvPolynomial.monomial (Finsupp.single j 1) 1) = op j
  simp [DifferentialFrame.evalCommuting, ← MvPolynomial.X_pow_eq_monomial]

variable {R D : Type u} [CommRing R] [Ring D] {ψ : R →+* D} [Module R D] [SMulCommClass R D D]
  (hright : ∀ (r : R) (P : D), r • P = P * ψ r) {e : ℕ} {w : Fin e → D}
  {δ : Fin e → Derivation ℤ R R} (hw : ∀ j a, w j * ψ a = ψ a * w j + ψ (δ j a))
  {F : Type u} [AddCommGroup F] [Module R F] {wF : Fin e → F →+ F}
  (hwF : ∀ j a m, wF j (a • m) = a • wF j m + δ j a • m)

/-- The two-variable map beneath `inducedEnd`. -/
def inducedPairing (j : Fin e) (w : Fin e → D) (wF : Fin e → F →+ F) : D →+ F →+ D ⊗[R] F where
  toFun P :=
    (TensorProduct.mk R D F (P * w j)).toAddMonoidHom -
      (TensorProduct.mk R D F P).toAddMonoidHom.comp (wF j)
  map_zero' := AddMonoidHom.ext fun m => by
    change (0 * w j) ⊗ₜ[R] m - (0 : D) ⊗ₜ[R] wF j m = 0
    rw [zero_mul, zero_tmul, zero_tmul, sub_zero]
  map_add' P P' := AddMonoidHom.ext fun m => by
    change ((P + P') * w j) ⊗ₜ[R] m - (P + P') ⊗ₜ[R] wF j m =
      ((P * w j) ⊗ₜ[R] m - P ⊗ₜ[R] wF j m) + ((P' * w j) ⊗ₜ[R] m - P' ⊗ₜ[R] wF j m)
    rw [add_mul, add_tmul, add_tmul]
    abel

omit [SMulCommClass R D D] in
include hright hw hwF in
theorem inducedPairing_smul (j : Fin e) (r : R) (P : D) (m : F) :
    inducedPairing (R := R) j w wF (r • P) m = inducedPairing (R := R) j w wF P (r • m) := by
  have h1 : (r • P) * w j = r • (P * w j) - δ j r • P := by
    rw [hright, hright, hright, mul_assoc P (w j), hw, mul_add, ← mul_assoc, add_sub_cancel_right]
  change ((r • P) * w j) ⊗ₜ[R] m - (r • P) ⊗ₜ[R] wF j m =
    (P * w j) ⊗ₜ[R] (r • m) - P ⊗ₜ[R] wF j (r • m)
  rw [h1, hwF, sub_tmul, tmul_add, smul_tmul r (P * w j) m, smul_tmul r P (wF j m),
    smul_tmul (δ j r) P m]
  abel

/-- Right multiplication by a vector field less its action on the coefficients. -/
def inducedEnd (j : Fin e) : (D ⊗[R] F) →ₗ[D] (D ⊗[R] F) where
  toFun := TensorProduct.liftAddHom (inducedPairing (R := R) j w wF)
    (inducedPairing_smul hright hw hwF j)
  map_add' := map_add _
  map_smul' Q x := by
    rw [RingHom.id_apply]
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul P m =>
      change ((Q * P) * w j) ⊗ₜ[R] m - (Q * P) ⊗ₜ[R] wF j m =
        Q • ((P * w j) ⊗ₜ[R] m - P ⊗ₜ[R] wF j m)
      rw [smul_sub, smul_tmul', smul_tmul', smul_eq_mul, smul_eq_mul, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

@[simp]
theorem inducedEnd_tmul (j : Fin e) (P : D) (m : F) :
    inducedEnd hright hw hwF j (P ⊗ₜ[R] m) = (P * w j) ⊗ₜ[R] m - P ⊗ₜ[R] wF j m :=
  rfl

theorem inducedEnd_smul (j : Fin e) (a : R) (x : D ⊗[R] F) :
    inducedEnd hright hw hwF j (a • x) =
      a • inducedEnd hright hw hwF j x - δ j a • x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul P m =>
    rw [← tmul_smul, inducedEnd_tmul, inducedEnd_tmul, hwF, smul_sub, ← tmul_smul, ← tmul_smul,
      ← tmul_smul, tmul_add]
    abel
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]; abel

theorem inducedEnd_comm (hwc : ∀ i j, Commute (w i) (w j))
    (hwFc : ∀ i j m, wF i (wF j m) = wF j (wF i m)) (i j : Fin e) :
    inducedEnd hright hw hwF i ∘ₗ inducedEnd hright hw hwF j =
      inducedEnd hright hw hwF j ∘ₗ inducedEnd hright hw hwF i := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul P m =>
    simp only [LinearMap.comp_apply, inducedEnd_tmul, map_sub]
    rw [hwFc i j, mul_assoc P (w j) (w i), mul_assoc P (w i) (w j), (hwc i j).eq]
    abel
  | add x y hx hy => rw [map_add, hx, hy, map_add]

variable (hwc : ∀ i j, Commute (w i) (w j)) (hwFc : ∀ i j m, wF i (wF j m) = wF j (wF i m))
  {B : Type*} (b : Module.Basis (B × (Fin e →₀ ℕ)) R D)
  (hb : ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w j)

include hwc hwFc hb in
/-- The induced endomorphisms form a regular family. -/
theorem isRegularFamily_inducedEnd :
    CochainComplex.IsRegularFamily (inducedEnd hright hw hwF)
      (⨆ i, LinearMap.range (inducedEnd hright hw hwF i)).mkQ := by
  classical
  let f := inducedEnd hright hw hwF
  let tr : Fin e → B × (Fin e →₀ ℕ) → B × (Fin e →₀ ℕ) :=
    fun j p => (p.1, p.2 + Finsupp.single j 1)
  have htr : ∀ j, Function.Injective (tr j) := fun j p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext h1 (add_right_cancel h2)
  let sh : Fin e → AddMonoid.End ((B × (Fin e →₀ ℕ)) →₀ F) :=
    fun j => Finsupp.mapDomain.addMonoidHom (tr j)
  let pt : Fin e → AddMonoid.End ((B × (Fin e →₀ ℕ)) →₀ F) :=
    fun j => Finsupp.mapRange.addMonoidHom (wF j)
  have hshsingle : ∀ j p m, sh j (Finsupp.single p m) = Finsupp.single (tr j p) m :=
    fun j p m => Finsupp.mapDomain_single
  have hptsingle : ∀ j p m, pt j (Finsupp.single p m) = Finsupp.single p (wF j m) :=
    fun j p m => Finsupp.mapRange_single (hf := map_zero (wF j))
  have hsh : ∀ i j, Commute (sh i) (sh j) := fun i j => Finsupp.addHom_ext fun p m => by
    change sh i (sh j (Finsupp.single p m)) = sh j (sh i (Finsupp.single p m))
    simp only [hshsingle, tr, add_assoc, add_comm (Finsupp.single i 1)]
  have hpt : ∀ i j, Commute (pt i) (pt j) := fun i j => Finsupp.addHom_ext fun p m => by
    change pt i (pt j (Finsupp.single p m)) = pt j (pt i (Finsupp.single p m))
    simp only [hptsingle, hwFc i j]
  have hshpt : ∀ i j, Commute (sh i) (pt j) := fun i j => Finsupp.addHom_ext fun p m => by
    change sh i (pt j (Finsupp.single p m)) = pt j (sh i (Finsupp.single p m))
    simp only [hshsingle, hptsingle]
  have hS : ∀ i j, Commute (sh i + pt i) (sh j + pt j) := fun i j =>
    ((hsh i j).add_right (hshpt i j)).add_left ((hshpt j i).symm.add_right (hpt i j))
  let S := DifferentialFrame.monomialHom (fun j => sh j + pt j) hS
  let fE : Fin e → AddMonoid.End (D ⊗[R] F) := fun j => (f j).toAddMonoidHom
  have hfE : ∀ i j, Commute (fE i) (fE j) := fun i j => AddMonoidHom.ext fun x =>
    LinearMap.congr_fun (inducedEnd_comm hright hw hwF hwc hwFc i j) x
  let P := DifferentialFrame.monomialHom fE hfE
  let E := (TensorProduct.equivFinsuppOfBasisLeft (N := F) b).toAddEquiv
  -- the two changes of normal form
  let Θ' : (D ⊗[R] F) →+ ((B × (Fin e →₀ ℕ)) →₀ F) :=
    (Finsupp.liftAddHom fun p : B × (Fin e →₀ ℕ) =>
      (S (Multiplicative.ofAdd p.2)).comp (Finsupp.singleAddHom (p.1, 0))).comp E.toAddMonoidHom
  let Θ : ((B × (Fin e →₀ ℕ)) →₀ F) →+ (D ⊗[R] F) :=
    Finsupp.liftAddHom fun p => (P (Multiplicative.ofAdd p.2)).comp
      (TensorProduct.mk R D F (b (p.1, 0))).toAddMonoidHom
  have hE : ∀ p m, E (b p ⊗ₜ[R] m) = Finsupp.single p m := fun p m => by
    change TensorProduct.equivFinsuppOfBasisLeft b (b p ⊗ₜ[R] m) = _
    rw [TensorProduct.equivFinsuppOfBasisLeft_apply_tmul, Module.Basis.repr_self,
      Finsupp.mapRange_single, one_smul]
  have hΘ' : ∀ p m, Θ' (b p ⊗ₜ[R] m) =
      S (Multiplicative.ofAdd p.2) (Finsupp.single (p.1, 0) m) := fun p m => by
    change Finsupp.liftAddHom _ (E (b p ⊗ₜ[R] m)) = _
    rw [hE, Finsupp.liftAddHom_apply_single]
    rfl
  have hsingle : ∀ x : D ⊗[R] F, ∀ Q : (D ⊗[R] F) → Prop, Q 0 → (∀ a c, Q a → Q c → Q (a + c)) →
      (∀ p m, Q (b p ⊗ₜ[R] m)) → Q x := fun x Q h0 hadd hs => by
    obtain ⟨s, rfl⟩ := E.symm.surjective x
    induction s using Finsupp.induction_linear with
    | zero => simpa using h0
    | add s t hs ht => rw [map_add]; exact hadd _ _ hs ht
    | single p m => rw [← hE, E.symm_apply_apply]; exact hs p m
  have hinter : ∀ j x, Θ' (f j x) = sh j (Θ' x) := fun j x => by
    refine hsingle x (fun x => Θ' (f j x) = sh j (Θ' x)) (by simp only [map_zero])
      (fun a c ha hc => by simp only [map_add, ha, hc]) fun p m => ?_
    obtain ⟨β, α⟩ := p
    rw [inducedEnd_tmul, ← hb, map_sub, hΘ', hΘ', hΘ', ofAdd_add, map_mul, monomialHom_single]
    change S _ (sh j (Finsupp.single (β, 0) m) + pt j (Finsupp.single (β, 0) m)) - _ = _
    rw [map_add, hptsingle, add_sub_cancel_right]
    have hcomm : Commute (S (Multiplicative.ofAdd α)) (sh j) := by
      induction α using exponent_induction with
      | h0 => rw [ofAdd_zero, map_one]; exact Commute.one_left _
      | hsucc α i ih =>
        rw [ofAdd_add, map_mul, monomialHom_single]
        exact ih.mul_left ((hsh i j).add_left (hshpt j i).symm)
    exact DFunLike.congr_fun hcomm.eq _
  have hΘf : ∀ j s, Θ (sh j s) = f j (Θ s) := fun j s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht]
    | single p m =>
      rw [hshsingle]
      simp only [Θ, Finsupp.liftAddHom_apply_single, tr]
      rw [add_comm p.2, ofAdd_add, map_mul, monomialHom_single]
      rfl
  have hΘ : ∀ p m, Θ (Finsupp.single p m) = P (Multiplicative.ofAdd p.2) (b (p.1, 0) ⊗ₜ[R] m) :=
    fun p m => Finsupp.liftAddHom_apply_single _ p m
  have hP0 : P (Multiplicative.ofAdd 0) = 1 := by rw [ofAdd_zero, map_one]
  have hS0 : S (Multiplicative.ofAdd 0) = 1 := by rw [ofAdd_zero, map_one]
  have hleft : ∀ s, Θ' (Θ s) = s := fun s => by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add s t hs ht => rw [map_add, map_add, hs, ht]
    | single p m =>
      obtain ⟨β, α⟩ := p
      induction α using exponent_induction with
      | h0 => rw [hΘ, hP0, AddMonoid.End.one_apply, hΘ', hS0, AddMonoid.End.one_apply]
      | hsucc α j ih =>
        rw [← hshsingle j (β, α) m, hΘf, hinter, ih]
  have hright' : Function.Surjective Θ := fun x => by
    refine hsingle x (fun x => ∃ s, Θ s = x) ⟨0, map_zero _⟩ ?_ ?_
    · rintro _ _ ⟨s, rfl⟩ ⟨t, rfl⟩
      exact ⟨s + t, map_add _ _ _⟩
    rintro ⟨β, α⟩
    induction α using exponent_induction with
    | h0 => exact fun m => ⟨Finsupp.single (β, 0) m, by rw [hΘ, hP0, AddMonoid.End.one_apply]⟩
    | hsucc α j ih =>
      intro m
      obtain ⟨s, hs⟩ := ih m
      obtain ⟨t, ht⟩ := ih (wF j m)
      refine ⟨sh j s + t, ?_⟩
      rw [map_add, hΘf, hs, ht, inducedEnd_tmul, ← hb, sub_add_cancel]
  have hmem : ∀ (p : Fin e → Prop) x, x ∈ (⨆ i : {i // p i}, LinearMap.range (f i.1)) ↔
      ∀ q, Θ' x q ≠ 0 → ∃ i, p i ∧ q.2 i ≠ 0 := by
    intro p x
    constructor
    · intro hx
      induction hx using Submodule.iSup_induction' with
      | mem i y hy =>
        obtain ⟨z, rfl⟩ := hy
        intro q hq
        refine ⟨i.1, i.2, fun h => hq ?_⟩
        rw [hinter]
        refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨q', rfl⟩
        simp [tr] at h
      | zero => simp
      | add a c _ _ ha hc =>
        intro q hq
        rw [map_add, Finsupp.add_apply] at hq
        by_cases h : Θ' a q = 0
        · exact hc q fun h' => hq (by rw [h, h', add_zero])
        · exact ha q h
    · intro h
      obtain ⟨s, rfl⟩ := hright' x
      rw [hleft] at h
      rw [← s.sum_single, map_finsuppSum]
      refine Submodule.sum_mem _ fun q hq => ?_
      obtain ⟨i, hi, hqi⟩ := h q (Finsupp.mem_support_iff.1 hq)
      refine Submodule.mem_iSup_of_mem ⟨i, hi⟩
        ⟨Θ (Finsupp.single (q.1, q.2 - Finsupp.single i 1) (s q)), ?_⟩
      change f i (Θ _) = Θ _
      rw [← hΘf, hshsingle]
      simp only [tr]
      rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hqi))]
  refine ⟨Submodule.mkQ_surjective _, Submodule.ker_mkQ _, fun j x hx => ?_⟩
  rw [hmem] at hx ⊢
  intro q hq
  obtain ⟨i, hi, hqi⟩ := hx (tr j q) (by
    rw [hinter]
    exact fun h => hq ((Finsupp.mapDomain_apply (htr j) (Θ' x) q).symm.trans h))
  refine ⟨i, hi, ?_⟩
  simpa [tr, Finsupp.single_eq_of_ne hi.ne] using hqi

end Semipurity
