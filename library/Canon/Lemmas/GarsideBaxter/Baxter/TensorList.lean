import Canon.QuantumGroup.QuantumAffineBorelClasses
import Mathlib.LinearAlgebra.Multilinear.Curry

/-!
# Tensor products of lists of modules over the Borel algebra

A tensor product of `n + 1` modules is a tensor product of the first with a tensor product of the
others, and tensor products of a family are isomorphic to one another. So a quantity that is
multiplicative on binary tensor products is multiplicative on finite ones.

## Main statements

* `GarsideBaxter.Baxter.nonempty_equiv_of_isTensorProduct`
* `GarsideBaxter.Baxter.isTensorProduct_cons`
* `GarsideBaxter.Baxter.exists_isTensorProduct_of_binary`
* `GarsideBaxter.Baxter.eq_prod_of_isTensorProduct`
-/

open Module TensorProduct QuantumGroup QuantumGroup.QuantumAffine
open scoped ModuleCat

namespace GarsideBaxter.Baxter

section consEquiv

variable {n : ℕ} (s : Fin (n + 1) → Type*) [∀ r, AddCommGroup (s r)] [∀ r, Module ℂ (s r)]

/-- The multilinear map that splits off the first vector. -/
noncomputable def consMultilinear :
    MultilinearMap ℂ s (s 0 ⊗[ℂ] (⨂[ℂ] r : Fin n, s r.succ)) where
  toFun v := v 0 ⊗ₜ PiTensorProduct.tprod ℂ (Fin.tail v)
  map_update_add' {inst} v i x y := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin _)
    induction i using Fin.cases with
    | zero => simp [Fin.tail_update_zero, add_tmul]
    | succ i =>
      simp only [Fin.tail_update_succ, MultilinearMap.map_update_add, tmul_add,
        Function.update_of_ne (Fin.succ_ne_zero i).symm]
  map_update_smul' {inst} v i c x := by
    obtain rfl := Subsingleton.elim inst (instDecidableEqFin _)
    induction i using Fin.cases with
    | zero => simp [Fin.tail_update_zero, smul_tmul']
    | succ i =>
      simp only [Fin.tail_update_succ, MultilinearMap.map_update_smul, tmul_smul,
        Function.update_of_ne (Fin.succ_ne_zero i).symm]

/-- A tensor product of `n + 1` spaces is the first tensored with the product of the others. -/
noncomputable def consEquiv :
    (⨂[ℂ] r, s r) ≃ₗ[ℂ] s 0 ⊗[ℂ] (⨂[ℂ] r : Fin n, s r.succ) :=
  LinearEquiv.ofLinearMap (PiTensorProduct.lift (consMultilinear s))
    (TensorProduct.lift (PiTensorProduct.lift.toLinearMap ∘ₗ
      (PiTensorProduct.tprod ℂ (s := s)).curryLeft))
    (by
      ext a v
      simp [consMultilinear])
    (by
      ext v
      simp [consMultilinear])

/-- The value of `consEquiv` on a pure tensor. -/
theorem consEquiv_tprod (v : (r : Fin (n + 1)) → s r) :
    consEquiv s (PiTensorProduct.tprod ℂ v) = v 0 ⊗ₜ PiTensorProduct.tprod ℂ (Fin.tail v) :=
  PiTensorProduct.lift.tprod _

end consEquiv

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- A linear map that commutes with the generators commutes with the Borel algebra. -/
theorem map_smul_of_generators {M N : ModuleCat.{0} (borel C q)} (f : M →ₗ[ℂ] N)
    (hk : ∀ s i v, f (Borel.k C q s i • v) = Borel.k C q s i • f v)
    (he : ∀ i v, f (Borel.e C q i • v) = Borel.e C q i • f v)
    (h0 : ∀ l j (h : IsHighestRootPath C l j) v,
      f ((⟨toLoop C q (eZero C q l j),
          Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) • v) =
        (⟨toLoop C q (eZero C q l j),
          Algebra.subset_adjoin (Or.inr (Or.inr ⟨l, j, h, rfl⟩))⟩ : borel C q) • f v)
    (b : borel C q) (v : M) : f (b • v) = b • f v := by
  obtain ⟨b, hb⟩ := b
  revert v
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, h, rfl⟩
    · exact hk s i
    · exact he i
    · exact h0 l j h
  | algebraMap r =>
    intro v
    change f (algebraMap ℂ (borel C q) r • v) = algebraMap ℂ (borel C q) r • f v
    rw [algebraMap_smul, algebraMap_smul, map_smul]
  | add x y hx hy ihx ihy =>
    intro v
    change f (((⟨x, hx⟩ : borel C q) + ⟨y, hy⟩) • v) = ((⟨x, hx⟩ : borel C q) + ⟨y, hy⟩) • f v
    rw [add_smul, add_smul, map_add, ihx, ihy]
  | mul x y hx hy ihx ihy =>
    intro v
    change f (((⟨x, hx⟩ : borel C q) * ⟨y, hy⟩) • v) = ((⟨x, hx⟩ : borel C q) * ⟨y, hy⟩) • f v
    rw [mul_smul, mul_smul, ihx, ihy]

/-- Two tensor products of the same family are isomorphic. -/
theorem nonempty_equiv_of_isTensorProduct {n : ℕ} {M : Fin n → ModuleCat.{0} (borel C q)}
    {T T' : ModuleCat.{0} (borel C q)} (hT : Borel.IsTensorProduct C q M T)
    (hT' : Borel.IsTensorProduct C q M T') : Nonempty (T ≃ₗ[borel C q] T') := by
  obtain ⟨φ, hφ⟩ := hT
  obtain ⟨ψ, hψ⟩ := hT'
  set f : T ≃ₗ[ℂ] T' := φ.symm.trans ψ
  have hspan : ∀ {g g' : (⨂[ℂ] r, M r) →ₗ[ℂ] T'},
      (∀ v, g (PiTensorProduct.tprod ℂ v) = g' (PiTensorProduct.tprod ℂ v)) → ∀ x, g x = g' x :=
    fun h x => LinearMap.congr_fun (PiTensorProduct.ext (MultilinearMap.ext h)) x
  have key : ∀ b : borel C q, (∀ v, f (b • φ (PiTensorProduct.tprod ℂ v)) =
      b • ψ (PiTensorProduct.tprod ℂ v)) → ∀ x, f (b • x) = b • f x := fun b h x => by
    obtain ⟨y, rfl⟩ := φ.surjective x
    refine (hspan (g := f.toLinearMap ∘ₗ Algebra.lsmul ℂ ℂ T b ∘ₗ φ.toLinearMap)
      (g' := Algebra.lsmul ℂ ℂ T' b ∘ₗ ψ.toLinearMap) h y).trans ?_
    simp [f]
  have hf : ∀ v, f (φ (PiTensorProduct.tprod ℂ v)) = ψ (PiTensorProduct.tprod ℂ v) := by simp [f]
  exact ⟨{ f with
    map_smul' := map_smul_of_generators (f : T →ₗ[ℂ] T')
      (fun s i => key _ fun v => by rw [(hφ v).1, (hψ v).1, hf])
      (fun i => key _ fun v => by rw [(hφ v).2.1, (hψ v).2.1, map_sum]; simp only [hf])
      (fun l j h => key _ fun v => by
        rw [(hφ v).2.2 l j h, (hψ v).2.2 l j h, map_sum]; simp only [hf]) }⟩

/-- **Splitting off the first factor.** A tensor product of `M 0` and of a tensor product of the
other factors is a tensor product of the family. -/
theorem isTensorProduct_cons {n : ℕ} {M : Fin (n + 1) → ModuleCat.{0} (borel C q)}
    {T' T : ModuleCat.{0} (borel C q)}
    (hT' : Borel.IsTensorProduct C q (fun r : Fin n => M r.succ) T')
    (hT : Borel.IsTensorProduct C q ![M 0, T'] T) : Borel.IsTensorProduct C q M T := by
  obtain ⟨ψ, hψ⟩ := hT'
  obtain ⟨φ, hφ⟩ := hT
  let S : Fin 2 → Type := fun r => ↥(![M 0, T'] r)
  let pair : M 0 ⊗[ℂ] T' ≃ₗ[ℂ] ⨂[ℂ] r, ↥(![M 0, T'] r) :=
    (TensorProduct.congr (LinearEquiv.refl ℂ _)
      (PiTensorProduct.subsingletonEquiv (s := fun r : Fin 1 => S r.succ) (0 : Fin 1)).symm).trans
      (consEquiv S).symm
  have hpair : ∀ a b, pair (a ⊗ₜ b) = PiTensorProduct.tprod ℂ (s := S)
      (Fin.cons a (Fin.cons b isEmptyElim)) := fun a b => by
    refine ((consEquiv S).eq_symm_apply.mpr ?_).symm
    rw [consEquiv_tprod]
    change _ = a ⊗ₜ[ℂ]
      (PiTensorProduct.subsingletonEquiv (s := fun r : Fin 1 => S r.succ) (0 : Fin 1)).symm b
    congr 1
    exact (LinearEquiv.eq_symm_apply _).2
      (PiTensorProduct.subsingletonEquiv_apply_tprod (s := fun r : Fin 1 => S r.succ) 0 _)
  let χ : (⨂[ℂ] r, M r) ≃ₗ[ℂ] T :=
    ((consEquiv fun r => ↥(M r)).trans
      ((TensorProduct.congr (LinearEquiv.refl ℂ _) ψ).trans pair)).trans φ
  have hχ : ∀ v, χ (PiTensorProduct.tprod ℂ v) = φ (PiTensorProduct.tprod ℂ (s := S)
      (Fin.cons (v 0) (Fin.cons (ψ (PiTensorProduct.tprod ℂ (Fin.tail v))) isEmptyElim))) :=
    fun v => by
      simp only [χ, LinearEquiv.trans_apply, consEquiv_tprod, TensorProduct.congr_tmul,
        LinearEquiv.refl_apply, hpair]
  have hlin : ∀ (a : M 0) {ι : Type} [Fintype ι] (b : ι → T'),
      φ (PiTensorProduct.tprod ℂ (s := S) (Fin.cons a (Fin.cons (∑ t, b t) isEmptyElim))) =
        ∑ t, φ (PiTensorProduct.tprod ℂ (s := S) (Fin.cons a (Fin.cons (b t) isEmptyElim))) :=
    fun a ι _ b => (congrArg φ ((hpair a _).symm.trans
      ((congrArg pair (TensorProduct.tmul_sum a _ _)).trans (map_sum pair _ _)))).trans
        ((map_sum φ _ _).trans (Finset.sum_congr rfl fun t _ => congrArg φ (hpair a (b t))))
  refine ⟨χ, fun v => ⟨fun s i => ?_, fun i => ?_, fun l j h => ?_⟩⟩
  · rw [hχ, hχ, (hφ _).1]
    congr 2
    funext r
    fin_cases r
    · rfl
    · exact (hψ _).1 s i
  · rw [hχ, (hφ _).2.1, Fin.sum_univ_two, Fin.sum_univ_succ]
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [hχ]
      congr 2
      refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
      exact congrArg (fun w => ψ (PiTensorProduct.tprod ℂ w)) (funext fun t => by simp [Fin.tail])
    · rw [Finset.sum_congr rfl fun t _ => hχ _]
      refine Eq.trans ?_ (hlin (Borel.k C q 1 i • v 0) _)
      congr 2
      refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
      exact ((hψ _).2.1 i).trans (Finset.sum_congr rfl fun t _ =>
        congrArg (fun w => ψ (PiTensorProduct.tprod ℂ w)) (funext fun u => by simp [Fin.tail]))
  · rw [hχ, (hφ _).2.2 l j h, Fin.sum_univ_two, Fin.sum_univ_succ]
    refine congr_arg₂ (· + ·) ?_ ?_
    · rw [hχ]
      congr 2
      refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
      exact congrArg (fun w => ψ (PiTensorProduct.tprod ℂ w)) (funext fun t => by simp [Fin.tail])
    · rw [Finset.sum_congr rfl fun t _ => hχ _]
      refine Eq.trans ?_ (hlin (Borel.kZero C q 1 • v 0) _)
      congr 2
      refine funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩)
      exact ((hψ _).2.2 l j h).trans (Finset.sum_congr rfl fun t _ =>
        congrArg (fun w => ψ (PiTensorProduct.tprod ℂ w)) (funext fun u => by simp [Fin.tail]))

/-- Finite tensor products exist, with a property that passes from the factors to binary products
and holds of empty ones, as soon as binary and empty ones do. -/
theorem exists_isTensorProduct_of_binary (P : ModuleCat.{0} (borel C q) → Prop)
    (h0 : ∀ M : Fin 0 → ModuleCat.{0} (borel C q), ∃ T, Borel.IsTensorProduct C q M T ∧ P T)
    (h2 : ∀ A B, P A → P B → ∃ T, Borel.IsTensorProduct C q ![A, B] T ∧ P T) :
    ∀ (n : ℕ) (M : Fin n → ModuleCat.{0} (borel C q)), (∀ r, P (M r)) →
      ∃ T, Borel.IsTensorProduct C q M T ∧ P T := by
  intro n
  induction n with
  | zero => exact fun M _ => h0 M
  | succ n ih =>
    intro M hM
    obtain ⟨T', hT', hP'⟩ := ih (fun r => M r.succ) fun r => hM r.succ
    obtain ⟨T, hT, hP⟩ := h2 _ _ (hM 0) hP'
    exact ⟨T, isTensorProduct_cons hT' hT, hP⟩

/-- An invariant that is multiplicative on binary tensor products of objects with property `P`
takes the product of its values on a finite one. -/
theorem eq_prod_of_isTensorProduct {R : Type*} [CommMonoid R]
    (P : ModuleCat.{0} (borel C q) → Prop) (f : ModuleCat.{0} (borel C q) → R)
    (hf : ∀ {A B : ModuleCat.{0} (borel C q)}, Nonempty (A ≃ₗ[borel C q] B) → f A = f B)
    (h0 : ∀ M : Fin 0 → ModuleCat.{0} (borel C q), ∃ T, Borel.IsTensorProduct C q M T ∧ P T)
    (hf0 : ∀ (M : Fin 0 → ModuleCat.{0} (borel C q)) T, Borel.IsTensorProduct C q M T → f T = 1)
    (h2 : ∀ A B, P A → P B → ∃ T, Borel.IsTensorProduct C q ![A, B] T ∧ P T)
    (hf2 : ∀ A B T, P A → P B → Borel.IsTensorProduct C q ![A, B] T → f T = f A * f B) :
    ∀ (n : ℕ) (M : Fin n → ModuleCat.{0} (borel C q)) T, (∀ r, P (M r)) →
      Borel.IsTensorProduct C q M T → f T = ∏ r, f (M r) := by
  intro n
  induction n with
  | zero => exact fun M T _ hT => (hf0 M T hT).trans (Finset.prod_of_isEmpty _).symm
  | succ n ih =>
    intro M T hM hT
    obtain ⟨T', hT', hP'⟩ :=
      exists_isTensorProduct_of_binary P h0 h2 n (fun r => M r.succ) fun r => hM r.succ
    obtain ⟨T₂, hT₂, -⟩ := h2 _ _ (hM 0) hP'
    rw [hf (nonempty_equiv_of_isTensorProduct hT (isTensorProduct_cons hT' hT₂)),
      hf2 _ _ _ (hM 0) hP' hT₂, ih _ _ (fun r => hM r.succ) hT', Fin.prod_univ_succ]

end GarsideBaxter.Baxter
