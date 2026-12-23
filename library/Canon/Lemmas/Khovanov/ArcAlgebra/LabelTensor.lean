import Canon.Lemmas.Khovanov.ArcAlgebra.EdgeProduct
import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.BigOperators.Pi

/-!
# Edge maps of a cube of circles as merge-and-multiply maps

The module on the labellings of a finite set of circles by `false` (the unit) and `true` (the
generator) is the tensor power of `A = ℤ[x]/(x²)`.  Read there, the edge map of a merge is the
merge map and that of a split is the merge map followed by the multiplication with the copy of
`1 ⊗ x + x ⊗ 1` on the two new circles, so that composites of edge maps are computed by
`EdgeProduct.push_mul_prod_eq`.
-/

noncomputable section

open scoped TensorProduct
open Finset

namespace LabelTensor

/-- The basis vector of a label. -/
def vec (b : Bool) : DualNumber ℤ := if b then DualNumber.eps else 1

/-- The coefficient of a label. -/
def coeff (b : Bool) : DualNumber ℤ →ₗ[ℤ] ℤ :=
  if b then TrivSqZeroExt.sndHom ℤ ℤ else (TrivSqZeroExt.fstHom ℤ ℤ ℤ).toLinearMap

/-- A dual number is the combination of the two basis vectors with its coefficients. -/
theorem sum_coeff_smul_vec (z : DualNumber ℤ) : ∑ b : Bool, coeff b z • vec b = z := by
  ext <;> simp [coeff, vec, Fintype.univ_bool]

/-- The coefficients of the basis vectors. -/
theorem coeff_vec (b c : Bool) : coeff b (vec c) = if b = c then 1 else 0 := by
  cases b <;> cases c <;> simp [coeff, vec]

/-- The coefficients of a product of basis vectors are the structure constants. -/
theorem coeff_vec_mul (a b c : Bool) :
    coeff c (vec a * vec b) = KhovanovB.CubeCommutes.mulCoeff a b c := by
  cases a <;> cases b <;> cases c <;> simp [coeff, vec, KhovanovB.CubeCommutes.mulCoeff]

/-- The value of the comultiplication at `1`. -/
def comulOne : DualNumber ℤ ⊗[ℤ] DualNumber ℤ :=
  1 ⊗ₜ DualNumber.eps + DualNumber.eps ⊗ₜ 1

/-- The value of the comultiplication at `1` is balanced. -/
theorem isBalanced_comulOne : EdgeProduct.IsBalanced comulOne where
  comm_eq := by simp [comulOne, add_comm]
  left_eq_right z := by
    rw [← sum_coeff_smul_vec z]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_mul_assoc, smul_mul_assoc]
    congr 1
    cases b <;> simp [vec, comulOne, mul_add, DualNumber.eps_mul_eps]

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The element of a labelling. -/
def pure (ℓ : A → Bool) : ⨂[ℤ] _ : A, DualNumber ℤ :=
  PiTensorProduct.tprod ℤ fun a => vec (ℓ a)

/-- The coefficient of a labelling. -/
def evalAt (ℓ : A → Bool) : (⨂[ℤ] _ : A, DualNumber ℤ) →ₗ[ℤ] ℤ :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra ℤ A ℤ).compLinearMap fun a => coeff (ℓ a))

omit [DecidableEq A] in
/-- The coefficient of a labelling in a pure tensor. -/
@[simp]
theorem evalAt_tprod (ℓ : A → Bool) (y : A → DualNumber ℤ) :
    evalAt ℓ (PiTensorProduct.tprod ℤ y) = ∏ a, coeff (ℓ a) (y a) := by
  simp [evalAt]

/-- Every element is the combination of the labellings with its coefficients. -/
theorem sum_evalAt_smul_pure (x : ⨂[ℤ] _ : A, DualNumber ℤ) :
    ∑ ℓ : A → Bool, evalAt ℓ x • pure ℓ = x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    simp only [map_smul, smul_assoc, ← Finset.smul_sum, evalAt_tprod, pure]
    congr 1
    conv_rhs => rw [show y = fun a => ∑ b : Bool, coeff b (y a) • vec b from
      funext fun a => (sum_coeff_smul_vec (y a)).symm, MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun ℓ _ => (MultilinearMap.map_smul_univ _ _ _).symm
  | add x y hx hy => simp only [map_add, add_smul, Finset.sum_add_distrib, hx, hy]

/-- Elements with the same coefficients are equal. -/
theorem ext_evalAt {x y : ⨂[ℤ] _ : A, DualNumber ℤ} (h : ∀ ℓ, evalAt ℓ x = evalAt ℓ y) :
    x = y := by
  rw [← sum_evalAt_smul_pure x, ← sum_evalAt_smul_pure y]
  simp only [h]

omit [DecidableEq A] in
/-- The coefficient of a labelling in the element of a labelling. -/
theorem evalAt_pure (ℓ ℓ' : A → Bool) : evalAt ℓ (pure ℓ') = if ℓ = ℓ' then 1 else 0 := by
  simp only [pure, evalAt_tprod, coeff_vec]
  split_ifs with h
  · simp [h]
  · obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)

omit [DecidableEq A] [Fintype B] in
/-- A merge map on a pure tensor multiplies the factors over each place. -/
theorem push_tprod_eq (h : A → B) (y : A → DualNumber ℤ) :
    EdgeProduct.push ℤ (DualNumber ℤ) h (PiTensorProduct.tprod ℤ y) =
      PiTensorProduct.tprod ℤ fun b => ∏ a with h a = b, y a := by
  rw [EdgeProduct.push_tprod]
  simp only [PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply]
  rw [← PiTensorProduct.tprod_prod]
  congr 1
  funext b
  rw [Finset.prod_apply, Finset.prod_filter]
  exact Finset.prod_congr rfl fun a _ => by simp [Pi.mulSingle_apply, eq_comm]

variable {X : Type*} {f : X → A} {g : X → B} {p q : X}

open KhovanovB.CubeCommutes in
/-- A merge is the merge map. -/
theorem sum_edgeCoeff_smul_of_merge (hfg : Refines f g p q) (hf : Function.Surjective f)
    (hg : Function.Surjective g) [Fintype X] (Δ : Bool → Bool → Bool → ℤ) {h : A → B}
    (hh : ∀ z, h (f z) = g z) (ℓ : A → Bool) :
    ∑ ℓ' : B → Bool, edgeCoeff f g p q mulCoeff Δ ℓ ℓ' • pure ℓ' =
      EdgeProduct.push ℤ (DualNumber ℤ) h (pure ℓ) := by
  refine ext_evalAt fun ℓ' => ?_
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, evalAt_pure, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [pure, push_tprod_eq, evalAt_tprod]
  have hoff : ∀ z, g z ≠ g p →
      (Finset.univ.filter fun a => h a = g z) = {f z} := fun z hz => by
    ext a
    obtain ⟨w, rfl⟩ := hf a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hh, Finset.mem_singleton]
    refine ⟨fun e => ?_, hfg.of_fine_eq⟩
    rcases (hfg.2.2 w z).1 e with e' | ⟨-, e'⟩
    · exact e'
    · exact absurd ((hfg.coarse_eq_iff z).2 e') hz
  have hon : (Finset.univ.filter fun a => h a = g p) = {f p, f q} := by
    ext a
    obtain ⟨w, rfl⟩ := hf a
    simp [hh, hfg.coarse_eq_iff]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (g p)), hon, Finset.prod_pair hfg.1,
    coeff_vec_mul]
  have hrest : ∀ b ∈ Finset.univ.erase (g p), coeff (ℓ' b)
      (∏ a with h a = b, vec (ℓ a)) =
        if ∀ z, g z = b → ℓ' (g z) = ℓ (f z) then 1 else 0 := by
    intro b hb
    obtain ⟨z, rfl⟩ := hg b
    have hz : g z ≠ g p := Finset.ne_of_mem_erase hb
    rw [hoff z hz, Finset.prod_singleton, coeff_vec]
    refine if_congr ⟨fun e w hw => ?_, fun e => e z rfl⟩ rfl rfl
    rcases (hfg.2.2 w z).1 hw with e' | ⟨-, e'⟩
    · rw [hw, e', e]
    · exact absurd ((hfg.coarse_eq_iff z).2 e') hz
  rw [Finset.prod_congr rfl hrest, edgeCoeff, if_neg hfg.1, Finset.prod_boole]
  simp only [mul_ite, mul_one, mul_zero]
  have hiff : (∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)) ↔
      ∀ b ∈ (Finset.univ : Finset B).erase (g p), ∀ z, g z = b → ℓ' (g z) = ℓ (f z) := by
    refine ⟨fun e b hb z hz => ?_, fun e z hzp hzq => ?_⟩
    · have hzp : g z ≠ g p := hz ▸ Finset.ne_of_mem_erase hb
      exact e z (fun e' => hzp (hfg.of_fine_eq e')) fun e' =>
        hzp ((hfg.coarse_eq_iff z).2 (.inr e'))
    · refine e (g z) (Finset.mem_erase.2 ⟨fun e' => ?_, Finset.mem_univ _⟩) z rfl
      rcases (hfg.coarse_eq_iff z).1 e' with e'' | e''
      · exact hzp e''
      · exact hzq e''
  by_cases h : ∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg fun h' => h (hiff.2 h')]

open KhovanovB.CubeCommutes in
/-- A split is the merge map into one of the new circles followed by the multiplication with the
value of the comultiplication at `1` on the two new circles. -/
theorem sum_edgeCoeff_smul_of_split (hgf : Refines g f p q) (hf : Function.Surjective f)
    (hg : Function.Surjective g) [Fintype X] (m : Bool → Bool → Bool → ℤ) {s : A → B}
    (hs : ∀ z, f z ≠ f p → s (f z) = g z) (hsp : s (f p) = g p) (ℓ : A → Bool) :
    ∑ ℓ' : B → Bool, edgeCoeff f g p q m comulCoeff ℓ ℓ' • pure ℓ' =
      EdgeProduct.push ℤ (DualNumber ℤ) s (pure ℓ) * EdgeProduct.edge comulOne (g p, g q) := by
  refine ext_evalAt fun ℓ' => ?_
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, evalAt_pure, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]
  rw [pure, push_tprod_eq]
  simp only [EdgeProduct.edge, comulOne, map_add, Algebra.TensorProduct.productMap_apply_tmul,
    PiTensorProduct.singleAlgHom_apply, MonoidHom.mulSingle_apply,
    Pi.mulSingle_one, mul_add, PiTensorProduct.tprod_mul_tprod, one_mul, mul_one]
  rw [evalAt_tprod, evalAt_tprod]
  have hon : (Finset.univ.filter fun a => s a = g p) = {f p} := by
    ext a
    obtain ⟨w, rfl⟩ := hf a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun e => ?_, fun e => e ▸ hsp⟩
    by_contra hw
    exact hw (hgf.of_fine_eq (hs w hw ▸ e : g w = g p))
  have honq : (Finset.univ.filter fun a => s a = g q) = ∅ := by
    ext a
    obtain ⟨w, rfl⟩ := hf a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro e
    by_cases hw : f w = f p
    · exact hgf.1 ((hw ▸ hsp : s (f w) = g p).symm.trans e)
    · exact hw ((hgf.coarse_eq_iff w).2 (.inr (hs w hw ▸ e)))
  have hoff : ∀ z, g z ≠ g p → g z ≠ g q →
      (Finset.univ.filter fun a => s a = g z) = {f z} := fun z hzp hzq => by
    ext a
    obtain ⟨w, rfl⟩ := hf a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hw : f w = f p
    · simp only [hw, hsp]
      refine iff_of_false (Ne.symm hzp) fun e => ?_
      rcases (hgf.coarse_eq_iff z).1 e.symm with h' | h'
      · exact hzp h'
      · exact hzq h'
    · rw [hs w hw]
      refine ⟨hgf.of_fine_eq, fun e => ?_⟩
      rcases (hgf.2.2 w z).1 e with e' | ⟨e', -⟩
      · exact e'
      · exact absurd ((hgf.coarse_eq_iff w).2 e') hw
  have hne : g p ≠ g q := hgf.1
  have hq : g q ∈ (Finset.univ : Finset B).erase (g p) :=
    Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩
  simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ (g p)), ← Finset.mul_prod_erase _ _ hq,
    Pi.mul_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne, Pi.mulSingle_eq_of_ne hne.symm,
    hon, honq, Finset.prod_empty, Finset.prod_singleton, mul_one, one_mul]
  have hrest : ∀ (u : B), u = g p ∨ u = g q →
      ∀ b ∈ ((Finset.univ : Finset B).erase (g p)).erase (g q),
        coeff (ℓ' b) ((∏ a with s a = b, vec (ℓ a)) *
          (Pi.mulSingle u DualNumber.eps : B → DualNumber ℤ) b) =
        if ∀ z, g z = b → ℓ' (g z) = ℓ (f z) then 1 else 0 := by
    intro u hu b hb
    obtain ⟨z, rfl⟩ := hg b
    have hzq : g z ≠ g q := Finset.ne_of_mem_erase hb
    have hzp : g z ≠ g p := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb)
    rw [hoff z hzp hzq, Finset.prod_singleton,
      Pi.mulSingle_eq_of_ne (by rcases hu with rfl | rfl <;> assumption), mul_one, coeff_vec]
    exact if_congr ⟨fun e w hw => by rw [hw, e, hgf.of_fine_eq hw], fun e => e z rfl⟩ rfl rfl
  rw [Finset.prod_congr rfl (hrest (g q) (.inr rfl)),
    Finset.prod_congr rfl (hrest (g p) (.inl rfl)),
    edgeCoeff, if_pos hgf.2.1, Finset.prod_boole]
  have key : ∀ c a b : Bool, comulCoeff c a b =
      coeff a (vec c) * coeff b DualNumber.eps + coeff a (vec c * DualNumber.eps) * coeff b 1 := by
    intro c a b
    cases c <;> cases a <;> cases b <;> simp [coeff, vec, comulCoeff]
  rw [key]
  simp only [mul_ite, mul_one, mul_zero]
  have hiff : (∀ z, f z ≠ f p → f z ≠ f q → ℓ' (g z) = ℓ (f z)) ↔
      ∀ b ∈ ((Finset.univ : Finset B).erase (g p)).erase (g q),
        ∀ z, g z = b → ℓ' (g z) = ℓ (f z) := by
    refine ⟨fun e b hb z hz => ?_, fun e z hzp _ => ?_⟩
    · subst hz
      have hzp : f z ≠ f p := fun h' => by
        rcases (hgf.coarse_eq_iff z).1 h' with h'' | h''
        · exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hb) h''
        · exact Finset.ne_of_mem_erase hb h''
      exact e z hzp (hgf.2.1 ▸ hzp)
    · refine e (g z) ?_ z rfl
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun e' => hzp ((hgf.coarse_eq_iff z).2 (.inr e')),
        fun e' => hzp (hgf.of_fine_eq e')⟩
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.1 h1) h2
  · exact absurd (hiff.2 h2) h1
  · ring

end LabelTensor
