/-
Categories with the fusion rule of one row: the order of the parameter of the braiding.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.RowChain
import Canon.Lemmas.KazhdanWenzl.PartialTrace
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleValue
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The root of unity of a fusion rule of one row

Let `S 0 ≅ 𝟙`, …, `S M` have the fusion rule of one row and let `d` be the loop value of `S 1`.
The partial trace of the projection of `S j ⊗ S 1` to `S (j + 1)` is a scalar `t j`, with
`t 0 = d`, `t (j + 1) = d - (t j)⁻¹` and `t M = 0`.

* `TubaWenzl.isPrimitiveRoot_of_loop_recursion`: for `d = -(x + x⁻¹)` this recursion makes `x ^ 2`
  a primitive root of unity of order `M + 2`.
* `TubaWenzl.IsRowChain.isPrimitiveRoot`: this order for the parameter of the braiding.
* `TubaWenzl.IsRowChain.exists_isKauffmanQuotient`: the category is the quotient of the Kauffman
  category of `Sp(2)` at a root of unity `a`, `(a ^ 2) ^ 2` of order `M + 2`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat KazhdanWenzl Module
open BraidRep (tensorPow)

namespace TubaWenzl

universe w v u

/-- The recursion `t (j + 1) = d - (t j)⁻¹` from `t 0 = d = -(x + x⁻¹)`, zero for the first time
at `M`, makes `x ^ 2` a primitive root of unity of order `M + 2`. -/
theorem isPrimitiveRoot_of_loop_recursion {k : Type w} [Field k] [CharZero k] {x d : k}
    (hx : x ≠ 0) (hd : d = -(x + x⁻¹)) {M : ℕ} {t : ℕ → k} (h0 : t 0 = d)
    (hsucc : ∀ j, j < M → t (j + 1) = d - (t j)⁻¹) (hne : ∀ j, j < M → t j ≠ 0)
    (hM : t M = 0) : IsPrimitiveRoot (x ^ 2) (M + 2) := by
  have h1 : x ^ 2 ≠ 1 := fun h1 => by
    have hxi : x⁻¹ = x := inv_eq_of_mul_eq_one_right (by rw [← sq, h1])
    have key : ∀ j ≤ M, t j * (j + 1 : ℕ) = -((j + 2 : ℕ) * x) := by
      intro j hj
      induction j with
      | zero => rw [h0, hd, hxi]; push_cast; ring
      | succ j ih =>
        have e := ih (by omega)
        have ht := hne j (by omega)
        rw [hsucc j (by omega), hd, hxi]
        push_cast at e ⊢
        field_simp
        linear_combination (-x) * e + ((j : k) + 2) * h1
    have e := key M le_rfl
    rw [hM, zero_mul, eq_comm, neg_eq_zero, mul_eq_zero] at e
    exact e.elim (Nat.cast_ne_zero.2 (by omega)) hx
  have key : ∀ j ≤ M, (x ^ 2) ^ (j + 1) ≠ 1 ∧
      t j * (x * ((x ^ 2) ^ (j + 1) - 1)) = -((x ^ 2) ^ (j + 2) - 1) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨by simpa using h1, ?_⟩
      rw [h0, hd]
      field_simp
      ring
    | succ j ih =>
      obtain ⟨hj1, e⟩ := ih (by omega)
      have ht := hne j (by omega)
      refine ⟨fun h2 => ?_, ?_⟩
      · rw [show j + 1 + 1 = j + 2 from rfl] at h2
        rw [h2, sub_self, neg_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero] at e
        exact e.elim ht fun e => e.elim hx hj1
      · rw [hsucc j (by omega), hd]
        field_simp
        linear_combination (-x) * e
  refine (IsPrimitiveRoot.iff (by omega)).2 ⟨?_, fun l hl0 hl => ?_⟩
  · obtain ⟨-, e⟩ := key M le_rfl
    rw [hM, zero_mul, eq_comm, neg_eq_zero, sub_eq_zero] at e
    exact e
  · obtain ⟨i, rfl⟩ : ∃ i, l = i + 1 := ⟨l - 1, by omega⟩
    exact (key i (by omega)).1

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsAlgClosed k] [IsTensor k C] [IsSemisimple C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {S : ℕ → C} {M : ℕ} {p : ExactPairing (S 1) (S 1)} {d : k}

namespace IsRowChain

omit [Field k] [Linear k C] [IsAlgClosed k] [IsTensor k C] [BraidedCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A morphism that fixes every morphism from a simple object of the row is the identity. -/
theorem eq_id_of_forall (h : IsRowChain S M) {T : C} (f : T ⟶ T)
    (hf : ∀ l ≤ M, ∀ q : S l ⟶ T, q ≫ f = q) : f = 𝟙 T := by
  obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject T
  calc f = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv ≫ f := by
        rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id_assoc]
    _ = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨j, hj, ⟨ej⟩⟩ := h.exists_iso (Q i) (hQ i)
        have e1 := hf j hj (ej.inv ≫ b.ι i ≫ e.inv)
        simp only [Category.assoc, cancel_epi] at e1
        simp only [Category.assoc, e1]
    _ = 𝟙 T := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

omit [IsAlgClosed k] [IsTensor k C] [IsSemisimple C] [BraidedCategory C] in
/-- The first projection: the traces begin with the loop value. -/
theorem exists_trace_zero (h : IsRowChain S M)
    (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C)) :
    ∃ (u : S 1 ⟶ S 0 ⊗ S 1) (v : S 0 ⊗ S 1 ⟶ S 1), u ≫ v = 𝟙 _ ∧
      partialTrace k p.coevaluation' p.evaluation' (S 0) (v ≫ u) = d • 𝟙 (S 0) := by
  obtain ⟨e0⟩ := h.unit
  let e : S 0 ⊗ S 1 ≅ S 1 := whiskerRightIso e0 (S 1) ≪≫ λ_ _
  refine ⟨e.inv, e.hom, e.inv_hom_id, ?_⟩
  rw [e.hom_inv_id]
  exact partialTrace_id k _ _ _ hd

omit [BraidedCategory C] in
/-- **One step of the traces.** With `u`, `v` through `S (j + 1)` in `S j ⊗ S 1` of trace `t`, one
has `t ≠ 0`, and the projection of `S (j + 1) ⊗ S 1` to `S (j + 2)` has trace `d - t⁻¹`, which is
zero when `j + 1 = M`. -/
theorem trace_step (h : IsRowChain S M) (hd : p.coevaluation' ≫ p.evaluation' = d • 𝟙 (𝟙_ C))
    {j : ℕ} (hj : j + 1 ≤ M) (u : S (j + 1) ⟶ S j ⊗ S 1) (v : S j ⊗ S 1 ⟶ S (j + 1))
    (huv : u ≫ v = 𝟙 _) {t : k}
    (ht : partialTrace k p.coevaluation' p.evaluation' (S j) (v ≫ u) = t • 𝟙 (S j)) :
    t ≠ 0 ∧ (j + 1 = M → d - t⁻¹ = 0) ∧
      (j + 2 ≤ M → ∃ (u' : S (j + 2) ⟶ S (j + 1) ⊗ S 1) (v' : S (j + 1) ⊗ S 1 ⟶ S (j + 2)),
        u' ≫ v' = 𝟙 _ ∧ partialTrace k p.coevaluation' p.evaluation' (S (j + 1)) (v' ≫ u') =
          (d - t⁻¹) • 𝟙 (S (j + 1))) := by
  have := IsLocallyFinite.hasKernels k C
  have : ∀ A B : C, FiniteDimensional k (A ⟶ B) := fun A B =>
    IsLocallyFinite.finite_hom (k := k) A B
  have hA := h.simple (j + 1) hj
  have := h.simple j (by omega)
  let := p
  let i : S j ⟶ S (j + 1) ⊗ S 1 := tensorRightHomEquiv (S j) (S 1) (S 1) (S (j + 1)) v
  let r : S (j + 1) ⊗ S 1 ⟶ S j := (tensorRightHomEquiv (S (j + 1)) (S 1) (S 1) (S j)).symm u
  have hv0 : v ≠ 0 := fun h0 => id_nonzero (S (j + 1)) <| by rw [← huv, h0, comp_zero]
  have hu0 : u ≠ 0 := fun h0 => id_nonzero (S (j + 1)) <| by rw [← huv, h0, zero_comp]
  have hi : i ≠ 0 := tensorRightHomEquiv_ne_zero hv0
  have hr : r ≠ 0 := fun h0 => hu0 <| by
    rw [← (tensorRightHomEquiv (S (j + 1)) (S 1) (S 1) (S j)).apply_symm_apply u]
    change tensorRightHomEquiv (S (j + 1)) (S 1) (S 1) (S j) r = 0
    rw [h0]
    simp [tensorRightHomEquiv]
  have hir : i ≫ r = t • 𝟙 (S j) := ((partialTrace_comp_eq k (S 1) (S 1) v u).symm.trans ht :)
  have hri : partialTrace k p.coevaluation' p.evaluation' (S (j + 1)) (r ≫ i) = 𝟙 (S (j + 1)) := by
    refine (partialTrace_comp_eq k (S 1) (S 1) r i).trans ?_
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply, huv]
  have h1 : finrank k (S j ⟶ S (j + 1) ⊗ S 1) = 1 := by
    rw [h.finrank_hom_mul (k := k) (S j) hj, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel,
      h.finrank_hom (k := k) (by omega) (by omega : j ≤ M), if_pos rfl]
    split_ifs with hM
    · rfl
    · rw [h.finrank_hom (k := k) (by omega) (by omega : j + 1 + 1 ≤ M), if_neg (by omega)]
  have ht0 : t ≠ 0 := fun h0 => by
    obtain ⟨g, hg⟩ := exists_comp_ne_zero k i hi
    obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' r hr).1
      (by rw [finrank_hom_symm k, h1]) g
    rw [Linear.comp_smul, hir, h0, zero_smul, smul_zero] at hg
    exact hg rfl
  have hirs : i ≫ r ≫ (t⁻¹ • i) = i := by
    rw [← Category.assoc, hir, Linear.smul_comp, Category.id_comp, smul_smul,
      mul_inv_cancel₀ ht0, one_smul]
  have hid : ∀ f : S (j + 1) ⊗ S 1 ⟶ S (j + 1) ⊗ S 1, i ≫ f = i →
      (∀ (hj2 : j + 2 ≤ M) (q : S (j + 2) ⟶ S (j + 1) ⊗ S 1), q ≫ f = q) → f = 𝟙 _ := by
    intro f hf hf2
    refine h.eq_id_of_forall f fun l hl q => ?_
    by_cases hlj : l = j
    · subst hlj
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' i hi).1 h1 q
      rw [Linear.smul_comp, hf]
    · by_cases hl2 : l = j + 2
      · subst hl2; exact hf2 hl q
      · have h0 : finrank k (S l ⟶ S (j + 1) ⊗ S 1) = 0 := by
          rw [h.finrank_hom_mul (k := k) (S l) hj, if_neg (Nat.succ_ne_zero j), Nat.add_sub_cancel,
            h.finrank_hom (k := k) hl (by omega : j ≤ M), if_neg hlj, zero_add]
          split_ifs with hM
          · rfl
          · rw [h.finrank_hom (k := k) hl (by omega : j + 1 + 1 ≤ M), if_neg hl2]
        rw [finrank_zero_iff_forall_zero.1 h0 q, zero_comp]
  refine ⟨ht0, fun hM => ?_, fun hj2 => ?_⟩
  · have e : r ≫ (t⁻¹ • i) = 𝟙 _ := hid _ hirs fun hj2 => absurd hj2 (by omega)
    have e' := congrArg (partialTrace k p.coevaluation' p.evaluation' (S (j + 1))) e
    rw [Linear.comp_smul] at e'
    erw [map_smul, hri, partialTrace_id k _ _ _ hd] at e'
    have : (d - t⁻¹) • 𝟙 (S (j + 1)) = 0 := by rw [sub_smul, ← e', sub_self]
    exact (smul_eq_zero.1 this).resolve_right (id_nonzero _)
  · have := h.simple (j + 2) hj2
    have h12 : finrank k (S (j + 2) ⟶ S (j + 1) ⊗ S 1) = 1 := by
      rw [h.finrank_hom_mul (k := k) (S (j + 2)) hj, if_neg (Nat.succ_ne_zero j),
        Nat.add_sub_cancel, h.finrank_hom (k := k) hj2 (by omega : j ≤ M), if_neg (by omega),
        if_neg (by omega : ¬ j + 1 = M), h.finrank_hom (k := k) hj2 (by omega : j + 1 + 1 ≤ M),
        if_pos rfl]
    obtain ⟨u', hu'⟩ := finrank_pos_iff_exists_ne_zero.1 (by omega :
      0 < finrank k (S (j + 2) ⟶ S (j + 1) ⊗ S 1))
    obtain ⟨g, hg⟩ := exists_comp_ne_zero k u' hu'
    have := isIso_of_hom_simple hg
    have huv' : u' ≫ g ≫ inv (u' ≫ g) = 𝟙 _ := by rw [← Category.assoc, IsIso.hom_inv_id]
    refine ⟨u', g ≫ inv (u' ≫ g), huv', ?_⟩
    have hne : ¬ Nonempty (S j ≅ S (j + 2)) := fun e =>
      absurd (h.eq_of_iso j (by omega) (j + 2) hj2 e) (by omega)
    have hne' : ∀ f : S j ⟶ S (j + 2), f = 0 := fun f => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hne ⟨asIso f⟩
    have hne'' : ∀ f : S (j + 2) ⟶ S j, f = 0 := fun f => by
      by_contra hf
      have := isIso_of_hom_simple hf
      exact hne ⟨(asIso f).symm⟩
    have e : r ≫ (t⁻¹ • i) + (g ≫ inv (u' ≫ g)) ≫ u' = 𝟙 _ := by
      refine hid _ ?_ fun _ q => ?_
      · rw [Preadditive.comp_add, hirs, ← Category.assoc i, hne' (i ≫ g ≫ inv (u' ≫ g)),
          zero_comp, add_zero]
      · obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' u' hu').1 h12 q
        rw [Linear.smul_comp, Preadditive.comp_add, ← Category.assoc u' r, hne'' (u' ≫ r),
          zero_comp, zero_add, ← Category.assoc u', huv', Category.id_comp]
    have e' := congrArg (partialTrace k p.coevaluation' p.evaluation' (S (j + 1))) e
    rw [Linear.comp_smul] at e'
    erw [map_add, map_smul, hri, partialTrace_id k _ _ _ hd] at e'
    rw [sub_smul]
    exact eq_sub_of_add_eq' e'

omit [BraidedCategory C] in
/-- **The parameter is a root of unity.** If the loop value is `-(x + x⁻¹)`, then `x ^ 2` has
order `M + 2`. -/
theorem isPrimitiveRoot [CharZero k] (h : IsRowChain S M) {x : k} (hx : x ≠ 0)
    (hd : p.coevaluation' ≫ p.evaluation' = (-(x + x⁻¹)) • 𝟙 (𝟙_ C)) :
    IsPrimitiveRoot (x ^ 2) (M + 2) := by
  let t : ℕ → k := fun j => Nat.rec (-(x + x⁻¹)) (fun _ s => -(x + x⁻¹) - s⁻¹) j
  have key : ∀ j, j + 1 ≤ M → ∃ (u : S (j + 1) ⟶ S j ⊗ S 1) (v : S j ⊗ S 1 ⟶ S (j + 1)),
      u ≫ v = 𝟙 _ ∧
        partialTrace k p.coevaluation' p.evaluation' (S j) (v ≫ u) = t j • 𝟙 (S j) := by
    intro j hj
    induction j with
    | zero => exact h.exists_trace_zero hd
    | succ j ih =>
      obtain ⟨u, v, huv, ht⟩ := ih (by omega)
      exact (h.trace_step hd (by omega) u v huv ht).2.2 hj
  refine isPrimitiveRoot_of_loop_recursion (t := t) hx rfl rfl (fun j _ => rfl) (fun j hj => ?_) ?_
  · obtain ⟨u, v, huv, ht⟩ := key j hj
    exact (h.trace_step hd hj u v huv ht).1
  · obtain ⟨j, rfl⟩ : ∃ j, M = j + 1 := ⟨M - 1, by have := h.two_le; omega⟩
    obtain ⟨u, v, huv, ht⟩ := key j le_rfl
    exact (h.trace_step hd le_rfl u v huv ht).2.1 rfl

include k in
/-- **A fusion rule of one row is that of `Sp(2)`.** For the parameter `a` of the braiding, the
category is the quotient of the Kauffman category with `r = -a ^ 3`, and `(a ^ 2) ^ 2` has order
`M + 2`. -/
theorem exists_isKauffmanQuotient [CharZero k] (h : IsRowChain S M) :
    ∃ a : k, IsPrimitiveRoot ((a ^ 2) ^ 2) (M + 2) ∧ a ^ 2 ≠ 1 ∧
      1 + (-a ^ 3 - (-a ^ 3)⁻¹) / (a - a⁻¹) ≠ 0 ∧
      IsKauffmanQuotient k (S 1) (a - a⁻¹) (-a ^ 3)
        (1 + (-a ^ 3 - (-a ^ 3)⁻¹) / (a - a⁻¹)) := by
  have := IsLocallyFinite.hasKernels k C
  obtain ⟨p, a, ha, hd0, hd, hβ, hβi, hk1, hk2⟩ := h.exists_pairing (k := k)
  have hprim : IsPrimitiveRoot ((a ^ 2) ^ 2) (M + 2) :=
    h.isPrimitiveRoot (pow_ne_zero 2 ha) (by rw [hd, inv_pow])
  have ha2 : a ^ 2 ≠ 1 := fun e => hprim.ne_one (by omega) (by rw [e, one_pow])
  have hz : a - a⁻¹ ≠ 0 := fun e => ha2 <| by
    rw [sq]
    nth_rw 2 [sub_eq_zero.1 e]
    exact mul_inv_cancel₀ ha
  have hr : (-a ^ 3)⁻¹ = -(a⁻¹ ^ 3) := by rw [inv_neg, inv_pow]
  have hloop : 1 + (-a ^ 3 - (-a ^ 3)⁻¹) / (a - a⁻¹) = -(a ^ 2 + a⁻¹ ^ 2) := by
    have hsq : a ^ 2 - 1 ≠ 0 := sub_ne_zero.2 ha2
    rw [hr]
    field_simp
    ring
  have : Simple (𝟙_ C) := TensorCat.simple_unit k
  refine ⟨a, hprim, ha2, by rw [hloop]; exact neg_ne_zero.2 hd0, ?_⟩
  rw [hloop]
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have : IsIdempotentComplete C :=
    letI := IsLocallyFinite.toAbelian k C
    inferInstance
  refine ⟨neg_ne_zero.2 (pow_ne_zero 3 ha), by rw [hr]; field_simp; ring,
    finrank_end_simple k _, ⟨p, ?_, by rw [hr]; exact hk1, by rw [hr]; exact hk2, hd,
    fun n m => (range_tangleValue p n m).symm ▸ h.span_eq_top hd (neg_ne_zero.2 hd0) n m⟩, ‹_›,
    ‹_›, fun Y => ?_, fun f hf => exists_comp_ne_zero k f hf⟩
  · rw [hβ, hβi]
    module
  · obtain ⟨l, Q, b, hQ, ⟨hb⟩, ⟨e⟩⟩ := IsSemisimple.isSemisimpleObject Y
    choose j hj hej using fun i => h.exists_iso (Q i) (hQ i)
    have rt := fun i =>
      h.exists_retract_tensorPow (k := k) hd (neg_ne_zero.2 hd0) 0 (j i) (hj i)
    refine ⟨l, fun i => j i + 2 * 0, fun i => e.hom ≫ b.π i ≫ (hej i).some.hom ≫ (rt i).some.i,
      fun i => (rt i).some.r ≫ (hej i).some.inv ≫ b.ι i ≫ e.inv, ?_⟩
    calc _ = e.hom ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.inv := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Category.assoc]
          rw [(rt i).some.retract_assoc, Iso.hom_inv_id_assoc]
      _ = 𝟙 Y := by rw [IsBilimit.total hb, Category.id_comp, Iso.hom_inv_id]

end IsRowChain

end TubaWenzl
