import Canon.Lemmas.BorderedKnot.CrossingRule
import Canon.Lemmas.BorderedKnot.SliceAlgebraGenerators
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Monomials of the algebra of a slice

The monomial with given states, doubled weight and exterior generators is zero when there is no
such pure element.  Products, derivatives and the generators of the algebra are computed in terms
of monomials.
-/

namespace Published2.BorderedKnot.Terms

open _root_.BorderedKnot SliceState SliceAlgebra PureElement CrossingLocal
open scoped TensorProduct

variable {m k : ℕ} {S : Finset ℕ} {x y z : IdemState m k} {W W' : ℕ → ℕ} {J J' : Finset ℕ} {i : ℕ}

/-- The monomial with given states, doubled weight and exterior generators. -/
noncomputable def mono (S : Finset ℕ) (x y : IdemState m k) (W : ℕ → ℕ) (J : Finset ℕ) :
    SliceAlgebra m k S :=
  ofOption (ofData x y W J)

theorem mono_mul (h : Possible m x.1 y.1 W) (h' : Possible m y.1 z.1 W')
    (hJ : J ⊆ S ∩ Finset.Icc 1 m) (hJ' : J' ⊆ S ∩ Finset.Icc 1 m) :
    mono S x y W J * mono S y z W' J' =
      if Disjoint J J' then mono S x z (fun t => W t + W' t) (J ∪ J') else 0 := by
  classical
  have h3 := h.add h'
  have v1 := fun v : Vanishes m x.1 y.1 W =>
    v.add_right x.le y.le (x.card.trans y.card.symm) h.min_le h'.min_le
  have v2 := fun v : Vanishes m y.1 z.1 W' =>
    v.add_left y.le z.le (y.card.trans z.card.symm) h.min_le h'.min_le
  have key : ((ofData (S := S) x y W J).bind fun u => (ofData (S := S) y z W' J').bind fun v =>
      PureElement.mul u v) =
      if Disjoint J J' then ofData x z (fun t => W t + W' t) (J ∪ J') else none := by
    refine PureElement.option_ext ?_
    rw [map_bind_mul, map_ofData _ _ _ _ h.min_le h.parity h.support hJ,
      map_ofData _ _ _ _ h'.min_le h'.parity h'.support hJ']
    by_cases d : Disjoint J J'
    · rw [if_pos d, map_ofData _ _ _ _ h3.min_le h3.parity h3.support (Finset.union_subset hJ hJ')]
      by_cases n1 : Vanishes m x.1 y.1 W <;> by_cases n2 : Vanishes m y.1 z.1 W' <;>
        by_cases n : Vanishes m x.1 z.1 (fun t => W t + W' t) <;>
        simp_all [SlicePure.keep, SlicePure.mul]
    · rw [if_neg d]
      by_cases n1 : Vanishes m x.1 y.1 W <;> by_cases n2 : Vanishes m y.1 z.1 W' <;>
        simp_all [SlicePure.keep, SlicePure.mul]
  unfold mono
  rw [ofOption_mul_ofOption, key]
  split_ifs <;> rfl

theorem differential_mono (h : Possible m x.1 y.1 W) (hJ : J ⊆ S ∩ Finset.Icc 1 m) :
    differential (mono S x y W J) = ∑ j ∈ J, mono S x y (SlicePure.raise j W) (J.erase j) := by
  classical
  unfold mono
  rw [differential_ofOption _ J fun p hp => (states_of_ofData (Option.mem_def.1 hp)).2.2.le]
  refine Finset.sum_congr rfl fun j hj => congrArg ofOption (PureElement.option_ext ?_)
  have hj' := (Finset.mem_inter.1 (hJ hj)).2
  have h3 := h.raise hj'
  rw [map_bind_deriv, map_ofData _ _ _ _ h.min_le h.parity h.support hJ,
    map_ofData _ _ _ _ h3.min_le h3.parity h3.support ((Finset.erase_subset _ _).trans hJ)]
  have v1 : Vanishes m x.1 y.1 W → Vanishes m x.1 y.1 (SlicePure.raise j W) := fun v =>
    v.imp_right fun ⟨i, j, a, b, c, d, e⟩ => ⟨i, j, a, b, c, d, fun t ht ht' =>
      ⟨(e t ht ht').1, (e t ht ht').2.trans (by unfold SlicePure.raise; split_ifs <;> omega)⟩⟩
  by_cases n1 : Vanishes m x.1 y.1 W <;>
    by_cases n : Vanishes m x.1 y.1 (SlicePure.raise j W) <;>
    simp_all [SlicePure.keep, SlicePure.deriv]

theorem idempotent_mono (u v : IdemState m k) :
    idempotent u * mono S x y W J * idempotent v = if u = x ∧ v = y then mono S x y W J else 0 := by
  classical
  unfold mono
  cases h : ofData (S := S) x y W J with
  | none => simp [ofOption]
  | some p =>
    obtain ⟨rfl, rfl, -⟩ := states_of_ofData h
    rw [ofOption, idempotent, idempotent, mul_def, mul_def, mulHom_basisElem, idem_mul]
    by_cases hu : u = p.left
    · rw [if_pos hu, ofOption, mulHom_basisElem, mul_idem]
      by_cases hv : v = p.right
      · rw [if_pos hv.symm, if_pos ⟨hu, hv⟩]; rfl
      · rw [if_neg (Ne.symm hv), if_neg fun a => hv a.2]; rfl
    · rw [if_neg hu, if_neg fun a => hu a.1]
      simp [ofOption]

theorem possible_zero (x : IdemState m k) : Possible m x.1 x.1 0 :=
  ⟨fun t => by simp, fun t => by simp, fun t _ => rfl⟩

theorem possible_square (x : IdemState m k) (hi : i ∈ Finset.Icc 1 m) :
    Possible m x.1 x.1 (Pi.single i 2) := by
  convert (possible_zero x).raise hi using 1
  funext t
  by_cases ht : t = i <;> simp [SlicePure.raise, ht]

theorem exists_mono_eq (h : Possible m x.1 y.1 W) (hv : ¬ Vanishes m x.1 y.1 W)
    (hJ : J ⊆ S ∩ Finset.Icc 1 m) : ∃ p : PureElement m k S, mono S x y W J = basisElem p ∧
      p.left = x ∧ p.right = y ∧ p.weight = W ∧ p.gens = J :=
  ⟨⟨x, y, W, J, h.min_le, h.parity, h.support, hJ, hv⟩, by
    rw [mono, ofData, dif_pos ⟨h.min_le, h.parity, h.support, hJ, hv⟩]; rfl, rfl, rfl, rfl, rfl⟩

theorem mono_ne_zero (h : Possible m x.1 y.1 W) (hv : ¬ Vanishes m x.1 y.1 W)
    (hJ : J ⊆ S ∩ Finset.Icc 1 m) : mono S x y W J ≠ 0 := by
  unfold mono ofData
  rw [dif_pos ⟨h.min_le, h.parity, h.support, hJ, hv⟩, ofOption, basisElem]
  exact Finsupp.single_ne_zero.2 one_ne_zero

theorem mono_eq_zero (h : Vanishes m x.1 y.1 W) : mono S x y W J = 0 := by
  unfold mono ofData
  rw [dif_neg fun a => a.2.2.2.2 h]
  rfl

/-- The exterior generator `C_i` vanishes when the point `i` is not upward. -/
theorem mono_of_notMem (h : i ∉ S) : mono S x y W {i} = 0 := by
  unfold mono ofData
  rw [dif_neg fun a => h (Finset.mem_inter.1 (a.2.2.2.1 (Finset.mem_singleton_self i))).1]
  rfl

/-- The variable `U_i` vanishes at a state with both intervals next to the point `i` free. -/
theorem mono_of_free (hi : i ∈ Finset.Icc 1 m) (h : i - 1 ∉ x.1) (h' : i ∉ x.1) :
    mono S x x (Pi.single i 2) J = 0 := by
  have h1 := Finset.mem_Icc.1 hi
  refine mono_eq_zero (Or.inr ⟨i - 1, i, by omega, h1.2, by simpa using h, by simpa using h',
    fun t ht ht' => ⟨rfl, ?_⟩⟩)
  rw [show t = i by omega, Pi.single_eq_same]

theorem pureOf_eq_mono (W : ℕ → ℕ) :
    pureOf x y (fun t => (W t : ℤ) + if t ∈ J then 2 else 0) J = mono S x y W J := by
  unfold pureOf mono
  rw [if_pos fun t => le_add_of_nonneg_left (Int.natCast_nonneg _)]
  simp only [add_sub_cancel_right, Int.toNat_natCast]

/-- The variable `U_i` between two idempotents. -/
theorem sandwich_varU (x y : IdemState m k) :
    idempotent x * (varU i : SliceAlgebra m k S) * idempotent y =
      if x = y then mono S x x (Pi.single i 2) ∅ else 0 := by
  have e : ∀ z : IdemState m k, (pureOf z z (Pi.single i 2) ∅ : SliceAlgebra m k S) =
      mono S z z (Pi.single i 2) ∅ := fun z => by
    rw [← pureOf_eq_mono]
    congr 1
    funext t
    by_cases h : t = i <;> simp [h]
  simp only [varU, e, Finset.mul_sum, Finset.sum_mul, idempotent_mono]
  rw [Finset.sum_eq_single x (fun z _ h => if_neg fun a => h a.1.symm) (by simp)]
  simp [eq_comm]

/-- The exterior generator `C_i` between two idempotents. -/
theorem sandwich_genC (x y : IdemState m k) :
    idempotent x * (genC i : SliceAlgebra m k S) * idempotent y =
      if x = y then mono S x x 0 {i} else 0 := by
  have e : ∀ z : IdemState m k, (pureOf z z (Pi.single i 2) {i} : SliceAlgebra m k S) =
      mono S z z 0 {i} := fun z => by
    rw [← pureOf_eq_mono]
    congr 1
    funext t
    by_cases h : t = i <;> simp [h]
  simp only [genC, e, Finset.mul_sum, Finset.sum_mul, idempotent_mono]
  rw [Finset.sum_eq_single x (fun z _ h => if_neg fun a => h a.1.symm) (by simp)]
  simp [eq_comm]

open Classical in
/-- The right shift `R_i` between two idempotents. -/
theorem sandwich_rightShift (x y : IdemState m k) :
    idempotent x * (rightShift i : SliceAlgebra m k S) * idempotent y =
      if 1 ≤ i ∧ i - 1 ∈ x.1 ∧ i ∉ x.1 ∧ y.1 = insert i (x.1.erase (i - 1)) then
        mono S x y (Pi.single i 1) ∅ else 0 := by
  have e : ∀ z w : IdemState m k, (pureOf z w (Pi.single i 1) ∅ : SliceAlgebra m k S) =
      mono S z w (Pi.single i 1) ∅ := fun z w => by
    rw [← pureOf_eq_mono]
    congr 1
    funext t
    by_cases h : t = i <;> simp [h]
  simp only [rightShift, e, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    idempotent_mono]
  rw [Finset.sum_eq_single x (fun z _ h => Finset.sum_eq_zero fun w _ => by simp [Ne.symm h])
      (by simp),
    Finset.sum_eq_single y (fun w _ h => by simp [Ne.symm h]) (by simp)]
  simp

open Classical in
/-- The left shift `L_i` between two idempotents. -/
theorem sandwich_leftShift (x y : IdemState m k) :
    idempotent x * (leftShift i : SliceAlgebra m k S) * idempotent y =
      if 1 ≤ i ∧ i - 1 ∈ y.1 ∧ i ∉ y.1 ∧ x.1 = insert i (y.1.erase (i - 1)) then
        mono S x y (Pi.single i 1) ∅ else 0 := by
  have e : ∀ z w : IdemState m k, (pureOf z w (Pi.single i 1) ∅ : SliceAlgebra m k S) =
      mono S z w (Pi.single i 1) ∅ := fun z w => by
    rw [← pureOf_eq_mono]
    congr 1
    funext t
    by_cases h : t = i <;> simp [h]
  simp only [leftShift, e, Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
    idempotent_mono]
  rw [Finset.sum_eq_single x (fun z _ h => Finset.sum_eq_zero fun w _ => by simp [Ne.symm h])
      (by simp),
    Finset.sum_eq_single y (fun w _ h => by simp [Ne.symm h]) (by simp)]
  simp

theorem tmul_ne_zero {V V' : Type} [AddCommGroup V] [Module SliceField V] [AddCommGroup V']
    [Module SliceField V'] {a : V} {b : V'} (ha : a ≠ 0) (hb : b ≠ 0) : a ⊗ₜ[SliceField] b ≠ 0 := by
  obtain ⟨f, hf⟩ : ∃ f : Module.Dual SliceField V, f a ≠ 0 := by
    by_contra h
    push Not at h
    exact ha ((Module.forall_dual_apply_eq_zero_iff SliceField a).1 h)
  obtain ⟨g, hg⟩ : ∃ g : Module.Dual SliceField V', g b ≠ 0 := by
    by_contra h
    push Not at h
    exact hb ((Module.forall_dual_apply_eq_zero_iff SliceField b).1 h)
  intro h
  have := congrArg (fun t => TensorProduct.lid _ _ (TensorProduct.map f g t)) h
  simp [hf, hg] at this

end Published2.BorderedKnot.Terms
