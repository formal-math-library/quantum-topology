import Mathlib.RingTheory.Valuation.Basic
import Canon.Lemmas.Links2.CharacterValuation.Order
import Canon.Published2.CharacterValuation.Basic

/-!
# Properties of the valuation of a real character

For a strongly Hughes-free homomorphism from a group ring to a division ring the value of an element
of the division closure does not depend on the fraction that represents it, and the values form a
valuation.
-/

namespace Published2.CharacterValuation

open HughesFree

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]
  {f : MonoidAlgebra K G →+* D} {φ : G →* Multiplicative ℝ}

private theorem HasOrder.mem_univ {y : D} {s : ℝ} (h : HasOrder f φ y s) :
    y ∈ part (divisionClosure f φ.ker) (unitHom f) φ Set.univ :=
  part_mono (Set.subset_univ _) h.mem_part

/-- The value of `z⁻¹ * y` is the order of `y` minus the order of `z`. -/
theorem valuation_eq (hf : IsStronglyHughesFree f) {x y z : D} {s t : ℝ} (hy : HasOrder f φ y s)
    (hz : HasOrder f φ z t) (h : z * x = y) : valuation f φ x = (s - t : ℝ) := by
  subst h
  have key : {v | ∃ z s t, HasOrder f φ (z * x) s ∧ HasOrder f φ z t ∧
      v = ((s - t : ℝ) : WithTop ℝ)} = {((s - t : ℝ) : WithTop ℝ)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨z, s, t, hy, hz, rfl⟩, ?_⟩
    rintro _ ⟨z', s', t', hy', hz', rfl⟩
    obtain ⟨p, hp, q, hq, hp0, hpq⟩ := exists_mul_eq_mul (isGraded f φ) hz.mem_univ hz'.mem_univ
      (hz.ne_zero hf) (hz'.ne_zero hf)
    obtain ⟨a, ha⟩ := exists_hasOrder hp0 hp
    obtain ⟨b, hb⟩ := exists_hasOrder (left_ne_zero_of_mul
      (hpq ▸ mul_ne_zero hp0 (hz.ne_zero hf))) hq
    have h₁ : a + t = b + t' := (ha.mul hz).unique hf (hpq ▸ hb.mul hz')
    have h₂ : p * (z * x) = q * (z' * x) := by rw [← mul_assoc, ← mul_assoc, hpq]
    have h₃ : a + s = b + s' := (ha.mul hy).unique hf (h₂ ▸ hb.mul hy')
    rw [show s' - t' = s - t by linarith]
  rw [valuation, key, csInf_singleton]

private theorem map_mem_part (x : MonoidAlgebra K G) :
    f x ∈ part (divisionClosure f φ.ker) (unitHom f) φ Set.univ := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simpa using add_mem hx hy
  | single g a =>
    have ha : f (.single 1 a) ∈ divisionClosure f φ.ker := by
      refine Subfield.subset_closure ⟨_, fun h hh => ?_, rfl⟩
      have : h = 1 := by
        by_contra hne
        exact Finsupp.mem_support_iff.1 hh (Finsupp.single_eq_of_ne hne)
      exact this ▸ one_mem _
    have e : f (.single g a) = f (.single 1 a) * unitHom f g := by
      change _ = _ * f (.single g 1)
      rw [← map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, ha⟩ : divisionClosure f φ.ker)
      (Submodule.subset_span ⟨g, trivial, rfl⟩)

/-- A nonzero element of the division closure of the group ring is a fraction of two elements that
have an order. -/
theorem exists_hasOrder_mul (φ : G →* Multiplicative ℝ) {x : D}
    (hx : x ∈ divisionClosure f ⊤) (hx0 : x ≠ 0) :
    ∃ y z s t, HasOrder f φ y s ∧ HasOrder f φ z t ∧ z * x = y := by
  obtain ⟨z, hz, hz0, hzx⟩ := exists_mul_mem_part (isGraded f φ)
    (Set.image_subset_iff.2 fun x _ => map_mem_part x) hx
  obtain ⟨t, ht⟩ := exists_hasOrder hz0 hz
  obtain ⟨s, hs⟩ := exists_hasOrder (mul_ne_zero hz0 hx0) hzx
  exact ⟨_, z, s, t, hs, ht, rfl⟩

/-- An element that has an order belongs to the division closure of the group ring. -/
theorem HasOrder.mem_divisionClosure {y : D} {s : ℝ} (h : HasOrder f φ y s) :
    y ∈ divisionClosure f ⊤ := by
  have hle : divisionClosure f φ.ker ≤ divisionClosure f ⊤ :=
    Subfield.closure_mono (Set.image_mono fun _ _ _ _ => trivial)
  have hy := h.mem_univ
  clear h
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨g, -, rfl⟩ := hy
    exact Subfield.subset_closure ⟨_, fun _ _ => trivial, rfl⟩
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul e y _ hy => exact mul_mem (hle e.2) hy

/-- The value of zero is infinite. -/
theorem valuation_zero (hf : IsStronglyHughesFree f) : valuation f φ 0 = ⊤ := by
  refine (congrArg sInf (Set.eq_empty_of_forall_notMem ?_)).trans WithTop.sInf_empty
  rintro _ ⟨z, s, t, hz, -⟩
  exact hz.ne_zero hf (mul_zero z)

/-- The value of an element outside the division closure of the group ring is infinite. -/
theorem valuation_of_notMem (hf : IsStronglyHughesFree f) {x : D} (hx : x ∉ divisionClosure f ⊤) :
    valuation f φ x = ⊤ := by
  refine (congrArg sInf (Set.eq_empty_of_forall_notMem ?_)).trans WithTop.sInf_empty
  rintro _ ⟨z, s, t, hy, hz, -⟩
  refine hx ?_
  rw [← inv_mul_cancel_left₀ (hz.ne_zero hf) x]
  exact mul_mem (inv_mem hz.mem_divisionClosure) hy.mem_divisionClosure

theorem hasOrder_single (f : MonoidAlgebra K G →+* D) (φ : G →* Multiplicative ℝ) (g : G) :
    HasOrder f φ (f (.single g 1)) (φ g).toAdd :=
  ⟨1, one_mem _, one_ne_zero, g, rfl, by simp⟩

private theorem hasOrder_one : HasOrder f φ 1 0 := by
  have := hasOrder_single f φ 1
  rwa [← MonoidAlgebra.one_def, map_one, map_one] at this

/-- An element `g` of the group has the value `φ g`. -/
theorem valuation_single (hf : IsStronglyHughesFree f) (g : G) :
    valuation f φ (f (.single g 1)) = (φ g).toAdd := by
  rw [valuation_eq hf (hasOrder_single f φ g) hasOrder_one (one_mul _), sub_zero]

private theorem valuation_mul (hf : IsStronglyHughesFree f) {x y : D}
    (hx : x ∈ divisionClosure f ⊤) (hy : y ∈ divisionClosure f ⊤) :
    valuation f φ (x * y) = valuation f φ x + valuation f φ y := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_mul, valuation_zero hf, top_add]
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [mul_zero, valuation_zero hf, add_top]
  obtain ⟨a, z, s, t, ha, hz, hza⟩ := exists_hasOrder_mul φ hx hx0
  obtain ⟨b, w, s', t', hb, hw, hwb⟩ := exists_hasOrder_mul φ hy hy0
  obtain ⟨p, hp, q, hq, hp0, hpq⟩ := exists_mul_eq_mul (isGraded f φ) ha.mem_univ hw.mem_univ
    (ha.ne_zero hf) (hw.ne_zero hf)
  obtain ⟨m, hm⟩ := exists_hasOrder hp0 hp
  obtain ⟨n, hn⟩ := exists_hasOrder (left_ne_zero_of_mul
    (hpq ▸ mul_ne_zero hp0 (ha.ne_zero hf))) hq
  have h₁ : m + s = n + t' := (hm.mul ha).unique hf (hpq ▸ hn.mul hw)
  have h₂ : p * z * (x * y) = q * b := by
    rw [← mul_assoc, mul_assoc p, hza, hpq, mul_assoc, hwb]
  rw [valuation_eq hf ha hz hza, valuation_eq hf hb hw hwb,
    valuation_eq hf (hn.mul hb) (hm.mul hz) h₂, ← WithTop.coe_add]
  congr 1
  linarith

private theorem min_le_valuation_add (hf : IsStronglyHughesFree f) {x y : D}
    (hx : x ∈ divisionClosure f ⊤) (hy : y ∈ divisionClosure f ⊤) :
    min (valuation f φ x) (valuation f φ y) ≤ valuation f φ (x + y) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [zero_add]
    exact min_le_right _ _
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [add_zero]
    exact min_le_left _ _
  rcases eq_or_ne (x + y) 0 with h0 | h0
  · rw [h0, valuation_zero hf]
    exact le_top
  obtain ⟨a, z, s, t, ha, hz, hza⟩ := exists_hasOrder_mul φ hx hx0
  obtain ⟨b, w, s', t', hb, hw, hwb⟩ := exists_hasOrder_mul φ hy hy0
  obtain ⟨p, hp, q, hq, hp0, hpq⟩ := exists_mul_eq_mul (isGraded f φ) hz.mem_univ hw.mem_univ
    (hz.ne_zero hf) (hw.ne_zero hf)
  obtain ⟨m, hm⟩ := exists_hasOrder hp0 hp
  obtain ⟨n, hn⟩ := exists_hasOrder (left_ne_zero_of_mul
    (hpq ▸ mul_ne_zero hp0 (hz.ne_zero hf))) hq
  have h₁ : m + t = n + t' := (hm.mul hz).unique hf (hpq ▸ hn.mul hw)
  have h₂ : p * z * (x + y) = p * a + q * b := by
    rw [mul_add, mul_assoc, hza, hpq, mul_assoc, hwb]
  obtain ⟨l, hl⟩ := exists_hasOrder (f := f) (φ := φ)
    (h₂ ▸ mul_ne_zero (mul_ne_zero hp0 (hz.ne_zero hf)) h0)
    (add_mem (hm.mul ha).mem_univ (hn.mul hb).mem_univ)
  have h₃ : min (m + s) (n + s') ≤ l := hl.le_of_mem_part hf <| add_mem
    (part_mono (Set.Ici_subset_Ici.2 (min_le_left _ _)) (hm.mul ha).mem_part)
    (part_mono (Set.Ici_subset_Ici.2 (min_le_right _ _)) (hn.mul hb).mem_part)
  rw [valuation_eq hf ha hz hza, valuation_eq hf hb hw hwb, valuation_eq hf hl (hm.mul hz) h₂,
    ← WithTop.coe_min, WithTop.coe_le_coe]
  rcases min_le_iff.1 h₃ with h | h
  · exact (min_le_left _ _).trans (by linarith)
  · exact (min_le_right _ _).trans (by linarith)

/-- The values of a real character form a valuation on the division closure of the group ring. -/
theorem exists_addValuation (hf : IsStronglyHughesFree f) (φ : G →* Multiplicative ℝ) :
    ∃ v : AddValuation (divisionClosure f ⊤) (WithTop ℝ), ∀ x, v x = valuation f φ x := by
  refine ⟨AddValuation.of (fun x => valuation f φ x) (valuation_zero hf) ?_
    (fun x y => min_le_valuation_add hf x.2 y.2) fun x y => valuation_mul hf x.2 y.2, fun _ => rfl⟩
  exact (valuation_eq hf hasOrder_one hasOrder_one (one_mul 1)).trans (by simp)

end Published2.CharacterValuation
