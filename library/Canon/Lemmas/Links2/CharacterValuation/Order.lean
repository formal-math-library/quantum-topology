import Canon.Lemmas.Links2.CharacterValuation.Graded
import Canon.Published2.CharacterValuation.Order

/-!
# Properties of the order with respect to a real character

For a strongly Hughes-free homomorphism from a group ring to a division ring the order of an
element is unique, the order of a product is the sum of the orders, and every nonzero finite sum of
terms has an order.
-/

namespace Published2.CharacterValuation

open HughesFree

variable {K G D : Type*} [DivisionRing K] [Group G] [DivisionRing D]
  {f : MonoidAlgebra K G →+* D} {φ : G →* Multiplicative ℝ}

/-- The images of the elements of the group. -/
noncomputable def unitHom (f : MonoidAlgebra K G →+* D) : G →* D :=
  (f : MonoidAlgebra K G →* D).comp (MonoidAlgebra.of K G)

theorem unitHom_ne_zero (f : MonoidAlgebra K G →+* D) (g : G) : unitHom f g ≠ 0 :=
  left_ne_zero_of_mul (b := unitHom f g⁻¹) <| by
    rw [← map_mul, mul_inv_cancel, map_one]
    exact one_ne_zero

theorem isGraded (f : MonoidAlgebra K G →+* D) (φ : G →* Multiplicative ℝ) :
    IsGraded (divisionClosure f φ.ker) (unitHom f) φ := by
  have hu (g : G) : unitHom f g⁻¹ * unitHom f g = 1 := by
    rw [← map_mul, inv_mul_cancel, map_one]
  have hu' (g : G) : unitHom f g * unitHom f g⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel, map_one]
  refine ⟨fun g e he => ?_, fun g hg => Subfield.subset_closure ⟨_, ?_, rfl⟩⟩
  · induction he using Subfield.closure_induction with
    | mem e he =>
      obtain ⟨x, hx, rfl⟩ := he
      refine Subfield.subset_closure ⟨.single g 1 * x * .single g⁻¹ 1, ?_, ?_⟩
      · intro h hh
        have : x.coeff (g⁻¹ * (h * g)) ≠ 0 := by
          simpa [mul_assoc] using hh
        have := hx (Finsupp.mem_support_iff.2 this)
        simpa using φ.normal_ker.conj_mem _ this g
      · rw [map_mul, map_mul]
        rfl
    | one =>
      rw [mul_one, hu']
      exact one_mem _
    | add x y _ _ hx hy =>
      rw [mul_add, add_mul]
      exact add_mem hx hy
    | neg x _ hx =>
      rw [mul_neg, neg_mul]
      exact neg_mem hx
    | inv x _ hx =>
      have := inv_mem hx
      rwa [mul_inv_rev, mul_inv_rev, inv_eq_of_mul_eq_one_right (hu g),
        inv_eq_of_mul_eq_one_right (hu' g), ← mul_assoc] at this
    | mul x y _ _ hx hy =>
      have := mul_mem hx hy
      rwa [mul_assoc, ← mul_assoc _ _ (unitHom f g⁻¹), ← mul_assoc _ _ y, hu, one_mul,
        ← mul_assoc, mul_assoc (unitHom f g)] at this
  · intro h hh
    have : h = g := by
      by_contra hne
      exact Finsupp.mem_support_iff.1 hh (Finsupp.single_eq_of_ne hne)
    exact this ▸ hg

theorem hasOrder_iff {y : D} {s : ℝ} : HasOrder f φ y s ↔
    ∃ d ∈ divisionClosure f φ.ker, d ≠ 0 ∧ ∃ g, φ g = .ofAdd s ∧
      y - d * unitHom f g ∈ part (divisionClosure f φ.ker) (unitHom f) φ (Set.Ioi s) := by
  set A := AddSubgroup.closure {a : D | ∃ d ∈ divisionClosure f φ.ker, ∃ g, .ofAdd s < φ g ∧
    a = d * f (.single g 1)} with hA
  have key (a : D) : a ∈ A ↔
      a ∈ part (divisionClosure f φ.ker) (unitHom f) φ (Set.Ioi s) := by
    constructor
    · intro ha
      induction ha using AddSubgroup.closure_induction with
      | mem a ha =>
        obtain ⟨d, hd, g, hg, rfl⟩ := ha
        exact Submodule.smul_mem _ (⟨d, hd⟩ : divisionClosure f φ.ker)
          (Submodule.subset_span ⟨g, hg, rfl⟩)
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | neg a _ ha => exact neg_mem ha
    · intro ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨g, hg, rfl⟩ := ha
        exact AddSubgroup.subset_closure ⟨1, one_mem _, g, hg, (one_mul _).symm⟩
      | zero => exact zero_mem _
      | add a b _ _ ha hb => exact add_mem ha hb
      | smul e a ha' ha =>
        clear ha'
        induction ha using AddSubgroup.closure_induction with
        | mem a ha =>
          obtain ⟨d, hd, g, hg, rfl⟩ := ha
          exact AddSubgroup.subset_closure ⟨e * d, mul_mem e.2 hd, g, hg, (mul_assoc _ _ _).symm⟩
        | zero => simp
        | add a b _ _ ha hb => simpa using add_mem ha hb
        | neg a _ ha => simpa using neg_mem ha
  simp only [← key]
  rfl

/-- An element of degree outside `S` is independent of those with degrees in `S`. -/
theorem eq_zero_of_mem_part (hf : IsStronglyHughesFree f) {d : D}
    (hd : d ∈ divisionClosure f φ.ker) {g : G} {S : Set ℝ} (hg : (φ g).toAdd ∉ S)
    (h : d * unitHom f g ∈ part (divisionClosure f φ.ker) (unitHom f) φ S) : d = 0 := by
  classical
  set E := divisionClosure f φ.ker
  set u := unitHom f
  obtain ⟨c, hc, hcg⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1
    (part_le_span (isGraded f φ) S h)
  have hc (t) (ht : t ∈ c.support) : t ∈ S ∧ (φ (representative φ t)).toAdd = t :=
    ⟨(hc ht).1, representative_eq (hc ht).2⟩
  have hu (x : G) (e : D) : u x * (u x⁻¹ * e * u x) = e * u x := by
    rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hu₀ (x : G) : u x ≠ 0 := unitHom_ne_zero f x
  have hmem (x) (hx : x ∈ c.support.image (representative φ)) :
      (φ x).toAdd ∈ S ∧ x = representative φ (φ x).toAdd := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    rw [(hc t ht).2]
    exact ⟨(hc t ht).1, rfl⟩
  have hgT : g ∉ c.support.image (representative φ) := fun h => hg (hmem g h).1
  let a (x : G) : D := if x = g then u g⁻¹ * d * u g else -(u x⁻¹ * c (φ x).toAdd * u x)
  have key := hf φ.ker (insert g (c.support.image (representative φ))) a ?_ ?_ ?_ g
    (Finset.mem_insert_self _ _)
  · rw [show a g = _ from if_pos rfl] at key
    simpa [hu₀] using key
  · intro x hx y hy hxy
    have e : φ x = φ y := by
      have := QuotientGroup.eq.1 hxy
      rwa [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at this
    rcases Finset.mem_insert.1 hx with hx' | hx' <;> rcases Finset.mem_insert.1 hy with hy' | hy'
    · rw [hx', hy']
    · exact absurd (hx' ▸ e ▸ (hmem y hy').1) hg
    · exact absurd (hy' ▸ e ▸ (hmem x hx').1) hg
    · rw [(hmem x hx').2, (hmem y hy').2, e]
  · intro x _
    have hconj (x : G) (e : D) (he : e ∈ E) : u x⁻¹ * e * u x ∈ E := by
      simpa using (isGraded f φ).conj_mem x⁻¹ e he
    by_cases hx : x = g
    · rw [show a x = _ from if_pos hx]
      exact hconj g d hd
    · rw [show a x = _ from if_neg hx]
      exact neg_mem (hconj x _ (c _).2)
  · change ∑ x ∈ insert g (c.support.image (representative φ)), u x * a x = 0
    rw [Finset.sum_insert hgT, show a g = _ from if_pos rfl, hu, ← hcg,
      Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_image, ← Finset.sum_add_distrib]
    · refine Finset.sum_eq_zero fun t ht => ?_
      have : representative φ t ≠ g := fun e => hgT (e ▸ Finset.mem_image_of_mem _ ht)
      rw [show a (representative φ t) = _ from if_neg this, mul_neg, hu, (hc t ht).2]
      exact add_neg_cancel _
    · intro t ht t' ht' e
      rw [← (hc t ht).2, e, (hc t' ht').2]

/-- A nonzero finite sum of terms has an order. -/
theorem exists_hasOrder {y : D} (hy : y ≠ 0)
    (h : y ∈ part (divisionClosure f φ.ker) (unitHom f) φ Set.univ) : ∃ s, HasOrder f φ y s := by
  obtain ⟨c, hc, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination _).1
    (part_le_span (isGraded f φ) _ h)
  have hc (t) (ht : t ∈ c.support) : (φ (representative φ t)).toAdd = t :=
    representative_eq (hc ht).2
  have hne : c.support.Nonempty := Finsupp.support_nonempty_iff.2 fun e => hy (by simp [e])
  refine ⟨c.support.min' hne, hasOrder_iff.2 ⟨c (c.support.min' hne), (c _).2, ?_,
    representative φ (c.support.min' hne), hc _ (Finset.min'_mem _ _), ?_⟩⟩
  · exact fun e => Finsupp.mem_support_iff.1 (Finset.min'_mem _ hne) (Subtype.ext e)
  · rw [Finsupp.linearCombination_apply, Finsupp.sum,
      ← Finset.add_sum_erase _ _ (Finset.min'_mem _ hne)]
    have : ∑ t ∈ c.support.erase (c.support.min' hne), c t • unitHom f (representative φ t) ∈
        part (divisionClosure f φ.ker) (unitHom f) φ (Set.Ioi (c.support.min' hne)) := by
      refine sum_mem fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
      rw [hc t (Finset.mem_of_mem_erase ht)]
      exact Finset.min'_lt_of_mem_erase_min' _ _ ht
    simpa [add_sub_cancel_left, Subfield.smul_def] using this

theorem HasOrder.mem_part {y : D} {s : ℝ} (h : HasOrder f φ y s) :
    y ∈ part (divisionClosure f φ.ker) (unitHom f) φ (Set.Ici s) := by
  obtain ⟨d, hd, -, g, hg, h⟩ := hasOrder_iff.1 h
  rw [← sub_add_cancel y (d * unitHom f g)]
  refine add_mem (part_mono Set.Ioi_subset_Ici_self h) ?_
  exact Submodule.smul_mem _ (⟨d, hd⟩ : divisionClosure f φ.ker)
    (Submodule.subset_span ⟨g, (congrArg Multiplicative.toAdd hg).ge, rfl⟩)

/-- An element that has the order `s` is no sum of terms of higher degree. -/
theorem HasOrder.notMem_part (hf : IsStronglyHughesFree f) {y : D} {s : ℝ} (h : HasOrder f φ y s) :
    y ∉ part (divisionClosure f φ.ker) (unitHom f) φ (Set.Ioi s) := by
  obtain ⟨d, hd, hd0, g, hg, h⟩ := hasOrder_iff.1 h
  refine fun hy => hd0 (eq_zero_of_mem_part hf hd (g := g) (S := Set.Ioi s) ?_ ?_)
  · exact fun h' => (congrArg Multiplicative.toAdd hg).not_gt h'
  · simpa using sub_mem hy h

theorem HasOrder.ne_zero (hf : IsStronglyHughesFree f) {y : D} {s : ℝ} (h : HasOrder f φ y s) :
    y ≠ 0 :=
  fun e => h.notMem_part hf (e ▸ zero_mem _)

/-- The order of a sum is at least the smaller one of the orders. -/
theorem HasOrder.le_of_mem_part (hf : IsStronglyHughesFree f) {y : D} {s t : ℝ}
    (h : HasOrder f φ y s)
    (hy : y ∈ part (divisionClosure f φ.ker) (unitHom f) φ (Set.Ici t)) : t ≤ s :=
  not_lt.1 fun hst => h.notMem_part hf (part_mono (Set.Ici_subset_Ioi.2 hst) hy)

/-- The order is unique. -/
theorem HasOrder.unique (hf : IsStronglyHughesFree f) {y : D} {s t : ℝ} (h : HasOrder f φ y s)
    (h' : HasOrder f φ y t) : s = t :=
  le_antisymm (h'.le_of_mem_part hf h.mem_part) (h.le_of_mem_part hf h'.mem_part)

/-- The order of a product is the sum of the orders. -/
theorem HasOrder.mul {x y : D} {s t : ℝ} (hx : HasOrder f φ x s) (hy : HasOrder f φ y t) :
    HasOrder f φ (x * y) (s + t) := by
  have hy' := hy.mem_part
  obtain ⟨d, hd, hd0, g, hg, hx⟩ := hasOrder_iff.1 hx
  obtain ⟨e, he, he0, h, hh, hy⟩ := hasOrder_iff.1 hy
  refine hasOrder_iff.2 ⟨d * (unitHom f g * e * unitHom f g⁻¹),
    mul_mem hd ((isGraded f φ).conj_mem g e he), ?_, g * h, by rw [map_mul, hg, hh]; rfl, ?_⟩
  · exact mul_ne_zero hd0 (mul_ne_zero (mul_ne_zero (unitHom_ne_zero f g) he0)
      (unitHom_ne_zero f g⁻¹))
  · have e₁ : unitHom f g⁻¹ * unitHom f (g * h) = unitHom f h := by
      rw [← map_mul, inv_mul_cancel_left]
    have e₂ : x * y - d * (unitHom f g * e * unitHom f g⁻¹) * unitHom f (g * h) =
        d * unitHom f g * (y - e * unitHom f h) + (x - d * unitHom f g) * y := by
      rw [mul_assoc d, mul_assoc _ _ (unitHom f (g * h)), e₁]
      noncomm_ring
    have hg' : d * unitHom f g ∈ part (divisionClosure f φ.ker) (unitHom f) φ (Set.Ici s) :=
      Submodule.smul_mem _ (⟨d, hd⟩ : divisionClosure f φ.ker)
        (Submodule.subset_span ⟨g, (congrArg Multiplicative.toAdd hg).ge, rfl⟩)
    rw [e₂]
    refine add_mem (part_mono ?_ (mul_mem_part (isGraded f φ) hg' hy))
      (part_mono ?_ (mul_mem_part (isGraded f φ) hx hy'))
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Set.mem_Ioi.2 (add_lt_add_of_le_of_lt (Set.mem_Ici.1 ha) (Set.mem_Ioi.1 hb))
    · rintro _ ⟨a, ha, b, hb, rfl⟩
      exact Set.mem_Ioi.2 (add_lt_add_of_lt_of_le (Set.mem_Ioi.1 ha) (Set.mem_Ici.1 hb))

end Published2.CharacterValuation
