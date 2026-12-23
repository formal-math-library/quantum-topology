/-
The torus weights at the ends of the covers at a vertex.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.VertexTerm

/-!
# The ends of the covers at a vertex

The class of a vertex in the integral over the fixed stable maps with a numbered graph is a
quotient.  Its denominator comes from the torus weights at the ends of the covers, that is from the
smoothings of the nodes there and from the values of vector fields.

## Main definitions

* `GromovWitten.FixedMaps.markTerm`: the part of the discs and marked points at a vertex.

## Main results

* `GromovWitten.FixedMaps.vertexTerm_mul_of_not_isPoint`: the class of a vertex with a stable curve.
* `GromovWitten.FixedMaps.vertexTerm_mul_of_isPoint`: the class of a vertex that is a point.
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane StableNodalCurve
open StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

theorem eulerClass_markBundle_of_not_isPoint (t : ℂ) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    {y : Fin (h + n)} (hy : slotVertex Γ m (.inr y) = v) :
    (markBundle Γ m t y).eulerClass (two_lt_numPoints Γ m) =
      -atVertex Γ m v (slotClass Γ m v (.inr y)) := by
  subst hy
  rw [markBundle, dif_neg hv, TorusBundle.eulerClass_single, eulerAt_tangentBundle, map_zero,
    zero_sub, map_neg, slotClass, psiAt, dif_pos (place_lt Γ m hv)]

theorem eulerClass_markBundle_of_isPoint (t : ℂ) {v : Fin a ⊕ Fin b} (hv : IsPoint Γ m v)
    {y : Fin (h + n)} (hy : slotVertex Γ m (.inr y) = v) :
    (markBundle Γ m t y).eulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ (∑ s ∈ coverEnds Γ m v, endWeight Γ t s) := by
  subst hy
  rw [markBundle, dif_pos hv, TorusBundle.eulerClass_line]

theorem endWeight_ne_zero {t : ℂ} (ht : t ≠ 0) (s : Fin e × Bool) : endWeight Γ t s ≠ 0 := by
  refine div_ne_zero ?_ (Nat.cast_ne_zero.2 (Γ.degree_pos s.1).ne')
  split_ifs
  exacts [neg_ne_zero.2 ht, ht]

/-- The weights of the covers that meet at a vertex do not cancel. -/
theorem sum_endWeight_ne_zero {t : ℂ} (ht : t ≠ 0) {v : Fin a ⊕ Fin b}
    (hE : (coverEnds Γ m v).Nonempty) : ∑ s ∈ coverEnds Γ m v, endWeight Γ t s ≠ 0 := by
  have h1 : 0 < ∑ s ∈ coverEnds Γ m v, ((Γ.degree s.1 : ℕ) : ℝ)⁻¹ :=
    sum_pos (fun s _ => inv_pos.2 (Nat.cast_pos.2 (Γ.degree_pos s.1))) hE
  have h2 : ∑ s ∈ coverEnds Γ m v, ((Γ.degree s.1 : ℕ) : ℂ)⁻¹ ≠ 0 := by
    have h2 := Complex.ofReal_ne_zero.2 h1.ne'
    push_cast at h2
    exact h2
  have h3 : ∀ s ∈ coverEnds Γ m v, endWeight Γ t s =
      (if v.isRight then -t else t) * ((Γ.degree s.1 : ℕ) : ℂ)⁻¹ := fun s hs => by
    rw [endWeight, ← (mem_filter.1 hs).2, isRight_slotVertex, div_eq_mul_inv]
  rw [sum_congr rfl h3, ← mul_sum]
  refine mul_ne_zero ?_ h2
  split_ifs
  exacts [neg_ne_zero.2 ht, ht]

variable (W : Fin a ⊕ Fin b → Fin 3 → ℂ) (x : Fin h → ℂ)

/-- The **part of the discs and marked points** at a vertex in the integral, for the weights `x` of
the discs: every disc has a node with the curve of the vertex, and a power of the cotangent line
class belongs to every marked point. -/
def markTerm (t : ℂ) (κ : Fin n → ℕ) (v : Fin a ⊕ Fin b) :
    evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  (∏ i with .inl (Γ.leg i) = v, algebraMap ℂ _ (∏ l, W v l) * Ring.inverse (algebraMap ℂ _ (x i) +
      (markBundle Γ m t (i.castAdd n)).eulerClass (two_lt_numPoints Γ m))) *
    ∏ y with m y = v, (-(markBundle Γ m t (y.natAdd h)).eulerClass (two_lt_numPoints Γ m)) ^ κ y

/-- The **class of a vertex with a stable curve** as a quotient: the numerator is the Euler class of
the obstructions at the vertex, the denominator that of the tangent vectors there and of the
smoothings of the nodes. -/
theorem vertexTerm_mul_of_not_isPoint {t : ℂ} (ht : t ≠ 0)
    (hW0 : ∀ v, W v 0 = if v.isRight then -t else t) (hW : e = 0 → ∀ v l, W v l ≠ 0)
    (hx : ∀ i, x i ≠ 0) {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) (κ : Fin n → ℕ) :
    atVertex Γ m v (vertexTerm (Γ.genus v) (numPoints Γ m v) (W v) (weightsAt Γ W x v)
        ((marksAt m v).map κ)) *
      (algebraMap ℂ _ (W v 0 * if e = 0 then W v 1 * W v 2 else 1) *
        ∏ s ∈ coverEnds Γ m v, (algebraMap ℂ _ (endWeight Γ t s) -
          atVertex Γ m v (slotClass Γ m v (.inl s)))) =
      algebraMap ℂ _ (W v 0 ^ (coverEnds Γ m v).card) *
        (algebraMap ℂ _ ((W v 1 * W v 2) ^ ((coverEnds Γ m v).card - 1)) *
          ∏ l, atVertex Γ m v (dualHodgeClass _ _ (W v l))) * markTerm Γ m W x t κ v := by
  have hend : ∀ s ∈ coverEnds Γ m v, W v 0 / (Γ.degree s.1 : ℕ) = endWeight Γ t s := fun s hs => by
    rw [hW0, ← (mem_filter.1 hs).2, isRight_slotVertex, endWeight]
  have hS : (∏ l, W v l) ^ ((weightsAt Γ W x v).length - 1 : ℤ) *
      (W v 0 * if e = 0 then W v 1 * W v 2 else 1) = W v 0 ^ (coverEnds Γ m v).card *
        (W v 1 * W v 2) ^ ((coverEnds Γ m v).card - 1) *
          (∏ l, W v l) ^ (#{i | .inl (Γ.leg i) = v}) := by
    rw [length_weightsAt Γ m W x v, Fin.prod_univ_three]
    split_ifs with he
    · have h0 := hW he v
      have h2 : (coverEnds Γ m v).card = 0 := by
        subst he
        exact card_eq_zero.2 (eq_empty_of_isEmpty _)
      rw [h2, Nat.zero_sub, pow_zero, pow_zero, add_zero, zpow_sub_one₀ (by simp [h0]),
        zpow_natCast]
      field_simp [h0]
    · obtain ⟨s, hs⟩ := exists_slotVertex_eq (Γ := Γ) (m := m) ⟨0, Nat.pos_of_ne_zero he⟩ v
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero
        (card_ne_zero_of_mem (s := coverEnds Γ m v) (a := s) (by simpa [coverEnds] using hs))
      rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel,
        show (((#{i | Sum.inl (Γ.leg i) = v} + (k + 1) : ℕ) : ℤ) - 1) =
          ((#{i | Sum.inl (Γ.leg i) = v} + k : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
      ring
  have hU : (∏ s ∈ coverEnds Γ m v, atVertex Γ m v (Ring.inverse (algebraMap ℂ _
      (W v 0 / (Γ.degree s.1 : ℕ)) - slotClass Γ m v (.inl s)))) *
      ∏ s ∈ coverEnds Γ m v, (algebraMap ℂ _ (endWeight Γ t s) -
          atVertex Γ m v (slotClass Γ m v (.inl s))) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun s hs => ?_
    rw [hend s hs, ← AlgHom.commutes (atVertex Γ m v), ← map_sub, ← map_mul,
      Ring.inverse_mul_cancel _ (isUnit_sub_slotClass Γ m (endWeight_ne_zero Γ ht s) v _), map_one]
  rw [vertexTerm_of_not_isPoint Γ m W x hv, markTerm, prod_mul_distrib, prod_const, ← map_pow]
  have hi : ∀ i ∈ ({i | .inl (Γ.leg i) = v} : Finset (Fin h)), Ring.inverse (algebraMap ℂ _ (x i) +
      (markBundle Γ m t (i.castAdd n)).eulerClass (two_lt_numPoints Γ m)) = atVertex Γ m v
        (Ring.inverse (algebraMap ℂ _ (x i) - slotClass Γ m v (.inr (i.castAdd n)))) := by
    intro i hi
    rw [eulerClass_markBundle_of_not_isPoint Γ m t hv (by simpa [slotVertex] using hi),
      map_ringInverse _ (isUnit_sub_slotClass Γ m (hx i) v _), map_sub, AlgHom.commutes,
      sub_eq_add_neg]
  have hy : ∀ y ∈ ({y | m y = v} : Finset (Fin n)),
      (-(markBundle Γ m t (y.natAdd h)).eulerClass (two_lt_numPoints Γ m)) ^ κ y = atVertex Γ m v
        (slotClass Γ m v (.inr (y.natAdd h)) ^ κ y) := by
    intro y hy
    rw [eulerClass_markBundle_of_not_isPoint Γ m t hv (by simpa [slotVertex] using hy), neg_neg,
      map_pow]
  rw [prod_congr rfl hi, prod_congr rfl hy]
  have hS' := congrArg (algebraMap ℂ (evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)))) hS
  rw [map_mul _ ((∏ l, W v l) ^ _) _, map_mul _ (W v 0 ^ _ * _) _, map_mul _ (W v 0 ^ _) _] at hS'
  rw [map_mul, map_mul, map_mul, map_mul, AlgHom.commutes]
  simp only [map_prod (atVertex Γ m v)]
  generalize (∏ s ∈ coverEnds Γ m v, atVertex Γ m v (Ring.inverse (algebraMap ℂ _
      (W v 0 / (Γ.degree s.1 : ℕ)) - slotClass Γ m v (.inl s)))) = E at hU ⊢
  generalize ∏ s ∈ coverEnds Γ m v, (algebraMap ℂ _ (endWeight Γ t s) -
          atVertex Γ m v (slotClass Γ m v (.inl s))) = E' at hU ⊢
  linear_combination (∏ l, atVertex Γ m v (dualHodgeClass _ _ (W v l))) *
    (∏ i with .inl (Γ.leg i) = v, atVertex Γ m v (Ring.inverse (algebraMap ℂ _ (x i) -
      slotClass Γ m v (.inr (i.castAdd n))))) *
    (∏ y with m y = v, atVertex Γ m v (slotClass Γ m v (.inr (y.natAdd h)) ^ κ y)) *
    (E * E' * hS' + algebraMap ℂ _ (W v 0 ^ (coverEnds Γ m v).card) *
      algebraMap ℂ _ ((W v 1 * W v 2) ^ ((coverEnds Γ m v).card - 1)) *
      algebraMap ℂ _ ((∏ l, W v l) ^ (#{i | .inl (Γ.leg i) = v})) * hU)

open Classical in
/-- The scalars at a vertex that is a point. -/
theorem point_scalars {ι ι' ι'' : Type*} {D : Finset ι} {E : Finset ι'} {M : Finset ι''}
    (hE : E.Nonempty) (hDEM : D.card + E.card + M.card ≤ 2) (w : Fin 3 → ℂ)
    (p : ι → ℂ) (q : ι' → ℂ) (κ : ι'' → ℕ) (hq : E.card = 2 → ∑ s ∈ E, q s ≠ 0) :
    (∏ l, w l) ^ (D.card + E.card - 1 : ℤ) *
        (if D.card + E.card + M.card = 1 then ∑ i ∈ D, p i + ∑ s ∈ E, q s else
          if D.card + E.card = 1 then 1 else (∑ i ∈ D, p i + ∑ s ∈ E, q s)⁻¹) *
        (∏ y ∈ M, (-(∑ i ∈ D, p i + ∑ s ∈ E, q s)) ^ κ y) *
        (w 0 * if E.card = 2 then ∑ s ∈ E, q s else 1) =
      w 0 ^ E.card * ((if E.card = 2 then w 1 * w 2 else 1) *
        if D.card + E.card + M.card = 1 then ∑ s ∈ E, q s else 1) *
        ((∏ i ∈ D, (∏ l, w l) * (p i + ∑ s ∈ E, q s)⁻¹) * ∏ y ∈ M, (-∑ s ∈ E, q s) ^ κ y) := by
  have h1 := hE.card_pos
  obtain h2 | h2 : E.card = 2 ∨ E.card = 1 := by omega
  · obtain rfl : D = ∅ := card_eq_zero.1 (by omega)
    obtain rfl : M = ∅ := card_eq_zero.1 (by omega)
    have := hq h2
    simp [h2, Fin.prod_univ_three]
    field_simp
  · obtain h3 | h3 : D.card = 0 ∨ D.card = 1 := by omega
    · obtain rfl := card_eq_zero.1 h3
      simp only [h2, card_empty, prod_empty, sum_empty]
      obtain h4 | h4 : M.card = 0 ∨ M.card = 1 := by omega
      · obtain rfl := card_eq_zero.1 h4
        simp [mul_comm]
      · simp [h4, mul_comm]
    · obtain ⟨i, rfl⟩ := card_eq_one.1 h3
      obtain rfl : M = ∅ := card_eq_zero.1 (by omega)
      simp [h2, Fin.prod_univ_three]
      ring

open Classical in
/-- The **class of a vertex that is a point** as a quotient: here two covers may meet in a node, and
a cover may end without a special point. -/
theorem vertexTerm_mul_of_isPoint {t : ℂ} (ht : t ≠ 0)
    (hW0 : ∀ v, W v 0 = if v.isRight then -t else t) {v : Fin a ⊕ Fin b} (hv : IsPoint Γ m v)
    (hE : (coverEnds Γ m v).Nonempty) (κ : Fin n → ℕ) :
    atVertex Γ m v (vertexTerm (Γ.genus v) (numPoints Γ m v) (W v) (weightsAt Γ W x v)
        ((marksAt m v).map κ)) *
      algebraMap ℂ _ (W v 0 * if (coverEnds Γ m v).card = 2 then
        ∑ s ∈ coverEnds Γ m v, endWeight Γ t s else 1) =
      algebraMap ℂ _ (W v 0 ^ (coverEnds Γ m v).card) *
        algebraMap ℂ _ ((if (coverEnds Γ m v).card = 2 then W v 1 * W v 2 else 1) *
          if (slots Γ m v).length = 1 then ∑ s ∈ coverEnds Γ m v, endWeight Γ t s else 1) *
        markTerm Γ m W x t κ v := by
  have hp : 2 * (Γ.genus v : ℕ) + (slots Γ m v).length ≤ 2 := hv
  have hz := length_weightsAt Γ m W x v
  have hm : (marksAt m v).length = #{y | m y = v} :=
    length_eq_card (nodup_marksAt m v) (by simp [marksAt])
  have hl := length_slots_eq Γ m W x κ v
  rw [List.length_map, hz, hm] at hl
  have hend : ∀ s ∈ coverEnds Γ m v, W v 0 / (Γ.degree s.1 : ℕ) = endWeight Γ t s := fun s hs => by
    rw [hW0, ← (mem_filter.1 hs).2, isRight_slotVertex, endWeight]
  have hsum : (weightsAt Γ W x v).sum = ∑ i with .inl (Γ.leg i) = v, x i +
      ∑ s ∈ coverEnds Γ m v, endWeight Γ t s := by
    rw [weightsAt, List.sum_append, ← sum_congr rfl hend]
    exact congrArg₂ (· + ·) (prod_map_eq (M := Multiplicative ℂ) (nodup_discsAt Γ v)
      (by simp [discsAt]) x) (prod_map_eq (M := Multiplicative ℂ) (nodup_endsAt Γ v)
        (fun s => mem_endsAt Γ m) _)
  have hprod : (((marksAt m v).map κ).map fun k => (-(weightsAt Γ W x v).sum) ^ k).prod =
      ∏ y with m y = v, (-(weightsAt Γ W x v).sum) ^ κ y := by
    rw [List.map_map]
    exact prod_map_eq (nodup_marksAt m v) (by simp [marksAt]) _
  have hc := hE.card_pos
  have key := point_scalars (D := {i | .inl (Γ.leg i) = v}) (M := {y | m y = v}) hE (by omega)
    (W v) x (endWeight Γ t) κ fun _ => sum_endWeight_ne_zero Γ m ht hE
  have hi : ∀ i ∈ ({i | .inl (Γ.leg i) = v} : Finset (Fin h)), algebraMap ℂ
      (evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v))) (∏ l, W v l) * Ring.inverse
        (algebraMap ℂ _ (x i) + (markBundle Γ m t (i.castAdd n)).eulerClass
          (two_lt_numPoints Γ m)) =
      algebraMap ℂ _ ((∏ l, W v l) * (x i + ∑ s ∈ coverEnds Γ m v, endWeight Γ t s)⁻¹) :=
    fun i hi => by
      rw [eulerClass_markBundle_of_isPoint Γ m t hv (by simpa [slotVertex] using hi), ← map_add,
        ringInverse_algebraMap, ← map_mul]
  have hy : ∀ y ∈ ({y | m y = v} : Finset (Fin n)),
      (-(markBundle Γ m t (y.natAdd h)).eulerClass (two_lt_numPoints Γ m)) ^ κ y =
        algebraMap ℂ _ ((-∑ s ∈ coverEnds Γ m v, endWeight Γ t s) ^ κ y) := fun y hy => by
    rw [eulerClass_markBundle_of_isPoint Γ m t hv (by simpa [slotVertex] using hy), ← map_neg,
      ← map_pow]
  rw [vertexTerm_point (by omega) (by rw [numPoints, if_pos hv]; omega) _ _ _ (by
    rw [List.length_map]; omega), List.length_map, hprod, hsum, hz, hm, hl, AlgHom.commutes,
    ← map_mul, markTerm, prod_congr rfl hi, prod_congr rfl hy, ← map_prod, ← map_prod, ← map_mul,
    ← map_mul, ← map_mul, Nat.cast_add]
  exact congrArg _ key

end GromovWitten.FixedMaps
