/-
Braiding data of Birman–Murakami–Wenzl type give regular vertex models.
-/
import Canon.Lemmas.BMW.Datum
import Canon.Lemmas.Links2.VertexModel.Coordinates

/-!
# The vertex model of a braiding datum

* `Published2.VertexModel.isRegular_datum`: the vertex model whose crossings, minima and maxima have
  the braiding, the cup and the cap of a braiding datum as their weights is regular.
-/

namespace Published2.VertexModel

open Finset

variable {K : Type*} [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (d : BMW.Datum K K ι)

/-- The inverse of the braiding of a braiding datum, by the quadratic relation. -/
def datumInv (x y u v : ι) : K :=
  d.X x y u v - (d.q - d.q⁻¹) * (if x = u ∧ y = v then 1 else 0) +
    (d.q - d.q⁻¹) * (d.C x y * d.D u v)

/-- The braiding of a datum composed with its inverse. -/
theorem sum_X_mul_datumInv (x y u v : ι) :
    ∑ p, ∑ r, d.X x y p r * datumInv d p r u v = if x = u ∧ y = v then 1 else 0 := by
  have h := d.quad x y u v
  have h' := d.twist_cup x y
  simp only [smul_eq_mul] at h h'
  have e : ∑ p, ∑ r, d.X x y p r * datumInv d p r u v = (∑ p, ∑ r, d.X x y p r * d.X p r u v) -
      (d.q - d.q⁻¹) * (∑ p, ∑ r, d.X x y p r * if p = u ∧ r = v then 1 else 0) +
      (d.q - d.q⁻¹) * (∑ p, ∑ r, d.X x y p r * d.C p r) * d.D u v := by
    simp only [datumInv, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring
  rw [e, h, h']
  simp [ite_and]
  ring

/-- The inverse of the braiding of a datum composed with the braiding. -/
theorem sum_datumInv_mul_X (x y u v : ι) :
    ∑ p, ∑ r, datumInv d x y p r * d.X p r u v = if x = u ∧ y = v then 1 else 0 := by
  have h := d.quad x y u v
  have h' := d.twist_cap u v
  simp only [smul_eq_mul] at h h'
  have e : ∑ p, ∑ r, datumInv d x y p r * d.X p r u v = (∑ p, ∑ r, d.X x y p r * d.X p r u v) -
      (d.q - d.q⁻¹) * (∑ p, ∑ r, (if x = p ∧ y = r then 1 else 0) * d.X p r u v) +
      (d.q - d.q⁻¹) * d.C x y * (∑ p, ∑ r, d.D p r * d.X p r u v) := by
    simp only [datumInv, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun p _ => sum_congr rfl fun r _ => by ring
  rw [e, h, h']
  simp [ite_and]
  ring

/-- A crossing below a maximum changes sides and becomes the inverse crossing. -/
theorem sum_D_mul_X (a b c e : ι) :
    ∑ i, d.D i e * d.X a i b c = ∑ i, d.D b i * datumInv d i a c e := by
  have h := d.slide_cap a b c e
  have h' := d.snake_DC b a
  simp only [smul_eq_mul] at h
  have e₁ : ∑ i, d.D b i * datumInv d i a c e = (∑ i, d.D b i * d.X i a c e) -
      (d.q - d.q⁻¹) * (∑ i, d.D b i * if i = c ∧ a = e then 1 else 0) +
      (d.q - d.q⁻¹) * (∑ i, d.D b i * d.C i a) * d.D c e := by
    simp only [datumInv, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e₁, h', sum_congr rfl fun i _ => mul_comm (d.D i e) _, h]
  simp only [ite_and, eq_comm (a := b) (b := a)]
  split_ifs <;> simp <;> ring

/-- An inverse crossing below a maximum changes sides and becomes the crossing. -/
theorem sum_D_mul_datumInv (a b c e : ι) :
    ∑ i, d.D i e * datumInv d a i b c = ∑ i, d.D b i * d.X i a c e := by
  have h := d.slide_cap a b c e
  have h' := d.snake_CD a e
  simp only [smul_eq_mul] at h
  have e₁ : ∑ i, d.D i e * datumInv d a i b c = (∑ i, d.X a i b c * d.D i e) -
      (d.q - d.q⁻¹) * (∑ i, d.D i e * if a = b ∧ i = c then 1 else 0) +
      (d.q - d.q⁻¹) * (∑ i, d.C a i * d.D i e) * d.D b c := by
    simp only [datumInv, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [e₁, h', h]
  simp only [ite_and]
  split_ifs <;> simp
  ring

/-- A curl on the left of a strand. -/
theorem curl_left (a b : ι) : ∑ i, ∑ j, d.D i j * ∑ l, d.X j a l b * d.C i l =
    if b = a then d.a • 1 else 0 := by
  rw [← d.capXcup, BMW.sum₃_swap]
  simp only [mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- A curl on the right of a strand. -/
theorem curl_right (a b : ι) : ∑ i, ∑ j, d.D i j * ∑ l, d.X a i b l * d.C l j =
    if b = a then d.a • 1 else 0 := by
  simp only [← d.capXcup', mul_sum]
  rw [BMW.sum₃_rev]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring

/-- An inverse curl on the right is an inverse curl on the left. -/
theorem curl_datumInv (a b : ι) : ∑ i, ∑ j, d.D i j * ∑ l, datumInv d a i b l * d.C l j =
    ∑ i, ∑ j, d.D i j * ∑ l, datumInv d j a l b * d.C i l := by
  have e₁ (i j : ι) : ∑ l, datumInv d a i b l * d.C l j = (∑ l, d.X a i b l * d.C l j) -
      (d.q - d.q⁻¹) * (if a = b then d.C i j else 0) +
      (d.q - d.q⁻¹) * d.C a i * if b = j then 1 else 0 := by
    rw [← d.snake_DC b j, mul_sum]
    have : (if a = b then d.C i j else 0) = ∑ l, (if a = b ∧ i = l then 1 else 0) * d.C l j := by
      simp [ite_and]
    rw [this, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by rw [datumInv]; ring
  have e₂ (i j : ι) : ∑ l, datumInv d j a l b * d.C i l = (∑ l, d.X j a l b * d.C i l) -
      (d.q - d.q⁻¹) * (if a = b then d.C i j else 0) +
      (d.q - d.q⁻¹) * d.C j a * if i = b then 1 else 0 := by
    rw [← d.snake_CD i b, mul_sum]
    have : (if a = b then d.C i j else 0) = ∑ l, (if j = l ∧ a = b then 1 else 0) * d.C i l := by
      simp [ite_and]
    rw [this, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun l _ => by rw [datumInv]; ring
  simp only [e₁, e₂, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, curl_left, curl_right]
  congr 1
  have h₁ : ∑ i, ∑ j, d.D i j * ((d.q - d.q⁻¹) * d.C a i * if b = j then 1 else 0) =
      (d.q - d.q⁻¹) * if a = b then 1 else 0 := by
    rw [← d.snake_CD a b, mul_sum]
    exact sum_congr rfl fun i _ => by simp; ring
  have h₂ : ∑ i, ∑ j, d.D i j * ((d.q - d.q⁻¹) * d.C j a * if i = b then 1 else 0) =
      (d.q - d.q⁻¹) * if b = a then 1 else 0 := by
    rw [← d.snake_DC b a, mul_sum, sum_comm]
    exact sum_congr rfl fun i _ => by simp; ring
  rw [h₁, h₂, if_congr eq_comm rfl rfl]

/-- **The vertex model of a braiding datum is regular.** -/
theorem isRegular_datum : (ofWeights d.D d.C d.X (datumInv d)).IsRegular := by
  refine (isRegular_ofWeights_iff _ _ _ _).2 ⟨⟨fun a b =>
    (curl_right d a b).trans (curl_left d a b).symm, curl_datumInv d⟩,
    ⟨sum_X_mul_datumInv d, sum_datumInv_mul_X d⟩, fun a b c e f g => ?_,
    ⟨fun a b => ?_, fun a b => ?_⟩, sum_D_mul_X d, sum_D_mul_datumInv d⟩
  · refine (?_ : _ = _).trans ((d.ybe a b c e f g).trans ?_)
    · simp only [mul_sum, mul_assoc]
    · rw [← BMW.sum₃_rot]
      simp only [mul_sum, mul_assoc]
  · exact (d.snake_DC b a).trans (if_congr eq_comm rfl rfl)
  · simpa only [mul_comm] using d.snake_CD a b

open Diagram in
/-- The value of a circle in the vertex model of a braiding datum. -/
theorem operator_datum_circle :
    (ofWeights d.D d.C d.X (datumInv d)).operator [[.max], [.min]] 0 0 (by decide) =
      (1 + (d.a - d.a⁻¹) / (d.q - d.q⁻¹)) • 1 := by
  ext x y
  refine (operator_apply _ [[.max], [.min]] (by decide) x y).trans
    ((stateSum_circle _).trans (d.loop.trans ?_))
  rw [Subsingleton.elim x y, Matrix.smul_apply, Matrix.one_apply_eq]

open Diagram in
/-- The value of a curl in the vertex model of a braiding datum. -/
theorem operator_datum_curl :
    (ofWeights d.D d.C d.X (datumInv d)).operator [[.max, .id], [.id, .crossPos], [.min, .id]] 1 1
      (by decide) = d.a • 1 := by
  ext x y
  refine (operator_apply _ _ (by decide) x y).trans ((stateSum_curl _ (x 0) (y 0)).trans ?_)
  simp only [ofWeights_max, ofWeights_min, ofWeights_crossPos, curl_left, Matrix.smul_apply,
    Matrix.one_apply, funext_iff, Fin.forall_fin_one, eq_comm, smul_ite, smul_zero]

open Diagram in
/-- The Dubrovnik relation between the two crossings, the vertical strands and the minimum above a
maximum in the vertex model of a braiding datum. -/
theorem operator_datum_sub :
    (ofWeights d.D d.C d.X (datumInv d)).operator [[.crossPos]] 2 2 (by decide) -
        (ofWeights d.D d.C d.X (datumInv d)).operator [[.crossNeg]] 2 2 (by decide) =
      (d.q - d.q⁻¹) •
        (1 - (ofWeights d.D d.C d.X (datumInv d)).operator [[.min], [.max]] 2 2 (by decide)) := by
  ext x y
  have h := (operator_apply (ofWeights d.D d.C d.X (datumInv d)) [[.min], [.max]] (by decide)
    x y).trans (stateSum_min_max _ (x 0) (x 1) (y 0) (y 1))
  have h₁ := (operator_apply (ofWeights d.D d.C d.X (datumInv d)) [[.crossPos]] (by decide)
    x y).trans (stateSum_crossPos _ (x 0) (x 1) (y 0) (y 1))
  have h₂ := (operator_apply (ofWeights d.D d.C d.X (datumInv d)) [[.crossNeg]] (by decide)
    x y).trans (stateSum_crossNeg _ (x 0) (x 1) (y 0) (y 1))
  simp only [Matrix.sub_apply, Matrix.smul_apply, h, h₁, h₂, ofWeights_max, ofWeights_min,
    ofWeights_crossPos, ofWeights_crossNeg, datumInv, Matrix.one_apply, funext_iff,
    Fin.forall_fin_two, smul_eq_mul]
  ring

end Published2.VertexModel
