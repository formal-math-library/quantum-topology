import Canon.Lemmas.BMW.MinusForm
import Canon.Lemmas.KazhdanWenzl.BCD.CrossingData
import Canon.Lemmas.KazhdanWenzl.BCD.PowerPlace

/-!
# The relations of the Birman–Wenzl–Murakami algebras in the tensor powers

Let the braiding of the self-dual object `X` have the data `KazhdanWenzl.SelfDual.CrossingData`
with scalars `a`, `b`, `μ`, `δ`, and let `γ ^ 2 = -(a b)`. Put `q = a / γ` and
`r = γ / μ`, so that the eigenvalues are `γ q`, `-γ q⁻¹`, `γ r⁻¹`. Then `γ⁻¹ c` and
`γ ^ 2 ε ≫ η`, placed on neighbouring factors of a tensor power, satisfy the relations of the
algebra with `r`, the loop value `γ ^ 2 δ` and `z = q⁻¹ - q` (Tuba and Wenzl, Section 6). The
case `q = ± 1` of the Brauer algebra is included.

* `KazhdanWenzl.SelfDual.CrossingData.bmwRelations`: the relations.
* `KazhdanWenzl.SelfDual.CrossingData.loop_value`: `r⁻¹ - r = z (γ ^ 2 δ - 1)`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory
open TubaWenzl (cupcap)

universe w v u

namespace SelfDual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of `X` with itself divided by a nonzero scalar `γ`, as a unit of
`End (X ⊗ X)`. -/
def scaledBraiding (X : C) (γ : kˣ) : (End (X ⊗ X))ˣ where
  val := ((γ⁻¹ : kˣ) : k) • (β_ X X).hom
  inv := (γ : k) • (β_ X X).inv
  val_inv := by
    change ((γ : k) • (β_ X X).inv) ≫ (((γ⁻¹ : kˣ) : k) • (β_ X X).hom) = 𝟙 _
    simp [smul_smul]
  inv_val := by
    change (((γ⁻¹ : kˣ) : k) • (β_ X X).hom) ≫ ((γ : k) • (β_ X X).inv) = 𝟙 _
    simp [smul_smul]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The crossings on the tensor power `lpow X n`. -/
def placedBraiding (X : C) (γ : kˣ) (n : ℕ) (i : Fin (n - 1)) : (End (lpow X n))ˣ :=
  Units.map (ePlaceAlgHom k X (show (i : ℕ) + 2 ≤ n by omega) :
    End (X ⊗ X) →* End (lpow X n)) (scaledBraiding X γ)

/-- The value of a crossing on a tensor power. -/
theorem coe_placedBraiding (X : C) (γ : kˣ) (n : ℕ) (i : Fin (n - 1)) :
    (placedBraiding X γ n i : End (lpow X n)) =
      ePlace (((γ⁻¹ : kˣ) : k) • (β_ X X).hom) n i :=
  ePlaceAlgHom_apply k X _ _

variable {X : C} [ExactPairing X X] {a b μ δ : k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The sum of the eigenvalues `a = γ q` and `b = -γ q⁻¹` is `-γ z` for `z = q⁻¹ - q`. -/
theorem CrossingData.add_eq_neg_mul (h : CrossingData X a b μ δ) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) : a + b = -(γ : k) * ((γ : k) / a - a / (γ : k)) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul h.mul_ne_zero
  field_simp [γ.ne_zero]
  linear_combination hγ

/-- The parameter `r = γ / μ`. -/
def CrossingData.rParam (h : CrossingData X a b μ δ) (γ : kˣ) : kˣ :=
  γ * (Units.mk0 μ h.mu_ne_zero)⁻¹

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The value of the parameter `r`. -/
theorem CrossingData.coe_rParam (h : CrossingData X a b μ δ) (γ : kˣ) :
    (h.rParam γ : k) = (γ : k) / μ := by
  simp [rParam, div_eq_mul_inv]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inverse of the parameter `r`. -/
theorem CrossingData.coe_inv_rParam (h : CrossingData X a b μ δ) (γ : kˣ) :
    (((h.rParam γ)⁻¹ : kˣ) : k) = μ / (γ : k) := by
  simp [rParam, div_eq_mul_inv, mul_comm]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The loop value of the rescaled pairing: `r⁻¹ - r = z (γ ^ 2 δ - 1)` for `z = γ / a - a / γ`. -/
theorem CrossingData.loop_value (h : CrossingData X a b μ δ) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) :
    (((h.rParam γ)⁻¹ : kˣ) : k) - h.rParam γ =
      ((γ : k) / a - a / (γ : k)) * ((γ : k) ^ 2 * δ - 1) := by
  have hab := h.add_eq_neg_mul hγ
  have hl := h.loop_relation
  have hμ := h.mu_ne_zero
  rw [coe_rParam, coe_inv_rParam]
  generalize (γ : k) / a - a / (γ : k) = z at hab ⊢
  rw [← mul_right_inj' (_root_.mul_ne_zero hμ γ.ne_zero)]
  have e : (μ * (γ : k)) * (μ / γ - (γ : k) / μ) = μ ^ 2 - (γ : k) ^ 2 := by
    field_simp [γ.ne_zero]
  rw [e]
  linear_combination -hl + (μ + μ * δ * (a * b)) * hab - (1 + μ * δ * (γ : k) * z) * hγ

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The skein relation `t - t⁻¹ = z (γ ^ 2 ε ≫ η - 1)` on `X ⊗ X` for `t = γ⁻¹ c`. -/
theorem CrossingData.skein_two (h : CrossingData X a b μ δ) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) :
    ((γ⁻¹ : kˣ) : k) • (β_ X X).hom - (γ : k) • (β_ X X).inv =
      ((γ : k) / a - a / (γ : k)) • ((γ : k) ^ 2 • cupcap X - 𝟙 (X ⊗ X)) := by
  rw [← cancel_epi (β_ X X).hom]
  simp only [Preadditive.comp_sub, Linear.comp_smul, Iso.hom_inv_id, Category.comp_id,
    h.braiding_cupcap, h.quadratic, Units.val_inv_eq_inv_val]
  have hab := h.add_eq_neg_mul hγ
  have hn := γ.ne_zero
  generalize (γ : k) / a - a / (γ : k) = z at hab ⊢
  match_scalars
  · field_simp
    linear_combination hab
  · field_simp
    linear_combination -hγ
  · field_simp
    linear_combination μ * (a * b) * hab - μ * (γ : k) * z * hγ

/-- **The relations of the algebra on a tensor power** of a self-dual object. -/
theorem CrossingData.bmwRelations (h : CrossingData X a b μ δ) {γ : kˣ}
    (hγ : (γ : k) ^ 2 = -(a * b)) (n : ℕ) :
    BWMAlgebra.Relations (h.rParam γ) ((γ : k) ^ 2 * δ) ((γ : k) / a - a / (γ : k))
      (placedBraiding X γ n)
      (fun i : Fin (n - 1) =>
        (ePlace ((γ : k) ^ 2 • cupcap X) n i : End (lpow X n))) := by
  have hμ := h.mu_ne_zero
  have hn := γ.ne_zero
  have h4 : (γ : k) ^ 4 = 1 := by
    linear_combination ((γ : k) ^ 2 - a * b) * hγ + h.mul_sq_eq_one
  have hlt : ∀ i : Fin (n - 1), (i : ℕ) + 2 ≤ n := fun i => by omega
  set t : End (X ⊗ X) := ((scaledBraiding X γ : (End (X ⊗ X))ˣ) : End (X ⊗ X)) with ht
  set E : End (X ⊗ X) := (γ : k) ^ 2 • cupcap X with hE
  have htv : t = ((γ⁻¹ : kˣ) : k) • (β_ X X).hom := rfl
  have two : ∀ (i : Fin (n - 1)) {u v : End (X ⊗ X)}, u = v →
      ePlaceAlgHom k X (hlt i) u = ePlaceAlgHom k X (hlt i) v := fun i _ _ huv => by rw [huv]
  have hE2 : E * E = ((γ : k) ^ 2 * δ) • E := by
    change E ≫ E = _
    simp [hE, h.cupcap_cupcap, smul_smul, mul_comm, mul_left_comm]
  have htE : t * E = (((h.rParam γ)⁻¹ : kˣ) : k) • E := by
    change E ≫ t = _
    rw [h.coe_inv_rParam]
    simp only [htv, hE, Linear.smul_comp, Linear.comp_smul, h.cupcap_braiding, smul_smul,
      Units.val_inv_eq_inv_val]
    congr 1
    field_simp
  have hEt : E * t = (((h.rParam γ)⁻¹ : kˣ) : k) • E := by
    change t ≫ E = _
    rw [h.coe_inv_rParam]
    simp only [htv, hE, Linear.smul_comp, Linear.comp_smul, h.braiding_cupcap, smul_smul,
      Units.val_inv_eq_inv_val]
    congr 1
    field_simp
  have hskein : t - (((scaledBraiding X γ)⁻¹ : (End (X ⊗ X))ˣ) : End (X ⊗ X)) =
      ((γ : k) / a - a / (γ : k)) • (E - 1) := h.skein_two hγ
  have sF : ∀ (s : k) (f : X ⊗ X ⟶ X ⊗ X), onFirst (s • f) = s • onFirst f := fun s f => by
    simp [onFirst, MonoidalLinear.smul_whiskerRight]
  have sL : ∀ (s : k) (f : X ⊗ X ⟶ X ⊗ X), onLast (s • f) = s • onLast f := fun s f => by
    simp [onLast, MonoidalLinear.whiskerLeft_smul]
  have hr : ((γ : k) ^ 2 * (γ : k) ^ 2 * ((γ⁻¹ : kˣ) : k)) * μ⁻¹ =
      (h.rParam γ : k) * (γ : k) ^ 2 := by
    rw [coe_rParam, Units.val_inv_eq_inv_val]
    field_simp
  -- the relations on three factors, as products in `End ((X ⊗ X) ⊗ X)`
  have b1 : End.of (onFirst t) * End.of (onLast t) * End.of (onFirst t) =
      End.of (onLast t) * End.of (onFirst t) * End.of (onLast t) := by
    change onFirst t ≫ onLast t ≫ onFirst t = onLast t ≫ onFirst t ≫ onLast t
    simp only [htv, sF, sL, Linear.smul_comp, Linear.comp_smul, cFirst_cLast_cFirst]
  have ee : (γ : k) ^ 2 * ((γ : k) ^ 2 * (γ : k) ^ 2) = (γ : k) ^ 2 := by
    linear_combination (γ : k) ^ 2 * h4
  have e1 : End.of (onFirst E) * End.of (onLast E) * End.of (onFirst E) = End.of (onFirst E) := by
    change onFirst E ≫ onLast E ≫ onFirst E = onFirst E
    simp only [hE, sF, sL, Linear.smul_comp, Linear.comp_smul, cupCap_first_last_first,
      smul_smul]
    congr 1
    linear_combination ee
  have e2 : End.of (onLast E) * End.of (onFirst E) * End.of (onLast E) = End.of (onLast E) := by
    change onLast E ≫ onFirst E ≫ onLast E = onLast E
    simp only [hE, sF, sL, Linear.smul_comp, Linear.comp_smul, cupCap_last_first_last,
      smul_smul]
    congr 1
    linear_combination ee
  have gg : (γ : k) ^ 2 * (((γ⁻¹ : kˣ) : k) * ((γ⁻¹ : kˣ) : k)) = (γ : k) ^ 2 * (γ : k) ^ 2 := by
    rw [Units.val_inv_eq_inv_val]
    field_simp
    linear_combination -h4
  have gge1 : End.of (onFirst t) * End.of (onLast t) * End.of (onFirst E) =
      End.of (onLast E) * End.of (onFirst E) := by
    change onFirst E ≫ onLast t ≫ onFirst t = onFirst E ≫ onLast E
    simp only [htv, hE, sF, sL, Linear.smul_comp, Linear.comp_smul, cupCap_first_cLast_cFirst,
      smul_smul]
    congr 1
    linear_combination gg
  have gge2 : End.of (onLast t) * End.of (onFirst t) * End.of (onLast E) =
      End.of (onFirst E) * End.of (onLast E) := by
    change onLast E ≫ onFirst t ≫ onLast t = onLast E ≫ onFirst E
    simp only [htv, hE, sF, sL, Linear.smul_comp, Linear.comp_smul, cupCap_last_cFirst_cLast,
      smul_smul]
    congr 1
    linear_combination gg
  have egg1 : End.of (onFirst E) * End.of (onLast t) * End.of (onFirst t) =
      End.of (onFirst E) * End.of (onLast E) := by
    change onFirst t ≫ onLast t ≫ onFirst E = onLast E ≫ onFirst E
    simp only [htv, hE, sF, sL, Linear.smul_comp, Linear.comp_smul, cFirst_cLast_cupCap_first,
      smul_smul]
    congr 1
    linear_combination gg
  have egg2 : End.of (onLast E) * End.of (onFirst t) * End.of (onLast t) =
      End.of (onLast E) * End.of (onFirst E) := by
    change onLast t ≫ onFirst t ≫ onLast E = onFirst E ≫ onLast E
    simp only [htv, hE, sF, sL, Linear.smul_comp, Linear.comp_smul, cLast_cFirst_cupCap_last,
      smul_smul]
    congr 1
    linear_combination gg
  have ege1 : End.of (onFirst E) * End.of (onLast t) * End.of (onFirst E) =
      (h.rParam γ : k) • End.of (onFirst E) := by
    change onFirst E ≫ onLast t ≫ onFirst E = (h.rParam γ : k) • onFirst E
    simp only [htv, hE, sF, sL, Linear.smul_comp, Linear.comp_smul, h.cupcap_cLast_cupcap,
      smul_smul]
    congr 1
    linear_combination hr
  have ege2 : End.of (onLast E) * End.of (onFirst t) * End.of (onLast E) =
      (h.rParam γ : k) • End.of (onLast E) := by
    change onLast E ≫ onFirst t ≫ onLast E = (h.rParam γ : k) • onLast E
    simp only [htv, hE, sF, sL, Linear.smul_comp, Linear.comp_smul, h.cupcap_cFirst_cupcap,
      smul_smul]
    congr 1
    linear_combination hr
  have far : ∀ (u v : End (X ⊗ X)) (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
      End.of (ePlace u n i) * End.of (ePlace v n j) =
        End.of (ePlace v n j) * End.of (ePlace u n i) :=
    fun u v i j hij => (ePlace_comm u v hij (hlt j)).symm
  refine
    { e_mul_e := fun i => ?_
      braid := fun i j hij => ?_
      g_comm := fun i j hij => ?_
      g_e_comm := fun i j hij => ?_
      e_comm := fun i j hij => ?_
      e_e_e := fun i j hij => ?_
      g_g_e := fun i j hij => ?_
      e_g_g := fun i j hij => ?_
      skein := fun i => ?_
      g_mul_e := fun i => ?_
      e_mul_g := fun i => ?_
      e_g_e := fun i j hij => ?_ }
  all_goals try simp only [coe_placedBraiding, ← htv]
  · simpa only [map_mul, map_smul, ePlaceAlgHom_apply] using two i hE2
  · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (i : ℕ) + 3 ≤ n by omega)
    have := congrArg F b1
    simpa only [map_mul, (hF _).1, (hF _).2, hij] using this
  · exact far t t i j hij
  · rcases le_total i.val j.val with h' | h'
    · exact far t E i j (by rw [Nat.dist_eq_sub_of_le h'] at hij; omega)
    · exact (far E t j i (by rw [Nat.dist_eq_sub_of_le_right h'] at hij; omega)).symm
  · exact far E E i j hij
  · rcases (show i.val + 1 = j.val ∨ j.val + 1 = i.val by unfold Nat.dist at hij; omega) with
      h' | h'
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (i : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, (hF _).1, (hF _).2, h'] using congrArg F e1
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (j : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, (hF _).1, (hF _).2, h'] using congrArg F e2
  · rcases (show i.val + 1 = j.val ∨ j.val + 1 = i.val by unfold Nat.dist at hij; omega) with
      h' | h'
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (i : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, (hF _).1, (hF _).2, h'] using congrArg F gge1
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (j : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, (hF _).1, (hF _).2, h'] using congrArg F gge2
  · rcases (show i.val + 1 = j.val ∨ j.val + 1 = i.val by unfold Nat.dist at hij; omega) with
      h' | h'
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (i : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, (hF _).1, (hF _).2, h'] using congrArg F egg1
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (j : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, (hF _).1, (hF _).2, h'] using congrArg F egg2
  · have h1 := two i hskein
    simp only [map_sub, map_smul, map_one] at h1
    rw [ePlaceAlgHom_apply, ePlaceAlgHom_apply, ePlaceAlgHom_apply] at h1
    have h2 : ((placedBraiding X γ n i)⁻¹ : (End (lpow X n))ˣ) =
        (ePlaceAlgHom k X (hlt i) (((scaledBraiding X γ)⁻¹ : (End (X ⊗ X))ˣ) : End (X ⊗ X))) :=
      rfl
    rw [h2, ePlaceAlgHom_apply]
    exact h1
  · simpa only [map_mul, map_smul, ePlaceAlgHom_apply] using two i htE
  · simpa only [map_mul, map_smul, ePlaceAlgHom_apply] using two i hEt
  · rcases (show i.val + 1 = j.val ∨ j.val + 1 = i.val by unfold Nat.dist at hij; omega) with
      h' | h'
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (i : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, map_smul, (hF _).1, (hF _).2, h'] using congrArg F ege1
    · obtain ⟨F, hF⟩ := exists_ePlaceTriple k X (show (j : ℕ) + 3 ≤ n by omega)
      simpa only [map_mul, map_smul, (hF _).1, (hF _).2, h'] using congrArg F ege2

end SelfDual

end KazhdanWenzl
