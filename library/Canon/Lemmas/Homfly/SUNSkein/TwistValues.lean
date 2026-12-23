/-
The twist on the objects of the small diagrams of Blanchet's category.
-/
import Canon.Homfly.SUNSkein
import Canon.Lemmas.Homfly.SUNSkein.ColumnImage
import Canon.Lemmas.Homfly.SUNSkein.PointValues
import Canon.Lemmas.Homfly.SUNSkein.PurifiedPoint
import Canon.Lemmas.Homfly.SUNSkein.Ribbon
import Canon.Lemmas.Homfly.SUNSkein.RowTwo

/-!
# Framing values

A full turn multiplies the object of a diagram `μ` with `n` cells by
`x ^ n² s ^ (N n + 2 ∑ (j - i))`, the sum over the cells `(i, j)` of `μ`.
Here this is shown for one and for two cells.

* `Homfly.braidFirst_comp_row_two`, `Homfly.braidFirst_comp_antisymmetriser_two`: under the
  crossing relation the crossing of two factors is `x s` on the symmetriser and `-x s⁻¹` on the
  antisymmetriser.
* `Homfly.SUNSkeinCategory.twist_young_box`, `Homfly.SUNSkeinCategory.twist_young_row_two`,
  `Homfly.SUNSkeinCategory.twist_young_column_two`: the twist on the box, the row and the column
  of two cells.
-/

open CategoryTheory MonoidalCategory BraidRep YoungDiagram QuantumGroup

universe w v u

noncomputable section

namespace Homfly

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] (x s : kˣ) (W : C)

omit [Preadditive C] in
/-- The crossing of two factors is the braiding. -/
theorem braidFirst_unit_hom :
    (braidFirst W (𝟙_ C)).hom = W ◁ (ρ_ W).hom ≫ (β_ W W).hom ≫ W ◁ (ρ_ W).inv := by
  rw [braidFirst_hom]
  monoidal

/-- The twist of two factors on which it is `c` is `c²` times the square of the crossing. -/
theorem twist_tensorPow_two [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}
    (hθ : TensorCat.IsTwist θ) {c : k} (hc : θ.hom.app W = c • 𝟙 W) :
    θ.hom.app (tensorPow W 2) =
      c ^ 2 • ((braidFirst W (𝟙_ C)).hom ≫ (braidFirst W (𝟙_ C)).hom) := by
  have hn : W ◁ (ρ_ W).hom ≫ θ.hom.app (W ⊗ W) =
      θ.hom.app (W ⊗ W ⊗ 𝟙_ C) ≫ W ◁ (ρ_ W).hom :=
    θ.hom.naturality (W ◁ (ρ_ W).hom)
  have ht : θ.hom.app (W ⊗ W) = c ^ 2 • ((β_ W W).hom ≫ (β_ W W).hom) := by
    rw [hθ W W, hc]
    erw [MonoidalCategory.tensorHom_def]
    simp [smul_smul, sq]
  change θ.hom.app (W ⊗ W ⊗ 𝟙_ C) = _
  rw [← cancel_mono (W ◁ (ρ_ W).hom), ← hn, ht, braidFirst_unit_hom]
  simp

variable {x s W}

/-- Under the crossing relation the crossing squares to `x (s - s⁻¹)` times itself plus `x²`. -/
theorem braidFirst_comp_self
    (hW : (↑x⁻¹ : k) • (β_ W W).hom - (x : k) • (β_ W W).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) • 𝟙 (W ⊗ W)) :
    (braidFirst W (𝟙_ C)).hom ≫ (braidFirst W (𝟙_ C)).hom =
      ((x : k) * ((s : k) - ((s⁻¹ : kˣ) : k))) • (braidFirst W (𝟙_ C)).hom +
        (x : k) ^ 2 • 𝟙 (W ⊗ W ⊗ 𝟙_ C) := by
  have h := congrArg (fun g => (x : k) • ((β_ W W).hom ≫ g)) hW
  simp only [Preadditive.comp_sub, Linear.comp_smul, Iso.hom_inv_id, smul_sub, smul_smul,
    Units.mul_inv, one_smul, Category.comp_id, ← sq] at h
  rw [sub_eq_iff_eq_add] at h
  rw [braidFirst_unit_hom]
  simp [reassoc_of% h]

variable (x s W)

/-- The antisymmetriser of two factors as a combination of the identity and the crossing. -/
theorem antisymmetriser_two_eq :
    (show tensorPow W 2 ⟶ tensorPow W 2 from antisymmetriser x s W 2) =
      ((s : k) / ((s : k) + ((s⁻¹ : kˣ) : k))) • 𝟙 (tensorPow W 2) +
        (((s : k) / ((s : k) + ((s⁻¹ : kˣ) : k))) * (-(↑(x * s)⁻¹ : k))) •
          (show tensorPow W 2 ⟶ tensorPow W 2 from (braidFirst W (𝟙_ C)).hom) := by
  have h1 : (rep W 2 (Hecke.positivePermBraid (1 : Equiv.Perm (Fin 2)))).hom = 𝟙 _ := by
    rw [Hecke.positivePermBraid, Garside.Perm.permBraid_one (Braid.braidRel_σ 1), map_one]
    rfl
  have h2 : (rep W 2 (Hecke.positivePermBraid (Equiv.swap (0 : Fin 2) 1))).hom =
      (braidFirst W (𝟙_ C)).hom := by
    rw [Hecke.positivePermBraid, show Equiv.swap (0 : Fin 2) 1 =
      Garside.Perm.adjSwap (0 : Fin 1) from rfl,
      Garside.Perm.permBraid_adjSwap (Braid.braidRel_σ 1), BraidRep.rep_σ]
    rfl
  unfold antisymmetriser
  rw [show (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} from by decide, Finset.sum_pair (by decide), map_add,
    show braidSumEnd k W 2 = MonoidAlgebra.lift k _ _ (braidEnd W 2) from rfl,
    MonoidAlgebra.lift_single, MonoidAlgebra.lift_single, Garside.Perm.invCount_one,
    show Garside.Perm.invCount (Equiv.swap (0 : Fin 2) 1) = 1 by decide, smul_add, smul_smul,
    smul_smul, pow_zero, pow_one, mul_one]
  rw [show braidEnd W 2 (Hecke.positivePermBraid 1) =
      (rep W 2 (Hecke.positivePermBraid 1)).hom from rfl,
    show braidEnd W 2 (Hecke.positivePermBraid (Equiv.swap 0 1)) =
      (rep W 2 (Hecke.positivePermBraid (Equiv.swap 0 1))).hom from rfl, h1, h2,
    show (qFactorial s 2)⁻¹ * (s : k) ^ Nat.choose 2 2 =
      (s : k) / ((s : k) + ((s⁻¹ : kˣ) : k)) by
      simp [qFactorial, Finset.prod_range_succ, qInt, Finset.sum_range_succ, div_eq_mul_inv,
        mul_comm]]

variable {x s W}

/-- **The crossing is `-x s⁻¹` on the antisymmetriser of two factors.** -/
theorem braidFirst_comp_antisymmetriser_two
    (hW : (↑x⁻¹ : k) • (β_ W W).hom - (x : k) • (β_ W W).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) • 𝟙 (W ⊗ W)) :
    (show tensorPow W 2 ⟶ tensorPow W 2 from (braidFirst W (𝟙_ C)).hom) ≫
        (show tensorPow W 2 ⟶ tensorPow W 2 from antisymmetriser x s W 2) =
      (-((x : k) * ((s⁻¹ : kˣ) : k))) •
        (show tensorPow W 2 ⟶ tensorPow W 2 from antisymmetriser x s W 2) := by
  let b : tensorPow W 2 ⟶ tensorPow W 2 := (braidFirst W (𝟙_ C)).hom
  have hb : b ≫ b = ((x : k) * ((s : k) - ((s⁻¹ : kˣ) : k))) • b +
      (x : k) ^ 2 • 𝟙 (tensorPow W 2) := braidFirst_comp_self hW
  rw [antisymmetriser_two_eq]
  change b ≫ (_ • 𝟙 _ + _ • b) = _ • (_ • 𝟙 _ + _ • b)
  rw [Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul, Category.comp_id, hb]
  have hs := s.ne_zero
  have hx := x.ne_zero
  generalize (s : k) / ((s : k) + ((s⁻¹ : kˣ) : k)) = a
  match_scalars <;> field_simp
  ring

/-- **The crossing is `x s` on the symmetriser of two factors.** -/
theorem braidFirst_comp_row_two
    (hW : (↑x⁻¹ : k) • (β_ W W).hom - (x : k) • (β_ W W).inv =
      ((s : k) - ((s⁻¹ : kˣ) : k)) • 𝟙 (W ⊗ W))
    (h2 : (s : k) + ((s⁻¹ : kˣ) : k) ≠ 0) :
    (show tensorPow W 2 ⟶ tensorPow W 2 from (braidFirst W (𝟙_ C)).hom) ≫
        (show tensorPow W 2 ⟶ tensorPow W 2 from
          youngMorphism x s W (ofRowLens [2] (by decide))) =
      ((x : k) * (s : k)) •
        (show tensorPow W 2 ⟶ tensorPow W 2 from
          youngMorphism x s W (ofRowLens [2] (by decide))) := by
  let b : tensorPow W 2 ⟶ tensorPow W 2 := (braidFirst W (𝟙_ C)).hom
  let g : tensorPow W 2 ⟶ tensorPow W 2 := antisymmetriser x s W 2
  have hy : (show tensorPow W 2 ⟶ tensorPow W 2 from
      youngMorphism x s W (ofRowLens [2] (by decide))) = 𝟙 _ - g :=
    eq_sub_of_add_eq (youngMorphism_row_two_add_antisymmetriser x s W h2)
  have hg : g = ((s : k) / ((s : k) + ((s⁻¹ : kˣ) : k))) • 𝟙 (tensorPow W 2) +
      (((s : k) / ((s : k) + ((s⁻¹ : kˣ) : k))) * (-(↑(x * s)⁻¹ : k))) • b :=
    antisymmetriser_two_eq x s W
  have hbg : b ≫ g = (-((x : k) * ((s⁻¹ : kˣ) : k))) • g :=
    braidFirst_comp_antisymmetriser_two hW
  change b ≫ (show tensorPow W 2 ⟶ tensorPow W 2 from _) = _
  rw [hy]
  change b ≫ (𝟙 _ - g) = _
  rw [Preadditive.comp_sub, Category.comp_id, hbg, hg]
  have hs := s.ne_zero
  have hx := x.ne_zero
  rw [Units.val_inv_eq_inv_val] at h2
  have h3 : 1 + (s : k) ^ 2 ≠ 0 := fun h => h2 (by field_simp; linear_combination h)
  rw [Units.val_inv_eq_inv_val,
    show (s : k) / ((s : k) + (s : k)⁻¹) = (s : k) ^ 2 / (1 + (s : k) ^ 2)
    by rw [div_eq_div_iff h2 h3]; field_simp; ring]
  match_scalars <;> field_simp <;> ring

end Homfly

namespace Homfly.SUNSkeinCategory

variable {k : Type w} [Field k] {N : ℕ} (x s : kˣ)

/-- A value of the twist on a Young idempotent is the value on the object of the diagram. -/
theorem twist_young_of_comp {μ : YoungDiagram} (hμ : μ ∈ completionLabels s)
    (hy : youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ ≫
        youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ =
      youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ)
    {c : k}
    (h : (CouponSkeinCategory.twist (k := k) (N := N) x s).hom.app
          (tensorPow (CouponSkeinCategory.obj x s [false]) μ.cells.card) ≫
        youngMorphism x s (CouponSkeinCategory.obj x s [false]) μ =
      c • youngMorphism x s (CouponSkeinCategory.obj x s [false]) μ) :
    (twist (k := k) (N := N) x s).hom.app (young x s μ) = c • 𝟙 (young x s μ) := by
  refine ObjectProperty.hom_ext _ ?_
  change (TensorIdeal.Quotient.natIsoId (sunNegligibleIdeal k N x s)
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist (k := k) (N := N) x s))).hom.app
        (young x s μ).obj = c • 𝟙 (young x s μ).obj
  rw [young_obj x s hμ hy]
  refine Eq.trans (congrArg (sunNegligibleIdeal k N x s).quotientFunctor.map
    (Idempotents.Karoubi.Hom.ext ?_ :
      (TensorCat.karoubiTwist (CouponSkeinCategory.twist (k := k) (N := N) x s)).hom.app
        (TensorCat.idempotentCompletion.mk _ _ hy) = c • 𝟙 _)) ?_
  · exact (((CouponSkeinCategory.twist (k := k) (N := N) x s).hom.naturality
      (youngMorphism x s (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) μ)).trans h)
  · exact ((sunNegligibleIdeal k N x s).quotientFunctor.map_smul _ _).trans
      (congrArg (c • ·) ((sunNegligibleIdeal k N x s).quotientFunctor.map_id _))

/-- The twist of two upward points on a morphism that absorbs the crossing. -/
theorem twist_two_points_comp
    {y : tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) 2 ⟶
      tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) 2} {a : k}
    (h : (show tensorPow (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) 2 ⟶ _ from
        (braidFirst (CouponSkeinCategory.obj (k := k) (N := N) x s [false]) (𝟙_ _)).hom) ≫ y =
      a • y) :
    (CouponSkeinCategory.twist (k := k) (N := N) x s).hom.app
          (tensorPow (CouponSkeinCategory.obj x s [false]) 2) ≫ y =
      (((x : k) * (s : k) ^ N) ^ 2 * a ^ 2) • y := by
  let W : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  let b : tensorPow W 2 ⟶ tensorPow W 2 := (braidFirst W (𝟙_ _)).hom
  have hb : b ≫ y = a • y := h
  have ht : (CouponSkeinCategory.twist (k := k) (N := N) x s).hom.app (tensorPow W 2) =
      ((x : k) * (s : k) ^ N) ^ 2 • (b ≫ b) :=
    Homfly.twist_tensorPow_two W (CouponSkeinCategory.isTwist_twist x s)
      (CouponSkeinCategory.twist_point x s)
  refine (congrArg (· ≫ y) ht).trans ?_
  rw [Linear.smul_comp, Category.assoc, hb, Linear.comp_smul, hb, smul_smul, smul_smul, sq a,
    mul_assoc]

/-- **The twist of the box is `x sᴺ`.** -/
theorem twist_young_box :
    (twist (k := k) (N := N) x s).hom.app (young x s (ofRowLens [1] (by decide))) =
      ((x : k) * (s : k) ^ N) • 𝟙 _ := by
  let W : CouponSkeinCategory k N x s := CouponSkeinCategory.obj x s [false]
  have hy : (show tensorPow W 1 ⟶ tensorPow W 1 from
      youngMorphism x s W (ofRowLens [1] (by decide))) = 𝟙 _ :=
    youngMorphism_of_card_eq_one x s W (μ := ofRowLens [1] (by decide)) (by decide)
  refine twist_young_of_comp x s (μ := ofRowLens [1] (by decide))
    (mem_completionLabels_of_card_le_one (by decide)) ?_ ?_
  · change (show tensorPow W 1 ⟶ tensorPow W 1 from _) ≫ _ = _
    exact (congrArg (fun g : tensorPow W 1 ⟶ tensorPow W 1 => g ≫ g) hy).trans
      ((Category.id_comp _).trans hy.symm)
  · let θ := CouponSkeinCategory.twist (k := k) (N := N) x s
    have hn : (ρ_ W).hom ≫ θ.hom.app W = θ.hom.app (W ⊗ 𝟙_ _) ≫ (ρ_ W).hom :=
      θ.hom.naturality (ρ_ W).hom
    rw [CouponSkeinCategory.twist_point] at hn
    have ht : θ.hom.app (W ⊗ 𝟙_ _) = ((x : k) * (s : k) ^ N) • 𝟙 (W ⊗ 𝟙_ _) := by
      rw [← cancel_mono (ρ_ W).hom, ← hn, Linear.comp_smul, Linear.smul_comp]
      exact congrArg (_ • ·) ((Category.comp_id _).trans (Category.id_comp _).symm)
    exact (congrArg (· ≫ _) ht).trans ((Linear.smul_comp _ _ _ _ _ _).trans
      (congrArg (_ • ·) (Category.id_comp _)))

/-- **The twist of the row of two cells is `x⁴ s^(2N+2)`.** -/
theorem twist_young_row_two (h2 : (s : k) + ((s⁻¹ : kˣ) : k) ≠ 0) :
    (twist (k := k) (N := N) x s).hom.app (young x s (ofRowLens [2] (by decide))) =
      ((x : k) ^ 4 * (s : k) ^ (2 * N + 2)) • 𝟙 _ := by
  refine twist_young_of_comp x s (mem_completionLabels_of_card_le_two h2 (by decide))
    (Homfly.youngMorphism_comp_self x s _ _
    (CouponSkeinCategory.crossing_point (k := k) (N := N) x s) rfl _
      (by rw [hookProduct_row_two]; exact h2)) ?_
  have e : (x : k) ^ 4 * (s : k) ^ (2 * N + 2) =
      ((x : k) * (s : k) ^ N) ^ 2 * ((x : k) * (s : k)) ^ 2 := by ring
  rw [e]
  exact twist_two_points_comp x s
    (Homfly.braidFirst_comp_row_two (CouponSkeinCategory.crossing_point x s) h2)

/-- **The twist of the column of two cells is `x⁴ s^(2N-2)`.** -/
theorem twist_young_column_two (h2 : (s : k) + ((s⁻¹ : kˣ) : k) ≠ 0) :
    (twist (k := k) (N := N) x s).hom.app (young x s (ofRowLens [1, 1] (by decide))) =
      ((x : k) ^ 4 * ((s : k) ^ (2 * N) * ((s⁻¹ : kˣ) : k) ^ 2)) • 𝟙 _ := by
  have hcol : (ofRowLens [1, 1] (by decide) : YoungDiagram).colLen 1 = 0 :=
    Nat.eq_zero_of_not_pos fun h => by
      have := mem_iff_lt_colLen.2 h
      revert this
      decide
  refine twist_young_of_comp x s (mem_completionLabels_of_card_le_two h2 (by decide))
    (Homfly.youngMorphism_comp_self x s _ _
    (CouponSkeinCategory.crossing_point (k := k) (N := N) x s) rfl _ ?_) ?_
  · rw [hookProduct, show (ofRowLens [1, 1] (by decide) : YoungDiagram).cells =
      {(0, 0), (1, 0)} from by decide, Finset.prod_pair (by decide)]
    have hc : (ofRowLens [1, 1] (by decide) : YoungDiagram).colLen 0 = 2 := by
      refine eq_of_forall_lt_iff fun b => ?_
      rw [← mem_iff_lt_colLen, mem_ofRowLens]
      match b with
      | 0 | 1 => simp
      | n + 2 => simp
    rw [hookLength_of_column hcol (hc.symm ▸ by norm_num),
      hookLength_of_column hcol (hc.symm ▸ by norm_num), hc]
    simpa [qInt, Finset.sum_range_succ, add_comm, show Int.sign 2 = 1 from rfl] using h2
  · have e : (x : k) ^ 4 * ((s : k) ^ (2 * N) * ((s⁻¹ : kˣ) : k) ^ 2) =
        ((x : k) * (s : k) ^ N) ^ 2 * (-((x : k) * ((s⁻¹ : kˣ) : k))) ^ 2 := by ring
    rw [e, youngMorphism_of_column x s _ hcol]
    exact twist_two_points_comp x s
      (Homfly.braidFirst_comp_antisymmetriser_two (CouponSkeinCategory.crossing_point x s))

end Homfly.SUNSkeinCategory

end
