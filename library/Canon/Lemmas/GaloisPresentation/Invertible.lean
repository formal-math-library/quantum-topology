/-
A graded special Frobenius algebra whose part of degree one is the unit object.
-/
import Canon.Lemmas.GaloisPresentation.Comultiplication
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.TensorCat.GradingEpi
import Canon.Lemmas.Bimod.Grading
import Canon.TensorCat.Invertible
import Canon.BraidRep.Basic

/-!
# A graded special Frobenius algebra whose part of degree one is the unit object

Let `D` be a fusion category graded by the cyclic group with `p` elements, `p` prime, and `B`
a connected special Frobenius algebra of `D`, not of degree `1`, whose part of degree `1` is
the unit object. Then the parts `B_g` of `B` are invertible objects with `B_g ⊗ B_h ≅ B_{gh}`,
so `B` is the sum of the powers `z^j`, `j < p`, of the invertible object `z`, its part of the
degree of a generator.

* `TensorCat.Grading.closure_setOf_proj_ne_zero_of_not_component`: in a group of prime order
  the degrees of an object that is not of degree `1` generate the group.
* `TensorCat.Grading.nonempty_tensor_iso`: `B_g ⊗ B_h ≅ B_{gh}`, for any group of degrees:
  the multiplication is inverted by `x ↦ N • x b_{h⁻¹}`, where `b` is the central copairing
  and `N` the order of the group.
* `TensorCat.Grading.isInvertible_part`: the parts are invertible objects.
* `TensorCat.exists_invertible_of_proj_one_eq`: the decomposition of `B`.
-/

universe w w' v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonObj

namespace TensorCat

namespace Grading

section Support

variable {G : Type w} [Group G] [DecidableEq G] [Finite G] {C : Type u} [Category.{v} C]
  [Preadditive C] [MonoidalCategory C] (γ : Grading G C)

/-- In a group of prime order the degrees of an object that is not of degree `1` generate the
group. -/
theorem closure_setOf_proj_ne_zero_of_not_component (hp : (Nat.card G).Prime) {X : C}
    (hX : ¬ γ.component 1 X) : Subgroup.closure {i : G | γ.proj i X ≠ 0} = ⊤ := by
  obtain ⟨i, hi1, hi⟩ : ∃ i : G, i ≠ 1 ∧ γ.proj i X ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact hX (γ.of_proj_eq_zero fun a ha => hcon a ha)
  exact γ.closure_setOf_proj_ne_zero_of_prime hp hi1 hi

end Support

section Parts

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C) {A : C}
  {z : G → C} {i : ∀ g, z g ⟶ A} {r : ∀ g, A ⟶ z g} (hir : ∀ g, i g ≫ r g = 𝟙 (z g))
  (hri : ∀ g, r g ≫ i g = γ.proj g A)

include hir hri

/-- The inclusion of the part of degree `g` is fixed by the projection of degree `g`. -/
theorem incl_comp_proj (g : G) : i g ≫ γ.proj g A = i g := by
  rw [← hri, ← Category.assoc, hir, Category.id_comp]

/-- The retraction onto the part of degree `g` is fixed by the projection of degree `g`. -/
theorem proj_comp_retr (g : G) : γ.proj g A ≫ r g = r g := by
  rw [← hri, Category.assoc, hir, Category.comp_id]

/-- The parts of different degrees are orthogonal. -/
theorem incl_comp_retr_of_ne {g h : G} (hgh : g ≠ h) : i g ≫ r h = 0 := by
  rw [← incl_comp_proj γ hir hri g, ← proj_comp_retr γ hir hri h, Category.assoc,
    ← Category.assoc (γ.proj g A), γ.proj_comp_proj, if_neg hgh, zero_comp, comp_zero]

/-- The tensor product of two inclusions of parts is fixed by the projections. -/
theorem tensorHom_incl_comp_proj (g h : G) :
    (i g ⊗ₘ i h) ≫ γ.proj g A ▷ A ≫ A ◁ γ.proj h A = i g ⊗ₘ i h := by
  rw [← MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_comp_tensorHom,
    incl_comp_proj γ hir hri, incl_comp_proj γ hir hri]

/-- The tensor product of two retractions onto parts is fixed by the projections. -/
theorem proj_comp_tensorHom_retr (g h : G) :
    (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ (r g ⊗ₘ r h) = r g ⊗ₘ r h := by
  rw [← MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_comp_tensorHom,
    proj_comp_retr γ hir hri, proj_comp_retr γ hir hri]

end Parts

section Strong

variable (k : Type w') [Field k] {G : Type w} [Group G] [DecidableEq G] {C : Type u}
  [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] (γ : Grading G C) {A : C} [MonObj A]
  {z : G → C} {i : ∀ g, z g ⟶ A} {r : ∀ g, A ⟶ z g} (hir : ∀ g, i g ≫ r g = 𝟙 (z g))
  (hri : ∀ g, r g ≫ i g = γ.proj g A)
  {ε₀ : A ⟶ 𝟙_ C} (hε : η[A] ≫ ε₀ = 𝟙 (𝟙_ C)) (h1 : γ.proj 1 A = ε₀ ≫ η[A])
  {b : 𝟙_ C ⟶ A ⊗ A} (hb : elemMul b = mulElem b) {t N : k} (hN : N * t = 1)
  (ht : ∀ g : G, b ≫ γ.proj g A ▷ A ≫ μ[A] = t • η[A])
  (hb1 : b ≫ γ.proj 1 A ▷ A = t • ((λ_ (𝟙_ C)).inv ≫ (η[A] ⊗ₘ η[A])))

include hir hri hb hN ht hb1 in
/-- **The multiplication of a strongly graded algebra.** Let `b` be a central element of
`A ⊗ A` whose parts all have the product `t • 1`, with `N * t = 1`, and whose part of degree
`1` is `t • 1 ⊗ 1`. Then the parts `z g` of `A` satisfy `z g ⊗ z h ≅ z (g * h)`: the
multiplication has the inverse `x ↦ N • x b_{h⁻¹}`. -/
theorem nonempty_tensor_iso (g h : G) : Nonempty (z g ⊗ z h ≅ z (g * h)) := by
  refine ⟨⟨(i g ⊗ₘ i h) ≫ μ[A] ≫ r (g * h),
    N • (i (g * h) ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫ (r g ⊗ₘ r h)), ?_, ?_⟩⟩
  · have e1 := γ.whisker_proj_mul_proj (A := A) g h
    have e2 := γ.whisker_proj_mul_mulElem k hb hb1 g h
    calc ((i g ⊗ₘ i h) ≫ μ[A] ≫ r (g * h)) ≫
          (N • (i (g * h) ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫ (r g ⊗ₘ r h)))
        = N • ((i g ⊗ₘ i h) ≫ ((γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] ≫
            γ.proj (g * h) A) ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫ (r g ⊗ₘ r h)) := by
          rw [Linear.comp_smul]
          congr 1
          conv_lhs => rw [← tensorHom_incl_comp_proj γ hir hri g h]
          simp only [Category.assoc]
          rw [reassoc_of% (hri (g * h))]
      _ = N • ((i g ⊗ₘ i h) ≫ ((γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] ≫
            mulElem (b ≫ γ.proj h⁻¹ A ▷ A)) ≫ (r g ⊗ₘ r h)) := by
          rw [e1]
          simp only [Category.assoc]
      _ = N • t • ((i g ⊗ₘ i h) ≫ (γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ (r g ⊗ₘ r h)) := by
          rw [e2, Linear.smul_comp, Linear.comp_smul]
      _ = 𝟙 (z g ⊗ z h) := by
          rw [proj_comp_tensorHom_retr γ hir hri, MonoidalCategory.tensorHom_comp_tensorHom,
            hir, hir, MonoidalCategory.id_tensorHom_id, smul_smul, hN, one_smul]
  · have e3 := γ.proj_comp_mulElem_comp_whisker (A := A) b g h
    have e4 := mulElem_mul_of_eq_smul k ((Category.assoc _ _ _).trans (ht h⁻¹))
    calc (N • (i (g * h) ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫ (r g ⊗ₘ r h))) ≫
          (i g ⊗ₘ i h) ≫ μ[A] ≫ r (g * h)
        = N • (i (g * h) ≫ (γ.proj (g * h) A ≫ mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫
            γ.proj g A ▷ A ≫ A ◁ γ.proj h A) ≫ μ[A] ≫ r (g * h)) := by
          rw [Linear.smul_comp]
          congr 1
          conv_lhs => rw [← incl_comp_proj γ hir hri (g * h)]
          simp only [Category.assoc]
          rw [MonoidalCategory.tensorHom_comp_tensorHom_assoc, hri, hri,
            MonoidalCategory.tensorHom_def, Category.assoc]
      _ = N • (i (g * h) ≫ γ.proj (g * h) A ≫ (mulElem (b ≫ γ.proj h⁻¹ A ▷ A) ≫ μ[A]) ≫
            r (g * h)) := by
          rw [e3]
          simp only [Category.assoc]
      _ = 𝟙 (z (g * h)) := by
          rw [e4, Linear.smul_comp, Linear.comp_smul, Linear.comp_smul, Category.id_comp,
            ← Category.assoc, incl_comp_proj γ hir hri, hir, smul_smul, hN, one_smul]

include hir hri hε h1 in
omit [MonoidalPreadditive C] in
/-- The part of degree `1` of an algebra is the unit object, if the projection onto it
factors through the unit of the algebra. -/
theorem nonempty_part_one_iso_unit : Nonempty (z 1 ≅ 𝟙_ C) := by
  refine ⟨⟨i 1 ≫ ε₀, η[A] ≫ r 1, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc ε₀, ← h1, ← hri, Category.assoc, hir, Category.comp_id,
      hir]
  · rw [Category.assoc, ← Category.assoc (r 1), hri, h1, Category.assoc, hε, Category.comp_id,
      hε]

include hir hri hε h1 hb hN ht hb1

/-- The parts of a strongly graded algebra whose part of degree `1` is the unit object are
invertible objects. -/
theorem isInvertible_part (g : G) : IsInvertible (z g) := by
  obtain ⟨e⟩ := nonempty_part_one_iso_unit γ hir hri hε h1
  obtain ⟨e₁⟩ := nonempty_tensor_iso k γ hir hri hb hN ht hb1 g g⁻¹
  obtain ⟨e₂⟩ := nonempty_tensor_iso k γ hir hri hb hN ht hb1 g⁻¹ g
  exact (exists_exactPairing_isIso_iff (z g)).2 ⟨z g⁻¹,
    ⟨e₁ ≪≫ eqToIso (by rw [mul_inv_cancel]) ≪≫ e⟩,
    ⟨e₂ ≪≫ eqToIso (by rw [inv_mul_cancel]) ≪≫ e⟩⟩

/-- The tensor powers of the part of degree `a` are the parts of the degrees `a ^ n`. -/
theorem nonempty_tensorPow_iso (a : G) (n : ℕ) :
    Nonempty (BraidRep.tensorPow (z a) n ≅ z (a ^ n)) := by
  induction n with
  | zero =>
    obtain ⟨e⟩ := nonempty_part_one_iso_unit γ hir hri hε h1
    exact ⟨e.symm ≪≫ eqToIso (by rw [pow_zero])⟩
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨e'⟩ := nonempty_tensor_iso k γ hir hri hb hN ht hb1 a (a ^ n)
    exact ⟨whiskerLeftIso (z a) e ≪≫ e' ≪≫ eqToIso (by rw [pow_succ'])⟩

end Strong

end Grading

variable (k : Type w) [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [IsFusion k D] [MonoidalPreadditive D] [MonoidalLinear k D]

/-- A connected special Frobenius algebra, not of degree `1`, of a fusion category graded by
the cyclic group with `p` elements, `p` prime, whose part of degree `1` is the unit object, is
the sum of the powers `z^j`, `j < p`, of an invertible object `z` of the degree of a
generator. -/
theorem exists_invertible_of_proj_one_eq {p : ℕ} (hp : p.Prime)
    (γ : Grading (Multiplicative (ZMod p)) D) (B : Mon D) (hfrob : IsSpecialFrobenius B.X)
    (hconn : Module.finrank k (𝟙_ D ⟶ B.X) = 1) (hB : ¬ γ.component 1 B.X)
    (r : B.X ⟶ 𝟙_ D) (hr : η[B.X] ≫ r = 𝟙 (𝟙_ D)) (hr' : r ≫ η[B.X] = γ.proj 1 B.X) :
    ∃ z : D, γ.component (Multiplicative.ofAdd 1) z ∧ IsInvertible z ∧
      ∃ c : Bicone fun j : Fin p => BraidRep.tensorPow z j,
        Nonempty c.IsBilimit ∧ Nonempty (B.X ≅ c.pt) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨-, b, -, -, hb, hμ⟩ := hfrob
  have hcard : Nat.card (Multiplicative (ZMod p)) = p :=
    (Nat.card_congr Multiplicative.toAdd).trans (Nat.card_zmod p)
  have hS := γ.closure_setOf_proj_ne_zero_of_not_component (hcard.symm ▸ hp) hB
  have hN0 := γ.card_ne_zero_of_copairing (k := k) hconn hb hμ hS
  have ht := γ.copairing_proj_whiskerRight_mul (k := k) hconn hb hμ hS
  have hb1 := γ.copairing_proj_one (k := k) hconn hb hμ hS hr hr'.symm
  have hN := mul_inv_cancel₀ hN0
  have hic : IsIdempotentComplete D := by
    let := IsLocallyFinite.toAbelian k D
    infer_instance
  have hsplit : ∀ g : Multiplicative (ZMod p), ∃ (Z : D) (i : Z ⟶ B.X) (q : B.X ⟶ Z),
      i ≫ q = 𝟙 Z ∧ q ≫ i = γ.proj g B.X := fun g =>
    IsIdempotentComplete.idempotents_split B.X (γ.proj g B.X)
      (by rw [γ.proj_comp_proj, if_pos rfl])
  choose z i q hir hri using hsplit
  have hinj : ∀ j j' : Fin p, (Multiplicative.ofAdd (1 : ZMod p)) ^ (j : ℕ) =
      (Multiplicative.ofAdd (1 : ZMod p)) ^ (j' : ℕ) → j = j' := by
    intro j j' h
    rw [← ofAdd_nsmul, ← ofAdd_nsmul, nsmul_one, nsmul_one] at h
    have h' := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (Multiplicative.ofAdd.injective h)
    rw [Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt j'.isLt] at h'
    exact Fin.ext h'
  have hbij : Function.Bijective fun j : Fin p =>
      (Multiplicative.ofAdd (1 : ZMod p)) ^ (j : ℕ) := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun j j' h => hinj j j' h, by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
  have e : ∀ j : Fin p, BraidRep.tensorPow (z (Multiplicative.ofAdd 1)) j ≅
      z ((Multiplicative.ofAdd (1 : ZMod p)) ^ (j : ℕ)) := fun j =>
    (Grading.nonempty_tensorPow_iso k γ hir hri hr hr'.symm hb hN ht hb1
      (Multiplicative.ofAdd 1) j).some
  refine ⟨z (Multiplicative.ofAdd 1),
    γ.of_splitting_proj (i _) (q _) (hir _) (hri _),
    Grading.isInvertible_part k γ hir hri hr hr'.symm hb hN ht hb1 _,
    { pt := B.X
      π := fun j => q _ ≫ (e j).inv
      ι := fun j => (e j).hom ≫ i _
      ι_π := fun j j' => ?_ }, ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl _⟩⟩
  · by_cases hjj : j = j'
    · subst hjj
      rw [dif_pos rfl, eqToHom_refl, Category.assoc, ← Category.assoc (i _), hir,
        Category.id_comp, Iso.hom_inv_id]
    · rw [dif_neg hjj, Category.assoc, ← Category.assoc (i _),
        Grading.incl_comp_retr_of_ne γ hir hri fun h => hjj (hinj j j' h), zero_comp,
        comp_zero]
  · have h1 : ∀ j : Fin p, (q _ ≫ (e j).inv) ≫ (e j).hom ≫ i _ =
        γ.proj ((Multiplicative.ofAdd (1 : ZMod p)) ^ (j : ℕ)) B.X := fun j => by
      rw [Category.assoc, Iso.inv_hom_id_assoc, hri]
    change ∑ j : Fin p, (q _ ≫ (e j).inv) ≫ (e j).hom ≫ i _ = 𝟙 B.X
    rw [Finset.sum_congr rfl fun j _ => h1 j,
      hbij.sum_comp fun g => γ.proj g B.X, γ.sum_proj]

end TensorCat
