import Canon.Lemmas.FrobeniusSchur.Bantay
import Canon.Lemmas.Pivotal.Turn
import Canon.Lemmas.TensorCat.ModularCongruence
import Canon.TensorCat.TwistPivotal

/-!
# The rotation of a ribbon category is a braiding followed by a twist

Let `θ` be a ribbon structure on a braided monoidal category with duals, and give the category
the pivotal structure `TensorCat.twistPivotal θ` of the twist.  Then the map
`FrobeniusSchur.rotate`, which moves the first tensor factor of a morphism `𝟙 ⟶ V ⊗ W` to the
last place around the bottom of the morphism, is composition with the braiding `V ⊗ W ⟶ W ⊗ V`
and the twist of `V`.  Consequently the rotation operator on `Hom(𝟙, V^{⊗(n+1)})` is
post-composition with `FrobeniusSchur.braidRotation θ V n`, and the formula of Bantay, Ng and
Schauenburg computes the Frobenius–Schur indicators of a modular category:
`dim C * ν_{n+1}(V) = ∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^(n+1)`.

Over an algebraically closed field of characteristic zero this gives the Frobenius–Schur
exponent:

* `FrobeniusSchur.indicator_smul_id_eq_dim_iff_twistScalar_pow_eq_one`: `ν_N(V)` is the dimension
  of `V` for all simple objects `V` if and only if `θ_a^N = 1` for all classes `a` of simple
  objects (`N ≥ 1`);
* `FrobeniusSchur.exponent_eq_orderOf_diagonal_twistScalar`: the Frobenius–Schur exponent is the
  order of the T-matrix, the diagonal matrix of the twists.
-/

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u

namespace TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- For a twist `θ`, a morphism `𝟙 ⟶ V ⊗ W` followed by the inverse braiding is the same
morphism followed by the braiding and the twists of both factors. -/
theorem IsTwist.comp_braiding_inv {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V W : C}
    (f : 𝟙_ C ⟶ V ⊗ W) :
    f ≫ (β_ W V).inv = f ≫ (β_ V W).hom ≫ (θ.hom.app W ⊗ₘ θ.hom.app V) := by
  have hnat := θ.hom.naturality (f ≫ (β_ W V).inv)
  simp only [Functor.id_obj, Functor.id_map] at hnat
  rw [hθ.app_unit, Category.id_comp, hθ W V] at hnat
  rw [← hnat]
  simp

variable [RightRigidCategory C]

/-- For a ribbon structure `θ`, the twist may be moved from one tensor factor of a morphism
`𝟙 ⟶ W ⊗ V` to the other. -/
theorem IsRibbon.comp_whiskerRight_app {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {W V : C}
    (g : 𝟙_ C ⟶ W ⊗ V) : g ≫ θ.hom.app W ▷ V = g ≫ W ◁ θ.hom.app V := by
  have hnat : Pivotal.bendLeft W (Wᘁ : C) g ≫ θ.hom.app V =
      θ.hom.app (Wᘁ : C) ≫ Pivotal.bendLeft W (Wᘁ : C) g :=
    θ.hom.naturality (Pivotal.bendLeft W (Wᘁ : C) g)
  have hmate : η_ W (Wᘁ : C) ≫ W ◁ θ.hom.app (Wᘁ : C) =
      η_ W (Wᘁ : C) ≫ θ.hom.app W ▷ (Wᘁ : C) := by
    rw [← hθ.2 W]
    exact coevaluation_comp_rightAdjointMate (θ.hom.app W)
  have hex : W ◁ Pivotal.bendLeft W (Wᘁ : C) g ≫ θ.hom.app W ▷ V =
      θ.hom.app W ▷ (Wᘁ : C) ≫ W ◁ Pivotal.bendLeft W (Wᘁ : C) g :=
    whisker_exchange (θ.hom.app W) (Pivotal.bendLeft W (Wᘁ : C) g)
  calc g ≫ θ.hom.app W ▷ V
      = η_ W (Wᘁ : C) ≫ W ◁ Pivotal.bendLeft W (Wᘁ : C) g ≫ θ.hom.app W ▷ V := by
        rw [← Category.assoc, Pivotal.coevaluation_comp_whiskerLeft_bendLeft]
    _ = (η_ W (Wᘁ : C) ≫ W ◁ θ.hom.app (Wᘁ : C)) ≫ W ◁ Pivotal.bendLeft W (Wᘁ : C) g := by
        rw [hex, hmate, Category.assoc]
    _ = η_ W (Wᘁ : C) ≫ W ◁ (Pivotal.bendLeft W (Wᘁ : C) g ≫ θ.hom.app V) := by
        rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp, hnat]
    _ = g ≫ W ◁ θ.hom.app V := by
        rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc,
          Pivotal.coevaluation_comp_whiskerLeft_bendLeft]

end TensorCat

namespace FrobeniusSchur

open TensorCat BraidRep

section Rotate

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- For the pivotal structure of a twist `θ`, the map `rotate` is the turn through the right
dual with the left duality twisted by `θ`. -/
theorem rotate_twistPivotal_eq_turn {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V W : C}
    (f : 𝟙_ C ⟶ V ⊗ W) :
    @rotate C _ _ _ (twistPivotal θ hθ) V W f =
      @Pivotal.turn C _ _ V (Vᘁ : C) _ (twistedPairing θ V) W f := by
  have key : η_ (Vᘁ : C) ((Vᘁ : C)ᘁ : C) ≫
        (Vᘁ : C) ◁ (@PivotalCategoryB.pivotalIso C _ _ _ (twistPivotal θ hθ) V).inv =
      @ExactPairing.coevaluation _ _ _ (Vᘁ : C) V (twistedPairing θ V) :=
    coevaluation_comp_whiskerLeft_inv_of_hom_eq θ _ rfl
  dsimp only [rotate, Pivotal.turn]
  rw [← Category.assoc, key]
  rfl

/-- For the pivotal structure of a twist `θ`, the map `rotate` is composition with the inverse
braiding and the inverse twist of the factor that is moved. -/
theorem rotate_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) {V W : C} (f : 𝟙_ C ⟶ V ⊗ W) :
    @rotate C _ _ _ (twistPivotal θ hθ) V W f = f ≫ (β_ W V).inv ≫ W ◁ θ.inv.app V := by
  rw [rotate_twistPivotal_eq_turn]
  exact Pivotal.turn_twistedSwap V (Vᘁ : C) (θ.app V) f

/-- For the pivotal structure of a ribbon structure `θ`, the map `rotate` is composition with
the braiding and the twist of the factor that is moved. -/
theorem rotate_twistPivotal_of_isRibbon {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) {V W : C}
    (f : 𝟙_ C ⟶ V ⊗ W) :
    @rotate C _ _ _ (twistPivotal θ hθ.1) V W f = f ≫ (β_ V W).hom ≫ W ◁ θ.hom.app V := by
  have h1 : f ≫ (β_ W V).inv = f ≫ (β_ V W).hom ≫ θ.hom.app W ▷ V ≫ W ◁ θ.hom.app V := by
    rw [hθ.1.comp_braiding_inv, tensorHom_def]
    rfl
  have h2 : W ◁ θ.hom.app V ≫ W ◁ θ.inv.app V = 𝟙 (W ⊗ V) := by
    rw [← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app]
    exact MonoidalCategory.whiskerLeft_id W V
  have h3 := hθ.comp_whiskerRight_app (f ≫ (β_ V W).hom)
  calc @rotate C _ _ _ (twistPivotal θ hθ.1) V W f
      = (f ≫ (β_ W V).inv) ≫ W ◁ θ.inv.app V := by
        rw [rotate_twistPivotal, Category.assoc]
    _ = (f ≫ (β_ V W).hom ≫ θ.hom.app W ▷ V) ≫ W ◁ θ.hom.app V ≫ W ◁ θ.inv.app V := by
        rw [h1]
        simp only [Category.assoc]
    _ = (f ≫ (β_ V W).hom) ≫ θ.hom.app W ▷ V := by
        rw [h2]
        exact (Category.comp_id _).trans (Category.assoc _ _ _).symm
    _ = f ≫ (β_ V W).hom ≫ W ◁ θ.hom.app V := by
        rw [h3, Category.assoc]

/-- For the pivotal structure of a ribbon structure `θ`, rotating a morphism
`𝟙 ⟶ V ⊗ V^{⊗n}` and reassociating is composition with the braid rotation. -/
theorem rotate_comp_tensorPowShift_of_isRibbon {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : C) (n : ℕ)
    (f : 𝟙_ C ⟶ V ⊗ tensorPow V n) :
    @rotate C _ _ _ (twistPivotal θ hθ.1) V (tensorPow V n) f ≫ (tensorPowShift V n).hom =
      f ≫ braidRotation θ V n := by
  rw [rotate_twistPivotal_of_isRibbon hθ, braidRotation]
  simp only [Category.assoc]

end Rotate

section Linear

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C]

/-- For the pivotal structure of a ribbon structure `θ`, the rotation operator on
`Hom(𝟙, V^{⊗(n+1)})` is post-composition with the braid rotation. -/
theorem rotation_twistPivotal {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (V : C) (n : ℕ) :
    @rotation k _ C _ _ _ _ _ _ _ (twistPivotal θ hθ.1) V (n + 1) =
      Linear.rightComp k (𝟙_ C) (braidRotation θ V n) :=
  LinearMap.ext fun f => rotate_comp_tensorPowShift_of_isRibbon hθ V n f

/-- The formula of Bantay, Ng and Schauenburg for the Frobenius–Schur indicators of a modular
category, with the pivotal structure of its twist:
`dim C * ν_{n+1}(V) = ∑_{a,b} N_{a,V}^b d_a d_b (θ_b / θ_a)^(n+1)`, the sum being over the
classes of simple objects. -/
theorem premodularDim_mul_indicator [IsAlgClosed k] [Fintype (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsModular k θ) (V : C) (n : ℕ) :
    premodularDim k θ * @indicator k _ C _ _ _ _ _ _ _ (twistPivotal θ h.1.2.1) (n + 1) V =
      ∑ a : SimpleClass C, ∑ b : SimpleClass C, ribbonScalarDim k θ a.out *
        ((fusionCoeff k a.out V b.out : k) *
          ((twistScalar k θ b.out / twistScalar k θ a.out) ^ (n + 1) *
            ribbonScalarDim k θ b.out)) := by
  rw [← premodularDim_mul_trace_rightComp_braidRotation k h V n, indicator,
    rotation_twistPivotal k h.1.2 V n]
  rfl

end Linear

section Exponent

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RightRigidCategory C] [Fintype (SimpleClass C)]

/-- In a modular category over an algebraically closed field of characteristic zero, with the
pivotal structure of its twist, the indicators `ν_{n+1}(V)` of all simple objects `V` are their
dimensions if and only if `θ_a^(n+1) = 1` for all classes `a` of simple objects. -/
theorem indicator_smul_id_eq_dim_iff_twistScalar_pow_eq_one {θ : 𝟭 C ≅ 𝟭 C}
    (hC : IsModular k θ) (n : ℕ) :
    letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
    (∀ V : C, Simple V → indicator k (n + 1) V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V) ↔
      ∀ a : SimpleClass C, twistScalar k θ a.out ^ (n + 1) = 1 := by
  let _ : PivotalCategoryB C := twistPivotal θ hC.1.2.1
  have := hC.1.1
  have hU := IsTensor.unit_end (k := k) (C := C)
  have hind : ∀ V : C, indicator k (n + 1) V =
      LinearMap.trace k (𝟙_ C ⟶ V ⊗ tensorPow V n)
        (Linear.rightComp k (𝟙_ C) (braidRotation θ V n)) := by
    intro V
    rw [indicator, rotation_twistPivotal k hC.1.2 V n]
    rfl
  constructor
  · intro h
    rw [← hC.sum_fusionCoeff_twist_eq_iff k (n + 1)]
    intro c
    rw [← premodularDim_mul_trace_rightComp_braidRotation k hC c.out n, ← hind]
    congr 1
    have h1 := h c.out inferInstance
    rw [hC.1.2.dim_twistPivotal, ← hC.1.ribbonScalarDim_smul_id k c.out] at h1
    apply hU.injective
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    exact h1
  · intro h V _
    rw [hind, trace_rightComp_braidRotation_of_pow_eq_one k hC n h V,
      hC.1.ribbonScalarDim_smul_id k V, hC.1.2.dim_twistPivotal]

/-- **The Frobenius–Schur exponent of a modular category is the order of its T-matrix**
(Ng–Schauenburg). For the pivotal structure of the twist `θ` of a modular category over an
algebraically closed field of characteristic zero, the Frobenius–Schur exponent is the order of
the T-matrix, the diagonal matrix of the scalars of `θ` on the classes of simple objects. -/
theorem exponent_eq_orderOf_diagonal_twistScalar [DecidableEq (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (hC : IsModular k θ) :
    letI : PivotalCategoryB C := twistPivotal θ hC.1.2.1
    exponent k C = orderOf (twistMatrix k θ) := by
  let _ : PivotalCategoryB C := twistPivotal θ hC.1.2.1
  have hfin := hC.isOfFinOrder_diagonal_twistScalar k
  have hmem : ∀ N : ℕ, 0 < N → ((∀ V : C, Simple V →
      indicator k N V • 𝟙 (𝟙_ C) = PivotalCategoryB.dim V) ↔ twistMatrix k θ ^ N = 1) := by
    intro N hN
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    rw [twistMatrix_pow_eq_one_iff]
    exact indicator_smul_id_eq_dim_iff_twistScalar_pow_eq_one hC n
  apply le_antisymm
  · exact Nat.sInf_le ⟨hfin.orderOf_pos, (hmem _ hfin.orderOf_pos).mpr (pow_orderOf_eq_one _)⟩
  · refine le_csInf ⟨_, hfin.orderOf_pos, (hmem _ hfin.orderOf_pos).mpr (pow_orderOf_eq_one _)⟩ ?_
    rintro N ⟨hN, h⟩
    exact orderOf_le_of_pow_eq_one hN ((hmem N hN).mp h)

end Exponent

end FrobeniusSchur
