/-
Twists of a braided categorification along a parity.
-/
import Canon.KazhdanWenzl.BraidedCategorification
import Canon.TensorCat.Functor
import Canon.TensorCat.RSymbol
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.BraidedTwist
import Canon.Lemmas.TensorCat.TwistRigid

/-!
# The twists of a braided categorification along a parity

A parity is a grading by the group with two elements. For a scalar `ξ` with `ξ ^ 4 = 1` the
associativity isomorphisms multiplied by `ξ ^ 2` on three odd objects and the braiding multiplied
by `ξ` on two odd objects make a new braided categorification of the same ring. For an odd
object the scalars of the braiding are multiplied by `ξ`.
For `ξ = -1` the tensor category does not change.

* `TubaWenzl.BraidedCategorification.parityTwist`: the twist by `ξ`.
* `TubaWenzl.BraidedCategorification.negate`: the twist by `-1`, on the same tensor category.
* `TubaWenzl.BraidedCategorification.rSymbol_parityTwist_iff`,
  `TubaWenzl.BraidedCategorification.rSymbol_negate_iff`: R-symbols that are scalars.
-/

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w' w v u

namespace TensorCat.Grading

variable {k : Type w'} [CommRing k] {G : Type w} [Group G] [DecidableEq G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (γ : Grading G C)

/-- The trivial cocycle leaves the associativity isomorphisms as they are. -/
theorem twistAssociator_one (X Y Z : C) :
    γ.twistAssociator (1 : G → G → G → kˣ) X Y Z = α_ X Y Z := by
  apply Iso.ext
  apply TensorCat.Twist.hom_ext₃ γ.proj γ.degrees (sum_degrees_proj γ)
  intro a b d
  refine (TensorCat.Twist.tensorHom_comp_associator γ.proj γ.degrees (proj_comp_proj γ)
      (sum_degrees_proj γ) (1 : G → G → G → kˣ)
      (TensorCat.Twist.proj_comp_proj_self γ.proj (proj_comp_proj γ) a X)
      (TensorCat.Twist.proj_comp_proj_self γ.proj (proj_comp_proj γ) b Y)
      (TensorCat.Twist.proj_comp_proj_self γ.proj (proj_comp_proj γ) d Z)).trans ?_
  simp only [Pi.one_apply, Units.val_one, one_smul, associator_naturality]

end TensorCat.Grading

namespace TubaWenzl.BraidedCategorification

variable {k : Type w'} [Field k] [IsAlgClosed k] {A : Type w} [Ring A] {B : Set A}
  (𝒞 : BraidedCategorification.{w', w, v, u} k B)

instance instMonoidalPreadditive : MonoidalPreadditive 𝒞.C :=
  𝒞.isTensor.monoidalPreadditiveB

instance instMonoidalLinear : MonoidalLinear k 𝒞.C :=
  𝒞.isTensor.monoidalLinear

variable (γ : Grading (Multiplicative (ZMod 2)) 𝒞.C) (ξ : kˣ) (hξ : ξ ^ 4 = 1)

/-- The braided categorification twisted along the parity `γ` by `ξ`: on odd objects the
associativity isomorphism is multiplied by `ξ ^ 2` and the braiding by `ξ`. -/
noncomputable def parityTwist : BraidedCategorification.{w', w, v, u} k B where
  C := 𝒞.C
  category := 𝒞.category
  abelian := 𝒞.abelian
  isSemisimple := 𝒞.isSemisimple
  linear := 𝒞.linear
  monoidal := γ.twistMonoidal (cyclicAssoc ξ) (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1
  braided := γ.twistBraided (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ)
  isTensor := Grading.Twist.isTensor γ (cyclicAssoc ξ) (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ
    hξ).1
    (h := 𝒞.isTensor)
  iso := ⟨𝒞.iso.1.trans (Grading.Twist.grothendieckRingEquiv γ (cyclicAssoc ξ)
      (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1), by
    exact (Set.image_comp (Grading.Twist.grothendieckRingEquiv γ (cyclicAssoc ξ)
      (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1) 𝒞.iso.1 B).trans
        ((congrArg (Set.image _) 𝒞.iso.2).trans
          (Grading.Twist.image_simpleClasses γ (cyclicAssoc ξ)
            (isAbelianMulCocycle₃_cyclic (n := 2) ξ hξ hξ).1))⟩

omit hξ in
/-- On an odd object the twisted braiding acts on the morphisms from `Y` as `ξ * a` exactly when
the braiding acts as `a`. -/
theorem comp_twistBraiding_eq_iff (X Y : 𝒞.C) (hX : γ.component (Multiplicative.ofAdd 1) X)
    (a : k) :
    (∀ f : Y ⟶ X ⊗ X, f ≫ (γ.twistBraiding (cyclicBraid ξ) X X).hom = ((ξ : k) * a) • f) ↔
      ∀ f : Y ⟶ X ⊗ X, f ≫ (β_ X X).hom = a • f := by
  have hc : cyclicBraid ξ (Multiplicative.ofAdd (1 : ZMod 2)) (Multiplicative.ofAdd 1) = ξ :=
    pow_one ξ
  rw [Grading.twistBraiding_hom_of_mem γ _ hX hX, hc]
  simp only [Linear.comp_smul, ← smul_smul]
  exact forall_congr' fun f =>
    ⟨fun h => smul_right_injective _ ξ.ne_zero h, fun h => by rw [h]⟩

/-- On an odd object an R-symbol of the twist is the scalar `ξ * a` exactly when that of `𝒞`
is `a`. -/
theorem rSymbol_parityTwist_iff (X Y : (𝒞.parityTwist γ ξ hξ).C)
    (hX : γ.component (Multiplicative.ofAdd 1) (@id 𝒞.C X)) (a : k) :
    rSymbol k X X Y = ((ξ : k) * a) • LinearMap.id ↔
      rSymbol k (@id 𝒞.C X) (@id 𝒞.C X) (@id 𝒞.C Y) = a • LinearMap.id :=
  ⟨fun h => LinearMap.ext
      ((𝒞.comp_twistBraiding_eq_iff γ ξ X Y hX a).1 fun f => LinearMap.congr_fun h f),
    fun h => LinearMap.ext
      ((𝒞.comp_twistBraiding_eq_iff γ ξ X Y hX a).2 fun f => LinearMap.congr_fun h f)⟩

omit [IsAlgClosed k] in
/-- The braiding scalars of the sign and the trivial associativity scalars form an abelian
3-cocycle. -/
theorem isAbelianMulCocycle₃_negate :
    IsAbelianMulCocycle₃ (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) →
      Multiplicative (ZMod 2) → kˣ) (cyclicBraid (-1)) := by
  have h : cyclicAssoc (n := 2) (-1 : kˣ) = 1 :=
    funext fun a => funext fun b => funext fun c =>
      cyclicAssoc_eq_one (n := 2) (-1 : kˣ) neg_one_sq a b c
  rw [← h]
  exact isAbelianMulCocycle₃_cyclic _ (Even.neg_one_pow (by decide)) (Even.neg_one_pow (by decide))

/-- The braided categorification with the braiding negated on two odd objects: the tensor
category is that of `𝒞`. -/
noncomputable def negate : BraidedCategorification.{w', w, v, u} k B where
  C := 𝒞.C
  category := 𝒞.category
  abelian := 𝒞.abelian
  isSemisimple := 𝒞.isSemisimple
  linear := 𝒞.linear
  monoidal := 𝒞.monoidal
  braided := @BraidedCategory.mk 𝒞.C _ _
    (fun X Y => γ.twistBraiding (cyclicBraid (-1 : kˣ)) X Y)
    (fun X Y Z f => by rw [← id_tensorHom, Grading.twistBraiding_naturality, tensorHom_id])
    (fun f Z => by rw [← tensorHom_id, Grading.twistBraiding_naturality, id_tensorHom])
    (fun X Y Z => by
      have h := Grading.twist_hexagon_forward γ (isAbelianMulCocycle₃_negate (k := k)) X Y Z
      simpa only [Grading.twistAssociator_one] using h)
    (fun X Y Z => by
      have h := Grading.twist_hexagon_reverse γ (isAbelianMulCocycle₃_negate (k := k)) X Y Z
      simpa only [Grading.twistAssociator_one] using h)
  isTensor := 𝒞.isTensor
  iso := 𝒞.iso

/-- On an odd object an R-symbol of the negated category is `-a` exactly when that of `𝒞`
is `a`. -/
theorem rSymbol_negate_iff (X Y : (𝒞.negate γ).C)
    (hX : γ.component (Multiplicative.ofAdd 1) (@id 𝒞.C X)) (a : k) :
    rSymbol k X X Y = (-a) • LinearMap.id ↔
      rSymbol k (@id 𝒞.C X) (@id 𝒞.C X) (@id 𝒞.C Y) = a • LinearMap.id := by
  have h := 𝒞.comp_twistBraiding_eq_iff γ (-1 : kˣ) X Y hX a
  rw [Units.val_neg, Units.val_one, neg_one_mul] at h
  exact ⟨fun e => LinearMap.ext (h.1 fun f => LinearMap.congr_fun e f),
    fun e => LinearMap.ext (h.2 fun f => LinearMap.congr_fun e f)⟩

/-- The negated category is the same tensor category. -/
theorem isTensorEquivalent_negate : IsTensorEquivalent k 𝒞.C (𝒞.negate γ).C :=
  ⟨(𝟭 𝒞.C : 𝒞.C ⥤ (𝒞.negate γ).C), (inferInstance : (𝟭 𝒞.C).Monoidal),
    ⟨(inferInstance : (𝟭 𝒞.C).Additive), (inferInstance : Functor.Linear k (𝟭 𝒞.C)),
      (inferInstance : (𝟭 𝒞.C).Faithful),
      (inferInstance : Limits.PreservesFiniteLimits (𝟭 𝒞.C)),
      (inferInstance : Limits.PreservesFiniteColimits (𝟭 𝒞.C))⟩,
    (inferInstance : (𝟭 𝒞.C).IsEquivalence)⟩

end TubaWenzl.BraidedCategorification
