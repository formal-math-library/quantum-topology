import Canon.Lemmas.IntegralTransform.PushPull

/-!
# The action of correspondences

A correspondence from `X` to `Z` is a pair of maps `X ⟵ A ⟶ Z`.  For a sheaf theory with
pushforwards and base change it acts by pullback followed by pushforward.  We prove that the
action depends only on the correspondence up to isomorphism, that it takes composition of
correspondences, a cartesian square over the middle object, to composition, that it takes
products of correspondences to tensor products,
and that a closed correspondence may be computed by cutting it along any middle object.  This is the functoriality from
which a field theory is obtained by composing with mapping stacks, which turn gluing into
cartesian squares.
-/

universe v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Opposite

noncomputable section

namespace IntegralTransform

variable {S : Type u₁} [Category.{v₁} S] [CartesianMonoidalCategory S]
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]
  {F : Sᵒᵖ ⥤ C} [F.Monoidal] (P : PushPull F)

namespace PushPull

/-- The action of a correspondence `X ⟵ A ⟶ Z`: pull back, then push forward. -/
def act {X A Z : S} (a : A ⟶ X) (b : A ⟶ Z) : F.obj (op X) ⟶ F.obj (op Z) :=
  F.map a.op ≫ P.push b

/-- The identity correspondence acts as the identity. -/
theorem act_id (X : S) : P.act (𝟙 X) (𝟙 X) = 𝟙 _ := by
  simp [act, P.push_id]

/-- Isomorphic correspondences act equally. -/
theorem act_congr {X A A' Z : S} (e : A ≅ A') {a : A' ⟶ X} {b : A' ⟶ Z} :
    P.act (e.hom ≫ a) (e.hom ≫ b) = P.act a b := by
  simp only [act, P.push_comp, P.push_iso, op_comp, F.map_comp, Category.assoc]
  rw [← F.map_comp_assoc e.hom.op, ← op_comp, e.inv_hom_id, op_id, F.map_id, Category.id_comp]

/-- Composition of correspondences by a cartesian square over the middle object goes to
composition of their actions. -/
theorem act_comp {X Y Z A B M : S} {a : A ⟶ X} {b : A ⟶ Y} {c : B ⟶ Y} {d : B ⟶ Z}
    {p : M ⟶ A} {q : M ⟶ B} (h : IsPullback p q b c) :
    P.act a b ≫ P.act c d = P.act (p ≫ a) (q ≫ d) := by
  simp only [act, Category.assoc, reassoc_of% P.baseChange h, P.push_comp, op_comp, F.map_comp]

/-- Products of correspondences act by tensor products of their actions. -/
theorem act_box {X A Z X' A' Z' : S} (a : A ⟶ X) (b : A ⟶ Z) (a' : A' ⟶ X') (b' : A' ⟶ Z') :
    (P.act a b ⊗ₘ P.act a' b') ≫ (box F Z Z').hom =
      (box F X X').hom ≫ P.act (a ⊗ₘ a') (b ⊗ₘ b') := by
  have ha : (a ⊗ₘ a') = (a ▷ A' ≫ X ◁ a') := tensorHom_def a a'
  have hb : (b ⊗ₘ b') = (b ▷ A' ≫ Z ◁ b') := tensorHom_def b b'
  rw [ha, hb]
  simp only [act, P.push_comp, op_comp, F.map_comp, Category.assoc, tensorHom_def,
    comp_whiskerRight, whiskerLeft_comp]
  rw [P.push_box_left b' Z]
  rw [← whisker_exchange_assoc (P.push b) (F.map a'.op), reassoc_of% P.push_box_right b A',
    ← whisker_exchange_assoc (F.map a.op) (F.map a'.op), pull_box_right_assoc,
    pull_box_left_assoc]

/-- Cutting a closed correspondence along `Y` computes it by composition: if `M` is the fibre
product of `A` and `B` over `Y`, its action is that of `A` into `Y` followed by that of `B` out
of `Y`. -/
theorem act_closed_cut {Y A B M : S} {b : A ⟶ Y} {c : B ⟶ Y} {p : M ⟶ A} {q : M ⟶ B}
    (h : IsPullback p q b c) :
    P.act (toUnit A) b ≫ P.act c (toUnit B) = P.act (toUnit M) (toUnit M) := by
  rw [P.act_comp h, toUnit_unique (p ≫ toUnit A) (toUnit M),
    toUnit_unique (q ≫ toUnit B) (toUnit M)]

end PushPull

end IntegralTransform
