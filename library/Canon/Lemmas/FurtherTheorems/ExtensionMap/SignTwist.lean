/-
The vector spaces graded by `ℤ/2` and their twist by the sign, as extensions.
-/
import Canon.Lemmas.FurtherTheory.TensorCat.ComponentIdentification
import Canon.Lemmas.FurtherTheorems.ExtensionMap.GroupExtension
import Canon.Lemmas.TensorCat.GradedExtension.CocycleTwist
import Canon.Lemmas.TensorCat.SelfInverseTwist

/-!
# Two extensions that differ in the associator

The vector spaces graded by `ℤ/2` extend those graded by the trivial group. The twist by the sign,
the 3-cocycle that is `-1` at three generators and `1` elsewhere, has the same objects, degrees and
tensor products and another associator.

* `FurtherTheorems.parityExtension`, `FurtherTheorems.parityTwist`: the extension and its twist.
* `FurtherTheorems.isEquivalent_component_twist`: the twist of an extension by a cocycle has the same
  components as bimodule categories.
* `FurtherTheorems.not_isEquivalent_parityTwist`: they are not equivalent.
-/

noncomputable section

universe t

namespace FurtherTheorems

open CategoryTheory MonoidalCategory TensorCat groupCohomology

variable (k : Type) [Field k]

/-- The group with two elements. -/
abbrev ParityGroup : Type := Multiplicative (ZMod 2)

/-- The vector spaces graded by `ℤ/2`, as an extension of those graded by the trivial group. -/
def parityExtension : GradedExtension (gradedVect k PUnit.{1}) (ULift.{t} ParityGroup) :=
  let e : ParityGroup ≃* ULift.{t} ParityGroup := MulEquiv.ulift.symm
  groupExtension k e.toMonoidHom e.surjective (1 : PUnit.{1} →* ParityGroup) (fun _ _ _ => rfl)
    fun a => by
      rw [MulEquiv.coe_toMonoidHom, EmbeddingLike.map_eq_one_iff]
      exact ⟨fun h => ⟨1, h.symm⟩, fun ⟨_, h⟩ => h.symm⟩

/-- `-1` at three generators and `1` elsewhere. -/
def paritySign (a b c : ULift.{t} ParityGroup) : kˣ :=
  Units.map (Int.castRingHom k).toMonoidHom
    (if a.down.toAdd = 1 ∧ b.down.toAdd = 1 ∧ c.down.toAdd = 1 then -1 else 1)

/-- The sign is a cocycle, and `1` as soon as one argument is `1`. -/
theorem isUnitalCocycle_paritySign : IsUnitalCocycle (paritySign.{t} k) where
  isCocycle a b c d := by
    simp only [paritySign, ← map_mul]
    refine congrArg _ ?_
    obtain ⟨a⟩ := a
    obtain ⟨b⟩ := b
    obtain ⟨c⟩ := c
    obtain ⟨d⟩ := d
    simp only [ULift.mul_down]
    revert a b c d
    decide
  map_one_left g h := by simp [paritySign]
  map_one_mid g h := by simp [paritySign]
  map_one_right g h := by simp [paritySign]

/-- The twist of the vector spaces graded by `ℤ/2` by the sign. -/
def parityTwist : GradedExtension (gradedVect k PUnit.{1}) (ULift.{t} ParityGroup) :=
  (parityExtension k).twist (isUnitalCocycle_paritySign k)

/-- The components of the twist of an extension by a cocycle are those of the extension. -/
theorem isEquivalent_component_twist {k : Type*} [Field k] {C : FinTensorCat k} {G : Type*}
    [Group G] [DecidableEq G] {ω : G → G → G → kˣ} (E : GradedExtension C G)
    (hω : IsUnitalCocycle ω) (g : G) :
    (E.component g).IsEquivalent ((E.twist hω).component g) := by
  let q := E.twistComp hω (E.componentIncl g) fun m => m.property
  have : (GradedExtension.intoTotal q).Full := inferInstanceAs (E.grading.component g).ι.Full
  have : (GradedExtension.intoTotal q).Faithful :=
    inferInstanceAs (E.grading.component g).ι.Faithful
  obtain ⟨L, ⟨i⟩⟩ := FurtherTheory.GradedExtension.exists_comp_componentIncl_iso q
    fun m => m.property
  exact ⟨L, FurtherTheory.GradedExtension.isEquivalence_of_comp_componentIncl i
    fun x hx => ⟨⟨x, hx⟩, ⟨Iso.refl _⟩⟩⟩

section Inequivalent

variable {k}

private theorem inv_eq_neg {D : Type*} [Category* D] [Preadditive D] {x y : D} {e e' : x ≅ y}
    (h : e.hom = -e'.hom) : e.inv = -e'.inv := by
  calc e.inv = e.inv ≫ e.hom ≫ (-e'.inv) := by rw [h]; simp
    _ = -e'.inv := by simp

/-- The twist is another extension: the object of degree one whose square is the unit object tells
the associators apart. -/
theorem not_isEquivalent_parityTwist [CharZero k] :
    ¬ (parityTwist.{t} k).IsEquivalent (parityExtension k) := by
  rintro ⟨F, hF, hT, -⟩
  have := hT.additive
  let E := parityExtension.{t} k
  have hω := isUnitalCocycle_paritySign.{t} k
  let g : ParityGroup := Multiplicative.ofAdd 1
  let D := VecG k (1 : mulCocycles₃ ParityGroup kˣ)
  let x : D := VecG.single k 1 g
  let φ : x ⊗ x ≅ 𝟙_ D := VecG.monoIso (X := x ⊗ x) (Y := 𝟙_ D) (Equiv.prodPUnit PUnit)
    (fun _ => (by decide : g * g = 1).symm) fun _ => 1
  let D' := (parityTwist.{t} k).total.carrier
  let φ' : MonoidalCategory.tensorObj (C := D') x x ≅ 𝟙_ D' := φ
  have h0 : selfInverseTwist x φ = 𝟙 x := by
    apply VecG.hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [VecG.mat_selfInverseTwist, VecG.mat_id, Matrix.one_apply_eq]
    exact (by simp : (((1 : kˣ)⁻¹ * (1 : kˣ)⁻¹ * (1 : kˣ)⁻¹ : kˣ) : k) = 1)
  have hx : E.grading.component (ULift.up g) x := fun _ => rfl
  let T (r : x ⟶ x ⊗ 𝟙_ D) (a : x ⊗ (x ⊗ x) ⟶ (x ⊗ x) ⊗ x) (l : 𝟙_ D ⊗ x ⟶ x) : x ⟶ x :=
    r ≫ x ◁ φ.inv ≫ a ≫ φ.hom ▷ x ≫ l
  have h1 : selfInverseTwist (C := D') x φ' = -𝟙 x := by
    have hr : (MonoidalCategory.rightUnitor (C := D') x) = ρ_ x := Iso.ext
      (E.twist_rightUnitor_hom hω x)
    have hl : (MonoidalCategory.leftUnitor (C := D') x) = λ_ x := Iso.ext
      (E.twist_leftUnitor_hom hω x)
    have ha : (MonoidalCategory.associator (C := D') x x x).inv = -(α_ x x x).inv :=
      inv_eq_neg ((E.twist_associator_hom_of_mem hx hx hx).trans
        (by
          rw [show paritySign.{t} k ⟨g⟩ ⟨g⟩ ⟨g⟩ = -1 by simp [paritySign, g], Units.val_neg,
            Units.val_one, neg_one_smul]
          rfl))
    have e : T (MonoidalCategory.rightUnitor (C := D') x).inv
        (MonoidalCategory.associator (C := D') x x x).inv
        (MonoidalCategory.leftUnitor (C := D') x).hom = -𝟙 x := by
      rw [hr, hl, ha, ← h0]
      simp [T, selfInverseTwist]
    exact e
  have h2 := map_selfInverseTwist F x φ'
  rw [h1] at h2
  have hc := VecG.card_ι_of_tensor_self_iso (F.obj x) (mapSelfInverseIso F x φ')
  obtain ⟨i⟩ : Nonempty (F.obj x).ι := Fintype.card_pos_iff.1 (by rw [hc]; exact one_pos)
  have h3 : F.map (-𝟙 x) = -𝟙 (F.obj x) :=
    (F.map_neg (f := 𝟙 (show D' from x))).trans (congrArg Neg.neg (F.map_id x))
  have h4 : VecG.mat (-𝟙 (F.obj x)) i i =
      VecG.mat (selfInverseTwist (F.obj x) (mapSelfInverseIso F x φ')) i i :=
    congrArg (fun f => VecG.mat f i i) (h3.symm.trans h2)
  have h5 : VecG.mat (selfInverseTwist (F.obj x) (mapSelfInverseIso F x φ')) i i = 1 :=
    (VecG.mat_selfInverseTwist (F.obj x) _ i).trans
      (by simp : (((1 : kˣ)⁻¹ * (1 : kˣ)⁻¹ * (1 : kˣ)⁻¹ : kˣ) : k) = 1)
  have h6 : VecG.mat (-𝟙 (F.obj x)) i i = -1 :=
    congrArg Neg.neg (VecG.mat_id_apply_self (F.obj x) i)
  exact absurd (h6.symm.trans (h4.trans h5)) (by norm_num)

end Inequivalent

end FurtherTheorems

end
