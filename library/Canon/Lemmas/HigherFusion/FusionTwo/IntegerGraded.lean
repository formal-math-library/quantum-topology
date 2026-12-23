import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.Bicategory.GradedWords.CopiesPrefusion
import Canon.Lemmas.Bicategory.Semistrict.Basic

/-!
# Linear Gray monoids as linear Gray categories on one object

A strict linear 2-category with a Gray monoid structure whose tensor products with an object are
linear is a linear Gray category on one object.  As an example, the copies of the 2-category of
words indexed by the integers form one with infinitely many components, the 2-vector spaces
graded by the integers without their direct sums of objects.

## Main definitions

* `HigherFusion.ofGrayMonoid`: the linear Gray category of a linear Gray monoid.
* `HigherFusion.integerGraded k`: the example with infinitely many components.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion

variable {k : Type w} [Field k]

/-- The linear Gray category on one object of a Gray monoid with linear tensor products. -/
def ofGrayMonoid (B : LinearTwoCat.{w, u} k) (M : GrayMonoid B.Obj)
    (hl : ∀ a x y : B, (M.leftTensor a (x := x) (y := y)).Additive ∧
      (M.leftTensor a (x := x) (y := y)).Linear k)
    (hr : ∀ a x y : B, (M.rightTensor a (x := x) (y := y)).Additive ∧
      (M.rightTensor a (x := x) (y := y)).Linear k) :
    LinearGrayCat.{w, u} k (Fin 1) where
  hom _ _ := B
  unit _ := M.tensorUnit
  tensor a b := M.tensorObj a b
  tensor_assoc := M.tensorObj_assoc
  unit_tensor := M.tensorObj_unit_left
  tensor_unit := M.tensorObj_unit_right
  left a :=
    { map := fun _ _ => M.leftTensor a
      linear := hl a
      map_id := M.leftTensor_id a
      map_comp := M.leftTensor_comp a
      map_whiskerLeft := @fun _ _ _ p _ _ θ => M.leftTensor_whiskerLeft a p θ
      map_whiskerRight := @fun _ _ _ _ _ η q => M.leftTensor_whiskerRight a η q }
  right b :=
    { map := fun _ _ => M.rightTensor b
      linear := hr b
      map_id := M.rightTensor_id b
      map_comp := M.rightTensor_comp b
      map_whiskerLeft := @fun _ _ _ p _ _ θ => M.rightTensor_whiskerLeft b p θ
      map_whiskerRight := @fun _ _ _ _ _ η q => M.rightTensor_whiskerRight b η q }
  left_unit := M.leftTensor_unit
  right_unit := M.rightTensor_unit
  left_tensor := M.leftTensor_tensor
  right_tensor := M.rightTensor_tensor
  left_right := M.leftTensor_rightTensor
  interchange := M.interchange
  interchange_natural_left := M.interchange_naturality_left
  interchange_natural_right := M.interchange_naturality_right
  interchange_comp_left := M.interchange_comp_left
  interchange_comp_right := M.interchange_comp_right
  left_interchange := M.leftTensor_interchange
  right_interchange := M.rightTensor_interchange
  middle_interchange := M.interchange_middle

section IntegerGraded

open GradedWords

variable (k)

/-- The bicharacter with value `1`. -/
def trivialBichar : Bichar (ZMod 1) k where
  toFun _ _ := 1
  map_add_left _ _ _ := (mul_one 1).symm
  map_add_right _ _ _ := (mul_one 1).symm
  ne_zero _ _ := one_ne_zero

variable (k : Type) [Field k]

/-- The copies of the 2-category of words indexed by the integers, as a linear 2-category. -/
noncomputable def integerGradedTwoCat : LinearTwoCat.{0, 0} k where
  Obj := Copies (ZMod 1) k (MonoidHom.id (Multiplicative ℤ))
  strict := inferInstance
  locallyLinear := Copies.locallyLinear (ZMod 1) k _

/-- The integer-graded linear Gray monoid of 2-vector spaces without direct sums of objects. -/
noncomputable def integerGraded : LinearGrayCat.{0, 0} k (Fin 1) :=
  ofGrayMonoid (integerGradedTwoCat k)
    (Copies.semistrict (MonoidHom.id (Multiplicative ℤ)) (trivialBichar k)).toGrayMonoid
    (fun _ _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩) (fun _ _ _ => ⟨⟨rfl⟩, ⟨fun _ _ => rfl⟩⟩)

/-- Its categories of 2-morphisms are finite semisimple. -/
theorem isFiniteSemisimple_integerGraded (x y : (integerGraded k).hom 0 0) :
    Linear.IsFiniteSemisimple k (x ⟶ y) := by
  let X : Copies (ZMod 1) k (MonoidHom.id (Multiplicative ℤ)) := x
  let Y : Copies (ZMod 1) k (MonoidHom.id (Multiplicative ℤ)) := y
  have h : IsFiniteSemisimpleCategory (X ⟶ Y) k := Copies.isFiniteSemisimpleCategory X Y
  refine ⟨h.toIsSemisimpleCategory, h.finiteDimensional_hom, ?_⟩
  have := h.finite_simpleClasses
  classical
  have : Fintype {q : Quotient (isIsomorphicSetoid (X ⟶ Y)) // Simple q.out} := Fintype.ofFinite _
  refine ⟨Finset.univ.image
    fun q : {q : Quotient (isIsomorphicSetoid (X ⟶ Y)) // Simple q.out} => q.1.out, fun T hT => ?_⟩
  obtain ⟨e⟩ : Nonempty ((⟦T⟧ : Quotient (isIsomorphicSetoid (X ⟶ Y))).out ≅ T) :=
    Quotient.mk_out (s := isIsomorphicSetoid (X ⟶ Y)) T
  have hS : Simple (⟦T⟧ : Quotient (isIsomorphicSetoid (X ⟶ Y))).out :=
    @Simple.of_iso (X ⟶ Y) _ _ _ _ hT e
  exact ⟨_, Finset.mem_image.mpr ⟨⟨⟦T⟧, hS⟩, Finset.mem_univ _, rfl⟩, ⟨e.symm⟩⟩

/-- Its 1-morphisms have adjoints, the dual words. -/
theorem hasAdjoints_integerGraded {x y : (integerGraded k).hom 0 0} (f : x ⟶ y) :
    HasAdjoints f :=
  let V : (x : Copies (ZMod 1) k (MonoidHom.id (Multiplicative ℤ))) ⟶ y := f
  letI := exactPairingDual V.obj
  ⟨⟨_, ⟨Copies.adjunctionOfExactPairing V (Copies.dual₁ V)⟩⟩,
    _, ⟨Copies.adjunctionOfExactPairing (Copies.dual₁ V) V⟩⟩

/-- Its objects have duals, the inverse degrees. -/
theorem hasDuals_integerGraded : (integerGraded k).HasDuals := by
  intro i j x
  let φ := MonoidHom.id (Multiplicative ℤ)
  let X : Copies (ZMod 1) k φ := x
  have h : ∀ {i j : Fin 1} (x : (integerGraded k).hom i j) (y : (integerGraded k).hom j i),
      (y : Copies (ZMod 1) k φ).as * (x : Copies (ZMod 1) k φ).as = 1 →
      (x : Copies (ZMod 1) k φ).as * (y : Copies (ZMod 1) k φ).as = 1 →
      (integerGraded k).IsDualPair x y := fun x y h₁ h₂ => by
    refine ⟨Copies.ofEq (φ := φ) h₁ Word.nil, Copies.ofEq (φ := φ) h₂.symm Word.nil,
      ⟨eqToIso (Copies.Hom₁.ext ?_)⟩, ⟨eqToIso (Copies.Hom₁.ext ?_)⟩⟩ <;>
    · have he : ∀ {a b : (integerGradedTwoCat k)} (h : a = b),
          Copies.Hom₁.obj (eqToHom h : a ⟶ b) = Word.nil := fun h => by subst h; rfl
      have hc : ∀ {a b c : (integerGradedTwoCat k)} (p : a ⟶ b) (q : b ⟶ c),
          Copies.Hom₁.obj (p ≫ q) = (Copies.Hom₁.obj p).append (Copies.Hom₁.obj q) := fun _ _ => rfl
      exact (hc _ _).trans (congrArg₂ Word.append (he _) ((hc _ _).trans
        (congrArg₂ Word.append rfl ((hc _ _).trans (congrArg₂ Word.append (he _)
          ((hc _ _).trans (congrArg₂ Word.append rfl (he _))))))))
  exact ⟨⟨(⟨X.as⁻¹⟩ : Copies (ZMod 1) k φ), h _ _ (inv_mul_cancel X.as) (mul_inv_cancel X.as)⟩,
    (⟨X.as⁻¹⟩ : Copies (ZMod 1) k φ), h _ _ (mul_inv_cancel X.as) (inv_mul_cancel X.as)⟩

/-- No finite family of objects generates it. -/
theorem not_detectedBy_integerGraded {n : ℕ} (p : Fin n → (integerGraded k).hom 0 0) :
    ¬ ((integerGraded k).hom 0 0).DetectedBy p := by
  let P : Fin n → Copies (ZMod 1) k (MonoidHom.id (Multiplicative ℤ)) := p
  intro H
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (Finset.univ.image fun a => (P a).as)
  let x : Copies (ZMod 1) k (MonoidHom.id (Multiplicative ℤ)) := ⟨z⟩
  have hx : Limits.IsZero (𝟙 x) := H (y' := x) (y := x) (𝟙 x) fun a f =>
    (Copies.isZero_iff _).2 ((𝟙 x ≫ (f : x ⟶ P a)).isZero fun h =>
      hz (Finset.mem_image.2 ⟨a, Finset.mem_univ a, h.symm⟩))
  exact Copies.not_isZero_id x hx

end IntegerGraded

end HigherFusion
