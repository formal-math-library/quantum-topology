/-
Adjunctions in a bicategory that reads bimodule categories, in both directions.
-/
import Canon.Lemmas.FusionFieldTheory.Dualizable.Reading
import Canon.Lemmas.FusionFieldTheory.Dualizable.Zigzag
import Canon.Lemmas.TensorCat.Dual.AdjunctionSwap

/-!
# Adjunctions of read bimodule categories

Let the zigzags of a unit and a counit of semisimple bimodule categories `M` and `N`, formed with
the associator of a reading, be invertible. Then the reading of `M` is left adjoint to that of
`N`. It is also right adjoint to it: the right adjoints of the counit and of the unit are a unit
and a counit whose zigzags are read from right adjoints of the two invertible composites, and a
right adjoint of an invertible functor is invertible. No triangle identity is used.

## Main results

* `FusionFieldTheory.Dualizable.TCReading.isIso_two_of_adjunction`: right adjoints of invertible
  composites.
* `FusionFieldTheory.Dualizable.TCReading.exists_adjunction_and_swap`: both adjunctions, the
  counit of one read from `ε` and the unit of the other from a right adjoint of `ε`.
* `FusionFieldTheory.Dualizable.TCReading.nonempty_adjunction_and_swap`: both adjunctions.
-/

namespace FusionFieldTheory.Dualizable

open CategoryTheory Bicategory TensorCat TensorCat.FinBimodCat

universe w w₁ v₁ u₁

/-- A counit with invertible left zigzag at the unit of an adjunction is its counit up to an
automorphism of the left adjoint. -/
theorem exists_isIso_counit_eq {B : Type u₁} [Bicategory.{w₁, v₁} B] {a b : B} {f : a ⟶ b}
    {g : b ⟶ a} (adj : f ⊣ g) (ε : g ≫ f ⟶ 𝟙 b) [IsIso (leftZigzag adj.unit ε)] :
    ∃ φ : f ⟶ f, IsIso φ ∧ adj.counit = g ◁ φ ≫ ε := by
  let z : f ⟶ f := (λ_ f).inv ≫ leftZigzag adj.unit ε ≫ (ρ_ f).hom
  have : IsIso z := by dsimp only [z]; infer_instance
  refine ⟨inv z, inferInstance, counit_eq_of_triangles adj.unit _ _ ?_ adj.right_triangle⟩
  change leftZigzag adj.unit (correctedCounit (inv z) ε) = _
  rw [leftZigzag_correctedCounit]
  have h : leftZigzag adj.unit ε = (λ_ f).hom ≫ z ≫ (ρ_ f).inv := by simp [z]
  rw [h, leftUnitor_naturality_assoc, IsIso.inv_hom_id_assoc]

namespace TCReading

variable {k : Type w} [Field k] {B : Type u₁} [Bicategory.{w₁, v₁} B] (R : TCReading k B)
  {C D : FinTensorCat.{w, w, w + 1} k}

/-- If the composite of `f`, an invertible 2-morphism and `g` is invertible, so is the composite
of the right adjoints in the other order. -/
theorem isIso_two_of_adjunction {S X Y T : FinBimodCat k C D} {f : S ⟶ X} {g : Y ⟶ T}
    {f' : X ⟶ S} {g' : T ⟶ Y} (φ : R.one X ≅ R.one Y) (af : Bicategory.Adjunction f f')
    (ag : Bicategory.Adjunction g g') (h : IsIso (R.two f ≫ φ.hom ≫ R.two g)) :
    IsIso (R.two g' ≫ φ.inv ≫ R.two f') := by
  obtain ⟨a, ha⟩ := R.exists_two φ.hom
  obtain ⟨a', ha'⟩ := R.exists_two φ.inv
  obtain ⟨θ₁⟩ : Nonempty (a ≫ a' ≅ 𝟙 X) := R.two_eq_iff.1 (by simp [R.two_comp, R.two_id, ha, ha'])
  obtain ⟨θ₂⟩ : Nonempty (a' ≫ a ≅ 𝟙 Y) := R.two_eq_iff.1 (by simp [R.two_comp, R.two_id, ha, ha'])
  rw [← ha, ← R.two_comp, ← R.two_comp] at h
  obtain ⟨w, ⟨w₁⟩, ⟨w₂⟩⟩ := (R.isIso_two_iff _).1 h
  let adj := af.comp ((adjunctionOfIso θ₁.symm θ₂).comp ag)
  let e : (g' ≫ a') ≫ f' ≅ w :=
    conjugateIsoEquiv adj (adjunctionOfIso w₁.symm w₂) (Iso.refl _)
  rw [← ha', ← R.two_comp, ← R.two_comp, R.two_eq_iff.2 ⟨(α_ g' a' f').symm ≪≫ e⟩]
  exact (R.isIso_two_iff w).2 ⟨_, ⟨w₂⟩, ⟨w₁⟩⟩

variable {M : FinBimodCat k C D} {N : FinBimodCat k D C} {P : FinBimodCat k C C}
  {Q : FinBimodCat k D D} {η : regular C ⟶ P} {ε : Q ⟶ regular D} {cP : Composite M N P}
  {cQ : Composite N M Q} {X Y : FinBimodCat k C D} {cX : Composite P M X}
  {cY : Composite M Q Y} {h₁ : M ⟶ X} {h₂ : Y ⟶ M} {X' Y' : FinBimodCat k D C}
  {cX' : Composite N P X'} {cY' : Composite Q N Y'} {k₁ : N ⟶ X'} {k₂ : Y' ⟶ N}

/-- Invertible zigzags of semisimple bimodule categories give adjunctions of their readings in
both directions; the counit of the first is read from `ε`, up to an automorphism, and the unit of
the second from a right adjoint of `ε`. -/
theorem exists_adjunction_and_swap [IsSemisimple D.carrier] [IsSemisimple M.carrier]
    [IsSemisimple N.carrier] [IsSemisimple P.carrier] [IsSemisimple X.carrier]
    [IsSemisimple X'.carrier]
    (e₁ : (Composite.leftUnit M).IsInduced cX η (𝟙 M) h₁)
    (e₂ : cY.IsInduced (Composite.rightUnit M) (𝟙 M) ε h₂)
    (hz : IsIso (R.two h₁ ≫ (R.assocIso cP cX cQ cY).hom ≫ R.two h₂))
    (f₁ : (Composite.rightUnit N).IsInduced cX' (𝟙 N) η k₁)
    (f₂ : cY'.IsInduced (Composite.leftUnit N) ε (𝟙 N) k₂)
    (hz' : IsIso (R.two k₁ ≫ (R.assocIso cQ cY' cP cX').inv ≫ R.two k₂)) :
    ∃ (adj : R.one M ⊣ R.one N) (adj' : R.one N ⊣ R.one M) (φ : R.one M ⟶ R.one M)
      (ε' : regular D ⟶ Q), IsIso φ ∧ Nonempty (Bicategory.Adjunction ε ε') ∧
        adj.counit = R.one N ◁ φ ≫ R.counitCell cQ ε ∧ adj'.unit = R.unitCell cQ ε' := by
  have : IsSemisimple (regular D).carrier := ‹IsSemisimple D.carrier›
  have := R.isIso_leftZigzag e₁ e₂ hz
  have := R.isIso_rightZigzag f₁ f₂ hz'
  obtain ⟨adj, hadj⟩ := nonempty_adjunction_of_isIso_zigzag (R.unitCell cP η) (R.counitCell cQ ε)
  have : IsIso (leftZigzag adj.unit (R.counitCell cQ ε)) := by rw [hadj]; infer_instance
  obtain ⟨φ, hφ, hcounit⟩ := exists_isIso_counit_eq adj (R.counitCell cQ ε)
  obtain ⟨ε', ⟨aε⟩⟩ := exists_rightAdjoint_of_isSemisimple ε
  obtain ⟨η', ⟨aη⟩⟩ := exists_rightAdjoint_of_isSemisimple η
  obtain ⟨h₁', ⟨ah₁⟩⟩ := exists_rightAdjoint_of_isSemisimple h₁
  obtain ⟨h₂', ⟨ah₂⟩⟩ := exists_rightAdjoint_of_isSemisimple h₂
  obtain ⟨k₁', ⟨ak₁⟩⟩ := exists_rightAdjoint_of_isSemisimple k₁
  obtain ⟨k₂', ⟨ak₂⟩⟩ := exists_rightAdjoint_of_isSemisimple k₂
  have := R.isIso_leftZigzag (f₂.of_adjunction aε (Bicategory.Adjunction.id N) ak₂)
    (f₁.of_adjunction (Bicategory.Adjunction.id N) aη ak₁)
    (R.isIso_two_of_adjunction (R.assocIso cQ cY' cP cX').symm ak₁ ak₂ hz')
  have := R.isIso_rightZigzag (e₂.of_adjunction (Bicategory.Adjunction.id M) aε ah₂)
    (e₁.of_adjunction aη (Bicategory.Adjunction.id M) ah₁)
    (R.isIso_two_of_adjunction (R.assocIso cP cX cQ cY) ah₁ ah₂ hz)
  obtain ⟨adj', hadj'⟩ :=
    nonempty_adjunction_of_isIso_zigzag (R.unitCell cQ ε') (R.counitCell cP η')
  exact ⟨adj, adj', φ, ε', hφ, ⟨aε⟩, hcounit, hadj'⟩

/-- Invertible zigzags of semisimple bimodule categories give adjunctions of their readings in
both directions. -/
theorem nonempty_adjunction_and_swap [IsSemisimple D.carrier] [IsSemisimple M.carrier]
    [IsSemisimple N.carrier] [IsSemisimple P.carrier] [IsSemisimple X.carrier]
    [IsSemisimple X'.carrier]
    (e₁ : (Composite.leftUnit M).IsInduced cX η (𝟙 M) h₁)
    (e₂ : cY.IsInduced (Composite.rightUnit M) (𝟙 M) ε h₂)
    (hz : IsIso (R.two h₁ ≫ (R.assocIso cP cX cQ cY).hom ≫ R.two h₂))
    (f₁ : (Composite.rightUnit N).IsInduced cX' (𝟙 N) η k₁)
    (f₂ : cY'.IsInduced (Composite.leftUnit N) ε (𝟙 N) k₂)
    (hz' : IsIso (R.two k₁ ≫ (R.assocIso cQ cY' cP cX').inv ≫ R.two k₂)) :
    Nonempty (R.one M ⊣ R.one N) ∧ Nonempty (R.one N ⊣ R.one M) :=
  let ⟨adj, adj', _⟩ := R.exists_adjunction_and_swap e₁ e₂ hz f₁ f₂ hz'
  ⟨⟨adj⟩, ⟨adj'⟩⟩

end FusionFieldTheory.Dualizable.TCReading
