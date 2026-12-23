/-
The braiding of the bimodules with crossings of a commutative algebra is that of local modules.
-/
import Canon.Lemmas.DefectTQFT.Orbifold.Crossing.BubbleLoop
import Canon.Lemmas.FurtherNotions.CommutativeDatum.LocalEquivalence

/-!
# The bubble diagram over a commutative algebra

For the orbifold datum of a commutative algebra `A` the bubble diagram is the braiding of the
underlying objects, over `A`: both sheets carry one crossing, which slides through the product
over `A`, and what remains is a loop of `A` beside the line.

## Main results

* `FurtherNotions.CommutativeDatum.bubbleBraiding_tensorProj`: the bubble diagram is the braiding.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat
  SpecialOrbifoldDatum Limits

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} {θ : 𝟭 C ≅ 𝟭 C}

/-- The loop of a contraction with the algebra is the identity. -/
theorem loop_contraction [FrobeniusObj A] {X : C} {r : X ⊗ A ⟶ X} (hθ : IsRibbon θ)
    (hs : IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A)
    (one_r : X ◁ η[A] ≫ r = (ρ_ X).hom) : loop θ (contraction r μ[A]) = 𝟙 X := by
  have h : (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫ μ[A] ▷ (Aᘁ : C) ≫
      evaluationTwisted θ A = ε[A] := by
    rw [reassoc_of% (coevaluation_mul_left (A := A)), pairingMapRight_evaluationTwisted hθ hs,
      reassoc_of% hA]
  have h' : loop θ ((α_ X A A).hom ≫ X ◁ μ[A]) = X ◁ ε[A] ≫ (ρ_ X).hom := by
    rw [← h, loop]; monoidal
  rw [contraction_eq, loop_whiskerRight_comp, h']
  calc
    _ = 𝟙 _ ⊗≫ X ◁ (η[A] ≫ Δ[A]) ⊗≫ (r ▷ A ≫ X ◁ ε[A]) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ X ◁ (η[A] ≫ Δ[A] ≫ A ◁ ε[A]) ⊗≫ r := by rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ η[A] ≫ r) := by rw [ComonObj.comul_counit]; monoidal
    _ = 𝟙 X := by rw [one_r]; monoidal

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Crossings on both sides of a map `s` slide through a projection. -/
theorem slide_crossing {U V Z Z' : C} {p : U ⟶ Z} {p' : V ⟶ Z'} {s : U ⟶ V} {b : Z ⟶ Z'}
    {P : U ⊗ A ⟶ A ⊗ U} {Q : A ⊗ V ⟶ V ⊗ A} {t : Z ⊗ A ⟶ A ⊗ Z} {t₁ : Z' ⊗ A ⟶ A ⊗ Z'}
    {t' : A ⊗ Z' ⟶ Z' ⊗ A} (hb : p ≫ b = s ≫ p') (h₁ : p ▷ A ≫ t = P ≫ A ◁ p)
    (h₂ : A ◁ p' ≫ t' = Q ≫ p' ▷ A) (h₃ : b ▷ A ≫ t₁ = t ≫ A ◁ b) :
    (P ≫ A ◁ s ≫ Q) ≫ p' ▷ A = (s ≫ p') ▷ A ≫ t₁ ≫ t' := by
  rw [← hb, comp_whiskerRight]
  simp only [Category.assoc]
  rw [reassoc_of% h₃, reassoc_of% h₁, ← h₂, ← whiskerLeft_comp_assoc, ← hb, whiskerLeft_comp_assoc]

/-- The bubble of two pairs of crossings, with trivial weights, is a loop. -/
theorem bubble_eq_loop {X Y : C} (a : X ⊗ A ⟶ A ⊗ X) (b : Y ⊗ A ⟶ A ⊗ Y) (a' : A ⊗ X ⟶ X ⊗ A)
    (b' : A ⊗ Y ⟶ Y ⊗ A) :
    𝟙 X ▷ Y ≫ (ρ_ _).inv ≫ (X ⊗ Y) ◁ η_ A (Aᘁ : C) ⊗≫ X ◁ b ▷ (Aᘁ : C) ⊗≫
        a ▷ (Y ⊗ (Aᘁ : C)) ⊗≫
        ((𝟙 A ≫ 𝟙 A) ⊗ₘ ((𝟙 X ≫ 𝟙 X) ⊗ₘ (𝟙 Y ≫ 𝟙 Y))) ▷ (Aᘁ : C) ⊗≫
        A ◁ (β_ X Y).hom ▷ (Aᘁ : C) ⊗≫ b' ▷ (X ⊗ (Aᘁ : C)) ⊗≫
        Y ◁ a' ▷ (Aᘁ : C) ⊗≫ (Y ⊗ X) ◁ evaluationTwisted θ A ≫ (ρ_ _).hom ≫ 𝟙 Y ▷ X =
      loop θ (((α_ X Y A).hom ≫ X ◁ b ≫ (α_ X A Y).inv ≫ a ▷ Y ≫ (α_ A X Y).hom) ≫
        A ◁ (β_ X Y).hom ≫ (α_ A Y X).inv ≫ b' ▷ X ≫ (α_ Y A X).hom ≫ Y ◁ a' ≫
          (α_ Y X A).inv) := by
  simp only [loop, Category.comp_id, id_tensorHom_id, id_whiskerRight]
  monoidal

variable [FrobeniusObj A] [IsCommMonObj A] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1} {hθ : IsRibbon θ}
  {hs : IsSymmetricAlgebra A θ ε[A]} {hA : Δ[A] ≫ μ[A] = 𝟙 A}

/-- The weights of an object act trivially. -/
theorem actRightBy_psi (X : (datum A hk hθ hs hA).CrossingObject) :
    actRightBy X.bimodule.actRight (datum A hk hθ hs hA).psi.hom = 𝟙 X.X :=
  actRightBy_id (bimoduleOf X).actRight_one

/-- The bubble diagram of two objects as a loop. -/
theorem bubbleBraiding_eq_loop (X Y : (datum A hk hθ hs hA).CrossingObject) :
    CrossingObject.bubbleBraiding X Y =
      loop θ (((α_ X.X Y.X A).hom ≫ X.X ◁ tauOf Y 0 ≫ (α_ X.X A Y.X).inv ≫ tauOf X 1 ▷ Y.X ≫
          (α_ A X.X Y.X).hom) ≫ A ◁ (β_ X.X Y.X).hom ≫ (α_ A Y.X X.X).inv ≫
            tauBarOf Y 0 ▷ X.X ≫ (α_ Y.X A X.X).hom ≫ Y.X ◁ tauBarOf X 1 ≫
              (α_ Y.X X.X A).inv) := by
  rw [← bubble_eq_loop, CrossingObject.bubbleBraiding, actRightBy_psi, actRightBy_psi,
    datum_weightAt, datum_weightAt]
  have h : (((datum A hk hθ hs hA).phi ^ 2 : kˣ) : k) = 1 := congrArg Units.val (one_pow 2)
  exact (congrArg (fun c : k => c • _) h).trans (one_smul k _)

/-- The crossing of a pair, with trivial weights. -/
theorem pairTau_eq (X Y : (datum A hk hθ hs hA).CrossingObject) (i : Fin 2) :
    CrossingObject.pairTau X Y i =
      (α_ X.X Y.X A).hom ≫ X.X ◁ tauOf Y i ≫ (α_ X.X A Y.X).inv ≫ tauOf X i ▷ Y.X ≫
        (α_ A X.X Y.X).hom := by
  have h : (𝟙 X.X ▷ Y.X) ▷ A ≫ (α_ X.X Y.X A).hom ≫ X.X ◁ tauOf Y i ≫ (α_ X.X A Y.X).inv ≫
      tauOf X i ▷ Y.X ≫ (α_ A X.X Y.X).hom ≫ A ◁ 𝟙 X.X ▷ Y.X = (α_ X.X Y.X A).hom ≫
        X.X ◁ tauOf Y i ≫ (α_ X.X A Y.X).inv ≫ tauOf X i ▷ Y.X ≫ (α_ A X.X Y.X).hom := by
    simp
  rw [CrossingObject.pairTau, actRightBy_psi, ← h]
  rfl

/-- The crossing back of a pair, with trivial weights. -/
theorem pairTauBar_eq (X Y : (datum A hk hθ hs hA).CrossingObject) (i : Fin 2) :
    CrossingObject.pairTauBar X Y i =
      (α_ A X.X Y.X).inv ≫ tauBarOf X i ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫ X.X ◁ tauBarOf Y i ≫
        (α_ X.X Y.X A).inv := by
  have h : A ◁ (𝟙 X.X ▷ Y.X) ≫ (α_ A X.X Y.X).inv ≫ tauBarOf X i ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫
      X.X ◁ tauBarOf Y i ≫ (α_ X.X Y.X A).inv ≫ 𝟙 X.X ▷ Y.X ▷ A = (α_ A X.X Y.X).inv ≫
        tauBarOf X i ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫ X.X ◁ tauBarOf Y i ≫ (α_ X.X Y.X A).inv := by
    simp
  rw [CrossingObject.pairTauBar, actRightBy_psi, ← h]
  rfl

section Canonical

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  [MonoidalCategory (datum A hk hθ hs hA).CrossingObject]
  [BraidedCategory (datum A hk hθ hs hA).CrossingObject]
  [RightRigidCategory (datum A hk hθ hs hA).CrossingObject]
  {θ' : 𝟭 (datum A hk hθ hs hA).CrossingObject ≅ 𝟭 (datum A hk hθ hs hA).CrossingObject}
  {L : (CrossingObject.forget (datum A hk hθ hs hA)).LaxMonoidal}
  (hL : (datum A hk hθ hs hA).IsCanonicalStructure θ' L)
  (X Y : (datum A hk hθ hs hA).CrossingObject)

variable (L) in
/-- The projection onto the tensor product over `A`. -/
def tensorProj : X.X ⊗ Y.X ⟶ (X ⊗ Y).X :=
  Functor.LaxMonoidal.μ (self := L) (CrossingObject.forget _) X Y

include hL

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The projection carries the crossings of a pair. -/
theorem tensorProj_tauOf (i : Fin 2) : tensorProj L X Y ▷ A ≫ tauOf (X ⊗ Y) i =
    ((α_ X.X Y.X A).hom ≫ X.X ◁ tauOf Y i ≫ (α_ X.X A Y.X).inv ≫ tauOf X i ▷ Y.X ≫
      (α_ A X.X Y.X).hom) ≫ A ◁ tensorProj L X Y := by
  rw [← pairTau_eq]
  exact hL.tau_tensor X Y i

omit [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- The projection carries the crossings back of a pair. -/
theorem tensorProj_tauBarOf (i : Fin 2) : A ◁ tensorProj L X Y ≫ tauBarOf (X ⊗ Y) i =
    ((α_ A X.X Y.X).inv ≫ tauBarOf X i ▷ Y.X ≫ (α_ X.X A Y.X).hom ≫ X.X ◁ tauBarOf Y i ≫
      (α_ X.X Y.X A).inv) ≫ tensorProj L X Y ▷ A := by
  rw [← pairTauBar_eq]
  exact hL.tauBar_tensor X Y i

/-- The tensor product of two objects is that of local modules. -/
theorem exists_tensorIso : ∃ e : toLocal X ⊗ toLocal Y ≅ toLocal (X ⊗ Y),
    LocalMod.tensorπ (toLocal X) (toLocal Y) ≫ e.hom.1 = tensorProj L X Y :=
  letI := laxMonoidal L
  ⟨(isLaxLift hL).tensorIso X Y, (isLaxLift hL).tensorπ_tensorIso X Y⟩

/-- The braiding of the underlying objects is one of local modules, over `A`. -/
theorem exists_braiding : ∃ b : toLocal (X ⊗ Y) ⟶ toLocal (Y ⊗ X),
    tensorProj L X Y ≫ b.1 = (β_ X.X Y.X).hom ≫ tensorProj L Y X := by
  obtain ⟨e, he⟩ := exists_tensorIso hL X Y
  obtain ⟨e', he'⟩ := exists_tensorIso hL Y X
  refine ⟨e.inv ≫ (β_ (toLocal X) (toLocal Y)).hom ≫ e'.hom, ?_⟩
  have hi : e.hom.1 ≫ e.inv.1 = 𝟙 _ := congrArg Subtype.val e.hom_inv_id
  have hβ : LocalMod.tensorπ (toLocal X) (toLocal Y) ≫ (β_ (toLocal X) (toLocal Y)).hom.1 =
      (β_ X.X Y.X).hom ≫ LocalMod.tensorπ (toLocal Y) (toLocal X) :=
    LocalMod.tensorπ_braiding (toLocal X) (toLocal Y)
  rw [← he, ← he', LocalMod.comp_val, LocalMod.comp_val, Category.assoc, reassoc_of% hi,
    reassoc_of% hβ]

/-- **The bubble diagram is the braiding**, over `A`. -/
theorem bubbleBraiding_tensorProj : CrossingObject.bubbleBraiding X Y ≫ tensorProj L Y X =
    (β_ X.X Y.X).hom ≫ tensorProj L Y X := by
  obtain ⟨b, hb⟩ := exists_braiding hL X Y
  have h := crossing_naturality b
  rw [← tauOf_eq (X ⊗ Y) 0, ← tauOf_eq (Y ⊗ X) 0] at h
  rw [bubbleBraiding_eq_loop, ← loop_comp_whiskerRight, tauOf_eq X 1, tauBarOf_eq X 1,
    ← tauOf_eq X 0, ← tauBarOf_eq X 0, slide_crossing hb (tensorProj_tauOf hL X Y 0)
      (tensorProj_tauBarOf hL Y X 0) h, tauOf_tauBarOf, loop_whiskerRight_comp,
    loop_contraction hθ hs hA (bimoduleOf (Y ⊗ X)).actRight_one, Category.comp_id]

end Canonical

end FurtherNotions.CommutativeDatum
