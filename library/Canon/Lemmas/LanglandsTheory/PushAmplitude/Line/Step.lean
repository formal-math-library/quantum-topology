import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Decomposition
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Kronecker

/-!
# One step along a line

On a glued pair shaped like a projective line let `X` vanish at infinity and let its restriction to
the first chart be the cone of an endomorphism of the universal object of a sheaf `M` whose classes
lie in degrees at most `m`.  Then the value of the left adjoint at `X` is the cone of a morphism
between objects built by coproducts from the translates `U⟦n + 1⟧`, `n ≤ m`: the sheaf `M` is a sum
of cokernels of `t - T`, these extend to infinity, and maps into objects vanishing at infinity
extend from the chart.

## Main result

* `LanglandsTheory.LineStep.exists_leftAdjoint_triangle`: the step.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject

variable {C : Type*} [Category* C] [Preadditive C]
  {C₀ : Type*} [Category* C₀] [Preadditive C₀] {C₁ : Type*} [Category* C₁] [Preadditive C₁]
  {C₀₁ : Type*} [Category* C₀₁] [Preadditive C₀₁]
  {R₀ : C ⥤ C₀} {R₁ : C ⥤ C₁} {S₀ : C₀ ⥤ C₀₁} {S₁ : C₁ ⥤ C₀₁}
  {E₀ : Type*} [Category* E₀] [Preadditive E₀] {E₁ : Type*} [Category* E₁] [Preadditive E₁]
  {E₀₁ : Type*} [Category* E₀₁] [Preadditive E₀₁]
  {Q₀ : C₀ ⥤ E₀} {Q₁ : C₁ ⥤ E₁} {Q₀₁ : C₀₁ ⥤ E₀₁} {B₀ : E₀ ⥤ E₀₁} {B₁ : E₁ ⥤ E₀₁}
  [B₀.Additive] [B₁.Additive] [R₀.Additive] [R₁.Additive] [Q₀.Additive] [Q₁.Additive]
  [Q₀₁.Additive] [S₀.Additive] [S₁.Additive]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [CategoryTheory.IsTriangulated C]
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ]
  [R₀.IsTriangulated] [R₁.IsTriangulated] [S₁.IsTriangulated]
  [HasShift E₀ ℤ] [HasZeroObject E₀] [∀ n : ℤ, (shiftFunctor E₀ n).Additive]
  [Pretriangulated E₀] [Q₀.CommShift ℤ]
  [HasShift E₁ ℤ] [HasZeroObject E₁] [∀ n : ℤ, (shiftFunctor E₁ n).Additive]
  [Pretriangulated E₁] [Q₁.CommShift ℤ] [Q₁.IsTriangulated]
  {P : GluedPair R₀ R₁ S₀ S₁} {ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀} {ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁}
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : D ⥤ C} [F.Additive] [F.CommShift ℤ] {U : D}
  {t : End ((F ⋙ R₀ ⋙ Q₀).obj U)} {s : End ((F ⋙ R₁ ⋙ Q₁).obj U)} [IsIso (B₀.map t)]
  {G G' : C} {η : G' ⟶ F.obj U}
  [HasCoproducts.{w} C] [HasCoproducts.{w} C₀] [HasCoproducts.{w} C₁] [HasCoproducts.{w} C₀₁]
  [HasCoproducts.{w} E₀] [HasCoproducts.{w} E₁] [HasCoproducts.{w} E₀₁] [HasCoproducts.{w} D]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) (R₁ ⋙ S₁)]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) B₀]
  [LocallySmall.{w} E₀] [LocallySmall.{w} E₁] [LocallySmall.{w} E₀₁]
  {L₀ : E₀ ⥤ C₀} [L₀.CommShift ℤ] [L₀.IsTriangulated]
  {L₁ : E₁ ⥤ C₁} [L₁.CommShift ℤ] [L₁.IsTriangulated]
  {Λ : C ⥤ D} [Λ.CommShift ℤ] [Λ.IsTriangulated]

/-- **One step along a line.** -/
theorem exists_leftAdjoint_triangle (hL : P.IsLineAt ν₀ ν₁ F U t s)
    (hG : GluedPair.IsLineGenerators P ν₀ ν₁ F t G G' η)
    (hC : GluedPair.IsCompactDetecting.{w} (Q₁ := Q₁) U P ν₀ F)
    (adj₀ : L₀ ⊣ Q₀) (adj₁ : L₁ ⊣ Q₁) (adj : Λ ⊣ F)
    (hc₀ : ∀ a : U ⟶ U,
      (t : _ ⟶ _) ≫ (F ⋙ R₀ ⋙ Q₀).map a = (F ⋙ R₀ ⋙ Q₀).map a ≫ t)
    (hc₁ : ∀ a : U ⟶ U,
      (s : _ ⟶ _) ≫ (F ⋙ R₁ ⋙ Q₁).map a = (F ⋙ R₁ ⋙ Q₁).map a ≫ s)
    (hU : ∀ n : ℤ, n ≠ 0 → ∀ f : U ⟶ U⟦n⟧, f = 0) [Nontrivial (End U)]
    (hdiv : ∀ a : U ⟶ U, a ≠ 0 → IsIso a)
    (hdet : ∀ Z : E₀, (∀ (n : ℤ) (x : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ Z⟦n⟧), x = 0) → IsZero Z)
    (hnil : ∀ (n : ℤ) (x : (F ⋙ R₁ ⋙ Q₁).obj U ⟶
      ((L₁ ⋙ Q₁).obj ((F ⋙ R₁ ⋙ Q₁).obj U))⟦n⟧),
      ∃ m, (fun y => y ≫ ((L₁ ⋙ Q₁).map s)⟦n⟧' - (s : _ ⟶ _) ≫ y)^[m] x = 0)
    (S : ObjectProperty D) [S.IsClosedUnderIsomorphisms]
    [∀ J : Type w, S.IsClosedUnderColimitsOfShape (Discrete J)] {m : ℤ}
    (hS : ∀ n : ℤ, n ≤ m → S (U⟦n + 1⟧)) {X : C} (hX : localAtInfinity R₁ Q₁ s X) {M : E₀}
    (hM : ∀ i : ℤ, i < -m → ∀ x : (F ⋙ R₀ ⋙ Q₀).obj U ⟶ M⟦i⟧, x = 0)
    {f : L₀.obj M ⟶ L₀.obj M} {g : L₀.obj M ⟶ R₀.obj X} {δ : R₀.obj X ⟶ (L₀.obj M)⟦(1 : ℤ)⟧}
    (hf : Triangle.mk f g δ ∈ distTriang C₀) :
    ∃ T ∈ distTriang D, S T.obj₁ ∧ S T.obj₂ ∧ Nonempty (T.obj₃ ≅ Λ.obj X) := by
  have := adj₀.leftAdjoint_preservesColimits
  have := adj.leftAdjoint_preservesColimits
  obtain ⟨J, T, τ₀, N, hτ₀, hN, hJ, ⟨eM⟩⟩ :=
    exists_sigma_iso hL.poly₀ hC.compact₀ hdet hc₀ hU hdiv M
  choose τ₁ hτ₁ using fun i => exists_extend hL.poly₁ hC.compact₁ hc₁ (J i)
  choose p ε hp using hN
  choose Y hY eY eΛ using fun i => exists_lineExtension hL hG adj₀ adj₁ adj hC.compact₁
    hnil (T i) (hτ₀ i) (hτ₁ i) (hp i)
  let K (i : ULift.{w} ℤ) : C := (Y i.down)⟦-i.down⟧
  let A : C := ∐ K
  have := fun J : Type w => isClosedUnderColimitsOfShape_actsInvertibly s hC.compact₁ J
  have hA : localAtInfinity R₁ Q₁ s A :=
    (actsInvertibly s).prop_of_iso (PreservesCoproduct.iso (R₁ ⋙ Q₁) K).symm
      ((actsInvertibly s).prop_colimit _ fun ⟨i⟩ =>
        (localAtInfinity R₁ Q₁ s).le_shift (-i.down) _ (hY i.down))
  let eA : R₀.obj A ≅ L₀.obj M :=
    PreservesCoproduct.iso R₀ K ≪≫
      Sigma.mapIso (fun i => (R₀.commShiftIso (-i.down)).app (Y i.down) ≪≫
        (shiftFunctor C₀ (-i.down)).mapIso (eY i.down).some.symm ≪≫
        ((L₀.commShiftIso (-i.down)).app (N i.down)).symm) ≪≫
      (PreservesCoproduct.iso L₀ fun i : ULift.{w} ℤ => (N i.down)⟦-i.down⟧).symm ≪≫ L₀.mapIso eM
  have hbij := homBijectiveInto_localAtInfinity hL hG hC
  obtain ⟨h, hh⟩ := (hbij A A hA).2 (eA.hom ≫ f ≫ eA.inv)
  obtain ⟨Z, q, ζ, hZ⟩ := distinguished_cocone_triangle h
  have hZ₀ : localAtInfinity R₁ Q₁ s Z :=
    (localAtInfinity R₁ Q₁ s).ext_of_isTriangulatedClosed₃ _ hZ hA hA
  let e : R₀.obj Z ≅ R₀.obj X := Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _
    (R₀.map_distinguished _ hZ) hf eA eA (by
      change R₀.map h ≫ eA.hom = eA.hom ≫ f
      simp [hh]))
  obtain ⟨a, ha⟩ := (hbij Z X hX).2 e.hom
  obtain ⟨b, hb⟩ := (hbij X Z hZ₀).2 e.inv
  let eX : Z ≅ X :=
    { hom := a
      inv := b
      hom_inv_id := (hbij Z Z hZ₀).1 (by rw [R₀.map_comp, ha, hb, e.hom_inv_id, R₀.map_id])
      inv_hom_id := (hbij X X hX).1 (by rw [R₀.map_comp, ha, hb, e.inv_hom_id, R₀.map_id]) }
  have hΛA : S (Λ.obj A) := by
    refine S.prop_of_iso (PreservesCoproduct.iso Λ K).symm (S.prop_colimit _ fun ⟨⟨i⟩⟩ => ?_)
    refine S.prop_of_iso ((Λ.commShiftIso (-i)).app (Y i) ≪≫
      (shiftFunctor D (-i)).mapIso ((eΛ i).some ≪≫
        PreservesCoproduct.iso (shiftFunctor D (1 : ℤ)) fun _ : J i => U) ≪≫
      PreservesCoproduct.iso (shiftFunctor D (-i)) _).symm (S.prop_colimit _ fun ⟨j⟩ => ?_)
    have hi : -i ≤ m := not_lt.1 fun hi => (hJ i (hM i (by omega))).elim j
    exact S.prop_of_iso ((shiftFunctorAdd' D 1 (-i) (-i + 1) (add_comm _ _)).app U) (hS (-i) hi)
  exact ⟨_, Λ.map_distinguished _ hZ, hΛA, hΛA, ⟨Λ.mapIso eX⟩⟩

end LanglandsTheory.LineStep
