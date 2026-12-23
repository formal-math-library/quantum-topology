import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Extension
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Nilpotent
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Line.Presentation

/-!
# The extension to infinity of a sheaf with an operator

On a glued pair shaped like a projective line let `T` be an endomorphism of a sum of copies of
`U`.  The cone of `x - T y` between sums of the two twists restricts on the first chart to the
universal object of the cokernel of `t - T`, has at the second chart that of the cokernel of
`1 - s T`, on which `s` is invertible if its two actions on the universal object of the chart
differ locally nilpotently, and is carried by the left adjoint to a translate of the sum of copies
of `U`.

## Main results

* `LanglandsTheory.LineStep.isZero_leftAdjoint_sigma`,
  `LanglandsTheory.LineStep.exists_leftAdjoint_sigma_iso`: the left adjoint on sums of twists.
* `LanglandsTheory.LineStep.exists_lineExtension`: the extension.
-/

universe w

namespace LanglandsTheory.LineStep

open CategoryTheory Category Limits Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject

section LeftAdjoint

variable {C D : Type*} [Category* C] [Category* D] {F : D ⥤ C} {Λ : C ⥤ D} (adj : Λ ⊣ F)
  {J : Type w}

include adj

/-- A left adjoint kills a sum of objects without morphisms into images. -/
theorem isZero_leftAdjoint_sigma [Preadditive D] [Preadditive C] {G : C}
    [HasCoproduct fun _ : J => G]
    (hG : ∀ (W : D) (f : G ⟶ F.obj W), f = 0) : IsZero (Λ.obj (∐ fun _ : J => G)) := by
  rw [IsZero.iff_id_eq_zero]
  refine (adj.homEquiv _ _).injective (Sigma.hom_ext _ _ fun j => ?_)
  exact (hG _ _).trans (hG _ _).symm

/-- A left adjoint carries a sum of objects with universal arrows to the sum of their targets. -/
theorem exists_leftAdjoint_sigma_iso {G : C} {U : D} {η : G ⟶ F.obj U}
    [HasCoproduct fun _ : J => G] [HasCoproduct fun _ : J => U] (hη : F.IsUniversalArrowTo η) :
    Nonempty (Λ.obj (∐ fun _ : J => G) ≅ ∐ fun _ : J => U) := by
  let ζ : (∐ fun _ : J => G) ⟶ F.obj (∐ fun _ : J => U) :=
    Sigma.desc fun j => η ≫ F.map (Sigma.ι (fun _ : J => U) j)
  have hζ : F.IsUniversalArrowTo ζ := fun W =>
    ⟨fun f f' h => Sigma.hom_ext _ _ fun j => (hη W).1 (by
      simpa [ζ] using congrArg (Sigma.ι (fun _ : J => G) j ≫ ·) h), fun x => by
      choose f hf using fun j => (hη W).2 (Sigma.ι (fun _ : J => G) j ≫ x)
      refine ⟨Sigma.desc f, Sigma.hom_ext _ _ fun j => ?_⟩
      simp only [ζ, Sigma.ι_desc_assoc, assoc, ← F.map_comp, Sigma.ι_desc]
      exact hf j⟩
  obtain ⟨e, -⟩ := GluedPair.exists_iso_of_isUniversalArrowTo (adj.isUniversalArrowTo_unit _) hζ
    (𝟙 _)
  exact ⟨e⟩

end LeftAdjoint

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
  [HasZeroObject C₀] [HasShift C₀ ℤ] [∀ n : ℤ, (shiftFunctor C₀ n).Additive] [Pretriangulated C₀]
  [HasZeroObject C₁] [HasShift C₁ ℤ] [∀ n : ℤ, (shiftFunctor C₁ n).Additive] [Pretriangulated C₁]
  [HasZeroObject C₀₁] [HasShift C₀₁ ℤ] [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive]
  [Pretriangulated C₀₁] [R₀.CommShift ℤ] [R₁.CommShift ℤ] [S₀.CommShift ℤ] [S₁.CommShift ℤ]
  [R₀.IsTriangulated] [R₁.IsTriangulated] [S₁.IsTriangulated]
  [HasShift E₀ ℤ] [HasZeroObject E₀] [∀ n : ℤ, (shiftFunctor E₀ n).Additive]
  [Pretriangulated E₀]
  [HasShift E₁ ℤ] [HasZeroObject E₁] [∀ n : ℤ, (shiftFunctor E₁ n).Additive]
  [Pretriangulated E₁] [Q₁.CommShift ℤ] [Q₁.IsTriangulated]
  {P : GluedPair R₀ R₁ S₀ S₁} {ν₀ : S₀ ⋙ Q₀₁ ≅ Q₀ ⋙ B₀} {ν₁ : S₁ ⋙ Q₀₁ ≅ Q₁ ⋙ B₁}
  {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : D ⥤ C} [F.Additive] {U : D}
  {t : End ((F ⋙ R₀ ⋙ Q₀).obj U)} {s : End ((F ⋙ R₁ ⋙ Q₁).obj U)} [IsIso (B₀.map t)]
  {G G' : C} {η : G' ⟶ F.obj U}
  [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) R₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₀]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Q₁]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) B₀] [HasCoproducts.{w} E₁]
  {L₀ : E₀ ⥤ C₀} [L₀.CommShift ℤ] [L₀.IsTriangulated]
  {L₁ : E₁ ⥤ C₁} [L₁.CommShift ℤ] [L₁.IsTriangulated]
  {Λ : C ⥤ D} [Λ.CommShift ℤ] [Λ.IsTriangulated]

omit [S₀.CommShift ℤ] [HasShift C₀₁ ℤ] [HasZeroObject C₀₁]
  [∀ n : ℤ, (shiftFunctor C₀₁ n).Additive] [Pretriangulated C₀₁] [S₁.CommShift ℤ]
  [S₁.IsTriangulated] in
/-- **The extension to infinity of the cokernel of `t - T`.** -/
theorem exists_lineExtension (hL : P.IsLineAt ν₀ ν₁ F U t s)
    (hG : GluedPair.IsLineGenerators P ν₀ ν₁ F t G G' η) (adj₀ : L₀ ⊣ Q₀) (adj₁ : L₁ ⊣ Q₁)
    (adj : Λ ⊣ F) (hO₁ : CompactThick.factorsFiniteSums.{w} E₁ ((F ⋙ R₁ ⋙ Q₁).obj U))
    (hnil : ∀ (n : ℤ) (x : (F ⋙ R₁ ⋙ Q₁).obj U ⟶
      ((L₁ ⋙ Q₁).obj ((F ⋙ R₁ ⋙ Q₁).obj U))⟦n⟧),
      ∃ m, (fun y => y ≫ ((L₁ ⋙ Q₁).map s)⟦n⟧' - (s : _ ⟶ _) ≫ y)^[m] x = 0)
    {J : Type w} (T : (∐ fun _ : J => U) ⟶ ∐ fun _ : J => U)
    {τ₀ : (F ⋙ R₀ ⋙ Q₀).obj (∐ fun _ : J => U) ⟶ (F ⋙ R₀ ⋙ Q₀).obj (∐ fun _ : J => U)}
    (h₀ : ∀ f, (F ⋙ R₀ ⋙ Q₀).map f ≫ τ₀ = (t : _ ⟶ _) ≫ (F ⋙ R₀ ⋙ Q₀).map f)
    {τ₁ : (F ⋙ R₁ ⋙ Q₁).obj (∐ fun _ : J => U) ⟶ (F ⋙ R₁ ⋙ Q₁).obj (∐ fun _ : J => U)}
    (h₁ : ∀ f, (F ⋙ R₁ ⋙ Q₁).map f ≫ τ₁ = (s : _ ⟶ _) ≫ (F ⋙ R₁ ⋙ Q₁).map f)
    {N : E₀} {p : (F ⋙ R₀ ⋙ Q₀).obj (∐ fun _ : J => U) ⟶ N}
    {δ : N ⟶ ((F ⋙ R₀ ⋙ Q₀).obj (∐ fun _ : J => U))⟦(1 : ℤ)⟧}
    (hN : Triangle.mk (τ₀ - (F ⋙ R₀ ⋙ Q₀).map T) p δ ∈ distTriang E₀) :
    ∃ X : C, localAtInfinity R₁ Q₁ s X ∧ Nonempty (L₀.obj N ≅ R₀.obj X) ∧
      Nonempty (Λ.obj X ≅ (∐ fun _ : J => U)⟦(1 : ℤ)⟧) := by
  let Φ₀ := F ⋙ R₀ ⋙ Q₀
  let Φ₁ := F ⋙ R₁ ⋙ Q₁
  let W : D := ∐ fun _ : J => U
  obtain ⟨g₀, g₁, hgen⟩ := hG.twist₀
  obtain ⟨g₀', g₁', hgen', -⟩ := hG.twist₁
  let A : C := ∐ fun _ : J => G
  let ι : J → (G ⟶ A) := fun j => Sigma.ι (fun _ : J => G) j
  let ι' : J → (G' ⟶ ∐ fun _ : J => G') := fun j => Sigma.ι (fun _ : J => G') j
  let ιU : J → (U ⟶ W) := fun j => Sigma.ι (fun _ : J => U) j
  obtain ⟨γ₀, hγ₀⟩ := exists_map_ι_comp Φ₀ (Y := fun _ : J => U)
    fun j => g₀ ≫ Q₀.map (R₀.map (ι j))
  obtain ⟨γ₁, hγ₁⟩ := exists_map_ι_comp Φ₁ (Y := fun _ : J => U)
    fun j => g₁ ≫ Q₁.map (R₁.map (ι j))
  obtain ⟨γ₀', hγ₀'⟩ := exists_map_ι_comp Φ₀ (Y := fun _ : J => U)
    fun j => g₀' ≫ Q₀.map (R₀.map (ι' j))
  obtain ⟨γ₁', hγ₁'⟩ := exists_map_ι_comp Φ₁ (Y := fun _ : J => U)
    fun j => g₁' ≫ Q₁.map (R₁.map (ι' j))
  let ω := P.chartIso ν₀ ν₁ (F.obj U)
  let c := P.chartIso ν₀ ν₁ A
  have hlt : B₀.map t ≫ P.lineTwist ν₀ ν₁ F t 0 = ω.hom := by
    rw [GluedPair.lineTwist, Nat.cast_zero, zero_sub, zpow_neg_one]
    exact IsIso.hom_inv_id_assoc (B₀.map t) ω.hom
  -- the classes of a summand on the intersection
  have hagree : ∀ j, B₀.map ((t : _ ⟶ _) ≫ g₀ ≫ Q₀.map (R₀.map (ι j))) ≫ c.hom =
      ω.hom ≫ B₁.map (g₁ ≫ Q₁.map (R₁.map (ι j))) := fun j => by
    have e := (P.chartDifference_comp ν₀ ν₁ _ g₀ g₁ (ι j)).trans
      ((congrArg (· ≫ _) hgen.agree).trans zero_comp)
    rw [GluedPair.chartDifference_apply, sub_eq_zero] at e
    refine ((congrArg (· ≫ c.hom) (B₀.map_comp _ _)).trans (assoc _ _ _)).trans ?_
    rw [e, reassoc_of% hlt]
  have key : B₀.map (τ₀ ≫ γ₀) ≫ c.hom =
      (P.chartIso ν₀ ν₁ (F.obj W)).hom ≫ B₁.map γ₁ := by
    refine hom_ext_map_ι (Φ₀ ⋙ B₀) fun j => ?_
    change B₀.map (Φ₀.map (ιU j)) ≫ _ = B₀.map (Φ₀.map (ιU j)) ≫ _
    rw [← assoc, ← B₀.map_comp, ← assoc (Φ₀.map (ιU j)), h₀, assoc, hγ₀, hagree]
    have e := P.chartIso_natural ν₀ ν₁ (F.map (ιU j))
    refine Eq.trans ?_ (assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ B₁.map γ₁) e).symm
    rw [assoc, ← B₁.map_comp]
    exact congrArg (fun z => ω.hom ≫ B₁.map z) (hγ₁ j).symm
  have hts := hL.inverse
  -- the map of the twists
  have hψ : ∀ j, ∃ ψ : G' ⟶ A,
      g₀' ≫ Q₀.map (R₀.map ψ) =
        (t : _ ⟶ _) ≫ g₀ ≫ Q₀.map (R₀.map (ι j)) - Φ₀.map (ιU j ≫ T) ≫ γ₀ ∧
      g₁' ≫ Q₁.map (R₁.map ψ) =
        g₁ ≫ Q₁.map (R₁.map (ι j)) - (s : _ ⟶ _) ≫ Φ₁.map (ιU j ≫ T) ≫ γ₁ := fun j => by
    refine hgen'.exists_of_chartDifference_eq_zero _ _ ?_
    have hτ : P.lineTwist ν₀ ν₁ F t 1 = ω.hom := by
      rw [GluedPair.lineTwist, Nat.cast_one, sub_self, zpow_zero, Units.val_one, End.one_def,
        id_comp]
    have e : B₀.map (Φ₀.map (ιU j ≫ T) ≫ γ₀) ≫ c.hom =
        ω.hom ≫ B₁.map ((s : _ ⟶ _) ≫ Φ₁.map (ιU j ≫ T) ≫ γ₁) := by
      rw [← cancel_epi (B₀.map t)]
      refine ((assoc _ _ _).symm.trans (congrArg (· ≫ c.hom) (B₀.map_comp _ _).symm)).trans ?_
      rw [← assoc (t : _ ⟶ _), ← h₀, assoc, B₀.map_comp, assoc, key]
      have e₂ := P.chartIso_natural ν₀ ν₁ (F.map (ιU j ≫ T))
      refine ((assoc _ _ _).symm.trans (congrArg (· ≫ B₁.map γ₁) e₂)).trans ?_
      rw [B₁.map_comp, B₁.map_comp, reassoc_of% hts, assoc]
      rfl
    rw [GluedPair.chartDifference_apply, hτ, B₀.map_sub, B₁.map_sub, Preadditive.sub_comp,
      Preadditive.comp_sub, hagree j, e, sub_self]
  choose ψ hψ₀ hψ₁ using hψ
  let θ : (∐ fun _ : J => G') ⟶ A := Sigma.desc ψ
  have sq₀ : γ₀' ≫ Q₀.map (R₀.map θ) = (τ₀ - Φ₀.map T) ≫ γ₀ := by
    refine hom_ext_map_ι Φ₀ fun j => ?_
    rw [← assoc, hγ₀', assoc, ← Q₀.map_comp, ← R₀.map_comp, Sigma.ι_desc, hψ₀, Φ₀.map_comp,
      Preadditive.sub_comp, Preadditive.comp_sub, ← assoc (Φ₀.map (Sigma.ι _ j)), h₀, assoc, assoc]
    exact congrArg (fun z => (t : _ ⟶ _) ≫ z - _) (hγ₀ j).symm
  have sq₁ : γ₁' ≫ Q₁.map (R₁.map θ) = (𝟙 _ - τ₁ ≫ Φ₁.map T) ≫ γ₁ := by
    refine hom_ext_map_ι Φ₁ fun j => ?_
    rw [← assoc, hγ₁', assoc, ← Q₁.map_comp, ← R₁.map_comp, Sigma.ι_desc, hψ₁, Φ₁.map_comp,
      Preadditive.sub_comp, Preadditive.comp_sub, id_comp, hγ₁]
    simp only [assoc]
    rw [← assoc (Φ₁.map (Sigma.ι _ j)) τ₁, h₁, assoc]
  obtain ⟨X, q, ε, hX⟩ := distinguished_cocone_triangle θ
  obtain ⟨N₁, p₁, δ₁, hN₁⟩ := distinguished_cocone_triangle (𝟙 _ - τ₁ ≫ Φ₁.map T)
  have := adj₁.leftAdjoint_preservesColimits
  refine ⟨X, ?_, exists_iso_of_presentation adj₀ hX hN
    (isUniversalArrowTo_sigma (fun _ => hgen'.universal₀) hγ₀')
    (isUniversalArrowTo_sigma (fun _ => hgen.universal₀) hγ₀) sq₀, ?_⟩
  · obtain ⟨e⟩ := exists_iso_of_presentation adj₁ hX hN₁
      (isUniversalArrowTo_sigma (fun _ => hgen'.universal₁) hγ₁')
      (isUniversalArrowTo_sigma (fun _ => hgen.universal₁) hγ₁) sq₁
    exact (actsInvertibly s).prop_of_iso (Q₁.mapIso e)
      (actsInvertibly_map_of_nilpotent hO₁ (L₁ ⋙ Q₁) hnil h₁ T hN₁)
  · have hΛ := Λ.map_distinguished _ hX
    have : IsIso ((Λ.mapTriangle.obj (Triangle.mk θ q ε)).mor₃) :=
      (Triangle.isZero₂_iff_isIso₃ _ hΛ).1 (isZero_leftAdjoint_sigma adj hG.eq_zero)
    obtain ⟨e⟩ := exists_leftAdjoint_sigma_iso adj (J := J) hG.universal
    exact ⟨@asIso _ _ _ _ ((Λ.mapTriangle.obj (Triangle.mk θ q ε)).mor₃) this ≪≫
      (shiftFunctor D (1 : ℤ)).mapIso e⟩

end LanglandsTheory.LineStep
