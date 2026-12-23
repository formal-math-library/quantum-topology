import Canon.Lemmas.LanglandsSatake.Convolution.CompositeBounds
import Canon.Lemmas.LanglandsSatake.Exact.PairSquares
import Canon.Lemmas.LanglandsSatake.Exact.SectionGeometry
import Canon.Lemmas.LanglandsSatake.HolonomicOperations
import Canon.Lemmas.LanglandsSatake.HolonomicPreservation

/-!
# The bound along a composite of two compositions of graphs

When `g_*` of a holonomic module is in degrees at least `n` and `f_*` of its cohomology is in
degrees at least `a`, its direct image along `g ≫ f` is in degrees at least `n + a`. So the direct
images of products of three lifts along `(graphComp × 1) ≫ graphComp` are in degrees at least
minus the sum of the dimensions of the two middle windows.

## Main results

* `LanglandsSatake.isGE_directImage_comp_of_eq`, `LanglandsSatake.isGE_directImage_comp`
* `LanglandsSatake.isGE_directImage_map_id`: the bound of `(g × 1)_*` on an external product.
* `LanglandsSatake.isGE_directImage_composite`: the bound along the composite.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  DerivedCategory ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

attribute [local instance] smooth_prod smooth_graphComp HasFiniteBiproducts.of_hasFiniteProducts

section General

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory.{w} C] [HasDerivedCategory.{w} D] [HasDerivedCategory.{w} E]

/-- The lower bound of `G (F K)` in two steps, where `F` and `G` and a functor isomorphic to their
composite are given on subcategories. -/
private theorem isGE_obj_of_lift_comp {P₁ : ObjectProperty (DerivedCategory C)}
    {P₂ : ObjectProperty (DerivedCategory D)} {P₃ : ObjectProperty (DerivedCategory E)}
    {F F' : DerivedCategory C ⥤ DerivedCategory D} {G G' : DerivedCategory D ⥤ DerivedCategory E}
    {L L' : DerivedCategory C ⥤ DerivedCategory E} {hF hG hL} [G'.CommShift ℤ] [G'.IsTriangulated]
    {K : DerivedCategory C} {b n a : ℤ} (hn : (F'.obj K).IsGE n)
    (ha : ∀ q, (G'.obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj (F'.obj K)))).IsGE a)
    (c : Nonempty (P₂.lift (P₁.ι ⋙ F) hF ⋙ P₃.lift (P₂.ι ⋙ G) hG ≅ P₃.lift (P₁.ι ⋙ L) hL))
    (hK : P₁ K) (hb : (F.obj K).IsLE b) (h₁ : F = F') (h₂ : G = G') (h₃ : L = L') :
    (L'.obj K).IsGE (n + a) := by
  subst h₁ h₂ h₃
  obtain ⟨c⟩ := c
  have e : G.obj (F.obj K) ≅ L.obj K := P₃.ι.mapIso (c.app ⟨K, hK⟩)
  let S : ObjectProperty D := fun N => (G.obj ((singleFunctor _ 0).obj N)).IsGE a
  have : S.IsClosedUnderIsomorphisms := ⟨fun i hi =>
    @Triangulated.TStructure.isGE_of_iso _ _ _ _ _ _ _ TStructure.t _ _
      (G.mapIso ((singleFunctor _ 0).mapIso i)) a hi⟩
  have := isGE_obj_of_single G S (fun _ hN => hN) hn hb ha
  exact TStructure.t.isGE_of_iso e _

end General

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ T : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf T))]

/-- The bound in two steps, between spaces equal to those of varieties. -/
theorem isGE_directImage_comp_of_eq {X Y Z : SmoothVariety k}
    {X' Y' Z' : Over (Spec (CommRingCat.of k))} [Smooth X'.hom] [Smooth Y'.hom] [Smooth Z'.hom]
    (hX : X.obj = X') (hY : Y.obj = Y') (hZ : Z.obj = Z') (g : X' ⟶ Y') (f : Y' ⟶ Z')
    {M : SheafOfModules.{u} (differentialOperatorSheaf X')} (hM : IsHolonomicDModule M)
    {n a : ℤ} (hg : ((directImage g).obj ((singleFunctor _ 0).obj M)).IsGE n)
    (hf : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g).obj ((singleFunctor _ 0).obj M))))).IsGE a) :
    ((directImage (g ≫ f)).obj ((singleFunctor _ 0).obj M)).IsGE (n + a) := by
  subst hX hY hZ
  let P : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨⟨-, b, hb⟩, -⟩ := P.push (ObjectProperty.homMk g : X ⟶ Y) _
    (holonomicComplexes_single X.obj hM)
  exact isGE_obj_of_lift_comp hg hf
    (I.nonempty_pushComp (ObjectProperty.homMk g : X ⟶ Y) (ObjectProperty.homMk f : Y ⟶ Z))
    (holonomicComplexes_single X.obj hM) hb rfl rfl rfl

/-- **The bound of a direct image in two steps.** -/
theorem isGE_directImage_comp {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] [Smooth Z.hom] (hX : smoothSeparated k X) (hY : smoothSeparated k Y)
    (hZ : smoothSeparated k Z) (g : X ⟶ Y) (f : Y ⟶ Z)
    {M : SheafOfModules.{u} (differentialOperatorSheaf X)} (hM : IsHolonomicDModule M) {n a : ℤ}
    (hg : ((directImage g).obj ((singleFunctor _ 0).obj M)).IsGE n)
    (hf : ∀ q, ((directImage f).obj ((singleFunctor _ 0).obj ((homologyFunctor _ q).obj
      ((directImage g).obj ((singleFunctor _ 0).obj M))))).IsGE a) :
    ((directImage (g ≫ f)).obj ((singleFunctor _ 0).obj M)).IsGE (n + a) := by
  exact isGE_directImage_comp_of_eq (X := ⟨X, hX⟩) (Y := ⟨Y, hY⟩) (Z := ⟨Z, hZ⟩) (X' := X)
    (Y' := Y) (Z' := Z) rfl rfl rfl g f hM hg hf

variable [∀ T : Over (Spec (CommRingCat.of k)),
  (DerivedCategory.Qh (C := SheafOfModules.{u} (differentialOperatorSheaf T))).IsLeftAdjoint]

/-- **The bound of `(g × 1)_* (N ⊠ C)`** is that of `g_* N`. -/
theorem isGE_directImage_map_id {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] [Smooth Z.hom] [CompactSpace X.left] (g : X ⟶ Y) [Smooth g.left]
    [Smooth (prod.map g (𝟙 Z)).left] (N : SheafOfModules.{u} (differentialOperatorSheaf X))
    (C : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (prod.map g (𝟙 Z))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct X Z).obj ((extendFromOpen
            (relativeDimensionPart g r) (differentialOperatorSheaf X)).obj N)).obj C))) ≅
      ((externalProduct Y Z).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule g).sheafHom).obj ((singleFunctor _ 0).obj
          ((extendFromOpen (relativeDimensionPart g r)
            (differentialOperatorSheaf X)).obj N))))).obj C))
    {n : ℤ} [((directImage g).obj ((singleFunctor _ 0).obj N)).IsGE n] :
    ((directImage (prod.map g (𝟙 Z))).obj ((singleFunctor _ 0).obj
      (((externalProduct X Z).obj N).obj C))).IsGE n :=
  (isGE_iff _ _).2 fun m hm => by
    obtain ⟨K⟩ := nonempty_homology_directImage_map_id_iso g N C hK m
    exact (((externalProduct Y Z).flip.obj C).map_isZero
      (isZero_of_isGE ((directImage g).obj ((singleFunctor _ 0).obj N)) n m hm)).of_iso K

section Graphs

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (ρ : MatrixRealisation k H)
  (P : HopfAlgebra.BorelTorus k H Λ) {a b c d : ℕ}

/-- **The bound along `(graphComp b c d × 1) ≫ graphComp a b d`** of a product with a lift, from
that along `graphComp b c d` of the first factor and the inputs of the one-step bound. -/
theorem isGE_directImage_composite
    (N : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ c d ⨯ graphAmbient ρ b c)))
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))}
    (hC : windowModules ρ P a b C)
    (hNC : IsHolonomicDModule (((externalProduct _ (graphAmbient ρ a b)).obj N).obj
      ((graphLift ρ a b).obj C)))
    (hK : ∀ r j, Nonempty ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule
            (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)))).sheafHom).obj
          ((singleFunctor _ 0).obj (((externalProduct _ (graphAmbient ρ a b)).obj ((extendFromOpen
            (relativeDimensionPart (graphComp ρ b c d) r) (differentialOperatorSheaf _)).obj
              N)).obj ((graphLift ρ a b).obj C)))) ≅
      ((externalProduct _ (graphAmbient ρ a b)).obj ((homologyFunctor _ j).obj
        ((kInjectiveDerived (transferBimodule (graphComp ρ b c d)).sheafHom).obj
          ((singleFunctor _ 0).obj ((extendFromOpen (relativeDimensionPart (graphComp ρ b c d) r)
            (differentialOperatorSheaf _)).obj N))))).obj ((graphLift ρ a b).obj C)))
    [((directImage (graphComp ρ b c d)).obj ((singleFunctor _ 0).obj N)).IsGE
      (-(jetsDimension k H (2 * c) : ℤ))]
    (himage : ∀ m, ∃ T, windowModules ρ P b d T ∧ Nonempty ((homologyFunctor _ m).obj
        ((directImage (graphComp ρ b c d)).obj ((singleFunctor _ 0).obj N)) ≅
      (graphLift ρ b d).obj T))
    (hbound : ∀ T T', windowModules ρ P b d T → windowModules ρ P a b T' →
      ((directImage (graphComp ρ a b d)).obj ((singleFunctor _ 0).obj
        (((externalProduct _ _).obj ((graphLift ρ b d).obj T)).obj
          ((graphLift ρ a b).obj T')))).IsGE (-(jetsDimension k H (2 * b) : ℤ))) :
    ((directImage (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b)) ≫
      graphComp ρ a b d)).obj ((singleFunctor _ 0).obj
        (((externalProduct _ _).obj N).obj ((graphLift ρ a b).obj C)))).IsGE
      (-(jetsDimension k H (2 * c) : ℤ) + -(jetsDimension k H (2 * b) : ℤ)) := by
  have hs := smoothSeparated_prod (smoothSeparated_graphAmbient ρ c d)
    (smoothSeparated_graphAmbient ρ b c)
  have := compactSpace_prod (graphAmbient ρ c d) (graphAmbient ρ b c)
  have : Smooth (prod.map (graphComp ρ b c d) (𝟙 (graphAmbient ρ a b))).left :=
    MorphismProperty.of_isPullback (P := @Smooth)
      ((isPullback_prod_map_id_right _ _).map (Over.forget _)).flip (smooth_graphComp ρ b c d)
  exact isGE_directImage_comp (smoothSeparated_prod hs (smoothSeparated_graphAmbient ρ a b))
    (smoothSeparated_prod (smoothSeparated_graphAmbient ρ b d)
      (smoothSeparated_graphAmbient ρ a b))
    (smoothSeparated_graphAmbient ρ a d) _ _ hNC
    (isGE_directImage_map_id (graphComp ρ b c d) N ((graphLift ρ a b).obj C) hK)
    fun q => isGE_directImage_homology_composite_left ρ P N hC hK himage hbound q

end Graphs

end LanglandsSatake

end
