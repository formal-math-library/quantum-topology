import Canon.LanglandsSatake.Convolution
import Canon.Lemmas.LanglandsSatake.Convolution.DeltaMoveRight
import Canon.Lemmas.LanglandsSatake.Convolution.LiftRetraction
import Canon.Lemmas.LanglandsSatake.Convolution.TrivialTwistedValue
import Canon.Lemmas.LanglandsSatake.ExternalProduct.PointPushforward
import Canon.Lemmas.LanglandsSatake.Fibre.FibreBaseChange
import Canon.Lemmas.LanglandsSatake.Fibre.PushforwardIdentity

/-!
# The delta module is a right unit of convolution

For a connected reductive group let `A` be a holonomic module on the window of level `a + N` that
vanishes off the loops of level `N`.  Times the delta module of the window of level `a` its lift is
the image of the lift along `Γ ↦ (Γ, Λ₀)`, whose pair of windows is the lattice of the graph twice.
The direct image to the lattices undoes the lift, so the twisted exterior product of `A` with delta
is the diagonal image of `A` and the convolution is `A`, in degree zero.

## Main results

* `LanglandsSatake.nonempty_twistedProduct_basePoint_iso`: `A ⊠~ δ` is the diagonal image of `A`.
* `LanglandsSatake.nonempty_convolution_basePoint_iso`: `A ⋆ δ` is `A`.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry DerivedCategory
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

/-- The cohomology of the direct image of a closed image, along a square over a closed map, for
schemes. -/
theorem nonempty_homology_directImage_square_iso {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] [∀ V : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf V))]
    {G T B P : Over (Spec (CommRingCat.of k))} [Smooth G.hom] [Smooth T.hom] [Smooth B.hom]
    [Smooth P.hom] (hG : smoothSeparated k G) (hT : smoothSeparated k T)
    (hB : smoothSeparated k B) (hP : smoothSeparated k P) (s : G ⟶ T) (π : T ⟶ P) (q : G ⟶ B)
    (i : B ⟶ P) [IsClosedImmersion s.left] [IsClosedImmersion i.left] (h : s ≫ π = q ≫ i)
    {L : SheafOfModules.{u} (differentialOperatorSheaf G)} (hL : IsHolonomicDModule L) (n : ℤ) :
    Nonempty ((homologyFunctor _ n).obj
        ((directImage π).obj ((singleFunctor _ 0).obj ((pushforwardDModule s).obj L))) ≅
      (pushforwardDModule i).obj
        ((homologyFunctor _ n).obj ((directImage q).obj ((singleFunctor _ 0).obj L)))) := by
  obtain ⟨G, rfl⟩ : ∃ V : SmoothVariety k, V.obj = G := ⟨⟨G, hG⟩, rfl⟩
  obtain ⟨T, rfl⟩ : ∃ V : SmoothVariety k, V.obj = T := ⟨⟨T, hT⟩, rfl⟩
  obtain ⟨B, rfl⟩ : ∃ V : SmoothVariety k, V.obj = B := ⟨⟨B, hB⟩, rfl⟩
  obtain ⟨P, rfl⟩ : ∃ V : SmoothVariety k, V.obj = P := ⟨⟨P, hP⟩, rfl⟩
  let s' : G ⟶ T := ObjectProperty.homMk s
  let i' : B ⟶ P := ObjectProperty.homMk i
  have : IsClosedImmersion (toSchemeHom s') := ‹IsClosedImmersion s.left›
  have : IsClosedImmersion (toSchemeHom i') := ‹IsClosedImmersion i.left›
  obtain ⟨I⟩ := nonempty_holonomicInputs (P := holonomicPreservation.{w} (k := k))
  exact nonempty_homology_directImage_fibre_iso _ I (ObjectProperty.homMk π : T ⟶ P)
    (ObjectProperty.homMk q : G ⟶ B) (ObjectProperty.homMk s : G ⟶ T)
    (ObjectProperty.homMk i : B ⟶ P) (ObjectProperty.hom_ext _ h) hL n

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_prod smooth_rationalPoint

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The delta module at the base point of the window of level `a`. -/
abbrev basePointModule (a : ℕ) :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)) :=
  (pushforwardDModule (ρ.loopPoint (K := k) a 1)).obj
    (DModule.structureSheaf (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k))))).obj

/-- The diagonal of a window. -/
abbrev windowDiagonal (b : ℕ) : ρ.latticeAmbient b k ⟶ pairAmbient ρ b :=
  prod.lift (𝟙 _) (𝟙 _)

omit [CharZero k] in
/-- The diagonal of a window is a closed immersion. -/
theorem isClosedImmersion_windowDiagonal (b : ℕ) :
    IsClosedImmersion (windowDiagonal ρ b).left := by
  have : IsSeparated (prod.snd : pairAmbient ρ b ⟶ ρ.latticeAmbient b k).left := by
    have := isProper_ambientPair ρ b b
    have : IsSeparated ((prod.snd : pairAmbient ρ b ⟶ ρ.latticeAmbient b k).left ≫
        (ρ.latticeAmbient b k).hom) := by
      rw [Over.w]; infer_instance
    exact IsSeparated.of_comp _ (ρ.latticeAmbient b k).hom
  have : IsClosedImmersion ((windowDiagonal ρ b).left ≫
      (prod.snd : pairAmbient ρ b ⟶ ρ.latticeAmbient b k).left) := by
    rw [← Over.comp_left, prod.lift_snd, Over.id_left]
    infer_instance
  exact IsClosedImmersion.of_comp _ (prod.snd : pairAmbient ρ b ⟶ ρ.latticeAmbient b k).left

omit [CharZero k] in
/-- Over the base point the pair of windows of a graph is its lattice, twice. -/
theorem baseSection_graphPair
    [IsIso (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))).hom] (a b : ℕ) :
    baseSection (X := graphAmbient ρ a b) (ρ.loopPoint (K := k) a 1) ≫ graphPair ρ a b =
      graphLattice ρ a b ≫ windowDiagonal ρ b := by
  have h : baseSection (X := graphAmbient ρ a b) (ρ.loopPoint (K := k) a 1) ≫ graphAct ρ a b =
      graphLattice ρ a b := by
    have e : (toBaseHom : graphAmbient ρ a b ⟶
        Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k k)))) =
        Over.homMk (graphAmbient ρ a b).hom (by simp) := Over.OverMorphism.ext (by simp [toBaseHom])
    unfold baseSection graphLattice originMap
    rw [e]
  rw [graphPair, prod.comp_lift, prod.comp_lift, Category.comp_id, h, prod.lift_fst_assoc,
    Category.id_comp]

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) {a N : ℕ}
  {A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}

include hG P in
/-- The twisted exterior product with delta on the right is the diagonal image. -/
theorem nonempty_twistedProduct_basePoint_iso (hA : levelModules ρ a N A) :
    Nonempty (((twistedProduct ρ a (a + N)).obj A).obj (basePointModule ρ a) ≅
      (pushforwardDModule (windowDiagonal ρ (a + N))).obj A) := by
  let : ∀ V : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf V)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphAmbient ρ a (a + N)
  have := isIso_rationalPoint_hom (k := k)
  have := isClosedImmersion_loopPoint_one ρ a
  have hGa := smoothSeparated_graphAmbient ρ a (a + N)
  have hWa := smoothSeparated_latticeAmbient ρ a
  have hWb := smoothSeparated_latticeAmbient ρ (a + N)
  let e := ρ.loopPoint (K := k) a 1
  let s := baseSection (X := graphAmbient ρ a (a + N)) e
  have : IsClosedImmersion s.left := by
    let eV : (⟨_, smoothSeparated_baseOver (k := k) k⟩ : SmoothVariety k) ⟶
        (⟨_, hWa⟩ : SmoothVariety k) := ObjectProperty.homMk e
    have : IsClosedImmersion (toSchemeHom eV) := ‹IsClosedImmersion e.left›
    exact isClosedImmersion_baseSection (X := ⟨_, hGa⟩) eV
  have := isClosedImmersion_windowDiagonal ρ (a + N)
  have hL := isHolonomicDModule_graphLift ρ (a := a) hA.1
  obtain ⟨x⟩ :=
    nonempty_externalProduct_basePoint_iso hGa hWa (smoothSeparated_baseOver (k := k) k) e
  obtain ⟨sq⟩ := nonempty_homology_directImage_square_iso hGa (smoothSeparated_prod hGa hWa) hWb
    (smoothSeparated_prod hWb hWb) s (graphPair ρ a (a + N)) (graphLattice ρ a (a + N))
    (windowDiagonal ρ (a + N)) (baseSection_graphPair ρ a (a + N)) hL
    (-(jetsDimension k H (2 * a) : ℤ))
  obtain ⟨r⟩ := nonempty_retraction_graphLift hG P ρ a N (Q := levelModules ρ a N) fun _ h => h
  have hT : twistedProduct ρ a (a + N) = graphLift ρ a (a + N) ⋙
      externalProduct (graphAmbient ρ a (a + N)) (ρ.latticeAmbient a k) ⋙
        (Functor.whiskeringRight _ _ _).obj (pairDescent ρ a (a + N)) := rfl
  rw [hT]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  rw [pairDescent, Functor.comp_obj, Functor.comp_obj]
  exact ⟨(homologyFunctor _ _).mapIso ((directImage _).mapIso ((singleFunctor _ 0).mapIso
    (x.app ⟨_, hL⟩))) ≪≫ sq ≪≫ (pushforwardDModule _).mapIso (r.app ⟨A, hA⟩)⟩

include hG P in
/-- The delta module is a right unit of convolution. -/
theorem nonempty_convolution_basePoint_iso (hA : levelModules ρ a N A) :
    letI := HasDerivedCategory.standard
      (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k)))
    Nonempty (((convolution ρ a (a + N)).obj A).obj (basePointModule ρ a) ≅
      (singleFunctor _ 0).obj A) := by
  let : ∀ V : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf V)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨t⟩ := nonempty_twistedProduct_basePoint_iso ρ hG P hA
  let p : pairAmbient ρ (a + N) ⟶ ρ.latticeAmbient (a + N) k := prod.snd
  have hp : windowDiagonal ρ (a + N) ≫ p = 𝟙 _ := prod.lift_snd _ _
  have := isClosedImmersion_windowDiagonal ρ (a + N)
  have : IsClosedImmersion (windowDiagonal ρ (a + N) ≫ p).left := by
    rw [hp, Over.id_left]; infer_instance
  obtain ⟨d⟩ := nonempty_directImage_pushforward_iso (windowDiagonal ρ (a + N)) p A
  obtain ⟨o⟩ := nonempty_pushforwardDModule_id_iso (X := ρ.latticeAmbient (a + N) k)
  have hF : convolution ρ a (a + N) = twistedProduct ρ a (a + N) ⋙
      (Functor.whiskeringRight _ _ _).obj (singleFunctor _ 0 ⋙ directImage p) := rfl
  rw [hF]
  simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj]
  exact ⟨(directImage p).mapIso ((singleFunctor _ 0).mapIso t) ≪≫ d ≪≫
    eqToIso (congrArg (fun f => (singleFunctor _ 0).obj ((pushforwardDModule f).obj A)) hp) ≪≫
    (singleFunctor _ 0).mapIso (o.app A)⟩

end LanglandsSatake

end
