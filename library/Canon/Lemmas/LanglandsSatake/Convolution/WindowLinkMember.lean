import Canon.Lemmas.ClassicalLanglands.SixOperations.InverseImageIdentity
import Canon.Lemmas.LanglandsSatake.Convolution.ExternalPullbackNatural
import Canon.Lemmas.LanglandsSatake.Convolution.ProductParts
import Canon.Lemmas.LanglandsSatake.Convolution.RepresentingClasses
import Canon.Lemmas.LanglandsSatake.Convolution.SatakeWindows
import Canon.Lemmas.LanglandsSatake.Convolution.UniversalComparison
import Canon.Lemmas.LanglandsSatake.Convolution.WindowConvolution

/-!
# The members of the product are the convolutions

In a window `(0, b, c)` let `T x` be modules of the window `(0, c)` with a natural family of classes
`μ^* L (T x) ⟶ L (A x) ⊠ L (B x)` which is universal among the modules of the window.  When the
twisted exterior products have pair charts and their convolutions are modules of the Satake
category, `T x` is naturally the cohomology in degree zero of `A x ⋆ B x`.

## Main results

* `LanglandsSatake.nonempty_liftTimes_levelZero_iso`
* `LanglandsSatake.vanishesOffLevel_self`: a module of the Satake category has its own level.
* `LanglandsSatake.exists_natural_universal_homology_convolution`
-/

universe w u v' u'

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison DerivedCategory

open LanglandsStatement (MatrixRealisation)

noncomputable section

namespace LanglandsSatake

attribute [local instance] smooth_ambientPair smooth_graph_prod_lattice smooth_graph_prod_graph
  MatrixRealisation.smooth_latticeAmbient SheafOfModules.hasExt

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (ρ : MatrixRealisation k H) {b c : ℕ} {C : Type u'} [Category.{v'} C]
  (FA : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
  (FB : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))

/-- A natural universal family along a functor that is bijective on the maps from some objects. -/
private theorem exists_universal_comp {A B D : Type*} [Category* A] [Abelian A] [HasExt.{w} A]
    [Category* B] [Category* D] {F : B ⥤ A} {N : C ⥤ A} (V : C ⥤ D) (G : D ⥤ B)
    {K : ∀ x W, Set (∀ n, Abelian.Ext (F.obj W) (N.obj x) n)}
    {P : (∀ x n, Abelian.Ext (F.obj ((V ⋙ G).obj x)) (N.obj x) n) → Prop}
    (h : ∃ ψ : ∀ x n, Abelian.Ext (F.obj ((V ⋙ G).obj x)) (N.obj x) n, P ψ ∧
      (∀ x W, Set.BijOn (fun g : W ⟶ (V ⋙ G).obj x => gradedPre (F.map g) (ψ x)) Set.univ (K x W)) ∧
      ∀ {x y : C} (g : x ⟶ y),
        gradedPre (F.map ((V ⋙ G).map g)) (ψ y) = gradedPost (ψ x) (N.map g))
    (S : ObjectProperty D)
    (hG : ∀ x W, S W → Function.Bijective fun g : W ⟶ V.obj x => G.map g) :
    ∃ ψ : ∀ x n, Abelian.Ext (F.obj (G.obj (V.obj x))) (N.obj x) n,
      (∀ x W, S W → Set.BijOn (fun g : W ⟶ V.obj x => gradedPre (F.map (G.map g)) (ψ x)) Set.univ
        (K x (G.obj W))) ∧
      ∀ {x y : C} (g : x ⟶ y),
        gradedPre (F.map (G.map (V.map g))) (ψ y) = gradedPost (ψ x) (N.map g) := by
  obtain ⟨ψ, -, hbij, hnat⟩ := h
  exact ⟨ψ, fun x W hW => bijOn_gradedPre_of_bijective_map (hbij x _) (hG x W hW), hnat⟩

/-- If `V ⋙ G` is the lowest direct image along `f` of a functor `N`, there is a natural family
of classes from `f^* G (V j)` to `N j` that is universal among the objects from which `G` is
bijective on the maps. -/
theorem exists_natural_universal_map {D : Type*} [Category D] {Y Z : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] [Smooth Z.hom] [CompactSpace Y.left] (f : Y ⟶ Z) [Smooth f.left]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Z))]
    (δ : ℕ) (N : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y)) (V : C ⥤ D)
    (G : D ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z))
    (hb : ∀ x, ((directImage f).obj ((singleFunctor _ 0).obj (N.obj x))).IsGE (-(δ : ℤ)) ∧
      ∃ m : ℤ, ((directImage f).obj ((singleFunctor _ 0).obj (N.obj x))).IsLE m)
    (e : V ⋙ G ≅ N ⋙ singleFunctor _ 0 ⋙ directImage f ⋙ homologyFunctor _ (-(δ : ℤ)))
    (S : ObjectProperty D)
    (hG : ∀ x W, S W → Function.Bijective fun g : W ⟶ V.obj x => G.map g) :
    ∃ ψ : ∀ x n, Abelian.Ext ((modulePullback f).obj (G.obj (V.obj x))) (N.obj x) n,
      (∀ x W, S W → Set.BijOn
        (fun g : W ⟶ V.obj x => gradedPre ((modulePullback f).map (G.map g)) (ψ x)) Set.univ
        (codimensionClasses f δ (G.obj W) (N.obj x) : Set _)) ∧
      ∀ {x y : C} (g : x ⟶ y),
        gradedPre ((modulePullback f).map (G.map (V.map g))) (ψ y) =
          gradedPost (ψ x) (N.map g) :=
  exists_universal_comp V G (exists_natural_universal_codimensionClasses f δ N (V ⋙ G)
    (fun x => (hb x).1) (fun x => (hb x).2) e) S hG

/-- The exterior products of the lifts of the modules of two consecutive windows from level zero. -/
abbrev liftLiftTimes :
    C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)) :=
  Functor.prod' (FA ⋙ graphLift ρ b c) (FB ⋙ graphLift ρ 0 b) ⋙
    Functor.uncurry.obj (externalProduct (graphAmbient ρ b c) (graphAmbient ρ 0 b))

/-- An isomorphism of functors on a full subcategory, along a functor into it. -/
private theorem nonempty_comp_iso_of_ι {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {p : ObjectProperty A} {G G' : A ⥤ B} (e : p.ι ⋙ G ≅ p.ι ⋙ G') {F : E ⥤ A}
    (hF : ∀ x, p (F.obj x)) : Nonempty (F ⋙ G ≅ F ⋙ G') :=
  ⟨Functor.isoWhiskerLeft (p.lift F hF) e⟩

omit [CharZero k] in
/-- On modules that vanish off the closure of the points of the loops of the level the lift of
level zero is, along any functor, the inverse image by the lattice of a graph. -/
theorem nonempty_comp_graphLift_zero_iso {n : ℕ}
    (F : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k)))
    (hF : ∀ x, IsZeroOn (F.obj x) ⟨(closure (ρ.loopClosedPoint n '' {g | ρ.IsBounded n g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    Nonempty (F ⋙ graphLift ρ 0 n ≅ F ⋙ modulePullback (graphLattice ρ 0 n)) := by
  obtain ⟨e⟩ := nonempty_graphLift_zero_iso ρ n (fun M => IsZeroOn M
    ⟨(closure (ρ.loopClosedPoint n '' {g | ρ.IsBounded n g}))ᶜ, isClosed_closure.isOpen_compl⟩)
    fun _ h => h
  exact nonempty_comp_iso_of_ι e hF

/-- A square of functors of two variables, along a pair of functors. -/
theorem nonempty_prod'_comp_iso {E D D' : Type*} {A₁ A₂ B₁ B₂ : Type u'} [Category E]
    [Category.{v'} A₁] [Category.{v'} A₂] [Category.{v'} B₁] [Category.{v'} B₂] [Category D]
    [Category D'] {T : A₁ × A₂ ⥤ D} {Q : D ⥤ D'} {Q₁ : A₁ ⥤ B₁} {Q₂ : A₂ ⥤ B₂}
    {T' : B₁ × B₂ ⥤ D'} (t : T ⋙ Q ≅ Q₁.prod Q₂ ⋙ T') {F₁ : E ⥤ A₁} {F₂ : E ⥤ A₂}
    {G₁ : E ⥤ B₁} {G₂ : E ⥤ B₂} (a : F₁ ⋙ Q₁ ≅ G₁) (e : F₂ ⋙ Q₂ ≅ G₂) :
    Nonempty ((Functor.prod' F₁ F₂ ⋙ T) ⋙ Q ≅ Functor.prod' G₁ G₂ ⋙ T') := by
  let p : Functor.prod' F₁ F₂ ⋙ Q₁.prod Q₂ ≅ Functor.prod' G₁ G₂ :=
    NatIso.ofComponents (fun x => Iso.prod (a.app x) (e.app x))
      fun f => Prod.ext (a.hom.naturality f) (e.hom.naturality f)
  exact ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ t ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight p _⟩

omit [IsAlgClosed k] [CharZero k] in
/-- Equal bifunctors into the modules on equal spaces have equal functors of pairs. -/
theorem uncurry_obj_heq {X Y W W' : Over (Spec (CommRingCat.of k))} (hW : W = W')
    (T : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W))
    (T' : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W')) (hT : T ≍ T')
    (F : (SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W')) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf X) ×
        SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W'))
    (hF : Functor.uncurry (C := SheafOfModules.{u} (differentialOperatorSheaf X))
      (D := SheafOfModules.{u} (differentialOperatorSheaf Y))
      (E := SheafOfModules.{u} (differentialOperatorSheaf W)) ≍ F) :
    Functor.uncurry.obj T ≍ F.obj T' := by
  subst hW
  cases hT
  cases hF
  rfl

omit [IsAlgClosed k] [CharZero k] in
/-- The inverse image along the identity and a map, on pairs of functors followed by functors of
two variables equal to the uncurried bifunctors. -/
theorem nonempty_prod'_pullback_iso_of_square {E : Type*} [Category E]
    {Z Y Y' W W' : Over (Spec (CommRingCat.of k))} (g : Y' ⟶ Y) (hW : (Z ⨯ Y) = W)
    (hW' : (Z ⨯ Y') = W')
    (T : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (Z ⨯ Y)))
    (T' : SheafOfModules.{u} (differentialOperatorSheaf Z) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Y') ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (Z ⨯ Y')))
    (U : SheafOfModules.{u} (differentialOperatorSheaf Z) ×
      SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W))
    (U' : SheafOfModules.{u} (differentialOperatorSheaf Z) ×
      SheafOfModules.{u} (differentialOperatorSheaf Y') ⥤
      SheafOfModules.{u} (differentialOperatorSheaf W'))
    (f : W' ⟶ W) (hf : prod.map (𝟙 Z) g ≍ f)
    (t : Nonempty (Functor.uncurry.obj T ⋙
        (transferBimodule (prod.map (𝟙 Z) g)).sheafTensorOnSheaves ≅
      (transferBimodule (𝟙 Z)).sheafTensorOnSheaves.prod
        (transferBimodule g).sheafTensorOnSheaves ⋙ Functor.uncurry.obj T'))
    (hU : Functor.uncurry.obj T ≍ U) (hU' : Functor.uncurry.obj T' ≍ U')
    (F₁ : E ⥤ SheafOfModules.{u} (differentialOperatorSheaf Z))
    (F₂ : E ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y))
    {G₂ : E ⥤ SheafOfModules.{u} (differentialOperatorSheaf Y')}
    (e : F₂ ⋙ modulePullback g ≅ G₂) :
    Nonempty ((Functor.prod' F₁ F₂ ⋙ U) ⋙ modulePullback f ≅ Functor.prod' F₁ G₂ ⋙ U') := by
  subst hW hW'
  cases hU
  cases hU'
  cases hf
  obtain ⟨t⟩ := t
  exact nonempty_prod'_comp_iso t
    (Functor.isoWhiskerLeft F₁ (sheafTensorTransferIdIso Z) ≪≫ Functor.rightUnitor _) e

/-- **The lifts times the second modules, on the graphs of level zero.** -/
theorem nonempty_liftTimes_levelZero_iso
    (hB : ∀ x, IsZeroOn (FB.obj x) ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
      isClosed_closure.isOpen_compl⟩) :
    Nonempty (liftTimes ρ b c FA FB ⋙ modulePullback (levelZeroPairs ρ b c).hom ≅
      liftLiftTimes ρ FA FB) := by
  have := smooth_graphAmbient ρ b c
  have := smooth_graphAmbient ρ 0 b
  obtain ⟨e⟩ := nonempty_comp_graphLift_zero_iso ρ FB hB
  refine nonempty_prod'_pullback_iso_of_square (graphLattice ρ 0 b) rfl rfl
    (externalProduct (graphAmbient ρ b c) (ρ.latticeAmbient b k))
    (externalProduct (graphAmbient ρ b c) (graphAmbient ρ 0 b)) _ _ _ HEq.rfl
    (nonempty_externalProduct_prodMap_iso (𝟙 (graphAmbient ρ b c)) (graphLattice ρ 0 b)) ?_ ?_
    (FA ⋙ graphLift ρ b c) FB e.symm
  · exact uncurry_obj_heq rfl _ _ HEq.rfl _ HEq.rfl
  · exact uncurry_obj_heq rfl _ _ HEq.rfl _ HEq.rfl

omit [IsAlgClosed k] in
/-- The bounds of a direct image, with its spaces and map spelled as any equal ones. -/
theorem bounds_push_of_heq {X X' Y Y' : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth X'.hom] [Smooth Y.hom] [Smooth Y'.hom]
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {f : Y ⟶ X} {f' : Y' ⟶ X'} (hX : X = X') (hY : Y = Y') (hf : f ≍ f')
    {M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {M' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hM : M ≍ M') {n : ℤ}
    (h : ((directImage f).obj ((singleFunctor _ 0).obj M)).IsGE n ∧
      ∃ m : ℤ, ((directImage f).obj ((singleFunctor _ 0).obj M)).IsLE m) :
    ((directImage f').obj ((singleFunctor _ 0).obj M')).IsGE n ∧
      ∃ m : ℤ, ((directImage f').obj ((singleFunctor _ 0).obj M')).IsLE m := by
  subst hX hY
  cases hf
  cases hM
  exact h

/-- The bounds of a direct image, across a square with two isomorphisms. -/
private theorem bounds_push_of_square
    [∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
    {S S' T T' : SmoothVariety k} (e : S' ⟶ S) [IsIso e] (q : T' ⟶ T) [IsIso q] (f : S ⟶ T)
    (g : S' ⟶ T') (h : g ≫ q = e ≫ f)
    {Φ : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S.obj)}
    (hΦ : ∀ x, IsHolonomicDModule (Φ.obj x))
    {L : C ⥤ SheafOfModules.{u} (differentialOperatorSheaf S'.obj)}
    (hl : Nonempty (Φ ⋙ modulePullback e.hom ≅ L)) {d : ℤ} {x : C} {_ : Smooth S.obj.hom}
    {_ : Smooth T.obj.hom}
    (hd : ((directImage f.hom).obj ((singleFunctor _ 0).obj (Φ.obj x))).IsGE d) :
    ((directImage g.hom).obj ((singleFunctor _ 0).obj (L.obj x))).IsGE d ∧
      ∃ m : ℤ, ((directImage g.hom).obj ((singleFunctor _ 0).obj (L.obj x))).IsLE m := by
  have hP : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨l⟩ := hl
  have : IsIso (toSchemeHom e) := isIso_toSchemeHom _
  obtain ⟨v⟩ := nonempty_single_shriekPullback_iso e Φ
  have := S.property.1
  have := S'.property.2.2
  have hL : holonomicComplexes S'.obj ((singleFunctor _ 0).obj (L.obj x)) :=
    (holonomicComplexes S'.obj).prop_of_iso ((v.app x).symm ≪≫ (singleFunctor _ 0).mapIso (l.app x))
      (hP.pull e _ (holonomicComplexes_single _ (hΦ x)))
  obtain ⟨⟨-, m, hm⟩, -⟩ := hP.push g _ hL
  refine ⟨(DerivedCategory.isGE_iff _ _).2 fun i hi => ?_, m, hm⟩
  obtain ⟨s⟩ := nonempty_lowest_push_square_iso (P := hP) Φ hΦ e q f g h i
  refine IsZero.of_iso ((modulePullback q.hom).map_isZero
    (isZero_of_isGE ((directImage f.hom).obj ((singleFunctor _ 0).obj (Φ.obj x))) d i hi)) ?_
  exact ((singleFunctor _ 0 ⋙ directImage g.hom ⋙ homologyFunctor _ i).mapIso (l.app x)).symm ≪≫
    s.app x

/-- A module of the Satake category of level `n` vanishes off the Schubert varieties of level
`n`. -/
theorem vanishesOffLevel_self {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.BorelTorus k H X) {n : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient n k))}
    (hM : ρ.IsSatakeModule P n M) : VanishesOffLevel ρ P n n M := by
  classical
  obtain ⟨-, ⟨S, hS⟩, -⟩ := hM
  refine ⟨S.filter fun l => ρ.IsBounded n (P.loopPoint l), fun l hl => (Finset.mem_filter.1 hl).2,
    fun O hO => hS O ?_⟩
  simp only [Set.disjoint_iUnion_right] at hO ⊢
  intro l hl
  by_cases h : ρ.IsBounded n (P.loopPoint l)
  · exact hO l (Finset.mem_filter.2 ⟨hl, h⟩)
  · rw [MatrixRealisation.schubertVariety,
      Set.not_nonempty_iff_eq_empty.1 fun h' => h ((ρ.schubertPoints_nonempty_iff P).1 h'),
      closure_empty]
    exact disjoint_bot_right

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X)
  {J : SmoothVariety k}
  [SmoothOfRelativeDimension (jetsDimension k H (2 * b)) J.obj.hom]
  (hΦ : ∀ x, IsHolonomicDModule ((liftTimes ρ b c FA FB).obj x))
  (hc : letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ∀ x, HasPairCharts ρ P (pairVarietyHom ρ b c : graphPairs ρ b c ⟶ ambientPair ρ c c)
      J (jetsDimension k H (2 * b)) b ((liftTimes ρ b c FA FB).obj x))
  (hB : ∀ x, IsZeroOn (FB.obj x) ⟨(closure (ρ.loopClosedPoint b '' {g | ρ.IsBounded b g}))ᶜ,
    isClosed_closure.isOpen_compl⟩)

include hG hΦ hc hB in
/-- The direct images of the exterior products of the lifts along the composition of graphs are
bounded, in degrees at least `-d(b)`. -/
theorem bounds_push_liftLiftTimes (x : C) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ((directImage (graphComp ρ 0 b c)).obj
        ((singleFunctor _ 0).obj ((liftLiftTimes ρ FA FB).obj x))).IsGE
        (-(jetsDimension k H (2 * b) : ℤ)) ∧
      ∃ m : ℤ, ((directImage (graphComp ρ 0 b c)).obj
        ((singleFunctor _ 0).obj ((liftLiftTimes ρ FA FB).obj x))).IsLE m := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphAmbient ρ 0 c
  have := isIso_levelZeroHom ρ c
  have := isIso_levelZeroPairs ρ b c
  exact bounds_push_of_heq
    (X := (⟨graphAmbient ρ 0 c, smoothSeparated_graphAmbient ρ 0 c⟩ : SmoothVariety k).obj)
    (X' := graphAmbient ρ 0 c) (Y := (compositionPairs ρ 0 b c).obj)
    (Y' := graphAmbient ρ b c ⨯ graphAmbient ρ 0 b) (f := (compositionHom ρ 0 b c).hom)
    (f' := graphComp ρ 0 b c) rfl rfl HEq.rfl (M := (liftLiftTimes ρ FA FB).obj x)
    (M' := (liftLiftTimes ρ FA FB).obj x) HEq.rfl
    (bounds_push_of_square (levelZeroPairs ρ b c) (levelZeroHom ρ c)
      (CategoryStruct.comp (Y := ambientPair ρ c c) (pairVarietyHom ρ b c) (pairSnd ρ c c))
      (compositionHom ρ 0 b c) (compositionHom_levelZero ρ b c) hΦ
      (nonempty_liftTimes_levelZero_iso ρ FA FB hB)
      (isGE_push_pairSnd_comp ρ P hG (P := holonomicPreservation) (liftTimes ρ b c FA FB) hΦ hc x))

include hG hΦ hc hB in
/-- The lift of `H^0 (A x ⋆ B x)` is the lowest direct image of `L (A x) ⊠ L (B x)`. -/
theorem nonempty_graphLift_homology_convolution_iso
    (hQ : letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
      ∀ x, ρ.IsSatakeModule P c
        ((Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙
          homologyFunctor _ 0).obj x)) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty ((Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙
        homologyFunctor _ 0) ⋙ graphLift ρ 0 c ≅
      liftLiftTimes ρ FA FB ⋙ singleFunctor _ 0 ⋙ directImage (graphComp ρ 0 b c) ⋙
        homologyFunctor _ (-(jetsDimension k H (2 * b) : ℤ))) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  obtain ⟨q⟩ := nonempty_homology_convolution_iso_composition ρ b c FA FB hG P hΦ hc
  obtain ⟨l⟩ := nonempty_liftTimes_levelZero_iso ρ FA FB hB
  obtain ⟨r⟩ := nonempty_comp_graphLift_zero_iso ρ
    (Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙ homologyFunctor _ 0)
    fun x => (vanishesOffLevel_self ρ P (hQ x)).isZeroOn_compl
  exact ⟨r ≪≫ q ≪≫ Functor.isoWhiskerRight l _⟩

include hG hΦ hc hB in
/-- **The convolutions represent the classes by codimension.** There is a natural family of
classes `μ^* L H^0 (A x ⋆ B x) ⟶ L (A x) ⊠ L (B x)` that is universal among the modules of the
Satake category of level `c`. -/
theorem exists_natural_universal_homology_convolution
    (hQ : letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
      ∀ x, ρ.IsSatakeModule P c
        ((Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙
          homologyFunctor _ 0).obj x)) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    let Q := Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙ homologyFunctor _ 0
    ∃ ψ : ∀ x n, Abelian.Ext
        ((modulePullback (graphComp ρ 0 b c)).obj ((graphLift ρ 0 c).obj (Q.obj x)))
        ((liftLiftTimes ρ FA FB).obj x) n,
      (∀ x Y, ρ.IsSatakeModule P c Y → Set.BijOn
        (fun f : Y ⟶ Q.obj x => gradedPre
          ((modulePullback (graphComp ρ 0 b c)).map ((graphLift ρ 0 c).map f)) (ψ x))
        Set.univ (codimensionClasses (graphComp ρ 0 b c) (jetsDimension k H (2 * b))
          ((graphLift ρ 0 c).obj Y) ((liftLiftTimes ρ FA FB).obj x) : Set _)) ∧
      ∀ {x y : C} (g : x ⟶ y), gradedPre
        ((modulePullback (graphComp ρ 0 b c)).map ((graphLift ρ 0 c).map (Q.map g))) (ψ y) =
        gradedPost (ψ x) ((liftLiftTimes ρ FA FB).map g) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have := smooth_graphAmbient ρ 0 c
  have := smooth_graphAmbient ρ b c
  have := smooth_graphAmbient ρ 0 b
  have := smooth_graphComp ρ 0 b c
  have := quasiCompact_graphAmbient ρ b c
  have := quasiCompact_graphAmbient ρ 0 b
  have := compactSpace_prod (graphAmbient ρ b c) (graphAmbient ρ 0 b)
  obtain ⟨e⟩ := nonempty_graphLift_homology_convolution_iso ρ FA FB hG P hΦ hc hB hQ
  exact exists_natural_universal_map (graphComp ρ 0 b c) _ (liftLiftTimes ρ FA FB) _
    (graphLift ρ 0 c) (bounds_push_liftLiftTimes ρ FA FB hG P hΦ hc hB) e (ρ.IsSatakeModule P c)
    fun x Y hY => bijective_graphLift_zero_map ρ c (vanishesOffLevel_self ρ P hY).isZeroOn_compl
      (vanishesOffLevel_self ρ P (hQ x)).isZeroOn_compl

include hG hΦ hc hB in
/-- **The members of a universal product are the convolutions.** -/
theorem nonempty_member_iso_homology_convolution
    (hQ : letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
      ∀ x, ρ.IsSatakeModule P c
        ((Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙
          homologyFunctor _ 0).obj x))
    (T : C ⥤ (windowModules ρ P 0 c).FullSubcategory)
    (ψ : ∀ x n, Abelian.Ext
      ((modulePullback (graphComp ρ 0 b c)).obj ((moduleWindowLift ρ P 0 c).obj (T.obj x)))
      ((liftLiftTimes ρ FA FB).obj x) n)
    (huniv : ∀ x Z, Set.BijOn
      (fun f : Z ⟶ T.obj x => gradedPre
        ((modulePullback (graphComp ρ 0 b c)).map ((moduleWindowLift ρ P 0 c).map f)) (ψ x))
      Set.univ (codimensionClasses (graphComp ρ 0 b c) (jetsDimension k H (2 * b))
        ((moduleWindowLift ρ P 0 c).obj Z) ((liftLiftTimes ρ FA FB).obj x) : Set _))
    (hnat : ∀ {x y : C} (g : x ⟶ y), gradedPre
        ((modulePullback (graphComp ρ 0 b c)).map ((moduleWindowLift ρ P 0 c).map (T.map g)))
        (ψ y) = gradedPost (ψ x) ((liftLiftTimes ρ FA FB).map g)) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    Nonempty (T ⋙ (windowModules ρ P 0 c).ι ≅
      Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙ homologyFunctor _ 0) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  let Q := Functor.prod' FA FB ⋙ Functor.uncurry.obj (convolution ρ b c) ⋙ homologyFunctor _ 0
  have hQw : ∀ x, windowModules ρ P 0 c (Q.obj x) := fun x =>
    (windowModules_iff (Nat.zero_le c)).2 ⟨hQ x, vanishesOffLevel_self ρ P (hQ x)⟩
  obtain ⟨ψ', hbij, hnat'⟩ :=
    exists_natural_universal_homology_convolution ρ FA FB hG P hΦ hc hB hQ
  let T' := (windowModules ρ P 0 c).lift Q hQw
  let F := moduleWindowLift ρ P 0 c ⋙ modulePullback (graphComp ρ 0 b c)
  let K : ∀ (x : C) (Z : (windowModules ρ P 0 c).FullSubcategory),
      Set (∀ n, Abelian.Ext (F.obj Z) ((liftLiftTimes ρ FA FB).obj x) n) := fun x Z =>
    SetLike.coe (codimensionClasses (graphComp ρ 0 b c) (jetsDimension k H (2 * b))
      ((moduleWindowLift ρ P 0 c).obj Z) ((liftLiftTimes ρ FA FB).obj x))
  have huniv' : ∀ x Z, Set.BijOn (fun f : Z ⟶ T'.obj x => gradedPre (F.map f) (ψ' x))
      Set.univ (K x Z) := fun x Z =>
    bijOn_gradedPre_of_bijective_map (G := (windowModules ρ P 0 c).ι)
      (F' := graphLift ρ 0 c ⋙ modulePullback (graphComp ρ 0 b c)) (hbij x Z.obj Z.property.1)
      ((windowModules ρ P 0 c).fullyFaithfulι.map_bijective Z (T'.obj x))
  obtain ⟨e⟩ := nonempty_iso_of_universal_families (F := F) K (T := T) (T' := T') ψ ψ' huniv huniv'
    hnat hnat'
  exact ⟨Functor.isoWhiskerRight e _⟩

end LanglandsSatake

end
