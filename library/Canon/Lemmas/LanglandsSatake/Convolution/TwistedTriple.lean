import Canon.Lemmas.LanglandsSatake.Convolution.TripleImage
import Canon.Lemmas.LanglandsSatake.Convolution.TwistedDescent
import Canon.Lemmas.LanglandsStatement.Satake.ConvolutionDirectImage

/-!
# The threefold twisted product

For a module `A` on lattices and a module `T` on pairs of lattices the threefold twisted product
`A ⊠~ T` on triples of lattices descends from the product of the lift of `A` to the graphs with `T`.
For modules of the windows its direct image by the last lattice is the iterated convolution,
`m_! (A ⊠~ (B ⊠~ C)) ≅ A ⋆ (B ⋆ C)`, naturally in `A`, `B` and `C`.

## Main definitions

* `LanglandsSatake.twistedTriple`: the functor `(A, T) ↦ A ⊠~ T`.
* `LanglandsSatake.lastLatticeImage`: the direct image by the last lattice of a triple.

## Main results

* `LanglandsSatake.nonempty_lastLatticeImage_iso`: it is the iterated convolution.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry DerivedCategory ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement

namespace LanglandsSatake

section Functors

variable {J A B E D : Type*} [Category* J] [Category* A] [Category* B] [Category* E] [Category* D]

/-- A functor of two variables followed by one of its values, at functors in both variables. -/
private def prodUncurryWhiskerIso (F : J ⥤ A) (G : J ⥤ B) (T : A ⥤ B ⥤ E) (S : E ⥤ D) :
    Functor.prod' F G ⋙ Functor.uncurry.obj (T ⋙ (Functor.whiskeringRight _ _ _).obj S) ≅
      (Functor.prod' F G ⋙ Functor.uncurry.obj T) ⋙ S :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun f => by simp

/-- A functor of two variables at isomorphic functors in the second variable. -/
private def prodUncurryIso (F : J ⥤ A) {G G' : J ⥤ B} (e : G ≅ G') (T : A ⥤ B ⥤ E) :
    Functor.prod' F G ⋙ Functor.uncurry.obj T ≅ Functor.prod' F G' ⋙ Functor.uncurry.obj T :=
  NatIso.ofComponents (fun x => (T.obj (F.obj x)).mapIso (e.app x)) fun f => by
    simp [← Functor.map_comp]

/-- An isomorphism of the composites of two functors of two variables, the first variable going
through `R` and the second of the second functor being `G ⋙ p`. -/
private def prodUncurryConjugateIso {A' B' E' D' V : Type*} [Category* A'] [Category* B']
    [Category* E'] [Category* D'] [Category* V] {F : J ⥤ A} {G : J ⥤ B} {K : J ⥤ B'} {R : A ⥤ A'}
    {T : A' ⥤ B ⥤ E} {S : E ⥤ D} {m : D ⥤ V} {p : B ⥤ B'} {T' : A' ⥤ B' ⥤ E'} {S' : E' ⥤ D'}
    {q : D' ⥤ V} (i : K ≅ G ⋙ p)
    (e : ((Functor.prod' (F ⋙ R) G ⋙ Functor.uncurry.obj T) ⋙ S) ⋙ m ≅
      ((Functor.prod' (F ⋙ R) (G ⋙ p) ⋙ Functor.uncurry.obj T') ⋙ S') ⋙ q) :
    (Functor.prod' F G ⋙ Functor.uncurry.obj (R ⋙ T ⋙
        (Functor.whiskeringRight _ _ _).obj S)) ⋙ m ≅
      Functor.prod' F K ⋙ Functor.uncurry.obj ((R ⋙ T' ⋙
        (Functor.whiskeringRight _ _ _).obj S') ⋙ (Functor.whiskeringRight _ _ _).obj q) :=
  Functor.isoWhiskerRight (prodUncurryWhiskerIso F G (R ⋙ T) S) m ≪≫ e ≪≫
    (prodUncurryWhiskerIso F (G ⋙ p) (R ⋙ T') (S' ⋙ q)).symm ≪≫ prodUncurryIso F i.symm _

/-- Functors composed with the values of a functor of two variables. -/
private theorem comp_whiskeringRight_comp {D' D'' : Type*} [Category* D'] [Category* D'']
    (T : A ⥤ B ⥤ E) (s : E ⥤ D) (d : D ⥤ D') (h : D' ⥤ D'') :
    (T ⋙ (Functor.whiskeringRight _ _ _).obj (s ⋙ d)) ⋙ (Functor.whiskeringRight _ _ _).obj h =
      T ⋙ (Functor.whiskeringRight _ _ _).obj (s ⋙ d ⋙ h) :=
  rfl

end Functors

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_prod

section Definitions

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) (b c : ℕ)

/-- Descent along the map to triples of lattices: the cohomology of the direct image in the degree
`-d`, for `d` the dimension of the fibres. -/
def tripleDescent :
    SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ pairAmbient ρ b)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ pairAmbient ρ c)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ b c ⨯ pairAmbient ρ b)))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ pairAmbient ρ c)))
  imageCohomology (graphLatticeTriple ρ b c) (-(jetsDimension k H (2 * b) : ℤ))

/-- The **threefold twisted product** `A ⊠~ T` of a module `A` on lattices and a module `T` on pairs
of lattices. -/
def twistedTriple :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ pairAmbient ρ c)) :=
  graphLift ρ b c ⋙ externalProduct (graphAmbient ρ b c) (pairAmbient ρ b) ⋙
    (Functor.whiskeringRight _ _ _).obj (tripleDescent ρ b c)

/-- The direct image by the threefold convolution map, the last lattice of a triple. -/
def lastLatticeImage :
    SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ pairAmbient ρ c)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) :=
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ pairAmbient ρ c)))
  letI := HasDerivedCategory.standard
    (SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
  imageCohomology (prod.snd ≫ prod.snd) 0

/-- The convolution in degree zero by the cohomology of a direct image. -/
private theorem convolutionModule_eq :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    ρ.convolutionModule b c = twistedProduct ρ b c ⋙ (Functor.whiskeringRight _ _ _).obj
      (imageCohomology (prod.snd : pairAmbient ρ c ⟶ _) 0) :=
  letI : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  comp_whiskeringRight_comp (twistedProduct ρ b c) (singleFunctor _ 0)
    (directImage (prod.snd : pairAmbient ρ c ⟶ _)) (homologyFunctor _ 0)

/-- The twisted product by the cohomology of a direct image. -/
private theorem twistedProduct_eq :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    twistedProduct ρ b c = graphLift ρ b c ⋙
      externalProduct (graphAmbient ρ b c) (ρ.latticeAmbient b k) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (imageCohomology (graphPair ρ b c) (-(jetsDimension k H (2 * b) : ℤ))) :=
  rfl

/-- The threefold twisted product by the cohomology of a direct image. -/
private theorem twistedTriple_eq :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    twistedTriple ρ b c = graphLift ρ b c ⋙
      externalProduct (graphAmbient ρ b c) (pairAmbient ρ b) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (imageCohomology (graphLatticeTriple ρ b c) (-(jetsDimension k H (2 * b) : ℤ))) :=
  rfl

/-- The threefold convolution by the cohomology of a direct image. -/
private theorem lastLatticeImage_eq :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    lastLatticeImage ρ c = imageCohomology (prod.snd ≫ prod.snd) 0 :=
  rfl

end Definitions

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H) (P₀ : HopfAlgebra.BorelTorus k H X)
  (ρ : MatrixRealisation k H) {a b c : ℕ} {J : Type*} [Category* J]
  (L : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
  (hL : ∀ x, IsHolonomicDModule (L.obj x))

section General

variable [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  (F : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k)))
  (G : J ⥤ SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k)))

include hG P₀ hL in
/-- The iterated convolution for functors that are known by direct images. -/
private theorem nonempty_iso_of_images (hbc : b ≤ c)
    (hF : ∀ x, IsHolonomicDModule (((twistedProduct ρ a b).obj (F.obj x)).obj (G.obj x)))
    (hinv : ∀ x, IsInvariantAlong (pairJetAction ρ b) prod.fst
      (((twistedProduct ρ a b).obj (F.obj x)).obj (G.obj x)))
    (h₀ : ∀ x, HasModuleImage (prod.snd : pairAmbient ρ b ⟶ _)
      (((twistedProduct ρ a b).obj (F.obj x)).obj (G.obj x)))
    {T : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (pairAmbient ρ b)) ⥤
        SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ pairAmbient ρ c))}
    (hT : T = graphLift ρ b c ⋙ externalProduct (graphAmbient ρ b c) (pairAmbient ρ b) ⋙
      (Functor.whiskeringRight _ _ _).obj
        (imageCohomology (graphLatticeTriple ρ b c) (-(jetsDimension k H (2 * b) : ℤ))))
    {m : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k ⨯ pairAmbient ρ c)) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k))}
    (hm : m = imageCohomology (prod.snd ≫ prod.snd) 0)
    (hp : twistedProduct ρ b c = graphLift ρ b c ⋙
      externalProduct (graphAmbient ρ b c) (ρ.latticeAmbient b k) ⋙
        (Functor.whiskeringRight _ _ _).obj
          (imageCohomology (graphPair ρ b c) (-(jetsDimension k H (2 * b) : ℤ))))
    (hc : ∀ a b, ρ.convolutionModule a b = twistedProduct ρ a b ⋙
      (Functor.whiskeringRight _ _ _).obj (imageCohomology (prod.snd : pairAmbient ρ b ⟶ _) 0)) :
    Nonempty ((Functor.prod' L (Functor.prod' F G ⋙ Functor.uncurry.obj (twistedProduct ρ a b)) ⋙
        Functor.uncurry.obj T) ⋙ m ≅
      Functor.prod' L (Functor.prod' F G ⋙ Functor.uncurry.obj (ρ.convolutionModule a b)) ⋙
        Functor.uncurry.obj (ρ.convolutionModule b c)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hbc
  have P : HolonomicPreservation.{u + 1} k := holonomicPreservation
  obtain ⟨I⟩ := nonempty_holonomicInputs P
  obtain ⟨e⟩ := nonempty_image_graphLatticeTriple_iso ρ (b := b) (N := N) L
    (Functor.prod' F G ⋙ Functor.uncurry.obj (twistedProduct ρ a b)) hL hF h₀ hG P₀ I hinv
  rw [hc, hc, hp, hT, hm]
  exact ⟨prodUncurryConjugateIso (prodUncurryWhiskerIso _ _ _ _) e⟩

end General

variable (hab : a ≤ b) (hbc : b ≤ c) (GB : J ⥤ (windowModules ρ P₀ a b).FullSubcategory)
  (GC : J ⥤ (windowModules ρ P₀ 0 a).FullSubcategory)

include hG hab in
/-- The twisted product of modules of two windows is holonomic and equivariant for the jets, and its
direct image by the second lattice is a module. -/
private theorem twistedProduct_windows (x : J) :
    letI : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    let T := ((twistedProduct ρ a b).obj (GB.obj x).obj).obj (GC.obj x).obj
    IsHolonomicDModule T ∧ IsInvariantAlong (pairJetAction ρ b) prod.fst T ∧
      HasModuleImage (prod.snd : pairAmbient ρ b ⟶ _) T := by
  have : Algebra.Smooth k H := hG.1
  have hB := (GB.obj x).property.1
  have hC := (GC.obj x).property.1
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact (isHolonomicDModule_twistedProduct_and_isZeroOn ρ hB.1 hC.1).1
  · exact isInvariantAlong_pairJetAction_twistedProduct ρ hB.1 hC.1
      (smoothOfRelativeDimension_jets hG (2 * b)) hab hB.2.2
  · let : ∀ Y : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
      fun _ => HasDerivedCategory.standard _
    obtain ⟨R, ⟨e⟩⟩ := exists_convolution_iso_single_windows hG hab GB GC
    exact hasModuleImage_of_iso (e.app x)

include hG hab hbc hL in
/-- **The direct image of the threefold twisted product is the iterated convolution**,
`m_! (A ⊠~ (B ⊠~ C)) ≅ A ⋆ (B ⋆ C)`, naturally. -/
theorem nonempty_lastLatticeImage_iso :
    Nonempty ((Functor.prod' L (Functor.prod' (GB ⋙ (windowModules ρ P₀ a b).ι)
        (GC ⋙ (windowModules ρ P₀ 0 a).ι) ⋙ Functor.uncurry.obj (twistedProduct ρ a b)) ⋙
          Functor.uncurry.obj (twistedTriple ρ b c)) ⋙ lastLatticeImage ρ c ≅
      Functor.prod' L (Functor.prod' (GB ⋙ (windowModules ρ P₀ a b).ι)
        (GC ⋙ (windowModules ρ P₀ 0 a).ι) ⋙ Functor.uncurry.obj (ρ.convolutionModule a b)) ⋙
          Functor.uncurry.obj (ρ.convolutionModule b c)) := by
  let : ∀ Y : Over (Spec (CommRingCat.of k)),
      HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf Y)) :=
    fun _ => HasDerivedCategory.standard _
  have h := twistedProduct_windows hG P₀ ρ hab GB GC
  exact nonempty_iso_of_images hG P₀ ρ L hL (GB ⋙ (windowModules ρ P₀ a b).ι)
    (GC ⋙ (windowModules ρ P₀ 0 a).ι) hbc (fun x => (h x).1) (fun x => (h x).2.1)
    (fun x => (h x).2.2) (twistedTriple_eq ρ b c) (lastLatticeImage_eq ρ c)
    (twistedProduct_eq ρ b c) (convolutionModule_eq ρ)

end LanglandsSatake
