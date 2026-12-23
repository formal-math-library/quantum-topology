import Canon.Lemmas.InfinityCat.NerveLeftFibration
import Canon.Lemmas.LanglandsSpectral.HK.CollageOpfibration
import Canon.Lemmas.LanglandsSpectral.HK.HeckeOutputs
import Canon.Lemmas.LanglandsSpectral.HK.RootedGlobalChainPush

/-!
# Chains of all outputs are cofibred in groupoids over operations and algebras

The chains on the curve are cofibred in groupoids over operations with the module as output and
algebras.  When those on discs are over operations with a colour as output, and maps to them from
a chain on the curve exist over every map of operations and algebras and factor uniquely, the
chains of all outputs are, so their nerve is a left fibration.

## Main results

* `LanglandsSpectral.rootedGlobalChain_exists_lift`,
  `LanglandsSpectral.rootedGlobalChain_existsUnique_factor`
* `LanglandsSpectral.leftFibrations_heckeChain_toBase`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite ClassicalLanglands InfinityCat LanglandsStatement

namespace LanglandsSpectral

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- The image of a chain on the curve lies over the given map. -/
theorem rootedGlobalChain_exists_lift (A : RootedGlobalChain.{u, u + 1} L)
    {σ : ModuleOperation.{u + 1}} {R : CommAlgCat.{u} k}
    (f : (RootedGlobalChain.toBase L).obj A ⟶ (σ.toOperationObj, R)) :
    ∃ (A' : RootedGlobalChain.{u, u + 1} L) (m : A ⟶ A'),
      (RootedGlobalChain.toBase L).IsHomLift f m :=
  ⟨RootedGlobalChain.push A f.1 f.2, RootedGlobalChain.toPush A f.1 f.2,
    IsHomLift.of_fac' _ _ _ rfl rfl 
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- Every morphism of chains on the curve with roots is cocartesian over operations and algebras. -/
theorem rootedGlobalChain_existsUnique_factor {A B C : RootedGlobalChain.{u, u + 1} L}
    (φ : A ⟶ B) (g : A ⟶ C)
    (w : (RootedGlobalChain.toBase L).obj B ⟶ (RootedGlobalChain.toBase L).obj C)
    (h : (RootedGlobalChain.toBase L).map φ ≫ w = (RootedGlobalChain.toBase L).map g) :
    ∃! χ : B ⟶ C, (RootedGlobalChain.toBase L).map χ = w ∧ φ ≫ χ = g := by
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, huniq⟩ := RootedGlobalChain.existsUnique_factor φ g w.1 w.2
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact ⟨χ, ⟨Prod.ext h₁ h₂, h₃⟩, fun χ' h' =>
    huniq χ' ⟨congrArg Prod.fst h'.1, congrArg Prod.snd h'.1, h'.2⟩⟩

variable (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The chains of all outputs form a left fibration over operations and algebras**, given
images and unique factorisation for the chains on discs and for the restrictions to them. -/
theorem leftFibrations_heckeChain_toBase
    (hcl : ∀ (B : RootedColourChain.{u, u + 1} k H X) {τ : ColourOperation.{u + 1}}
      {R : CommAlgCat.{u} k} (f : (RootedColourChain.toBase k H X).obj B ⟶ (τ.whole, R)),
      ∃ (B' : RootedColourChain.{u, u + 1} k H X) (m : B ⟶ B'),
        (RootedColourChain.toBase k H X).IsHomLift f m)
    (hcf : ∀ {A B C : RootedColourChain.{u, u + 1} k H X} (φ : A ⟶ B) (g : A ⟶ C)
      (w : (RootedColourChain.toBase k H X).obj B ⟶ (RootedColourChain.toBase k H X).obj C),
      (RootedColourChain.toBase k H X).map φ ≫ w = (RootedColourChain.toBase k H X).map g →
        ∃! m : B ⟶ C, (RootedColourChain.toBase k H X).map m = w ∧ φ ≫ m = g)
    (hxl : ∀ (A : RootedGlobalChain.{u, u + 1} L) {τ : ColourOperation.{u + 1}}
      {R : CommAlgCat.{u} k} (f : (RootedGlobalChain.toBase L).obj A ⟶ (τ.whole, R)),
      ∃ (B : RootedColourChain.{u, u + 1} k H X) (x : RootedCrossChain χ A B)
        (e : (RootedColourChain.toBase k H X).obj B = (τ.whole, R)),
        ((x.chain.operation, x.chain.map) : (RootedGlobalChain.toBase L).obj A ⟶
          (RootedColourChain.toBase k H X).obj B) ≫ eqToHom e = f)
    (hxf : ∀ {A : RootedGlobalChain.{u, u + 1} L} {B C : RootedColourChain.{u, u + 1} k H X}
      (x : RootedCrossChain χ A B) (y : RootedCrossChain χ A C)
      (w : (RootedColourChain.toBase k H X).obj B ⟶ (RootedColourChain.toBase k H X).obj C),
      ((x.chain.operation, x.chain.map) : (RootedGlobalChain.toBase L).obj A ⟶
          (RootedColourChain.toBase k H X).obj B) ≫ w =
        (y.chain.operation, y.chain.map) →
      ∃! m : B ⟶ C, (RootedColourChain.toBase k H X).map m = w ∧ x.postcomp hχ m = y) :
    SSet.leftFibrations (nerveMap (HeckeChain.toBase χ hχ)) := by
  delta HeckeChain.toBase
  refine leftFibrations_nerveMap_of_existsUnique _ (fun c {d} f => ?_) fun {a b} φ c g w h => ?_
  · refine @Collage.exists_homLift _ _ _ _ _ _ _ _ _ _ ?_ ?_ (fun A d f => ?_)
      (fun b d f => ?_) c _ f
    · rintro A A' f (B | B) x <;> rfl
    · obtain ⟨ρ, R⟩ := d
      rcases exists_kept_operation ρ with ⟨σ, rfl⟩ | ⟨τ, rfl⟩ | ⟨s, rfl⟩
      · exact Or.inl (rootedGlobalChain_exists_lift A f)
      · obtain ⟨B, x, e, he⟩ := hxl A f
        exact Or.inr ⟨.inl B, x, e, he⟩
      · exact Or.inr ⟨.inr (s, R), f, rfl, Category.comp_id _⟩
    · obtain ⟨ρ, R⟩ := d
      rcases b with B | s₀ <;> rcases exists_kept_operation ρ with ⟨σ, rfl⟩ | ⟨τ, rfl⟩ | ⟨s, rfl⟩
      · exact ((isEmpty_colour_to_module B.operation σ).false f.1).elim
      · obtain ⟨B', m, hm⟩ := hcl B f
        exact ⟨.inl B', (CategoryTheory.Sum.inl_ _ _).map m, IsHomLift.of_fac' _ _ _ rfl
          (@IsHomLift.codomain_eq _ _ _ _ (RootedColourChain.toBase k H X) _ _ _ _ f m hm)
          (@IsHomLift.fac' _ _ _ _ (RootedColourChain.toBase k H X) _ _ _ _ f m hm)⟩
      · exact ((isEmpty_colour_to_scalar B.operation s).false f.1).elim
      · exact ((isEmpty_scalar_to_module s₀.1 σ).false f.1).elim
      · exact ((isEmpty_scalar_to_colour s₀.1 τ).false f.1).elim
      · exact ⟨.inr (s, R), (CategoryTheory.Sum.inr_ _ _).map (f : s₀ ⟶ (s, R)),
          IsHomLift.of_fac' _ _ _ rfl rfl 
            ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  · refine @Collage.existsUnique_factor _ _ _ _ _ _ _ _ _ _ ?_ ?_
      (fun {_ _ _} φ g w h => rootedGlobalChain_existsUnique_factor φ g w h)
      (fun {a b c} φ g w h => ?_) (fun b A => ?_) (fun {A b c} x y w h => ?_)
      (fun {A c} w => ?_) _ _ φ _ g w h
    · rintro A A' f (B | B) x <;> rfl
    · induction φ with
      | inl a b φ =>
        rcases c with C | C
        · cases g with
          | inl _ _ g =>
            obtain ⟨m, ⟨hm, hm'⟩, huniq⟩ := hcf φ g w h
            refine ⟨(CategoryTheory.Sum.inl_ _ _).map m,
              ⟨hm, ((CategoryTheory.Sum.inl_ _ _).map_comp φ m).symm.trans
                (congrArg (CategoryTheory.Sum.inl_ _ _).map hm')⟩, ?_⟩
            rintro χ' ⟨h₁, h₂⟩
            cases χ' with
            | inl _ _ m' =>
              refine congrArg (CategoryTheory.Sum.inl_ _ _).map (huniq m' ⟨h₁, ?_⟩)
              have e := ((CategoryTheory.Sum.inl_ _ (ScalarPoint k)).map_comp φ m').trans h₂
              injection e
        · exact nomatch g
      | inr a b φ =>
        rcases c with C | C
        · exact nomatch g
        · cases g with
          | inr _ _ g =>
            refine ⟨(CategoryTheory.Sum.inr_ _ _).map (w : b ⟶ C),
              ⟨rfl, ((CategoryTheory.Sum.inr_ _ _).map_comp φ (w : b ⟶ C)).symm.trans
                (congrArg (CategoryTheory.Sum.inr_ _ _).map h)⟩, ?_⟩
            rintro χ' ⟨rfl, -⟩
            cases χ' with
            | inr _ _ m' => rfl
    · rcases b with B | s
      · exact ⟨fun f => (isEmpty_colour_to_module B.operation A.chain.operation).false f.1⟩
      · exact ⟨fun f => (isEmpty_scalar_to_module s.1 A.chain.operation).false f.1⟩
    · rcases b with B | B <;> rcases c with C | C
      · obtain ⟨m, ⟨hm, hm'⟩, huniq⟩ := hxf x y w h
        refine ⟨(CategoryTheory.Sum.inl_ _ _).map m, ⟨hm, hm'⟩, ?_⟩
        rintro χ' ⟨h₁, h₂⟩
        cases χ' with
        | inl _ _ m' => exact congrArg (CategoryTheory.Sum.inl_ _ _).map (huniq m' ⟨h₁, h₂⟩)
      · exact ((isEmpty_colour_to_scalar B.operation C.1).false w.1).elim
      · exact ((isEmpty_scalar_to_colour B.1 C.operation).false w.1).elim
      · refine ⟨(CategoryTheory.Sum.inr_ _ _).map (w : B ⟶ C), ⟨rfl, h⟩, ?_⟩
        rintro χ' ⟨rfl, -⟩
        cases χ' with
        | inr _ _ m' => rfl
    · rcases c with C | C
      · obtain ⟨B, x, e, he⟩ := hxl A (τ := C.operation) (R := C.point.chain.algebra) w
        exact ⟨.inl B, x, e, he⟩
      · exact ⟨.inr C, w, rfl, Category.comp_id _⟩

end LanglandsSpectral
