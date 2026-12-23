import Canon.InfinityCat.EquivalentFunctors
import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.InfinityCat.ColimitFamilyUnique
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullyFaithfulLeftAdjointHom

/-!
# Functors into a localisation

A functor into a quasicategory `D` is determined by its composite with a fully faithful right
adjoint `R : D ⟶ C`, and also by its composite with a family of endofunctors of `D` of which every
object is the colimit, naturally.  With `D` the sheaves on local systems these are the two forms in
which spectral localisation gives uniqueness of the coarse functor.

## Main results

* `LanglandsSpectral.areEquivalentFunctors_of_comp_rightAdjoint`
* `LanglandsSpectral.areEquivalentFunctors_of_comp_colimitFamily`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat
open SSet.Truncated (HomotopyCategory)
open CobordismGeneral.Localisation (natEquiv_of_areNaturallyEquivalent
  areNaturallyEquivalent_of_natEquiv)

noncomputable section

namespace LanglandsSpectral

/-- The underlying simplicial set of a quasicategory is a quasicategory. -/
local instance quasicategoryUniqueness (C : SSet.QCat.{u}) : Quasicategory C.obj := C.property

variable {P : SSet.{u}} [Quasicategory P]

/-- The counit of an adjunction with fully faithful right adjoint is invertible. -/
theorem isInvertibleTransformation_counit_of_isFullyFaithful {C D : SSet.QCat.{u}} {L : C ⟶ D}
    {R : D ⟶ C} (adj : InfinityCat.Adjunction L R) (hR : InfinityCat.IsFullyFaithful R.hom) :
    IsInvertibleTransformation adj.counit := by
  have : (HoCat.functor R).Full := ⟨fun {X Y} f => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence R.hom
        (isFullyFaithful_iff.1 hR x y)).2 f⟩
  have : (HoCat.functor R).Faithful := ⟨fun {X Y} => by
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective Y
    exact (MappingClass.bijective_map_of_isHomotopyEquivalence R.hom
      (isFullyFaithful_iff.1 hR x y)).1⟩
  exact adj.isInvertibleTransformation_counit_iff_fullyFaithful.2
    ⟨Functor.FullyFaithful.ofFullyFaithful _⟩

/-- Two functors into the target of a localisation are naturally equivalent as soon as their
composites with its fully faithful right adjoint are. -/
theorem areEquivalentFunctors_of_comp_rightAdjoint {C D : SSet.QCat.{u}} {L : C ⟶ D} {R : D ⟶ C}
    (adj : InfinityCat.Adjunction L R) (hR : InfinityCat.IsFullyFaithful R.hom) {c c' : P ⟶ D.obj}
    (h : AreEquivalentFunctors (c ≫ R.hom) (c' ≫ R.hom)) : AreEquivalentFunctors c c' := by
  have hε : AreNaturallyEquivalent (R.hom ≫ L.hom) (𝟙 D.obj) :=
    ⟨adj.counit, adj.ι₀_counit, adj.ι₁_counit,
      isInvertibleTransformation_counit_of_isFullyFaithful adj hR⟩
  have hc : ∀ f : P ⟶ D.obj, AreNaturallyEquivalent ((f ≫ R.hom) ≫ L.hom) f := fun f => by
    simpa only [Category.assoc, Category.comp_id] using hε.comp_left f
  exact natEquiv_of_areNaturallyEquivalent
    ((hc c).symm.trans (((areNaturallyEquivalent_of_natEquiv h).comp_right L.hom).trans (hc c')))

/-- Let every object `d` of `D` be the colimit of the `Ψ (s, d)`, naturally in `d`.  Two functors
into `D` are naturally equivalent as soon as the families `Ψ (s, c x)` and `Ψ (s, c' x)` are. -/
theorem areEquivalentFunctors_of_comp_colimitFamily {S D : SSet.{u}} [Quasicategory D]
    {Ψ : S ⊗ D ⟶ D} {b : (S ⊗ D) ⊗ Δ[1] ⟶ D} (b₀ : ι₀ ≫ b = Ψ) (b₁ : ι₁ ≫ b = snd S D)
    (hb : ∀ d : D _⦋0⦌, IsColimitCocone (lift (𝟙 S) (SSet.const d) ▷ Δ[1] ≫ b) d)
    {c c' : P ⟶ D} (h : AreNaturallyEquivalent (S ◁ c ≫ Ψ) (S ◁ c' ≫ Ψ)) :
    AreEquivalentFunctors c c' := by
  obtain ⟨W, W₀, W₁, hW⟩ := h
  have h₁ : ∀ f : P ⟶ D, ι₁ ≫ (S ◁ f) ▷ Δ[1] ≫ b = snd S P ≫ f := fun f => by
    rw [← Category.assoc, ι₁_comp, Category.assoc, b₁, whiskerLeft_snd]
  have h₀ : ∀ f : P ⟶ D, ι₀ ≫ (S ◁ f) ▷ Δ[1] ≫ b = S ◁ f ≫ Ψ := fun f => by
    rw [← Category.assoc, ι₀_comp, Category.assoc, b₀]
  have hcol : ∀ (f : P ⟶ D) (x : P _⦋0⦌),
      IsColimitCocone (lift (𝟙 S) (SSet.const x) ▷ Δ[1] ≫ (S ◁ f) ▷ Δ[1] ≫ b) (f.app _ x) := by
    intro f x
    have e : lift (𝟙 S) (SSet.const x) ≫ S ◁ f = lift (𝟙 S) (SSet.const (f.app _ x)) := by
      rw [lift_whiskerLeft, SSet.const_comp]
    rw [← Category.assoc, ← MonoidalCategory.comp_whiskerRight, e]
    exact hb _
  exact natEquiv_of_areNaturallyEquivalent (areNaturallyEquivalent_of_colimitFamilies (h₁ c)
    (hcol c) (h₁ c') (hcol c') W (W₀.trans (h₀ c).symm) (W₁.trans (h₀ c').symm) hW)

end LanglandsSpectral

end
