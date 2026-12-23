import Canon.Lemmas.CobordismProgram.SpectrumMaps.FamilySpectrum
import Mathlib.CategoryTheory.Action.Basic

/-!
# Spectra of families with an action

A group `G` acts on the space of coherent maps between two spectra of simplicial sets with an
action of `G` by conjugation. For a simplicial set `K` with an action of `G` the equivariant maps
from `K` to this space are the equivariant strict maps into the spectrum of families.

## Main definitions

* `CobordismProgram.conjugate E F g`: conjugation by an element of the group.
* `CobordismProgram.familyAction K F`: the spectrum of families, with its action.
* `CobordismProgram.familyAction.homEquiv`: the equivariant strict maps into it.
-/

open CategoryTheory

noncomputable section

namespace CobordismProgram

open coherentMapsSpace

variable {G : Type} [Group G] (E F : Action SSet.Spectrum.{0} G)

/-- Conjugation by a group element `g`: a coherent map `f` goes to `g ∘ f ∘ g⁻¹`. -/
def conjugate (g : G) : coherentMapsSpace E.V F.V ⟶ coherentMapsSpace E.V F.V :=
  restriction (E.ρ g⁻¹) F.V ≫ coherentMapsSpace.map E.V (F.ρ g)

/-- Restriction and composition along composites. -/
theorem restriction_map_comp {A A' A'' B B' B'' : SSet.Spectrum.{0}} (a : A' ⟶ A) (a' : A'' ⟶ A')
    (b : B ⟶ B') (b' : B' ⟶ B'') :
    restriction (a' ≫ a) B ≫ coherentMapsSpace.map A'' (b ≫ b') =
      (restriction a B ≫ coherentMapsSpace.map A' b) ≫
        restriction a' B' ≫ coherentMapsSpace.map A'' b' := by
  have h : coherentMapsSpace.map A'' (b ≫ b') =
      coherentMapsSpace.map A'' b ≫ coherentMapsSpace.map A'' b' :=
    (coherentMapsFunctor A'').map_comp b b'
  rw [h, restriction_comp, Category.assoc, Category.assoc, ← Category.assoc (restriction a' B),
    restriction_map, Category.assoc]

theorem restriction_map_id (A B : SSet.Spectrum.{0}) :
    restriction (𝟙 A) B ≫ coherentMapsSpace.map A (𝟙 B) = 𝟙 _ := by
  rw [restriction_id, Category.id_comp]
  exact (coherentMapsFunctor A).map_id B

theorem conjugate_one : conjugate E F 1 = 𝟙 _ := by
  refine Eq.trans ?_ (restriction_map_id E.V F.V)
  rw [conjugate, inv_one]
  exact congrArg₂ (fun a b => restriction a F.V ≫ coherentMapsSpace.map E.V b) E.ρ.map_one
    F.ρ.map_one

theorem conjugate_mul (g h : G) :
    conjugate E F (g * h) = conjugate E F h ≫ conjugate E F g := by
  refine Eq.trans ?_ (restriction_map_comp (E.ρ h⁻¹) (E.ρ g⁻¹) (F.ρ h) (F.ρ g))
  rw [conjugate, mul_inv_rev]
  exact congrArg₂ (fun a b => restriction a F.V ≫ coherentMapsSpace.map E.V b) (E.ρ.map_mul _ _)
    (F.ρ.map_mul _ _)

/-- Conjugation commutes with restriction and composition along equivariant maps. -/
theorem conjugate_map {E E' F F' : Action SSet.Spectrum.{0} G} (f : E' ⟶ E) (h : F ⟶ F') (g : G) :
    conjugate E F g ≫ restriction f.hom F.V ≫ coherentMapsSpace.map E'.V h.hom =
      (restriction f.hom F.V ≫ coherentMapsSpace.map E'.V h.hom) ≫ conjugate E' F' g := by
  refine (restriction_map_comp (E.ρ g⁻¹) f.hom (F.ρ g) h.hom).symm.trans
    (Eq.trans ?_ (restriction_map_comp f.hom (E'.ρ g⁻¹) h.hom (F'.ρ g)))
  exact congrArg₂ (fun a b => restriction a F.V ≫ coherentMapsSpace.map E'.V b) (f.comm g⁻¹).symm
    (h.comm g)

/-- The spectrum of families of coherent maps, on which the group acts through the parameters and
the target. -/
def familyAction (K : Action SSet.{0} G) : Action SSet.Spectrum.{0} G where
  V := familySpectrum K.V F.V
  ρ :=
    { toFun := fun g => familySpectrum.map (K.ρ g⁻¹) (F.ρ g)
      map_one' := by
        refine Eq.trans ?_ familySpectrum.map_id
        rw [inv_one]
        exact congrArg₂ familySpectrum.map K.ρ.map_one F.ρ.map_one
      map_mul' := fun g h => by
        refine Eq.trans ?_ (familySpectrum.map_comp _ _ _ _)
        rw [mul_inv_rev]
        exact congrArg₂ familySpectrum.map (K.ρ.map_mul _ _) (F.ρ.map_mul _ _) }

variable {E F} {K : Action SSet.{0} G}

/-- The two composites of an automorphism and its inverse. -/
theorem ρ_comp_ρ_inv {V : Type*} [Category V] (X : Action V G) (g : G) :
    X.ρ g ≫ X.ρ g⁻¹ = 𝟙 X.V :=
  (X.ρ.map_mul g⁻¹ g).symm.trans ((congrArg X.ρ (inv_mul_cancel g)).trans X.ρ.map_one)

theorem ρ_inv_comp_ρ {V : Type*} [Category V] (X : Action V G) (g : G) :
    X.ρ g⁻¹ ≫ X.ρ g = 𝟙 X.V :=
  (X.ρ.map_mul g g⁻¹).symm.trans ((congrArg X.ρ (mul_inv_cancel g)).trans X.ρ.map_one)

theorem restriction_ρ_comp (g : G) :
    restriction (E.ρ g) F.V ≫ restriction (E.ρ g⁻¹) F.V = 𝟙 _ :=
  (restriction_comp _ _ _).symm.trans
    ((congrArg (restriction · F.V) (ρ_inv_comp_ρ E g)).trans (restriction_id _ _))

theorem restriction_ρ_inv_comp (g : G) :
    restriction (E.ρ g⁻¹) F.V ≫ restriction (E.ρ g) F.V = 𝟙 _ :=
  (restriction_comp _ _ _).symm.trans
    ((congrArg (restriction · F.V) (ρ_comp_ρ_inv E g)).trans (restriction_id _ _))

/-- A strict map into the spectrum of families is equivariant when its family is. -/
theorem comm_iff_conjugate (h : E.V ⟶ familySpectrum K.V F.V) (g : G) :
    E.ρ g ≫ h = h ≫ (familyAction F K).ρ g ↔
      K.ρ g ≫ familySpectrum.homEquiv h = familySpectrum.homEquiv h ≫ conjugate E F g := by
  let φ := familySpectrum.homEquiv h
  have e : E.ρ g ≫ h = h ≫ (familyAction F K).ρ g ↔
      φ ≫ restriction (E.ρ g) F.V = K.ρ g⁻¹ ≫ φ ≫ coherentMapsSpace.map E.V (F.ρ g) := by
    refine familySpectrum.homEquiv.injective.eq_iff.symm.trans ?_
    exact Eq.congr (familySpectrum.homEquiv_comp _ _) (familySpectrum.homEquiv_comp_map h _ _)
  have hφ : ∀ a b : K.V ⟶ coherentMapsSpace E.V F.V,
      a ≫ restriction (E.ρ g) F.V = b ≫ coherentMapsSpace.map E.V (F.ρ g) ↔
        a = b ≫ conjugate E F g := fun a b => by
    refine ⟨fun H => ?_, fun H => ?_⟩
    · rw [conjugate, restriction_map, ← Category.assoc, ← H, Category.assoc, restriction_ρ_comp,
        Category.comp_id]
    · rw [H, conjugate, restriction_map, Category.assoc, Category.assoc, restriction_ρ_inv_comp,
        Category.comp_id]
  refine e.trans (Iff.trans ?_ (Iff.trans (hφ φ (K.ρ g⁻¹ ≫ φ)) ?_))
  · rw [Category.assoc]
  · refine ⟨fun H => ?_, fun H => ?_⟩
    · refine (congrArg (K.ρ g ≫ ·) H).trans ?_
      rw [Category.assoc, ← Category.assoc (K.ρ g), ρ_comp_ρ_inv, Category.id_comp]
    · refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (K.ρ g⁻¹ ≫ ·) H)
      rw [← Category.assoc, ρ_inv_comp_ρ, Category.id_comp]

/-- The space of coherent maps, with the action of the group by conjugation. -/
def conjugationAction (E F : Action SSet.Spectrum.{0} G) : Action SSet.{0} G where
  V := coherentMapsSpace E.V F.V
  ρ :=
    { toFun := conjugate E F
      map_one' := conjugate_one E F
      map_mul' := conjugate_mul E F }

/-- Restriction and composition along equivariant maps of the sources and of the targets. -/
def conjugationAction.map {E E' F F' : Action SSet.Spectrum.{0} G} (f : E' ⟶ E) (h : F ⟶ F') :
    conjugationAction E F ⟶ conjugationAction E' F' where
  hom := restriction f.hom F.V ≫ coherentMapsSpace.map E'.V h.hom
  comm := conjugate_map f h

/-- The underlying map of a restriction. -/
theorem conjugationAction.map_hom {E E' F : Action SSet.Spectrum.{0} G} (f : E' ⟶ E) :
    (map f (𝟙 F)).hom = restriction f.hom F.V :=
  (congrArg (restriction f.hom F.V ≫ ·) ((coherentMapsFunctor E'.V).map_id F.V)).trans
    (Category.comp_id _)

/-- **Equivariant strict maps into the spectrum of families** are the equivariant maps from the
parameters to the space of coherent maps. -/
def familyAction.homEquiv : (E ⟶ familyAction F K) ≃ (K ⟶ conjugationAction E F) where
  toFun h :=
    { hom := familySpectrum.homEquiv h.hom
      comm := fun g => (comm_iff_conjugate h.hom g).1 (h.comm g) }
  invFun φ :=
    { hom := familySpectrum.homEquiv.symm φ.hom
      comm := fun g => (comm_iff_conjugate _ g).2
        (have h := familySpectrum.homEquiv.apply_symm_apply φ.hom
        (congrArg (K.ρ g ≫ ·) h).trans ((φ.comm g).trans
          (congrArg (· ≫ conjugate E F g) h.symm))) }
  left_inv h := Action.hom_ext _ _ (familySpectrum.homEquiv.symm_apply_apply h.hom)
  right_inv φ := Action.hom_ext _ _ (familySpectrum.homEquiv.apply_symm_apply φ.hom)

/-- Composition on the left is restriction. -/
theorem familyAction.homEquiv_comp {E' : Action SSet.Spectrum.{0} G} (f : E' ⟶ E)
    (h : E ⟶ familyAction F K) : homEquiv (f ≫ h) = homEquiv h ≫ conjugationAction.map f (𝟙 F) :=
  Action.hom_ext _ _ ((familySpectrum.homEquiv_comp f.hom h.hom).trans
    (congrArg (familySpectrum.homEquiv h.hom ≫ ·) (conjugationAction.map_hom f).symm))

/-- Functoriality in the parameters. -/
def familyAction.map (F : Action SSet.Spectrum.{0} G) {K K' : Action SSet.{0} G} (κ : K' ⟶ K) :
    familyAction F K ⟶ familyAction F K' where
  hom := familySpectrum.map κ.hom (𝟙 F.V)
  comm g := by
    refine (familySpectrum.map_comp _ _ _ _).symm.trans
      (Eq.trans ?_ (familySpectrum.map_comp _ _ _ _))
    exact congrArg₂ familySpectrum.map (κ.comm g⁻¹).symm
      ((Category.comp_id _).trans (Category.id_comp _).symm)

theorem familyAction.map_comp {K' K'' : Action SSet.{0} G} (κ : K' ⟶ K) (κ' : K'' ⟶ K') :
    map F (κ' ≫ κ) = map F κ ≫ map F κ' :=
  Action.hom_ext _ _ ((congrArg (familySpectrum.map (κ'.hom ≫ κ.hom))
    (Category.comp_id _).symm).trans (familySpectrum.map_comp _ _ _ _))

/-- Composition with an induced map. -/
theorem familyAction.homEquiv_comp_map {K' : Action SSet.{0} G} (h : E ⟶ familyAction F K)
    (κ : K' ⟶ K) : homEquiv (h ≫ map F κ) = κ ≫ homEquiv h :=
  Action.hom_ext _ _ ((familySpectrum.homEquiv_comp_map h.hom κ.hom (𝟙 F.V)).trans
    (congrArg (κ.hom ≫ ·) ((congrArg (familySpectrum.homEquiv h.hom ≫ ·)
      ((coherentMapsFunctor E.V).map_id F.V)).trans (Category.comp_id _))))

end CobordismProgram
