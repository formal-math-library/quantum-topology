import Canon.Lemmas.CobordismProgram.SpectrumMaps.OmegaTarget
import Canon.Lemmas.FurtherTheory.StolzTeichner.FreeSuspension
import Canon.Lemmas.HigherCat.SigmaWeakEquivalence
import Mathlib.Topology.Category.TopCat.Limits.Products

/-!
# Maps out of suspension spectra of cell complexes
-/

open CategoryTheory Simplicial HigherCat SequentialSpectrum
open CobordismProgram CobordismProgram.coherentMapsSpace

noncomputable section

namespace FurtherTheory

namespace FreeSuspension

variable {P P' : SSet.{0}} (Y : SequentialSpectrum.{0})

/-- The space of maps from the free spectrum on a point to `Y`. -/
abbrev infiniteLoop : SSet.{0} :=
  coherentMapsSpace (FreeSpectrum.obj 0) (simplicialStabilisation.obj Y)

variable (P) in
/-- Maps `Σ^∞₊|P| → Y` in the homotopy category are homotopy classes of maps from `P`. -/
def classesEquiv : HomotopyClass P (infiniteLoop Y) ≃
    HomotopyClasses (suspensionSpectrum (Plus P) (.inr .unit)) Y :=
  SpectrumSmash.classEquiv.symm.trans
    ((Equiv.ofBijective homotopyMap (bijective_homotopyMap _ Y)).trans
      (toHomotopyCategory.mapIso (asIso (comparison P))).homFromEquiv)

/-- The bijection is natural in the simplicial set. -/
theorem classesEquiv_precomp (ψ : P ⟶ P') (c : HomotopyClass P' (infiniteLoop Y)) :
    classesEquiv P Y (HomotopyClass.precomp ψ _ c) =
      toHomotopyCategory.map (plusMap ψ) ≫ classesEquiv P' Y c := by
  obtain ⟨d, rfl⟩ := SpectrumSmash.classEquiv.surjective c
  let h := SpectrumSmash.map (𝟙 (FreeSpectrum.obj 0)) ψ
  have h₁ : SpectrumSmash.classEquiv.symm (HomotopyClass.precomp ψ _ (SpectrumSmash.classEquiv d)) =
      SSet.mapπ₀ (restriction h _) d := by
    refine SpectrumSmash.classEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    refine Eq.trans ?_ (SpectrumSmash.classEquiv_restriction _ ψ d).symm
    rw [restriction_id]
    obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (SpectrumSmash.classEquiv d)
    rw [← hf]
    simp
  have h₂ : toHomotopyCategory.map (inv (comparison P)) ≫ realisationHo.map h =
      toHomotopyCategory.map (plusMap ψ) ≫ toHomotopyCategory.map (inv (comparison P')) := by
    refine (toHomotopyCategory.map_comp _ _).symm.trans
      (Eq.trans ?_ (toHomotopyCategory.map_comp _ _))
    refine congrArg toHomotopyCategory.map ?_
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv, comparison_naturality]
  have h₃ : SpectrumSmash.classEquiv.symm (SpectrumSmash.classEquiv d) = d :=
    Equiv.symm_apply_apply _ _
  show toHomotopyCategory.map (inv (comparison P)) ≫ homotopyMap (SpectrumSmash.classEquiv.symm _) =
    _ ≫ toHomotopyCategory.map (inv (comparison P')) ≫ homotopyMap (SpectrumSmash.classEquiv.symm _)
  rw [h₁, h₃, homotopyMap_restriction, ← Category.assoc, h₂, Category.assoc]

variable {ι : Type} (A : ι → SSet.{0})

/-- The disjoint union of the spaces `|A i|` maps to the realisation of the disjoint union. -/
def sigmaRealisation : C(Σ i, SSet.toTop.obj (A i), SSet.toTop.obj (sigmaSSet A)) where
  toFun x := SSet.toTop.map (sigmaInj A x.1) x.2
  continuous_toFun := continuous_sigma fun i => map_continuous (SSet.toTop.map (sigmaInj A i)).hom

/-- The inverse map, by the universal property of the realisation. -/
def sigmaSplit : SSet.toTop.obj (sigmaSSet A) ⟶ .of (Σ i, SSet.toTop.obj (A i)) :=
  (sSetTopAdj.homEquiv _ _).symm
    (sigmaDesc fun i => sSetTopAdj.homEquiv _ _ (TopCat.sigmaι (fun i => SSet.toTop.obj (A i)) i))

theorem sigmaInj_sigmaDesc {W : SSet.{0}} (g : ∀ i, A i ⟶ W) (i : ι) :
    sigmaInj A i ≫ sigmaDesc g = g i := rfl

theorem map_sigmaInj_sigmaSplit (i : ι) :
    SSet.toTop.map (sigmaInj A i) ≫ sigmaSplit A =
      TopCat.sigmaι (fun i => SSet.toTop.obj (A i)) i := by
  rw [sigmaSplit, ← sSetTopAdj.homEquiv_naturality_left_symm, sigmaInj_sigmaDesc,
    Equiv.symm_apply_apply]

/-- Realisation preserves disjoint unions. -/
theorem isIso_sigmaRealisation : IsIso (TopCat.ofHom (sigmaRealisation A)) := by
  have h (x : Σ i, SSet.toTop.obj (A i)) : sigmaSplit A (sigmaRealisation A x) = x :=
    ConcreteCategory.congr_hom (map_sigmaInj_sigmaSplit A x.1) x.2
  refine ⟨sigmaSplit A, TopCat.hom_ext (ContinuousMap.ext h), ?_⟩
  ext y
  obtain ⟨k, ⟨i, x⟩, z, rfl⟩ := SSet.exists_toTopSimplexMap_eq y
  have e : sigmaRealisation A ⟨i, SSet.toTopSimplexMap x z⟩ =
      SSet.toTopSimplexMap (X := sigmaSSet A) ⟨i, x⟩ z := SSet.toTop_map_toTopSimplexMap _ _ _
  rw [← e]
  exact congrArg (sigmaRealisation A) (h ⟨i, SSet.toTopSimplexMap x z⟩)

/-- Maps out of the suspension spectrum of a disjoint union are families of maps. -/
theorem bijective_sigma :
    Function.Bijective fun (f : HomotopyClasses
      (suspensionSpectrum (Plus (sigmaSSet A)) (.inr .unit)) Y) (i : ι) =>
        (toHomotopyCategory.map (plusMap (sigmaInj A i)) ≫ f :
          HomotopyClasses (suspensionSpectrum (Plus (A i)) (.inr .unit)) Y) := by
  have : SSet.KanComplex (infiniteLoop Y) :=
    coherentMapsSpace.kanComplex (kanComplex_simplicialStabilisation Y) _
  have h : Function.Bijective fun (c : HomotopyClass (sigmaSSet A) (infiniteLoop Y)) (i : ι) =>
      HomotopyClass.precomp (sigmaInj A i) _ c := by
    refine ⟨fun c d h => ?_, fun c => ?_⟩
    · obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
      obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective d
      exact sigma_mk_eq_of_forall fun i => congrFun h i
    · choose f hf using fun i => HomotopyClass.mk_surjective (c i)
      exact ⟨HomotopyClass.mk (sigmaDesc f), funext hf⟩
  refine ((classesEquiv _ Y).bijective.of_comp_iff _).1 ?_
  refine (congrArg Function.Bijective ?_).mp
    ((Equiv.piCongrRight fun i => classesEquiv (A i) Y).bijective.comp h)
  exact funext fun c => funext fun i => classesEquiv_precomp Y _ c

/-- Maps `Σ^∞₊|P| → |F|` in the homotopy category, for an Ω-spectrum `F` of Kan complexes, are
homotopy classes of maps from `P` to the level zero of `F`. -/
theorem nonempty_equiv_homotopyClass {F : SSet.Spectrum.{0}} (hF : F.IsOmegaSpectrum)
    (P : SSet.{0}) : Nonempty (HomotopyClasses (suspensionSpectrum (Plus P) (.inr .unit))
      (spectrumRealisation.obj F) ≃ HomotopyClass P (F.X 0)) := by
  have hK (m : ℕ) : SSet.KanComplex (F.X m) := (hF m).1
  have : SSet.KanComplex (strictLevel F 0) := coherentMapsSpace.kanComplex hK _
  have hw := isWeakEquivalence_evalLevel hK 0
  obtain ⟨g, h, h'⟩ := HomotopyClass.exists_homotopyInverse (evalLevel F 0) (hw _).2 (hw _).1
  let e : HomotopyClass P (strictLevel F 0) ≃ HomotopyClass P (F.X 0) :=
    { toFun := HomotopyClass.postcomp P (evalLevel F 0)
      invFun := HomotopyClass.postcomp P g
      left_inv := fun c => by
        obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
        simpa using HomotopyClass.mk_comp_congr_right f h
      right_inv := fun c => by
        obtain ⟨f, rfl⟩ := HomotopyClass.mk_surjective c
        simpa using HomotopyClass.mk_comp_congr_right f h' }
  exact ⟨(toHomotopyCategory.mapIso (asIso (comparison P))).homFromEquiv.symm.trans
    ((SpectrumSmash.omegaMapsEquiv _ hF P).symm.trans e)⟩

end FreeSuspension

end FurtherTheory
