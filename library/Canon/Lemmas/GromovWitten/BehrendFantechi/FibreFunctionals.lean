/-
Functionals on the cohomology of the tautological line on a family of stable maps.
-/
import Canon.Lemmas.GromovWitten.PointSurface.LineCohomologyPullback
import Canon.Lemmas.StatementNotions.GromovWitten.CurveBaseChange
import Canon.Lemmas.StatementNotions.GromovWitten.StableFamily

/-!
# Functionals on the cohomology of a family of stable maps

Let `f` be a family of stable maps of positive degree over the spectrum of `A`, and let `p` be a
homomorphism from `A` to `ℂ`.  The functionals on `H¹(C, f^* O(-1))` that are linear over `p` are
those on the cohomology of the fibre over `p`.

## Main results

* `GromovWitten.isIso_tautologicalPullback`: the pull back of the tautological line.
* `GromovWitten.exists_eq_lineCohomologyPullback`: functionals come from the fibre.
-/

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules (cohomologyFunctor cohomologyModule)
open ClassicalLanglands (restrictFun_self)
open StatementNotions.GromovWitten (IsStableFamily)

noncomputable section

namespace GromovWitten

section

variable {k : Type} [Field k] {C C' : Scheme.{0}} {g : C' ⟶ C} {φ : C ⟶ (projectiveLine k).left}
  {φ' : C' ⟶ (projectiveLine k).left}

variable (g φ) in
/-- The pull backs of the frames of the tautological line are its frames. -/
theorem tautologicalPullbackHom_tautologicalFrame (i : Fin 2) :
    (tautologicalPullbackHom (g := g) rfl).app (φ ⁻¹ᵁ standardChart k i) (tautologicalFrame φ i) =
      tautologicalFrame (g ≫ φ) i :=
  Subtype.ext (funext fun _ => (appLE_tautologicalTransition rfl _ _ le_rfl _).trans
    (restrictFun_self _))

/-- **The pull back of the tautological line** is the tautological line. -/
theorem isIso_tautologicalPullback (h : g ≫ φ = φ') : IsIso (tautologicalPullback h) := by
  subst h
  have := (isInvertible_pullbackTautologicalLine φ).isQuasicoherent
  refine Scheme.Modules.isIso_of_frames _ fun x => ?_
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 ((iSup_preimage_standardChart φ).ge
    (show g x ∈ (⊤ : C.Opens) from trivial))
  refine ⟨g ⁻¹ᵁ φ ⁻¹ᵁ standardChart k i, hi, Fin 1, inferInstance, _,
    Scheme.Modules.isFrame_pullbackSec g (isGenerator_tautologicalFrame φ i).isFrame, ?_⟩
  have h := (Scheme.Modules.homEquiv_symm_app_pullbackSec g (tautologicalPullbackHom rfl) _
    (tautologicalFrame φ i)).trans (tautologicalPullbackHom_tautologicalFrame g φ i)
  refine (congrArg (ClassicalLanglands.CurveBridge.IsFrame _) (funext fun _ => h)).mpr ?_
  exact (isGenerator_tautologicalFrame (g ≫ φ) i).isFrame

end

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} {π : C ⟶ Spec (CommRingCat.of A)}
  {f : C ⟶ (projectiveLine ℂ).left} {g d : ℕ} {p : A →ₐ[ℂ] ℂ} {F : Scheme.{0}} {i : F ⟶ C}
  {r : F ⟶ Spec (CommRingCat.of ℂ)} {φ : F ⟶ (projectiveLine ℂ).left}
  [HasDerivedCategory.{1} C.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} A)]
  [HasDerivedCategory.{1} F.Modules] [HasDerivedCategory.{1} (ModuleCat.{0} ℂ)]

/-- **The functionals over a point of the base** come from the cohomology of the fibre. -/
theorem exists_eq_lineCohomologyPullback (h : IsStableFamily π f g d) (hd : 0 < d)
    (H : IsPullback i r π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ)))) (hφ : i ≫ f = φ)
    (ν : cohomologyModule π (pullbackTautologicalLine f) 1 →ₛₗ[(p : A →+* ℂ)] ℂ) :
    ∃ δ : Module.Dual ℂ (cohomologyModule r (pullbackTautologicalLine φ) 1),
      ∀ x, ν x = δ (lineCohomologyPullback π r i H.w hφ x) := by
  have := h.finiteType
  have := h.isProper
  have := h.flat
  have : IsNoetherianRing (CommRingCat.of A) := Algebra.FiniteType.isNoetherianRing ℂ A
  let σ : CommRingCat.of A ⟶ CommRingCat.of ℂ := CommRingCat.ofHom (p : A →+* ℂ)
  let _ := σ.hom.toAlgebra
  let N := (ModuleCat.restrictScalars σ.hom).obj
    (cohomologyModule r ((Scheme.Modules.pullback i).obj (pullbackTautologicalLine f)) 1)
  have : IsScalarTower A ℂ N := ⟨fun a b => mul_smul (σ.hom a) b⟩
  have hb := (h.hasCurveFibresWithoutSections hd).isBaseChange_cohomologyPullback
    (isInvertible_pullbackTautologicalLine f) H
  have := isIso_tautologicalPullback hφ
  let e := ((cohomologyFunctor r 1).mapIso (asIso (tautologicalPullback hφ))).toLinearEquiv
  let ν' : cohomologyModule π (pullbackTautologicalLine f) 1 →ₗ[A] ℂ :=
    { ν with map_smul' := fun a x => map_smulₛₗ ν a x }
  exact ⟨hb.lift ν' ∘ₗ e.symm.toLinearMap, fun x =>
    ((congrArg (hb.lift ν') (e.symm_apply_apply _)).trans (hb.lift_eq ν' x)).symm⟩

end GromovWitten
