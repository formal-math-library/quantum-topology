/-
Direct images of flasque and of K-injective complexes of sheaves.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingCycles
import Canon.Lemmas.Algebra.Homology.AcyclicClassKInjective
import Canon.Lemmas.ClassicalLanglands.Hypercohomology.Flasque

/-!
# Direct images of complexes of sheaves

The direct image of complexes of sheaves preserves quasi-isomorphisms between K-injective complexes,
and the quasi-isomorphism of a bounded below complex of flasque sheaves to its resolution.
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

variable {k : Type} [CommRing k] {U V : TopCat.{0}} (g : V ⟶ U)

instance preservesFiniteLimits_pushforward :
    PreservesFiniteLimits (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g) :=
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction
    (ModuleCat.{0} k) g).rightAdjoint_preservesLimits
  inferInstance

open ClassicalLanglands in
/-- **Flasque sheaves of modules are adapted to direct images.** -/
theorem isAcyclicClass_isFlasque_pushforward :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).IsAcyclicClass
      (fun F => TopCat.Sheaf.IsFlasque F) :=
  { isAcyclicClass_isFlasque (k := k) (X := V) with
    epi_map := fun {S} hS h => by
      have : TopCat.Sheaf.IsFlasque (S.map (toAbelianSheaf k V)).X₁ :=
        ⟨fun i => (AddCommGrpCat.epi_iff_surjective _).2
          ((ModuleCat.epi_iff_surjective _).1 (h.epi i))⟩
      refine (TopCat.Sheaf.isLocallySurjective_iff_epi _).1
        ((TopCat.Presheaf.isLocallySurjective_iff _).2 fun W t x hx => ?_)
      obtain ⟨s, hs⟩ := (AddCommGrpCat.epi_iff_surjective _).1
        (TopCat.Sheaf.IsFlasque.epi_of_shortExact (shortExact_map_toAbelianSheaf hS)
          (U := (Opens.map g).obj W)) t
      exact ⟨W, le_rfl, ⟨s, hs.trans
        (ConcreteCategory.congr_hom (S.X₃.obj.map_id (op ((Opens.map g).obj W))) t).symm⟩, hx⟩ }

/-- A quasi-isomorphism between K-injective complexes stays one under direct image. -/
theorem quasiIso_directImage_map {I J : SheafComplex k V} [I.IsKInjective] [J.IsKInjective]
    (a : I ⟶ J) [QuasiIso a] : QuasiIso ((directImageFunctor k g).map a) := by
  obtain ⟨e, rfl⟩ := (CochainComplex.IsKInjective.quasiIso_iff a).1 inferInstance
  exact ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).mapHomotopyEquiv e).quasiIso_hom

/-- The direct image of a bounded below complex of flasque sheaves is that of its resolution. -/
theorem quasiIso_directImage_toResolution {C : SheafComplex k V} (a : ℤ) [C.IsStrictlyGE a]
    (hC : ∀ n, (C.X n).IsFlasque) :
    QuasiIso ((directImageFunctor k g).map ((toResolution k V).app C)) :=
  have := (resolution_spec k C).2.1
  have : CochainComplex.IsKInjective ((resolution k V).obj C) := (resolution_spec k C).2.2.1
  (isAcyclicClass_isFlasque_pushforward g).quasiIso_map_of_isKInjective a hC _

end FurtherTheory.LagrangianFloer

end
