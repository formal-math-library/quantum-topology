/-
Coherent systems chosen for each Spin^c structure, put together.
-/
import Canon.Lemmas.FloerTheory.SuturedTests.OuterMultiplicity
import Canon.Lemmas.Sutured.CountedSpinc

/-!
# One system from systems of the single structures

A class of disks joins generators of one `Spin^c` structure.  So coherent systems may be chosen
separately for the structures: there is one system with the summand of each structure that the
system chosen for it has.

## Main definitions

* `FurtherTheory.SuturedGraded.glueSystems`: systems for the values of a function that is constant
  along classes, put together.

## Main results

* `FurtherTheory.SuturedGraded.exists_spincHomology_eq_and_signs`: the system with given summands
  and signs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer Sutured FarFloer.Sutured

noncomputable section

namespace FurtherTheory.SuturedGraded

section Glue

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {ι : Type*}

/-- The system that orients a class from `x` as the system of the value of `c` at `x` does, for a
function `c` that is constant along classes. -/
def glueSystems (c : ↥(Tα ∩ Tβ) → ι)
    (hc : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → c x = c y)
    (o : ι → CoherentOrientation 𝒥 Tα Tβ) : CoherentOrientation 𝒥 Tα Tβ where
  sign x _ φ J r b := (o (c x)).sign φ J r b
  sign_eq_one_or x _ φ := (o (c x)).sign_eq_one_or φ
  sign_mul_relSign x _ φ := (o (c x)).sign_mul_relSign φ
  sign_transport x _ φ := (o (c x)).sign_transport φ
  sign_reframe x _ φ := (o (c x)).sign_reframe φ
  sign_glue x y _ φ φ' J r r' b b' R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ := by
    rw [← hc x y φ]
    exact (o (c x)).sign_glue φ φ' J r r' b b' R h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  sign_sphereSum x _ φ := (o (c x)).sign_sphereSum φ

/-- The counts of the glued system from `x` are those of the system of the value at `x`. -/
theorem glueSystems_signedCount (c : ↥(Tα ∩ Tβ) → ι)
    (hc : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → c x = c y)
    (o : ι → CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (x y : ↥(Tα ∩ Tβ)) (P : WhitneyClass Tα Tβ (x : X) y → Prop) :
    (glueSystems c hc o).signedCount J x y P = (o (c x)).signedCount J x y P :=
  rfl

end Glue

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface]

/-- **A class of disks joins generators of one structure.** -/
theorem isGeneratorSpinc_iff_of_class {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) y)
    (s : γ.Spinc) : D.IsGeneratorSpinc x s ↔ D.IsGeneratorSpinc y s := by
  obtain ⟨t, hx, hy⟩ := BalancedDiagram.exists_isGeneratorSpinc_of_class φ fun _ hu n =>
    hasClassMultiplicity_iff_of_mem_outerRegions φ hu n
  exact ⟨fun h => (D.existsUnique_isGeneratorSpinc x).unique h hx ▸ hy,
    fun h => (D.existsUnique_isGeneratorSpinc y).unique h hy ▸ hx⟩

/-- **The system with given summands.**  For systems chosen for the structures there is one system
with the summand of each structure, and with the signs of disks between its generators, that the
system chosen for it has. -/
theorem exists_spincHomology_eq_and_signs
    {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)} (ors : γ.Spinc → T.Orientations) :
    ∃ or : T.Orientations,
      (∀ (J : T.Path) (s : γ.Spinc), T.spincHomology J or s = T.spincHomology J (ors s) s) ∧
      ∀ (x y : D.Generator) (s : γ.Spinc), D.IsGeneratorSpinc x s →
        ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (x : D.SymProduct) y) J O ε,
          or.HasDiskSign J φ O ε ↔ (ors s).HasDiskSign J φ O ε := by
  choose cls hcls using fun x : D.Generator => (D.existsUnique_isGeneratorSpinc x).exists
  have huniq : ∀ {x s}, D.IsGeneratorSpinc x s → cls x = s := fun h =>
    (D.existsUnique_isGeneratorSpinc _).unique (hcls _) h
  refine ⟨glueSystems cls (fun x y φ => (huniq ((isGeneratorSpinc_iff_of_class φ _).2
    (hcls y)))) ors, fun J s => ?_, fun x _ s hs _ _ _ _ => huniq hs ▸ Iff.rfl⟩
  have h : (glueSystems cls (fun x y φ => (huniq ((isGeneratorSpinc_iff_of_class φ _).2
      (hcls y)))) ors).signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s} =
        (ors s).signedDifferential J.1 D.IsCounted {x | D.IsGeneratorSpinc x s} := by
    unfold CoherentOrientation.signedDifferential
    refine congrArg _ (funext fun x => finsum_congr fun y => ?_)
    rw [glueSystems_signedCount, huniq x.2]
  unfold SurfaceFloerData.spincHomology SurfaceFloerData.homology CoherentOrientation.signedHomology
  rw [h]

/-- For systems chosen for the structures there is one system with the summands of all. -/
theorem exists_spincHomology_eq {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    (ors : γ.Spinc → T.Orientations) :
    ∃ or : T.Orientations, ∀ (J : T.Path) (s : γ.Spinc),
      T.spincHomology J or s = T.spincHomology J (ors s) s :=
  (exists_spincHomology_eq_and_signs ors).imp fun _ h => h.1

end FurtherTheory.SuturedGraded

end
