/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Fibre.BottomDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.DegreeWindows
import Canon.Lemmas.LanglandsSatake.Fibre.TransportDegrees

/-!
# The products on cohomology add degrees

For a universal pairing the classes on the window `a ≤ b` get the degree shifted by
`jetsDimension (2 a)`: the pairing keeps these degrees and products on consecutive windows add
them.  So every monoidal structure on cohomology with the formula of the pairing adds degrees.

## Main results

* `LanglandsSatake.isMonoidal_cohomologyGrading_of_windows`
-/

noncomputable section

universe u

open CategoryTheory Limits Abelian MonoidalCategory TopologicalSpace AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient smooth_graphAmbient_prod

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}

set_option maxHeartbeats 1600000 in
-- the classes on the windows and on their products are compared by unfolding
/-- **The products on cohomology add degrees**: any monoidal structure with the formula of a
universal pairing respects the grading of cohomology. -/
theorem isMonoidal_cohomologyGrading_of_windows [MonoidalCategory (ρ.SatakeCategory P)]
    (hγ : ∀ n, IsFundamentalClass (γ n))
    {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
      Ext ((modulePullback (graphComp ρ a b c)).obj
        ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
    (h : IsUniversalPairing ρ P ψ)
    [∀ a b c, PreservesFiniteLimits (transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves]
    [∀ a b c, PreservesFiniteColimits (transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves]
    (θ : ∀ b, (supportedModules ρ b).ι ⋙ modulePullback (graphLattice ρ 0 b) ≅
      (supportedModules ρ b).ι ⋙ graphLift ρ 0 b)
    {O : ∀ a b, SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ a b))}
    {O₂ : ∀ a b c, SheafOfModules.{u}
      (differentialOperatorSheaf (graphAmbient ρ b c ⨯ graphAmbient ρ a b))}
    (q : ∀ a b c, O₂ a b c ⟶
      (transferBimodule (graphComp ρ a b c)).sheafTensorOnSheaves.obj (O a c))
    (ι : ∀ a b c, O₂ a b c ⟶
      ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)).obj (O b c)).obj (O a b))
    (κ : ∀ b, O 0 b ⟶
      (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    (lift : ∀ (A : ρ.SatakeCategory P) (b c : ℕ),
      (ρ.cohomology P γ).obj A → ∀ n, Ext (O b c) (windowObj ρ P A b c) n)
    (unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P)))
    (hunit : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0)
    (pair : ∀ A B b c, (∀ n, Ext (O 0 c) (windowObj ρ P (A ⊗ B) 0 c) n) →ₗ[k]
      ∀ n, Ext (O₂ 0 b c) (liftPair ρ P A B 0 b c) n)
    (hpair_def : ∀ A B b c x, pair A B b c x =
      gradedComp (gradedPre (q 0 b c)
        (gradedMap (transferBimodule (graphComp ρ 0 b c)).sheafTensorOnSheaves x))
          (evenPairing ψ A B 0 b c))
    (box : ∀ A B b c, (∀ n, Ext (O b c) (windowObj ρ P A b c) n) →
      (∀ n, Ext (O 0 b) (windowObj ρ P B 0 b) n) → ∀ n, Ext (O₂ 0 b c) (liftPair ρ P A B 0 b c) n)
    (hbox_def : ∀ A B b c x y, box A B b c x y =
      gradedPre (ι 0 b c) (gradedComp
        (gradedMap ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ 0 b)).flip.obj (O 0 b)) x)
        (gradedMap ((externalProduct (graphAmbient ρ b c) (graphAmbient ρ 0 b)).obj
          (windowObj ρ P A b c)) y)))
    (hspec : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x,
      pair A (𝟙_ _) b c (bottomClasses ρ θ (κ c) γ hγ (A ⊗ 𝟙_ _)
          (((ρ.cohomology P γ).map (ρ_ A).inv).hom x)) =
        box A (𝟙_ _) b c (lift A b c x) (bottomClasses ρ θ (κ b) γ hγ (𝟙_ _) unit))
    (hcancel : ∀ A, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → Function.Injective fun x =>
      box A (𝟙_ _) b c x (bottomClasses ρ θ (κ b) γ hγ (𝟙_ _) unit))
    (hinj : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      Function.Injective (pair A B b c ∘ₗ bottomClasses ρ θ (κ c) γ hγ (A ⊗ B)))
    (M : (ρ.cohomology P γ).Monoidal) (hε : M.toLaxMonoidal.ε.hom (1 : k) = unit)
    (hμ : ∀ A B, ∃ n, ∀ b c, n ≤ b → b + n ≤ c → ∀ x y,
      pair A B b c (bottomClasses ρ θ (κ c) γ hγ (A ⊗ B)
          ((M.toLaxMonoidal.μ A B).hom (x ⊗ₜ y))) =
        box A B b c (lift A b c x) (bottomClasses ρ θ (κ b) γ hγ B y)) :
    letI := M
    (ρ.cohomologyGrading P γ).IsMonoidal := by
  let j : ℕ → ℤ := fun a => jetsDimension k H (2 * a)
  have hj : j 0 = 0 := by simp [j, jetsDimension]
  refine isMonoidal_of_parts (ρ.cohomologyGrading P γ)
    (cl := fun A a b => ∀ n, Ext (O a b) (windowObj ρ P A a b) n)
    (cl₂ := fun A B a b c => ∀ n, Ext (O₂ a b c) (liftPair ρ P A B a b c) n)
    box pair (fun A b => bottomClasses ρ θ (κ b) γ hγ A) lift unit hspec hinj
    (fun A a b i => degreeClasses (i - j a) (O a b) (windowObj ρ P A a b))
    (fun A B a b c i => degreeClasses (i - j a - j b) (O₂ a b c) (liftPair ρ P A B a b c))
    (fun A B a b c => iSupIndep_degreeClasses.comp fun i i' e => by simpa using e)
    ?_ ?_ ?_ ?_ hunit M hε hμ
  · refine fun A => ⟨0, fun b _ i x hx => ?_⟩
    rw [hj, sub_zero]
    exact bottomClasses_mem_degreeClasses ρ θ (κ b) γ hγ A hx
  · intro A B
    obtain ⟨n, hn⟩ := exists_pairing_mem_degreeClasses h A B
    refine ⟨n, fun b c hb hc i z hz => ?_⟩
    rw [hpair_def]
    exact hn 0 b c (by omega) hc (q 0 b c) hz
  · refine fun A B => ⟨0, fun b c _ _ i i' x hx y hy => ?_⟩
    rw [hbox_def, show i + i' - j 0 - j b = (i - j b) + (i' - j 0) by omega]
    have h := externalClasses_mem_degreeClasses (ι 0 b c) hx hy
    exact h
  · intro A
    obtain ⟨n, hn⟩ := hcancel A
    refine ⟨n, fun b c hb hc i x hx => ?_⟩
    have hy : bottomClasses ρ θ (κ b) γ hγ (𝟙_ _) unit ∈
        degreeClasses 0 (O 0 b) (windowObj ρ P (𝟙_ _) 0 b) :=
      bottomClasses_mem_degreeClasses ρ θ (κ b) γ hγ _ hunit
    refine mem_degreeClasses_of_externalClasses_mem (ι 0 b c) hy
      (by simpa only [hbox_def] using hn b c hb hc) ?_
    rw [hj, sub_zero, hbox_def] at hx
    rwa [add_zero]

end LanglandsSatake

end
