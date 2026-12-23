/-
Foams that the colouring model does not see.
-/
import Canon.Lemmas.FoamCategories.Comparison.LatticeBimodules
import Canon.Lemmas.FoamCategories.Foamation.GenFoamIdeal
import Canon.Lemmas.FoamCategories.SymModel.Sound

/-!
# Invisible foams

A combination of foams is invisible when the colouring model sends every disjointly coloured path
of its source to zero.  The invisible ones contain the relations and are closed under composition
and writing webs on both sides, so diagrams that follow from diagrams with invisible foams have
invisible foams.

* `FoamCat.invisibleRel`: the invisible combinations.
* `FoamCat.modelOp_eq_zero_of_mem_ideal`: their consequences are invisible.
* `FoamCat.modelOp_diagramFoam_eq_zero`: so are the foams of consequences of diagrams.
-/

noncomputable section

namespace FoamCat

open PresentedBicategory SymModel KacMoody

variable (k : Type) [Field k] {K : Type*} [Field K] [Algebra k K] {n : ℕ} (x : Fin n → K)

/-- The combinations of foams out of a web that are zero on its disjointly coloured paths. -/
def invisibleRel : FoamRelations k :=
  fun o u _ => {m | ∀ s ∈ disjointStates o u, modelOp x m (Finsupp.single s 1) = 0}

variable {k x}

/-- Relations are invisible. -/
theorem foamRel_subset_invisibleRel (hx : Function.Injective x) (o : Option (List ℕ))
    (u v : List WebStep) : foamRel k n o u v ⊆ invisibleRel k x o u v :=
  fun _ hm _ ⟨_, _, hc, hs⟩ => stateOp_foamRel hx
    (BaseChange.map_mem_foamRel (fun _ => FreeAlgebra.lift_ι_apply _ _) hm) hc.1 hs

/-- **Consequences of invisible combinations are invisible.** -/
theorem modelOp_eq_zero_of_mem_ideal {o : Option (List ℕ)} {u v : List WebStep} {m : FoamCell k}
    (hm : m ∈ ideal k (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod (invisibleRel k x) o u v)
    {w : List (List (Finset (Fin n))) →₀ K}
    (hw : w ∈ Finsupp.supported K K (disjointStates o u)) : modelOp x m w = 0 := by
  set φ := FreeAlgebra.lift k (FreeAlgebra.ι K : Layer WebStep FoamGen → FoamCell K) with hφdef
  have hφ : ∀ l, φ (FreeAlgebra.ι k l) = FreeAlgebra.ι K l := fun _ => FreeAlgebra.lift_ι_apply _ _
  let R : FoamRelations K :=
    fun o u _ => {p | ∀ s ∈ disjointStates o u, stateOp (foamLoc x) p (Finsupp.single s 1) = 0}
  have key : φ m ∈ ideal K (webAct n) FoamGen.reg FoamGen.dom FoamGen.cod R o u v := by
    clear hw
    induction hm using Submodule.span_induction with
    | mem m hm =>
      obtain ⟨p, q, x', y', ρ, α, β, hρR, hρ, hα, hβ, rfl⟩ := hm
      refine Submodule.subset_span ⟨p, q, x', y', φ ρ, φ α, φ β, ?_, BaseChange.map_mem_cells hφ hρ,
        BaseChange.map_mem_cells hφ hα, BaseChange.map_mem_cells hφ hβ,
        by rw [map_mul, map_mul, BaseChange.map_whisk hφ]⟩
      rcases hρR with h | ⟨p, g, q, g', r, h₁, h₂, rfl⟩
      · exact Or.inl h
      · exact Or.inr ⟨p, g, q, g', r, h₁, h₂, by simp [hφ]⟩
    | zero => simp
    | add m m' _ _ ih ih' => simpa using add_mem ih ih'
    | smul c m _ ih =>
      rw [map_smul, ← algebraMap_smul K]
      exact Submodule.smul_mem _ _ ih
  exact pathOp_eq_zero_of_mem_ideal (R := R) stepsAllowed_disjointOk
    keepsEnds_foamLoc_disjointOk
    (fun _ _ _ _ hρ _ c c' s hc hs => hρ s ⟨c, c', hc, hs⟩) key hw

variable {m : ℕ}

/-- **Diagrams that follow from diagrams with invisible foams have invisible foams.** -/
theorem modelOp_diagramFoam_eq_zero (hx : Function.Injective x)
    {R : (Fin m → ℤ) → List (Letter (Fin (m - 1))) → List (Letter (Fin (m - 1))) →
      Set (GlCell k m)}
    (hR : ∀ mu u v ρ, WordBounded n u mu → WordBounded n v mu → ρ ∈ R mu u v →
      ρ ∈ glCells k mu u v →
      ∀ s ∈ disjointStates (weightLabels n mu) (rungWord n u mu),
        modelOp x (diagramFoam n k mu ρ) (Finsupp.single s 1) = 0)
    {lam : Fin m → ℤ} {u v : List (Letter (Fin (m - 1)))} {γ : GlCell k m}
    (hγ : γ ∈ ideal k (act (glRoot m)) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R
      lam u v)
    {w : List (List (Finset (Fin n))) →₀ K}
    (hw : w ∈ Finsupp.supported K K (disjointStates (weightLabels n lam) (rungWord n u lam))) :
    modelOp x (diagramFoam n k lam γ) w = 0 :=
  modelOp_eq_zero_of_mem_ideal (genFoam_mem_ideal_of_le wordAct_dom_eq_cod foamationImage_mem
    (foamRel_subset_invisibleRel hx)
    (fun mu u v ρ hu hv h hρ => mem_ideal_of_mem (fun s hs => hR mu u v ρ hu hv h hρ s hs)
      (diagramFoam_mem hρ)) hγ) hw

end FoamCat

end
