/-
The structures of the data are an open set around the complex structure.
-/
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Sutured.Floer

/-!
# The structures are an open neighbourhood of `Sym(j)`

Among the almost complex structures that are multiplication by `i` on the open set `V` of the
data, those that tame the product form off `V` form an open set, because only a compact set of
tuples lies over the complement of `V`.  The complex structure `Sym(j)` is one of them.

## Main results

* `FloerTheory.SuturedPath.complexStructure_mem_structures`.
* `FloerTheory.SuturedPath.structures_mem_nhdsWithin`: openness at every structure of the data.
* `FloerTheory.SuturedPath.exists_isOpen_inter_eq`: the open neighbourhood of `Sym(j)`.
* `FloerTheory.SuturedPath.const_mem_paths`: constant paths at structures of the data are paths.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer

noncomputable section

namespace FloerTheory.SuturedPath

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b : Fin d → Set S} (T : Sutured.SurfaceFloerData a b)

/-- The complex structure of the symmetric product is a structure of the data. -/
theorem complexStructure_mem_structures :
    complexStructure (SymmetricProductSpace S d) ∈ T.structures := by
  obtain ⟨F, hF⟩ := T.exists_isNearlySymmetric
  exact ⟨hF.1, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hF.1.2.2.2.1 T.metric⟩

/-- The constant path at a structure of the data is a path of the data. -/
theorem const_mem_paths {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hF : F ∈ T.structures) : (fun _ => F) ∈ T.paths :=
  ⟨⟨hF.2, fun _ _ => hF⟩, fun _ => rfl⟩

/-- Near a structure of the data, every almost complex structure that is multiplication by `i`
on `V` is a structure of the data. -/
theorem structures_mem_nhdsWithin
    {F₀ : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (h₀ : F₀ ∈ T.structures) :
    T.structures ∈ 𝓝[{F | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => F) ∧
      ∀ x ∈ T.nearDiagonal, ∀ v : Fin d → ℂ, F x v = Complex.I • v}] F₀ := by
  obtain ⟨-, -, hopen, hdiag, -⟩ := h₀.1
  obtain ⟨K, hK, hKV⟩ := T.exists_compact
  have hc : IsCompact ((SymmetricProductSpace.mk : (Fin d → S) → _) ⁻¹' T.nearDiagonal)ᶜ := by
    refine (isCompact_univ_pi fun _ : Fin d => hK).of_isClosed_subset
      (hopen.preimage SymmetricProductSpace.mk.continuous).isClosed_compl fun p hp k _ => ?_
    by_contra hk
    exact hp (hKV p ⟨k, hk⟩)
  have hev := FloerAnalysis.eventually_isNearlySymmetricPathFor_of_isCompact hc hdiag h₀.2
  let ι : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) →
      EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) := fun F _ => F
  have hι : Continuous ι := continuous_induced_dom
  have ht : Tendsto ι
      (𝓝[{F | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => F) ∧
        ∀ x ∈ T.nearDiagonal, ∀ v : Fin d → ℂ, F x v = Complex.I • v}] F₀)
      (𝓝[FloerAnalysis.PathSpace.smoothPaths (Fin d → ℂ)
        (FloerAnalysis.structureValues T.nearDiagonal)] ι F₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(hι.tendsto F₀).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun F hF =>
        FloerAnalysis.mem_smoothPaths_iff.2 ⟨hF.1, fun _ _ => hF.2⟩⟩
  exact mem_of_superset (ht.eventually hev) fun F hF => ⟨h₀.1, hF⟩

/-- The structures of the data are an open neighbourhood of `Sym(j)` among the almost complex
structures that are multiplication by `i` on `V`. -/
theorem exists_isOpen_inter_eq :
    ∃ U : Set (EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      IsOpen U ∧ complexStructure (SymmetricProductSpace S d) ∈ U ∧
        U ∩ {F | IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => F) ∧
          ∀ x ∈ T.nearDiagonal, ∀ v : Fin d → ℂ, F x v = Complex.I • v} = T.structures := by
  set A := {F : EndomorphismField 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (fun _ => F) ∧
      ∀ x ∈ T.nearDiagonal, ∀ v : Fin d → ℂ, F x v = Complex.I • v}
  have hU : T.structures ⊆ interior {F | F ∈ A → F ∈ T.structures} := fun F hF =>
    mem_interior_iff_mem_nhds.2 (mem_inf_principal.1 (structures_mem_nhdsWithin T hF))
  refine ⟨_, isOpen_interior, hU (complexStructure_mem_structures T),
    Subset.antisymm (fun F hF => ((interior_subset hF.1 : F ∈ A → F ∈ T.structures)) hF.2)
      fun F hF => ⟨hU hF, hF.2.1, hF.2.2.1 0 ⟨le_rfl, zero_le_one⟩⟩⟩

end FloerTheory.SuturedPath
