/-
Conformal blocks through the rational functions of a curve.
-/
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.Expansion

/-!
# Global functions are rational

For distinct places with uniformisers the functions holomorphic off the places and meromorphic at
them are the values of the rational functions regular off the places.  So the relations which
define the conformal blocks are those of the rational functions.

## Main definitions

* `StackVerlinde.Bridge.insertionData`: distinct places with uniformisers as marked points.

## Main results

* `StackVerlinde.Bridge.mem_expansions_iff`: the expansions of the global functions.
* `StackVerlinde.Bridge.conformalRelations_eq_span`: the relations.
-/

open Filter Set AlgebraicSet CurveField CurveField.Complex CFT LieAlgebra
open scoped Topology Manifold ContDiff TensorProduct

noncomputable section

namespace StackVerlinde.Bridge

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K] {ι : Type*}

/-- Distinct places with uniformisers as marked points with coordinates. -/
def insertionData (p : ι ↪ Surface K) {π : ι → K} (hπ : ∀ i, ord (p i).place (π i) = 1) :
    InsertionData (Surface K) ι :=
  ⟨(p, fun i => coordinate (p i) (hπ i)), fun i =>
    ⟨coordinate_mem_maximalAtlas (hπ i), (coordinate_spec (hπ i)).1, (coordinate_spec (hπ i)).2.1⟩⟩

variable {p : ι ↪ Surface K} {π : ι → K} {hπ : ∀ i, ord (p i).place (π i) = 1}
  {ε : ι → K →+* LaurentSeries ℂ}

/-- **Global functions are rational**: their expansions are those of the rational functions
regular off the points. -/
theorem mem_expansions_iff [Finite ι] (hε : ∀ i, IsExpansion (p i) (π i) (ε i))
    {c : ι → LaurentSeries ℂ} : c ∈ (insertionData p hπ).expansions ↔
      ∃ f : K, (∀ y ∉ range p, f ∈ y.place.ring) ∧ ∀ i, c i = ε i f := by
  constructor
  · rintro ⟨F, hF, hc⟩
    obtain ⟨f, hf⟩ := exists_eventuallyEq_value
      ((insertionData p hπ).meromorphicOn_of_expansion hF hc) (finite_range p).toFinset
      fun x hx => hF x fun h => hx ((finite_range p).mem_toFinset.2 h)
    refine ⟨f, fun y hy => ?_, fun i => (hc i).eq_series (((hε i).isExpansionAtZero (hπ i) f
      ).of_eventuallyEq ((tendsto_coordinate_symm (hπ i)).eventually ((hf (p i)).symm)))⟩
    rcases eq_or_ne f 0 with rfl | hf0
    · exact zero_mem _
    refine mem_ring_of_ord_nonneg _ (ord_nonneg_of_tendsto hf0 (c := F y) ?_)
    exact (((hF y hy).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hf y)).comp
      (StableMappingClass.Moduli.tendsto_chartAt_symm_punctured y)
  · rintro ⟨f, hf, hc⟩
    exact ⟨fun y => value y f, fun y hy => mdifferentiableAt_value (hf y hy), fun i =>
      hc i ▸ (hε i).isExpansionAtZero (hπ i) f⟩

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {κ : LinearMap.BilinForm ℂ g}
  {hκ : κ.lieInvariant g} {hκs : κ.IsSymm} {ℓ : ℂ} [Fintype ι] [DecidableEq ι]
  {H : ι → Type*} [∀ i, AddCommGroup (H i)] [∀ i, Module ℂ (H i)]

/-- **The relations of the conformal blocks** are those of the rational functions. -/
theorem conformalRelations_eq_span (hε : ∀ i, IsExpansion (p i) (π i) (ε i))
    (ρ : ∀ i, AffineLaurent.LevelModule hκ hκs ℓ (H i)) :
    conformalRelations (insertionData p hπ) ρ = Submodule.span ℂ
      {w | ∃ (x : g) (f : K) (v : ⨂[ℂ] i, H i), (∀ y ∉ range p, f ∈ y.place.ring) ∧
        w = ∑ i, PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i
          ((ρ i).toLieHom (AffineLaurent.loop hκ hκs (ε i f ⊗ₜ x)))) v} := by
  refine congrArg (Submodule.span ℂ) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨x, F, c, v, hF, hc, rfl⟩
    obtain ⟨f, hf, hcf⟩ := (mem_expansions_iff (hπ := hπ) hε).1 ⟨F, hF, hc⟩
    exact ⟨x, f, v, hf, by simp only [hcf]⟩
  · rintro ⟨x, f, v, hf, rfl⟩
    obtain ⟨F, hF, hc⟩ := (mem_expansions_iff (hπ := hπ) hε).2 ⟨f, hf, fun _ => rfl⟩
    exact ⟨x, F, _, v, hF, hc, rfl⟩

end StackVerlinde.Bridge
