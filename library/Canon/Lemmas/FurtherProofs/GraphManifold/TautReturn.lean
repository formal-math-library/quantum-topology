/-
In a taut foliation every leaf of the universal cover lies below a translate of itself.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafSpace
import Canon.Lemmas.Topology.Pseudogroup.TransverseDirection

/-!
# Returning leaves of a taut foliation

A co-oriented foliation is taut if every leaf meets a closed transversal.  Lifted to the universal
cover, the transversal runs upwards from each leaf to a translate of this leaf.

## Main results

* `IsCoorientation.exists_isUpPath`: through each point of a closed transversal there is an
  upward loop that runs along it.
* `LeafSpace.exists_isBelow_smul`: every leaf of the universal cover lies below a translate.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)}

/-- A curve that crosses upwards and returns to its first point is an upward loop. -/
theorem exists_isUpPath_of_crossesUpward {γ : ℝ → Y} (hc : Continuous γ) (hγ : CrossesUpward S γ)
    {t : ℝ} (ht : γ (t + 1) = γ t) :
    ∃ p : Path (γ t) (γ t), IsUpPath S p ∧ range p ⊆ range γ := by
  refine ⟨⟨⟨fun s => γ (t + s), by fun_prop⟩, by simp, by simpa using ht⟩, fun s φ hφ hs => ?_,
    range_subset_iff.2 fun s => mem_range_self _⟩
  obtain ⟨δ, hδ, hm⟩ := hγ (t + s) φ hφ hs
  refine ⟨(fun r : I => t + (r : ℝ)) ⁻¹' Ioo (t + s - δ) (t + s + δ),
    (by fun_prop : Continuous fun r : I => t + (r : ℝ)).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by linarith) (by linarith)), fun a ha b hb hab => ?_⟩
  exact hm ha hb (by simpa using hab)

/-- Through each point of a closed transversal of a co-oriented foliation there is an upward loop
that runs along the transversal. -/
theorem IsCoorientation.exists_isUpPath (hS : IsCoorientation F S) {γ : ℝ → Y}
    (hγ : IsClosedTransversal F γ) (t : ℝ) :
    ∃ p : Path (γ t) (γ t), IsUpPath S p ∧ range p ⊆ range γ := by
  rcases hγ.crossesUpward_or hS.subset_charts hS.exists_mem_source hS.preserves with h | h
  · exact exists_isUpPath_of_crossesUpward hγ.1 h (hγ.2.1 t)
  · have hn : (fun s => γ (-s)) (-t) = γ t := by simp
    have h1 : (fun s => γ (-s)) (-t + 1) = (fun s => γ (-s)) (-t) := by
      simpa [sub_eq_neg_add] using hγ.2.1.sub_eq t
    obtain ⟨p, hp, hr⟩ := exists_isUpPath_of_crossesUpward (hγ.1.comp continuous_neg) h h1
    refine ⟨p.cast hn.symm hn.symm, hp, hr.trans ?_⟩
    rintro _ ⟨s, rfl⟩
    exact mem_range_self _

/-- **Leaves return.**  In a taut co-oriented foliation every leaf of the universal cover lies below
a translate of itself. -/
theorem LeafSpace.exists_isBelow_smul {x : Y} (hS : IsCoorientation F S)
    (hF : IsTopologicallyTaut F) (l : LeafSpace F x) :
    ∃ g : FundamentalGroup Y x, IsBelow S l (g • l) := by
  obtain ⟨⟨y, q⟩, rfl⟩ := Quot.exists_rep l
  obtain ⟨γ, hγ, t, ht⟩ := hF y
  obtain ⟨γ', hγ', ⟨s, rfl⟩, -⟩ := hγ.exists_through ht
  obtain ⟨p, hp, -⟩ := hS.exists_isUpPath hγ' s
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  refine ⟨FundamentalGroup.fromPath (.mk ((q.trans p).trans q.symm).symm), γ' s, γ' s, .mk q, p, hp,
    rfl, congrArg (mk F) ?_⟩
  show Path.Homotopic.Quotient.trans (.mk ((q.trans p).trans q.symm).symm.symm) (.mk q) = _
  rw [Path.symm_symm, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

end FurtherProofs.GraphManifold
