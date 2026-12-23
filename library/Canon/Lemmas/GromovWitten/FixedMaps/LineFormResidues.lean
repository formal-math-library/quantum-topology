/-
Residues of the regular differentials with values in a pulled back line bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineAction

/-!
# Residues of regular differentials with values in a line bundle

## Main results

* `GromovWitten.FixedMaps.exists_hasSimpleResidue_of_mem_lineForms`: there is a residue at every
  point, which is zero off the nodes.
* `GromovWitten.FixedMaps.eq_zero_off_finite_of_mem_lineForms`: a differential is given by its
  values off a finite set.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [Finite κ]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ}

/-- A regular differential with values in a line bundle has a residue at every point. -/
theorem exists_hasSimpleResidue_of_mem_lineForms (hφ : Continuous φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) {θ : Bool → atlas ℂ Y → ℂ → ℂ}
    (hθ : θ ∈ lineForms node φ l) {b : Bool} {y : Y} (hy : φ y ≠ framePole b) :
    ∃ r, HasSimpleResidue (θ b) y r ∧ (y ∉ branches node → r = 0) := by
  by_cases hb : y ∈ branches node
  · obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := hb
    · exact (hθ.2.2 b k hy).imp fun r h => ⟨h.1, fun h' => absurd (.inl ⟨k, rfl⟩) h'⟩
    · obtain ⟨r, h⟩ := hθ.2.2 b k (hn k ▸ hy)
      exact ⟨-r, h.2, fun h' => absurd (.inr ⟨k, rfl⟩) h'⟩
  · refine ⟨0, ?_, fun _ => rfl⟩
    have h1 := (analyticAt_of_mem_lineForms hφ hθ (b := b) (e := ⟨_, chart_mem_atlas ℂ y⟩)
      (z := chartAt ℂ y y) ⟨mem_chart_target ℂ y, by
        rw [mem_preimage, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)]
        exact not_or.2 ⟨hb, hy⟩⟩).continuousAt.tendsto
    have h2 := ((continuous_sub_right (chartAt ℂ y y)).tendsto _).mul h1
    rw [sub_self, zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds

/-- A regular differential with values in a line bundle is zero if it is so off a finite set. -/
theorem eq_zero_off_finite_of_mem_lineForms (hφ : Continuous φ) {θ : Bool → atlas ℂ Y → ℂ → ℂ}
    (hθ : θ ∈ lineForms node φ l) {S : Set Y} (hS : S.Finite)
    (h : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S → θ b e z = 0) : θ = 0 := by
  funext b e z
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (formPoles node φ b)ᶜ
  · have hc := (analyticAt_of_mem_lineForms hφ hθ hz).continuousAt.tendsto
    refine tendsto_nhds_unique (hc.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz.1).preimage_mem_nhds
      ((hS.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz.1), self_mem_nhdsWithin]
      with w h1 h2 h3
    exact (h b e w h2 fun h4 => h1 ⟨h4, fun h5 => h3 (e.1.symm.injOn h2 hz.1 h5)⟩).symm
  · exact (hθ.1 b e e).2.1 hz

end GromovWitten.FixedMaps
