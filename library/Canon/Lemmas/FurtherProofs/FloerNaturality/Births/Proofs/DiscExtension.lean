/-
Diffeomorphisms of surfaces less finitely many points that extend over the points.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Extension over finitely many discs

A diffeomorphism between two manifolds less finitely many points extends to the manifolds when near
each point it carries one smooth disc to another.

## Main results

* `FurtherProofs.FloerNaturality.exists_diffeomorph_of_discs`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ChartedSpace E X] [ChartedSpace E Y]
  {ι : Type*} [Finite ι] {d : ι → E → X} {d' : ι → E → Y}

/-- The discs miss the finitely many centres near zero, off zero. -/
theorem eventually_disc_notMem [T1Space X]
    (hd : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (d i) 0) (i : ι) :
    ∀ᶠ v in 𝓝[≠] 0, d i v ∉ range fun j => d j 0 := by
  have hfin : ((range fun j => d j 0) \ {d i 0}).Finite := (finite_range _).subset sdiff_subset
  have h1 : ∀ᶠ v in 𝓝 (0 : E), d i v ∈ ((range fun j => d j 0) \ {d i 0})ᶜ :=
    (hd i).contMDiffAt.continuousAt.eventually
      (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  obtain ⟨Φ, h0, hΦ⟩ := hd i
  have h2 : ∀ᶠ v in 𝓝 (0 : E), v ∈ Φ.source := Φ.open_source.mem_nhds h0
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, h2.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with v hv hvs hv0 hr
  refine hv ⟨hr, fun h => hv0 ?_⟩
  have h' : Φ v = Φ 0 := by rw [← hΦ hvs, ← hΦ h0]; exact h
  exact Φ.injOn hvs h0 h'

/-- A map that is smooth off the centres of the discs, and on each of them is a smooth disc off the
centre, has a smooth extension. -/
theorem exists_contMDiff_of_discs [T1Space X]
    (hd : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (d i) 0)
    (hd' : ∀ i, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (d' i) 0) {f : X → Y}
    (hf : ∀ x ∉ range fun i => d i 0, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x)
    (h : ∀ i, ∀ᶠ v in 𝓝[≠] 0, f (d i v) = d' i v) :
    ∃ Φ : X → Y, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ Φ ∧ ∀ x ∉ range fun i => d i 0, Φ x = f x := by
  classical
  let Φ : X → Y := fun x => if hx : ∃ i, d i 0 = x then d' hx.choose 0 else f x
  have hΦ : ∀ x ∉ range fun i => d i 0, Φ x = f x := fun x hx => dif_neg hx
  refine ⟨Φ, fun x => ?_, hΦ⟩
  by_cases hx : ∃ i, d i 0 = x
  · have hi := hx.choose_spec
    set i := hx.choose with hidef
    have hx0 : Φ x = d' i 0 := dif_pos hx
    have hl := hd i
    have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (d' i ∘ hl.localInverse) x := by
      rw [← hi]
      refine ContMDiffAt.comp _ ?_ hl.localInverse_contMDiffAt
      rw [hl.localInverse_left_inv hl.localInverse_mem_target]
      exact hd' i
    refine hc.congr_of_eventuallyEq ?_
    have hs : ∀ᶠ y in 𝓝 (d i 0), y ∈ hl.localInverse.source :=
      hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source
    have ht : Tendsto hl.localInverse (𝓝 (d i 0)) (𝓝 0) := by
      have h1 := hl.localInverse_contMDiffAt.continuousAt
      rwa [ContinuousAt, hl.localInverse_left_inv hl.localInverse_mem_target] at h1
    have hne := (eventually_nhdsWithin_iff.1 (h i)).and
      (eventually_nhdsWithin_iff.1 (eventually_disc_notMem hd i))
    rw [← hi]
    filter_upwards [hs, ht.eventually hne] with y hys hy
    have hy' : d i (hl.localInverse y) = y := hl.localInverse_right_inv hys
    rw [comp_apply]
    by_cases h0 : hl.localInverse y = 0
    · rw [h0, ← hy', h0, hi, hx0]
    · rw [← hy.1 h0, hy', hΦ y (hy' ▸ hy.2 h0)]
  · refine (hf x hx).congr_of_eventuallyEq ?_
    filter_upwards [(finite_range fun i => d i 0).isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hΦ y hy

variable (E) in
/-- The complement of finitely many points is dense. -/
theorem dense_compl_of_finite [Nontrivial E] [T1Space X] {A : Set X} (hA : A.Finite) :
    Dense Aᶜ := by
  have : ∀ x : X, (𝓝[≠] x).NeBot := fun x => ⟨fun h => by
    have hx : ({x} : Set X) ∈ 𝓝 x :=
      ((isOpen_singleton_iff_punctured_nhds x).2 h).mem_nhds rfl
    have := image_mem_map (m := extChartAt 𝓘(ℝ, E) x) hx
    rw [map_extChartAt_nhds, image_singleton] at this
    simp only [modelWithCornersSelf_coe, range_id, nhdsWithin_univ] at this
    obtain ⟨t, ht, hto, hxt⟩ := mem_nhds_iff.1 this
    exact not_isOpen_singleton (extChartAt 𝓘(ℝ, E) x x)
      ((subset_singleton_iff_eq.1 ht).resolve_left (nonempty_of_mem hxt).ne_empty ▸ hto)⟩
  rw [compl_eq_univ_sdiff]
  exact Dense.sdiff_finite dense_univ hA

/-- **A diffeomorphism between manifolds less finitely many points extends** when near each point it
carries one smooth disc to another. -/
theorem exists_diffeomorph_of_discs [Nontrivial E] [T2Space X] [T2Space Y]
    (hd : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (d i) 0)
    (hd' : ∀ i, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (d' i) 0) {f : X → Y} {g : Y → X}
    (hf : ∀ x ∉ range fun i => d i 0, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x)
    (hg : ∀ y ∉ range fun i => d' i 0, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g y)
    (hfm : MapsTo f (range fun i => d i 0)ᶜ (range fun i => d' i 0)ᶜ)
    (hgm : MapsTo g (range fun i => d' i 0)ᶜ (range fun i => d i 0)ᶜ)
    (hgf : LeftInvOn g f (range fun i => d i 0)ᶜ)
    (hfg : RightInvOn g f (range fun i => d' i 0)ᶜ)
    (h : ∀ i, ∀ᶠ v in 𝓝[≠] 0, f (d i v) = d' i v) :
    ∃ Φ : X ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ Y, (∀ x ∉ range fun i => d i 0, Φ x = f x) ∧
      ∀ i, Φ (d i 0) = d' i 0 := by
  obtain ⟨Φ, hΦ, hΦf⟩ := exists_contMDiff_of_discs hd (fun i => (hd' i).contMDiffAt) hf h
  obtain ⟨Ψ, hΨ, hΨg⟩ := exists_contMDiff_of_discs hd' (fun i => (hd i).contMDiffAt) hg fun i => by
    filter_upwards [h i, eventually_disc_notMem hd i] with v hv hv'
    rw [← hv, hgf hv']
  refine ⟨⟨⟨Φ, Ψ, fun x => ?_, fun y => ?_⟩, hΦ, hΨ⟩, hΦf, fun i => ?_⟩
  · refine congrFun (Continuous.ext_on (dense_compl_of_finite E (finite_range fun i => d i 0))
      (hΨ.continuous.comp hΦ.continuous) continuous_id fun x hx => ?_) x
    rw [comp_apply, hΦf x hx, hΨg _ (hfm hx), hgf hx, id]
  · refine congrFun (Continuous.ext_on (dense_compl_of_finite E (finite_range fun i => d' i 0))
      (hΦ.continuous.comp hΨ.continuous) continuous_id fun y hy => ?_) y
    rw [comp_apply, hΨg y hy, hΦf _ (hgm hy), hfg hy, id]
  · have : (𝓝[≠] (0 : E)).NeBot := Module.punctured_nhds_neBot ℝ E 0
    refine tendsto_nhds_unique (f := fun v => Φ (d i v)) (l := 𝓝[≠] (0 : E))
      ((hΦ.continuous.continuousAt.comp (hd i).contMDiffAt.continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds) ?_
    refine ((hd' i).contMDiffAt.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [h i, eventually_disc_notMem hd i] with v hv hv'
    rw [hΦf _ hv', hv]

end FurtherProofs.FloerNaturality

end
