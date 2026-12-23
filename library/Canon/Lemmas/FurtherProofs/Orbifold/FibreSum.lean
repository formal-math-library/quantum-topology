/-
Sums of functions over the fibres of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Partition
import Canon.Lemmas.FurtherProofs.Orbifold.Uniformized

/-!
# Sums over the fibres

A smooth function with small support on the manifold over an orbifold has a sum over the fibres,
which is a smooth function on the orbifold.

## Main result

* `FurtherProofs.Orbifold.OrbifoldSpace.IsUniformized.exists_sum`
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

open OrbifoldSpace

/-- **A function with small support on the manifold** has a sum over the fibres, which is smooth. -/
theorem OrbifoldSpace.IsUniformized.exists_sum [T2Space X] {W : Set (Cover I X)}
    {s : Finset (Move I X)} (h : IsUniformized W s) {ψ : Cover I X → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ) ∞ ψ) (hc : HasCompactSupport ψ) (hs : tsupport ψ ⊆ W) :
    ∃ f : X → ℝ, IsSmoothFunction I f ∧ (∀ u ∈ W, f (proj u) = ∑ m ∈ s, ψ (move m u)) ∧
      support f ⊆ proj '' support ψ := by
  have hcont (m) (hm : m ∈ s) : ContinuousOn (move m) W :=
    (move m).continuousOn.mono (h.subset_source hm)
  set Ψ : Cover I X → ℝ := fun u => ∑ m ∈ s, ψ (move m u) with hΨ
  have hsm : ContMDiffOn I 𝓘(ℝ) ∞ Ψ W := contMDiffOn_finsetSum fun m hm =>
    hψ.comp_contMDiffOn ((contMDiffOn_move m).mono (h.subset_source hm))
  -- over regular points it is the sum over the fibre
  have hfib {u : Cover I X} (hu : u ∈ W ∩ regular) :
      Ψ u = ∑ᶠ v ∈ W ∩ proj ⁻¹' {proj u}, ψ v := by
    have h4 : W ∩ proj ⁻¹' {proj u} = ((fun m => move m u) '' s : Set (Cover I X)) := by
      refine (h.surjOn hu.1).antisymm ?_
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨h.mapsTo hm hu.1, proj_move m (h.subset_source hm hu.1)⟩
    rw [h4, finsum_mem_image (h.injOn hu.1 hu.2), finsum_mem_coe_finset]
  have hΨ2 {u v : Cover I X} (hu : u ∈ W) (hv : v ∈ W) (e : proj u = proj v) : Ψ u = Ψ v := by
    obtain ⟨m, hm, hmu⟩ := h.surjOn hu ⟨hv, e.symm⟩
    have h5 : EqOn Ψ (Ψ ∘ move m) (W ∩ regular) := fun w hw => by
      have hw' : move m w ∈ W ∩ regular :=
        ⟨h.mapsTo hm hw.1, (move_mem_regular_iff m (h.subset_source hm hw.1)).2 hw.2⟩
      rw [comp_apply, hfib hw, hfib hw', proj_move m (h.subset_source hm hw.1)]
    have h6 : EqOn Ψ (Ψ ∘ move m) W := h5.of_subset_closure hsm.continuousOn
      (hsm.continuousOn.comp (hcont m hm) (h.mapsTo hm)) inter_subset_left
      (dense_regular.open_subset_closure_inter h.isOpen)
    rw [h6 hu, comp_apply]
    exact congrArg Ψ hmu
  classical
  set f : X → ℝ := fun x => if h : ∃ u ∈ W, proj u = x then Ψ h.choose else 0 with hf
  have hfW {u : Cover I X} (hu : u ∈ W) : f (proj u) = Ψ u := by
    have h : ∃ v ∈ W, proj v = proj u := ⟨u, hu, rfl⟩
    exact (dif_pos h).trans (hΨ2 h.choose_spec.1 hu h.choose_spec.2)
  have hsupp : support f ⊆ proj '' support ψ := fun x hx => by
    have h7 : ∃ u ∈ W, proj u = x := by
      by_contra h
      exact hx (dif_neg h)
    obtain ⟨u, hu, rfl⟩ := h7
    rw [mem_support, hfW hu] at hx
    obtain ⟨m, hm, hm'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    exact ⟨move m u, hm', proj_move m (h.subset_source hm hu)⟩
  refine ⟨f, fun z => ?_, fun u hu => hfW hu, hsupp⟩
  by_cases hz : ∃ u ∈ W, proj u = proj z
  · obtain ⟨u, hu, huz⟩ := hz
    obtain ⟨g, hg, hgz, hgs, hgp⟩ := exists_between huz.symm
    have h7 : f ∘ proj =ᶠ[𝓝 z] Ψ ∘ g := by
      have h8 : ∀ᶠ w in 𝓝 z, g w ∈ W :=
        (g.continuousAt hg).eventually_mem (h.isOpen.mem_nhds (hgz ▸ hu))
      filter_upwards [h8, g.open_source.mem_nhds hg] with w hw hw'
      rw [comp_apply, comp_apply, ← hfW hw, hgp w hw']
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h7
    exact ContMDiffAt.comp z (hsm.contMDiffAt (h.isOpen.mem_nhds (hgz ▸ hu)))
      (hgs.contMDiffAt (g.open_source.mem_nhds hg))
  · have h9 : IsClosed (proj '' tsupport ψ) := (hc.isCompact.image continuous_proj).isClosed
    have h10 : proj z ∉ proj '' tsupport ψ := by
      rintro ⟨u, hu, huz⟩
      exact hz ⟨u, hs hu, huz⟩
    refine ContMDiffAt.congr_of_eventuallyEq (contMDiffAt_const (c := 0)) ?_
    filter_upwards [continuous_proj.continuousAt.eventually_mem (h9.isOpen_compl.mem_nhds h10)]
      with w hw
    exact notMem_support.1 fun h => hw (image_mono (subset_tsupport ψ) (hsupp h))

end FurtherProofs.Orbifold
