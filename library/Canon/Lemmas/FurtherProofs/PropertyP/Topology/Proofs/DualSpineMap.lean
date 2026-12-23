/-
A map to the circle next to a side, extended along a level and dual there to a given map.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.PairingPower
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Levels
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.ConnectedPart
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SpineMap

/-!
# Dual maps along a level

In the context of a hierarchy a map to the circle next to the side extends along the level `-1` of
the turning map `E`.  Multiplied by a power of a map that is `1` next to the side, the extension is
dual to the map `b` on both closures of the level.  So it winds along a closed curve in the level.

## Main results

* `FurtherProofs.PropertyP.IsContext.exists_spineMap`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {h : N → ℝ} {a b E χ : N → ℂ} {J : S × ℝ → N} {ρ : ℝ} {U : Set N}

/-- **A map along the level that is dual to `b` on both of its closures.** -/
theorem IsContext.exists_spineMap (o : Manifold.Orientation (𝓡 2) S) (hc : IsContext h a b E)
    (hJ : IsCollar E J ρ) (hρ : ρ ≤ Real.pi) (hU : IsOpen U) (hhU : {x | 0 ≤ h x} ⊆ U)
    (hχ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ U) (hχ1 : ∀ x ∈ U, ‖χ x‖ = 1) :
    ∃ (H : N → ℝ) (φ : ℝ → N → N) (f : N → ℂ) (c : ℝ → N) (n : ℤ), IsSlowFlow H E φ ∧
      (∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, H y = 1 ∧ f y = χ y) ∧
      (∀ y, (H y = 0 → E y = -1) → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y ∧ ‖f y‖ = 1) ∧
      |circlePairing o (fun s => f (φ Real.pi (J (s, 0))))
        fun s => b (φ Real.pi (J (s, 0)))| = 1 ∧
      |circlePairing o (fun s => f (φ (-Real.pi) (J (s, 0))))
        fun s => b (φ (-Real.pi) (J (s, 0)))| = 1 ∧
      IsClosedCurve {x | h x < 0 ∧ E x = -1} c ∧ n ≠ 0 ∧ HasDegree f c n := by
  have hh := hc.isCompactSide.contMDiff.continuous
  obtain ⟨c, β, hcs, hc1, hcside, hcreg, hβ, hβi, hβr, hβb⟩ := hc.exists_dual
  -- distances from the side
  obtain ⟨ε, hε, hεO⟩ := exists_subset_of_le (f := fun x => -h x) hh.neg
    (hU.inter (isOpen_interior (s := {y | b y = 1 ∧ c y = 1}))) fun x hx => by
      have h0 : 0 ≤ h x := by linarith
      refine ⟨hhU h0, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [hc.eventually_eq_one x h0, hcside x h0] with y h1 h2
      exact ⟨h1.2, h2⟩
  obtain ⟨W, ε', hε', hW, hWε, hWc, hWE⟩ :=
    hc.toTurnsOutside.exists_isPreconnected hc.isPreconnected_level hε
  obtain ⟨d, hd, hflow⟩ := hc.toTurnsOutside.exists_slowFlow
  obtain ⟨δ, hδ, hδd, hδε, hδε'⟩ : ∃ δ > 0, δ ≤ d ∧ 3 * δ ≤ ε ∧ 3 * δ ≤ ε' := by
    refine ⟨min d (min ε ε' / 3), by positivity, min_le_left _ _, ?_, ?_⟩
    · linarith [min_le_right d (min ε ε' / 3), min_le_left ε ε']
    · linarith [min_le_right d (min ε ε' / 3), min_le_right ε ε']
  obtain ⟨H, φ, hφ, hH0, hH1⟩ := hflow δ ⟨hδ, hδd⟩
  have hj := hφ.isLevelClosure hJ hρ
  have hj' := (hφ.reverse.isLevelClosure (hJ.reverse hρ) hρ).of_conj
  simp only [neg_zero] at hj'
  set j : S → N := fun s => φ Real.pi (J (s, 0))
  set j' : S → N := fun s => φ (-Real.pi) (J (s, 0))
  have hW0 : ∀ y ∈ W, H y = 0 := fun y hy => (hH0 y).2 (by linarith [hWε y hy])
  have hO : ∀ y, -ε ≤ h y → y ∈ U ∧ ∀ᶠ z in 𝓝 y, b z = 1 ∧ c z = 1 := fun y hy => by
    have h1 := hεO y (by linarith)
    exact ⟨h1.1, mem_interior_iff_mem_nhds.1 h1.2⟩
  -- the extension along the level
  obtain ⟨G, hG, hGχ, hG0⟩ := hj.exists_extension o hW hW0 hWc hU hχ hχ1
    (P := {y | -3 * δ < h y}) (Q := {y | -2 * δ ≤ h y}) (isOpen_lt continuous_const hh)
    (fun y hy => (hO y (by linarith [mem_ofPred_eq.mp hy])).1)
    (disjoint_left.2 fun y hy hyW => by linarith [mem_ofPred_eq.mp hy, hWε y hyW])
    (isClosed_le continuous_const hh) (fun y hy => by
      have : -2 * δ ≤ h y := hy
      show -3 * δ < h y
      linarith) (fun y hy => (hH0 y).2 (not_le.1 hy).le) fun y hy => by
      rcases le_or_gt (h y) (-ε) with h1 | h1
      · exact Or.inl (hWE y h1 hy)
      · exact Or.inr (hO y h1.le).1
  have hr : ∀ y, G y ≠ 0 → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (fun y => ‖G y‖⁻¹ • G y) y := fun y hy =>
    (((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id).contMDiffAt.comp y
      (hG y)
  have hr1 : ∀ y, G y ≠ 0 → ‖‖G y‖⁻¹ • G y‖ = 1 := fun y hy => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hGj : ∀ s, G (j s) ≠ 0 := fun s => hG0 _ (hj.apply_eq s)
  -- a power of the dual map
  have hb := hc.contMDiff_right
  obtain ⟨m, hm⟩ := exists_int_circlePairing_eq o (f := fun s => ‖G (j s)‖⁻¹ • G (j s)) (b := b ∘ j)
    (fun s => (hr _ (hGj s)).comp s (hj.contMDiff s)) (fun s => hr1 _ (hGj s))
    (hb.comp hj.contMDiff) fun s => hc.norm_right _
  have hcH : ∀ y, c y = -1 → ∀ᶠ z in 𝓝 y, H z = 0 := fun y hy => by
    have h1 : h y < -2 * δ := by
      by_contra h1
      have h2 := (hO y (by linarith)).2.self_of_nhds.2
      rw [hy] at h2
      norm_num at h2
    filter_upwards [hh.continuousAt.eventually_lt_const h1] with z hz
    exact (hH0 z).2 hz.le
  obtain ⟨hcr, γ, hγ, hγi, hγr, hγb⟩ := hj.exists_curve hc.contMDiff hcs hcH hcreg hβ hβi hβr hβb
  have hp := abs_circlePairing_eq o (hcs.comp hj.contMDiff) (fun s => hc1 _)
    (hb.comp hj.contMDiff) (fun s => hc.norm_right _) hcr hγ hγi hγr hγb
  rw [Int.cast_one, abs_one] at hp
  obtain ⟨q, hq, hq1, hq0, hpq⟩ := exists_circlePairing_mul_eq_one o (hcs.comp hj.contMDiff)
    (fun s => hc1 _) (hb.comp hj.contMDiff) (fun s => hc.norm_right _)
    (fun s => (hr _ (hGj s)).comp s (hj.contMDiff s)) (fun s => hr1 _ (hGj s)) hm hp
  -- the map
  set f : N → ℂ := fun y => ‖G y‖⁻¹ • G y * q (c y)
  have hf : ∀ y, (H y = 0 → E y = -1) → ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f y ∧ ‖f y‖ = 1 := by
    intro y hy
    refine ⟨(contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt.comp y
      ((hr y (hG0 y hy)).prodMk_space (hq.comp_contMDiff hcs y)), ?_⟩
    rw [norm_mul, hr1 y (hG0 y hy), hq1 _ (hc1 y), one_mul]
  have hfj : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f ∘ j) := fun s =>
    (hf _ (hj.apply_eq s)).1.comp s (hj.contMDiff s)
  have hfj' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f ∘ j') := fun s =>
    (hf _ (hj'.apply_eq s)).1.comp s (hj'.contMDiff s)
  have hbC : ∀ y ∉ {y | h y ≤ -ε}, b =ᶠ[𝓝 y] fun _ => 1 := fun y hy =>
    (hO y (not_le.1 hy).le).2.mono fun z hz => hz.1
  have hCW : ∀ y ∈ {y | h y ≤ -ε}, H y = 0 ∧ (E y = -1 → y ∈ W) := fun y hy =>
    ⟨(hH0 y).2 (by linarith [mem_ofPred_eq.mp hy]), hWE y hy⟩
  have hC : IsClosed {y | h y ≤ -ε} := isClosed_le hh continuous_const
  obtain ⟨σ, hσ, hσ1⟩ := hj.exists_sign o hj' hW hW0 hWc hC hCW hb hc.norm_right hbC
  have hσf := hσ1 f hfj (fun s => (hf _ (hj.apply_eq s)).2) hfj' fun s => (hf _ (hj'.apply_eq s)).2
  have hpf : circlePairing o (f ∘ j) (b ∘ j) = 1 := hpq
  -- the curve
  obtain ⟨κ, n, hκ, hn, θ, hθ⟩ := exists_hasDegree_of_circlePairing_ne_zero o
    (hW.preimage hj.contMDiff.continuous) (hj.isPreconnected_preimage hW0 hWc)
    (hC.preimage hj.contMDiff.continuous)
    (fun s hs => (hCW _ hs).2 (hj.apply_eq s (hCW _ hs).1)) hfj (fun s => (hf _ (hj.apply_eq s)).2)
    (hb.comp hj.contMDiff) (fun s => hc.norm_right _)
    (fun s hs => hj.contMDiff.continuous.continuousAt.eventually (hbC _ hs)) (by rw [hpf]; simp)
  refine ⟨H, φ, f, j ∘ κ, n, hφ, fun x hx => ?_, hf, ?_, ?_, ⟨hj.contMDiff.continuous.comp
    hκ.continuous, fun t => congrArg j (hκ.periodic t), fun t => ?_⟩, hn, θ, hθ⟩
  · filter_upwards [hh.continuousAt.eventually_const_lt (show -δ < h x by linarith),
      (hO x (by linarith)).2, hU.mem_nhds (hhU hx)] with y hy hy1 hyU
    refine ⟨(hH1 y).2 hy.le, ?_⟩
    simp only [f, hGχ y (show -2 * δ ≤ h y by linarith), hχ1 y hyU, hy1.2, hq0]
    simp
  · exact (congrArg abs hpf).trans abs_one
  · have h1 := congrArg abs hσf
    rw [hpf, abs_mul, hσ, one_mul, abs_one] at h1
    exact h1.symm
  · have h1 := hκ.mem t
    exact ⟨(hWε _ h1).trans (by linarith), hj.apply_eq _ (hW0 _ h1)⟩

end FurtherProofs.PropertyP

end
