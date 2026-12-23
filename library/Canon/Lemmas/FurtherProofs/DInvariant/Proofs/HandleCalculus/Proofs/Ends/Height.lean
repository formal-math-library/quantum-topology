import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Ends.Flow
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SmallFacts.Proofs.CriticalPoints

/-!
# Standard ends from a proper height

A smooth field along which a proper height changes at bounded rate is complete: on bounded times
its orbits from a compact set stay between two levels.  So a manifold with a proper height and,
near the ends, a field along which it increases at rate one has standard ends: extend the field
by a partition of unity; its rate is bounded.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.exists_isFlowOf_of_abs_differential_le`: completeness;
* `FurtherProofs.DInvariant.HandleCalculus.exists_ends_of_height`: the standard ends of a proper
  height. -/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.HandleCalculus

open FurtherProofs.DInvariant

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] {h : M → ℝ} {X : M → EuclideanSpace ℝ (Fin n)}

/-- **Completeness.**  A smooth field along which a proper height changes at bounded rate has a
flow. -/
theorem exists_isFlowOf_of_abs_differential_le
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hprop : Tendsto (fun x => |h x|) (cocompact M) atTop)
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {L : ℝ} (hle : ∀ x, |differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x)| ≤ L) : ∃ φ, IsFlowOf φ X := by
  have hc := hh.continuous
  have hcpt : ∀ c, IsCompact {x | |h x| ≤ c} := fun c => by
    obtain ⟨K, hK, hKh⟩ := mem_cocompact.1 (hprop.eventually_gt_atTop c)
    exact hK.of_isClosed_subset (isClosed_le hc.abs continuous_const)
      fun x hx => by_contra fun hxK =>
        not_lt.2 (show |h x| ≤ c from hx) (show c < |h x| from hKh hxK)
  refine exists_isFlowOf_of_agree hX fun S hS T => ?_
  obtain ⟨r, hr⟩ := (hS.image hc.abs).bddAbove
  have hR : 0 < |r| + |L| * |T| + 1 := by positivity
  let β : ContDiffBump (0 : ℝ) := ⟨|r| + |L| * |T| + 1, |r| + |L| * |T| + 2, hR, by linarith⟩
  have hχ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => β (h x) := β.contDiff.contMDiff.comp hh
  have hY := hχ.smul_section hX
  have hY0 : ∀ x ∉ {x | |h x| ≤ |r| + |L| * |T| + 2}, β (h x) • X x = 0 := fun x hx => by
    have : β (h x) = 0 := β.zero_of_le_dist (by simpa using (not_le.1 hx).le)
    rw [this, zero_smul]
  obtain ⟨ψ, h0, hadd, hcurve, -⟩ := exists_flow_of_eq_zero hY (hcpt _) hY0
  have hψ : IsFlowOf ψ fun x => β (h x) • X x :=
    ⟨contMDiff_flow_of_eq_zero hY h0 hcurve (hcpt _) hY0, h0, hadd, hcurve⟩
  refine ⟨_, ψ, hψ, fun x hx t ht => ?_⟩
  have hd : ∀ s, HasDerivAt (fun s => h (ψ s x))
      (differential (𝓡 n) 𝓘(ℝ, ℝ) h (ψ s x) (β (h (ψ s x)) • X (ψ s x))) s :=
    fun s => hψ.hasDerivAt_comp (hh.mdifferentiable (by simp)) x s
  have hb : ∀ s, ‖deriv (fun s => h (ψ s x)) s‖ ≤ |L| := fun s => by
    rw [(hd s).deriv, map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg β.nonneg]
    exact (mul_le_of_le_one_left (abs_nonneg _) β.le_one).trans ((hle _).trans (le_abs_self L))
  have hmv := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun s _ => (hd s).differentiableAt) (fun s _ => hb s) (mem_univ (0 : ℝ)) (mem_univ t)
  rw [hψ.map_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at hmv
  have hβ : β (h (ψ t x)) = 1 := by
    refine β.one_of_mem_closedBall (Metric.mem_closedBall.2 ?_)
    rw [dist_zero_right, Real.norm_eq_abs]
    show |h (ψ t x)| ≤ |r| + |L| * |T| + 1
    have h1 : |h x| ≤ |r| := (hr (mem_image_of_mem _ hx)).trans (le_abs_self r)
    have h2 := abs_sub_abs_le_abs_sub (h (ψ t x)) (h x)
    linarith [mul_le_mul_of_nonneg_left (ht.trans (le_abs_self T)) (abs_nonneg L)]
  rw [hβ, one_smul]

/-- A proper height with a field on an open neighbourhood of the ends along which it increases at
rate one gives standard ends with that field. -/
theorem exists_ends_of_height [SigmaCompactSpace M]
    (hh : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ h) (hprop : Tendsto (fun x => |h x|) (cocompact M) atTop)
    {O : Set M} (hO : IsOpen O) (hOc : O ∈ cocompact M) {Y : M → EuclideanSpace ℝ (Fin n)}
    (hY : ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 n) M)) O)
    (hrate : ∀ x ∈ O, differential (𝓡 n) 𝓘(ℝ, ℝ) h x (Y x) = 1) :
    ∃ E : Ends n M, E.height = h ∧ ∀ᶠ x in cocompact M, E.field x = Y x := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨K, hK, hKO⟩ := mem_cocompact.1 hOc
  obtain ⟨C, hC, hKC⟩ := exists_compact_superset hK
  let t : (x : M) → Set (TangentSpace (𝓡 n) x) := fun x => {v | x ∉ C → v = Y x}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b _ _ hab hxC => by
    rw [hu hxC, hv hxC]
    exact Convex.combo_self hab (Y x)
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 n) (n := ⊤)
    (TangentSpace (𝓡 n) : M → Type _) t ht fun x₀ => by
    by_cases hx₀ : x₀ ∈ K
    · exact ⟨interior C, isOpen_interior.mem_nhds (hKC hx₀), fun _ => 0,
        (Bundle.contMDiff_zeroSection ℝ (F := EuclideanSpace ℝ (Fin n)) (IB := 𝓡 n) (n := ∞)
          (TangentSpace (𝓡 n) : M → Type _)).contMDiffOn,
        fun y hy hyC => absurd (interior_subset hy) hyC⟩
    · exact ⟨O, hO.mem_nhds (hKO hx₀), fun x => Y x, hY, fun y _ _ => rfl⟩
  let X : M → EuclideanSpace ℝ (Fin n) := fun x => s x
  have hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M) :=
    s.contMDiff
  have hone : ∀ x ∉ C, differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) = 1 := fun x hx =>
    (congrArg (differential (𝓡 n) 𝓘(ℝ, ℝ) h x) (hs x hx)).trans
      (hrate x (hKO fun hk => hx (interior_subset (hKC hk))))
  obtain ⟨L, hL⟩ := (hC.image (SmallFacts.contMDiff_differential_apply hh
      hX).continuous.abs).bddAbove
  obtain ⟨φ, hφ⟩ := exists_isFlowOf_of_abs_differential_le (L := max L 1) hh hprop hX fun x => by
    by_cases hx : x ∈ C
    · exact (hL (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · rw [hone x hx, abs_one]
      exact le_max_right _ _
  refine ⟨⟨h, X, φ, hh, hX, hφ, hprop, ?_⟩, rfl,
    mem_of_superset hC.compl_mem_cocompact fun x hx => hs x hx⟩
  filter_upwards [hC.compl_mem_cocompact] with x hx
  rw [hone x hx]
  exact one_pos

end FurtherProofs.DInvariant.HandleCalculus

end
