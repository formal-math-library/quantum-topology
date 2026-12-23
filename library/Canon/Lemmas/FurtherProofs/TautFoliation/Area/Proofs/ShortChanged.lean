/-
The short orbits keep the least integral when the flow is changed a little.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Changed
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.ShortSystem
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Closures

/-!
# The short orbits of a changed flow

The feet of a system of transverse orbits have a neighbourhood without other crossings.  So a small
change of the flow off a closed set keeps a system of short orbits with the least integral.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_isOpen_feet`
* `FurtherProofs.TautFoliation.RimField.FlowBoxes.exists_forall_changed`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X] [T2Space X] [CompactSpace X]
  {C : X × ℝ → M.carrier}

/-- **The feet of a system of transverse orbits** have a neighbourhood without other crossings. -/
theorem IsFlowCollar.exists_isOpen_feet {H : LinearZeroFlow M}
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C) (hH : H.HasBranchesToExtrema)
    {σ u : M.carrier → M.carrier} (hu : IsOrbitSystem H σ u)
    (hbox : ∀ q ∈ H.zeros 1, ∃ e, IsCrossingBox H q (σ q) (u q) e) :
    ∃ W : Set X, IsOpen W ∧ Disjoint (closure W) (unboxedFeet H C) ∧
      (∀ q ∈ H.zeros 1, ∀ z t, C (z, t) = u q → z ∈ W) ∧
      ∀ q ∈ H.zeros 1, ∀ q' ∈ H.zeros 2, ∀ z ∈ W, z ∈ comingFrom C q → z ∈ goingTo C q' →
        ∃ t, C (z, t) = u q := by
  have hfoot : ∀ q : H.zeros 1, ∃ p : X × ℝ, C p = u q := fun q =>
    hC.mem_range_of_tendsto q.2 le_rfl (hu.bijOn.mapsTo q.2) le_rfl (hu.tendsto_atBot q q.2)
      (hu.tendsto_atTop q q.2)
  choose p hp using hfoot
  have hfrom : ∀ q : H.zeros 1, (p q).1 ∈ comingFrom C q := fun q => by
    have h1 := hu.tendsto_atBot q q.2
    rw [← hp q] at h1
    exact hC.tendsto_atBot_iff.1 h1
  have hto : ∀ q : H.zeros 1, (p q).1 ∈ goingTo C (σ q) := fun q => by
    have h1 := hu.tendsto_atTop q q.2
    rw [← hp q] at h1
    exact hC.tendsto_atTop_iff.1 h1
  -- other crossings are not near
  have hchart : ∀ q : H.zeros 1, ∃ V : Set X, IsOpen V ∧ (p q).1 ∈ V ∧ ∀ k ∈ H.zeros 1,
      ∀ k' ∈ H.zeros 2, ∀ z ∈ V, z ∈ comingFrom C k → z ∈ goingTo C k' → z = (p q).1 := fun q => by
    obtain ⟨e, he⟩ := hbox q q.2
    rw [← hp q] at he
    obtain ⟨c, -, hzc, hc0, hc1, hc2⟩ := hC.exists_chart q.2 (hu.bijOn.mapsTo q.2) he
    refine ⟨c.source, c.open_source, hzc, fun k hk k' hk' z hz h1 h2 => c.injOn hz hzc ?_⟩
    rw [hc0]
    ext i
    fin_cases i
    · exact (hc2 z hz).1 ⟨k', hk', h2⟩
    · exact (hc1 z hz).1 ⟨k, hk, h1⟩
  choose V hV hpV hVz using hchart
  have hQ := hC.isClosed_unboxedFeet hH
  have hF : (range fun q => (p q).1) ⊆ (⋃ q, V q) ∩ (unboxedFeet H C)ᶜ := by
    rintro _ ⟨q, rfl⟩
    refine ⟨mem_iUnion.2 ⟨q, hpV q⟩, fun ⟨k, _, k', _, h1, h2, h3⟩ => ?_⟩
    obtain ⟨e, he⟩ := hbox q q.2
    rw [← hp q] at he
    rw [tendsto_nhds_unique h1 (hfrom q), tendsto_nhds_unique h2 (hto q)] at h3
    exact h3 _ e he
  obtain ⟨W, hW, hFW, hWV⟩ := normal_exists_closure_subset (finite_range _).isClosed
    ((isOpen_iUnion hV).inter hQ.isOpen_compl) hF
  refine ⟨W, hW, disjoint_left.2 fun z hz => (hWV hz).2, fun q hq z t hz => ?_,
    fun q hq q' hq' z hz h1 h2 => ?_⟩
  · have h1 := hC.injective (hz.trans (hp ⟨q, hq⟩).symm)
    exact hFW ⟨⟨q, hq⟩, (congrArg Prod.fst h1).symm⟩
  · obtain ⟨k, hk⟩ := mem_iUnion.1 (hWV (subset_closure hz)).1
    obtain rfl := hVz k q hq q' hq' z hk h1 h2
    rw [tendsto_nhds_unique h1 (hfrom k)]
    exact ⟨_, hp k⟩

namespace RimField.FlowBoxes

variable {N : ℕ} {B : FlowBoxes M.carrier N}

/-- **The short orbits keep the least integral** when the flow is changed a little. -/
theorem exists_forall_changed (h : B.Settles) (h' : B.reverse.Settles) (hl : B.HasLines)
    (hl' : B.reverse.HasLines)
    (ho : ∀ i, ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (B.chart i) x)
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) (toLinearZeroFlow h h') C)
    (hH : (toLinearZeroFlow h h').HasBranchesToExtrema)
    {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hs : Manifold.IsSmoothForm (𝓡 3) l)
    (hz : ∀ q, q ∈ (toLinearZeroFlow h h').zeros 1 ∨ q ∈ (toLinearZeroFlow h h').zeros 2 →
      ∀ᶠ x in 𝓝 q, l x = 0) {b : Bool} {σ u : M.carrier → M.carrier}
    (hu : IsOrbitSystem (toLinearZeroFlow h h') σ u) (hub : ∀ w : RimSaddle B.turning,
      u (B.point w.1 (w.2, 0)) = B.point w.1 (shortOrbit (B.isTurning w.1) b w.2 0, 0)) {δ : ℝ}
    (hδ : 0 < δ) (hgap : ∀ τ y, IsOrbitSystem (toLinearZeroFlow h h') τ y →
      (∀ q ∈ (toLinearZeroFlow h h').zeros 1, ∃ t, (toLinearZeroFlow h h').flow t (y q) = u q) ∨
        (∑ q ∈ (toLinearZeroFlow h h').zeros 1, orbitIntegral (toLinearZeroFlow h h') l (u q)) + δ ≤
          ∑ q ∈ (toLinearZeroFlow h h').zeros 1, orbitIntegral (toLinearZeroFlow h h') l (y q)) :
    ∃ K : Set X, IsClosed K ∧ Disjoint K (unboxedFeet (toLinearZeroFlow h h') C) ∧
      ∃ U ∈ 𝓝ˢ (diagonal X), ∃ ρ > 0, ∀ (H' : LinearZeroFlow M) (Φ : ℝ → X → X),
        H'.zeros = (toLinearZeroFlow h h').zeros →
        IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' (fun p => C (Φ p.2 p.1, p.2)) →
        (∀ t ≤ 0, ∀ z, Φ t z = z) → (∀ t ≥ 1, Φ t = Φ 1) → (∀ t z, (z, Φ t z) ∈ U) →
        (∀ t, ∀ z ∈ K, Φ t z = z) →
        (∀ z, |(∫ t in (0 : ℝ)..1, l (C (Φ t z, t)) ![H'.field (C (Φ t z, t))]) -
          ∫ t in (0 : ℝ)..1, l (C (z, t)) ![(toLinearZeroFlow h h').field (C (z, t))]| ≤ ρ) →
        ∀ τ y, IsOrbitSystem H' τ y → (∀ q ∈ H'.zeros 1, ∃ t, H'.flow t (y q) = u q) ∨
          (∑ q ∈ H'.zeros 1, orbitIntegral H' l (u q)) <
            ∑ q ∈ H'.zeros 1, orbitIntegral H' l (y q) := by
  obtain ⟨W, hW, hWQ, huW, hWu⟩ := hC.exists_isOpen_feet hH hu fun q hq => by
    obtain ⟨w, hw⟩ := (saddleEquiv h h').surjective ⟨q, hq⟩
    obtain rfl : B.point w.1 (w.2, 0) = q := congrArg Subtype.val hw
    have hr := isRimOrbit_shortOrbit (B.isTurning w.1) b w.2
    obtain ⟨e, he, -⟩ := exists_isCrossingBox h h' hl hl' (ho w.1) hr (σ := -side b) (by
      linarith [side_mul_neg (B.isTurning w.1) b w.2])
    have h1 := hu.tendsto_atTop _ hq
    rw [hub] at h1 ⊢
    rw [tendsto_nhds_unique h1 (tendsto_rim (toLinearZeroFlow h h').isFlow w.1 hr).2]
    exact ⟨e, he⟩
  obtain ⟨U, hU, ρ, hρ, key⟩ := hC.exists_forall_changed hH hs hz hu hδ hgap hW huW hWu
  refine ⟨closure W, isClosed_closure, hWQ, U, hU, ρ, hρ,
    fun H' Φ hzer hC' h0 h1 hΦU hΦK hint τ y hy => ?_⟩
  have h2 := key H' _ (Φ 1) hzer hC' (fun z t ht => by simp only [h0 t ht])
    (fun z t ht => by simp only [h1 t ht]) (hΦU 1)
    (fun z hz t => by simp only [hΦK t z (subset_closure hz)]) hint τ y hy
  rwa [← hzer] at h2

end RimField.FlowBoxes

end FurtherProofs.TautFoliation

end
