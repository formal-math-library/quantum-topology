/-
The weight of a flow is one of every flow that is changed a little.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.CollarForm
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CommonOrbits
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.GeneralPosition

/-!
# Weights of changed flows

A flow with a weight is changed near orbits along which the one-form is closed.  Then the orbits of
the new flow which leave or reach a saddle come near these orbits, and after or before that they are
near a graph; so the weight is one of the new flow.

## Main results

* `FurtherProofs.TautFoliation.IsWeight.exists_changed`
-/

noncomputable section

open Set Filter Function Topology
open Canon (LinearZeroFlow ClosedOrientedManifold)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : ClosedOrientedManifold 3} {H H' : LinearZeroFlow M} {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] {C C' : X × ℝ → M.carrier}
  {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {g : M.carrier → ℝ}

/-- The field of a flow is read off from any piece of its orbit. -/
theorem IsFlowCollar.field_eq (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
    (hC' : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' C') {z z' : X} {t : ℝ}
    (h : ∀ᶠ s in 𝓝 t, C' (z, s) = C (z', s)) :
    H'.field (C' (z, t)) = H.field (C (z', t)) := by
  have h2 : (1 : ℝ) • H.field (C (z', t)) = (1 : ℝ) • H'.field (C' (z, t)) :=
    congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) (hasMFDerivAt_unique
      ((hC.hasMFDerivAt_line z' t).congr_of_eventuallyEq h) (hC'.hasMFDerivAt_line z t))
  rwa [one_smul, one_smul, eq_comm] at h2

/-- **A weight of a flow is one of every flow that is changed a little** near orbits along which the
form is closed. -/
theorem IsWeight.exists_changed [CompactSpace X] (hg : IsWeight H l g)
    (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C) (hH : H.HasBranchesToExtrema) {Q : Set X}
    (hQ : ∀ z ∈ Q, ∀ t, ∀ᶠ y in 𝓝 (C (z, t)), Manifold.extDeriv (𝓡 3) l y = 0) :
    ∃ O, IsOpen O ∧ Q ⊆ O ∧ ∀ (S : Set X) (H' : LinearZeroFlow M) (Φ : ℝ → X → X), Sᶜ ⊆ O →
      H'.zeros = H.zeros →
      IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' (fun p => C (Φ p.2 p.1, p.2)) →
      (∀ t ≤ 0, ∀ z, Φ t z = z) → (∀ t ≥ 1, Φ t = Φ 1) → (∀ t, ∀ z ∈ S, Φ t z = z) →
      (∀ t, Injective (Φ t)) → EqOn H'.field H.field (C '' (Sᶜ ×ˢ Icc 0 1))ᶜ → IsWeight H' l g := by
  set F : Set M.carrier := interior {y | Manifold.extDeriv (𝓡 3) l y = 0}
  have hF : ∀ y ∈ F, Manifold.extDeriv (𝓡 3) l y = 0 := fun y hy =>
    (interior_subset hy : y ∈ {y | Manifold.extDeriv (𝓡 3) l y = 0})
  have hQF : ∀ z ∈ Q, ∀ t, C (z, t) ∈ F := fun z hz t => mem_interior_iff_mem_nhds.2 (hQ z hz t)
  set V : Set M.carrier := F ∪ (interior {y | g y = 1} \ partBelow H C ∪
    interior {y | g y = 0} \ partAbove H C)
  have hV : IsOpen V := isOpen_interior.union ((isOpen_interior.sdiff
    (hC.isClosed_partBelow hH)).union (isOpen_interior.sdiff (hC.isClosed_partAbove hH)))
  have hd := disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph hH)
  have hlV : H.lowGraph ⊆ V := fun x hx =>
    .inr (.inr ⟨mem_interior_iff_mem_nhds.2 (hg.low x hx), by
      rintro (h | ⟨z, -, rfl⟩)
      exacts [hd hx h, (hC.mem_range_iff.1 (mem_range_self z)).1 hx]⟩)
  have hhV : H.highGraph ⊆ V := fun x hx =>
    .inr (.inl ⟨mem_interior_iff_mem_nhds.2 (hg.high x hx), by
      rintro (h | ⟨z, -, rfl⟩)
      exacts [hd h hx, (hC.mem_range_iff.1 (mem_range_self z)).2 hx]⟩)
  obtain ⟨O, hO⟩ : ∃ O, O = {z | ∀ t, C (z, t) ∈ V} ∩ {z | ∀ t ∈ Icc (0 : ℝ) 1, C (z, t) ∈ F} :=
    ⟨_, rfl⟩
  have hmid : ∀ z ∈ O, ∀ t ∈ Icc (0 : ℝ) 1, C (z, t) ∈ F := fun z hz => (hO ▸ hz).2
  have hhi : ∀ z ∈ O, ∀ t ≥ 0, g (C (z, t)) ≠ 1 → C (z, t) ∈ F := fun z hz t ht h =>
    ((hO ▸ hz).1 t).resolve_right fun h1 => h1.elim
      (fun h1 => h (interior_subset h1.1 : C (z, t) ∈ {y | g y = 1}))
      fun h1 => h1.2 ((hC.mem_partAbove_iff z t).2 ht)
  have hlo : ∀ z ∈ O, ∀ t ≤ 0, g (C (z, t)) ≠ 0 → C (z, t) ∈ F := fun z hz t ht h =>
    ((hO ▸ hz).1 t).resolve_right fun h1 => h1.elim
      (fun h1 => h1.2 ((hC.mem_partBelow_iff z t).2 ht))
      fun h1 => h (interior_subset h1.1 : C (z, t) ∈ {y | g y = 0})
  refine ⟨O, hO ▸ (hC.isOpen_setOf_forall_mem hH hV hlV hhV).inter
      (isOpen_iff_mem_nhds.2 fun z hz => isCompact_Icc.eventually_forall_of_forall_eventually
        fun t ht => hC.continuous.continuousAt.eventually_mem (isOpen_interior.mem_nhds (hz t ht))),
    fun z hz => hO ▸ ⟨fun t => .inl (hQF z hz t), fun t _ => hQF z hz t⟩,
    fun S H' Φ hSO hz hC' h0 h1 hS hinj hf => ?_⟩
  have hO1 : ∀ z ∉ S, ∀ t, Φ t z ∈ O := fun z hz t =>
    hSO fun h => hz (hinj t (hS t _ h) ▸ h)
  obtain ⟨C', hCC⟩ : ∃ C' : X × ℝ → M.carrier, C' = fun p => C (Φ p.2 p.1, p.2) := ⟨_, rfl⟩
  rw [← hCC] at hC'
  have hlow : ∀ z, ∀ t ≤ 0, C' (z, t) = C (z, t) := fun z t ht => by simp only [hCC, h0 t ht]
  have hhigh : ∀ z, ∀ t ≥ 1, C' (z, t) = C (Φ 1 z, t) := fun z t ht => by simp only [hCC, h1 t ht]
  have hsame : ∀ z ∈ S, ∀ t, C' (z, t) = C (z, t) := fun z hz t => by simp only [hCC, hS t z hz]
  have hmid' : ∀ z ∉ S, ∀ t ∈ Icc (0 : ℝ) 1, C' (z, t) ∈ F := fun z hz t ht =>
    hCC ▸ hmid _ (hO1 z hz t) t ht
  -- on the graphs the orbits are the old ones
  obtain ⟨U, hUdef⟩ : ∃ U, U = (C '' (univ ×ˢ Icc (0 : ℝ) 1))ᶜ := ⟨_, rfl⟩
  have hU : IsOpen U := hUdef ▸
    ((isCompact_univ.prod isCompact_Icc).image hC.continuous).isClosed.isOpen_compl
  have hlU : H.lowGraph ⊆ U := fun x hx => hUdef ▸ by
    rintro ⟨z, -, rfl⟩
    exact (hC.mem_range_iff.1 (mem_range_self z)).1 hx
  have hhU : H.highGraph ⊆ U := fun x hx => hUdef ▸ by
    rintro ⟨z, -, rfl⟩
    exact (hC.mem_range_iff.1 (mem_range_self z)).2 hx
  have hfU : EqOn H'.field H.field U := hf.mono
    (hUdef ▸ compl_subset_compl.2 (image_mono (prod_mono_left (subset_univ _))))
  have hlg := lowGraph_eq_of_eqOn hz hU hlU hfU
  have hhg := highGraph_eq_of_eqOn hz hU hhU hfU
  have hgraph : ∀ x ∉ range C', H'.field x = H.field x ∧ ∀ t, H'.flow t x = H.flow t x :=
    fun x hx => by
      have h1 : ∀ t, H.flow t x ∈ U := fun t => by
        rw [hC'.mem_range_iff, hlg, hhg, not_and_or, not_not, not_not] at hx
        exact hx.elim (fun h => hlU ((H.flow_mem_lowGraph_iff t).2 h)) fun h =>
          hhU ((H.flow_mem_highGraph_iff t).2 h)
      exact ⟨hfU (by simpa [H.isFlow.map_zero] using h1 0),
        H.isFlow.eq_of_forall_eq H'.isFlow H'.contMDiff_field fun t => hfU (h1 t)⟩
  refine ⟨hg.contMDiff, hg.isSmoothForm, hlg ▸ hg.low, hhg ▸ hg.high, hz ▸ hg.eq_zero_one,
    hz ▸ hg.eq_zero_two, fun p hp x hx hgx v => ?_, fun q hq x hx hgx v => ?_⟩
  · rw [hz] at hp
    by_cases hxr : x ∈ range C'
    swap
    · obtain ⟨h2, h3⟩ := hgraph x hxr
      rw [h2]
      exact hg.unstable p hp x (by simpa only [h3] using hx) hgx v
    obtain ⟨⟨z, t⟩, rfl⟩ := hxr
    have hzp := hC'.tendsto_atBot_iff.1 hx
    have hold : (∀ᶠ s in 𝓝 t, C' (z, s) = C (z, s)) →
        Manifold.extDeriv (𝓡 3) l (C' (z, t)) ![H'.field (C' (z, t)), v] = 0 := fun h => by
      rw [hC.field_eq hC' h, h.self_of_nhds]
      refine hg.unstable p hp _ (hC.tendsto_atBot_iff.2 (hzp.congr' ?_)) (h.self_of_nhds ▸ hgx) v
      filter_upwards [eventually_le_atBot 0] with s hs using hlow z s hs
    by_cases hzS : z ∈ S
    · exact hold (.of_forall (hsame z hzS))
    rcases lt_or_ge t 0 with ht | ht
    · exact hold ((eventually_le_nhds ht).mono fun s hs => hlow z s hs)
    rcases le_or_gt t 1 with ht' | ht'
    · rw [hF _ (hmid' z hzS t ⟨ht, ht'⟩)]
      rfl
    · rw [hhigh z t ht'.le] at hgx ⊢
      rw [hF _ (hhi _ (hO1 z hzS 1) t ht hgx)]
      rfl
  · rw [hz] at hq
    by_cases hxr : x ∈ range C'
    swap
    · obtain ⟨h2, h3⟩ := hgraph x hxr
      rw [h2]
      exact hg.stable q hq x (by simpa only [h3] using hx) hgx v
    obtain ⟨⟨z, t⟩, rfl⟩ := hxr
    have hzq := hC'.tendsto_atTop_iff.1 hx
    have hold : ∀ z', (∀ᶠ s in 𝓝 t, C' (z, s) = C (z', s)) →
        (∀ᶠ s in atTop, C' (z, s) = C (z', s)) →
        Manifold.extDeriv (𝓡 3) l (C' (z, t)) ![H'.field (C' (z, t)), v] = 0 := fun z' h h' => by
      rw [hC.field_eq hC' h, h.self_of_nhds]
      exact hg.stable q hq _ (hC.tendsto_atTop_iff.2 (hzq.congr' h')) (h.self_of_nhds ▸ hgx) v
    by_cases hzS : z ∈ S
    · exact hold z (.of_forall (hsame z hzS)) (.of_forall (hsame z hzS))
    rcases lt_or_ge t 0 with ht | ht
    · have h2 := hO1 z hzS 0
      rw [h0 0 le_rfl] at h2
      rw [hlow z t ht.le] at hgx ⊢
      rw [hF _ (hlo _ h2 t ht.le hgx)]
      rfl
    rcases le_or_gt t 1 with ht' | ht'
    · rw [hF _ (hmid' z hzS t ⟨ht, ht'⟩)]
      rfl
    · exact hold (Φ 1 z) ((eventually_ge_nhds ht').mono fun s hs => hhigh z s hs)
        ((eventually_ge_atTop 1).mono fun s hs => hhigh z s hs)

end FurtherProofs.TautFoliation

end
