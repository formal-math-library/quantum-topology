import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.LinearField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Exact
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Side

/-!
# The exact band with a pseudo-gradient

An adapted Morse function with a collared height is, on a band of the double containing two given
levels, the restriction of a Morse function of the double, which has a pseudo-gradient.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_isPseudoGradient_morse`: every Morse
  function on a closed manifold has a pseudo-gradient;
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_double`: the band. -/

noncomputable section

open Set Function Filter Canon BordismB FurtherProofs.DInvariant.BordismB

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

/-- A Morse function on a closed manifold has a pseudo-gradient. -/
theorem exists_isPseudoGradient_morse {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {f : M → ℝ} (hf : IsMorseFunction (𝓡 n) f) :
    ∃ X : M → EuclideanSpace ℝ (Fin n), IsPseudoGradient f X := by
  have hfin := hf.finite_setOf_isCriticalPoint
  have : Finite {p // Canon.IsCriticalPoint (𝓡 n) f p} := hfin.to_subtype
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  choose i e he using fun q : {p // Canon.IsCriticalPoint (𝓡 n) f p} =>
    HandleCalculus.exists_isAdaptedChart hf q.2
  set e' := fun q : {p // Canon.IsCriticalPoint (𝓡 n) f p} => (e q).restr (U q.1)
  have hs : ∀ q, (e' q).source = (e q).source ∩ U q.1 := fun q =>
    (e q).restr_source' _ (hU q.1).2
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  choose K hKn hKc hKs using fun q => exists_mem_nhds_isClosed_subset
    ((e' q).open_source.mem_nhds
      (show q.1 ∈ (e' q).source from (hs q).symm ▸ ⟨(he q).mem_source, (hU q.1).1⟩))
  obtain ⟨Z, hZ, -, -⟩ := HandleCalculus.exists_linearField_of_finite hf.1
    (fun q => (he q).toIsNormalChart.restr (hU q.1).2 (hU q.1).1) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩)
    (fun q q' hne => by
      show Disjoint (e' q).source (e' q').source
      simp only [hs]
      exact (hdis q.2 q'.2 fun h => hne (Subtype.ext h)).mono (fun _ h => h.2) fun _ h => h.2)
    hKc hKs (fun q => mem_of_mem_nhds (hKn q)) (L := ∅) (fun q => disjoint_empty _) (fun _ => 0)
    fun x hx => let ⟨W, hW, V, hV, hpos⟩ := exists_local_field_pos hf.1 hx
      ⟨W, hW, V, hV, fun y hy => ⟨fun _ => hpos y hy, fun h => h.elim⟩⟩
  exact ⟨Z, hZ⟩

/-- **The exact band in the double.** -/
theorem exists_double {M N : BordismB.ClosedOrientedManifold 3} (U : BordismB M N)
    [ConnectedSpace U.carrier] [Nonempty M.carrier] [Nonempty N.carrier]
    (G : BordismB.AdaptedMorseFunction U) {δ : ℝ} (hh : IsCollaredHeight U G.toFun δ) {l u : ℝ}
    (hl : 0 < l) (hu : u < 1) :
    ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : T2Space Q) (_ : CompactSpace Q)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) Q) (_ : IsManifold (𝓡 4) ∞ Q)
      (k : U.carrier → Q) (q₀ q : Q → ℝ) (O : Set Q) (c δ' : ℝ)
      (Y₀ : Q → EuclideanSpace ℝ (Fin 4)),
      0 < c ∧ c < δ' ∧ c ≤ l ∧ u ≤ 1 - c ∧ IsCollaredHeight U G.toFun δ' ∧
      IsBandCopy U G.toFun c k q₀ O ∧
      (∀ w, G.toFun w ∈ Icc c (1 - c) → q ∘ k =ᶠ[𝓝 w] G.toFun) ∧
      (∀ z ∉ O, q =ᶠ[𝓝 z] q₀) ∧ IsMorseFunction (𝓡 4) q ∧
      HandleCalculus.IsHeightBand 4 q O c (1 - c) ∧
      InjOn q ({z | Canon.IsCriticalPoint (𝓡 4) q z} ∩ O) ∧
      (∀ w, G.toFun w ∈ Ioo c (1 - c) → (Canon.IsCriticalPoint (𝓡 4) q (k w) ↔
        Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun w)) ∧
      IsPseudoGradient q Y₀ := by
  obtain ⟨t, ht, htδ, htl, htu⟩ : ∃ t > 0, t ≤ δ ∧ t ≤ l ∧ t ≤ 1 - u :=
    ⟨min δ (min l (1 - u)), lt_min hh.pos (lt_min hl (by linarith)), min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hδ8 := hh.le_eighth
  -- the height is collared at the smaller width
  have hh' : IsCollaredHeight U G.toFun t := by
    refine ⟨ht, by linarith, fun p hp => hh.inCollar p (by linarith),
      fun p hp => hh.outCollar p (by linarith), fun x hx => ?_⟩
    by_cases hx' : x ∈ U.collarNhd δ
    · rcases hx' with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [hh.inCollar p hp]
        exact ⟨not_lt.1 fun h => hx (.inl ⟨p, h, rfl⟩),
          by linarith [show p.1.1 0 < δ from hp]⟩
      · rw [hh.outCollar p hp]
        have h : t ≤ p.1.1 0 := not_lt.1 fun h => hx (.inr ⟨p, h, rfl⟩)
        exact ⟨by linarith [show p.1.1 0 < δ from hp], by linarith⟩
    · exact ⟨htδ.trans (hh.mem_Icc x hx').1, (hh.mem_Icc x hx').2.trans (by linarith)⟩
  obtain ⟨Q, _, _, _, _, _, k, q₀, O, hB⟩ := hh'.exists_isBandCopy G.contMDiff_toFun
    (isNondegenerateCriticalPoint_adapted G) fun x hx =>
      U.not_isCriticalPoint_of_mem_collarNhd (a := 0) (b := 1)
        (fun p hp => by rw [hh'.inCollar p hp, zero_add]) hh'.outCollar hx
  obtain ⟨q, hq, hband, hout, hqk⟩ := exists_exact hB hh' G.contMDiff_toFun
    (isNondegenerateCriticalPoint_adapted G) (half_pos ht)
  obtain ⟨Y₀, hY⟩ := exists_isPseudoGradient_morse hq
  have hiff : ∀ w, G.toFun w ∈ Ioo (t / 2) (1 - t / 2) →
      (Canon.IsCriticalPoint (𝓡 4) q (k w) ↔ Manifold.IsCriticalPoint (𝓡∂ 4) G.toFun w) :=
    fun w hw => by
      rw [← SmallFacts.isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hB.isLocalDiffeomorphAt w
        (hh'.isInteriorPoint ⟨by linarith [hw.1], by linarith [hw.2]⟩))
        (hq.1.mdifferentiable (by simp) _)]
      exact Manifold.isCriticalPoint_congr_of_eventuallyEq (hqk w (Ioo_subset_Icc_self hw))
  refine ⟨Q, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, k, q₀, q,
    O, t / 2, t, Y₀, half_pos ht, half_lt_self ht, by linarith, by linarith, hh', hB, hqk, hout,
    hq, hband, ?_, hiff, hY⟩
  rintro z ⟨hz, hzO⟩ z' ⟨hz', hzO'⟩ e
  obtain ⟨w, hw, rfl⟩ := hB.eq_image.subset hzO
  obtain ⟨w', hw', rfl⟩ := hB.eq_image.subset hzO'
  have h := (hqk w (Ioo_subset_Icc_self hw)).eq_of_nhds
  have h' := (hqk w' (Ioo_subset_Icc_self hw')).eq_of_nhds
  rw [show q (k w) = G.toFun w from h, show q (k w') = G.toFun w' from h'] at e
  rw [G.injOn ((hiff w hw).1 hz) ((hiff w' hw').1 hz') e]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
