/-
The sheet of a twisted curve near a point that occurs once in its tuples.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Cluster
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.Sheets

/-!
# Separation of sheets of twisted curves

If over a half disc at `1 + i t` every tuple of a twisted curve has one entry in an open set and the
others away from it, the preimages in that set form a sheet.  So all branching over the half disc
happens near the other entries.

## Main results

* `BorderedFloer.Isotopy.East.exists_sheet_of_tuple`: the sheet near a point that occurs once.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer DiscBranchedCover FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- **The sheet near a point that occurs once.**  If over a half disc every tuple of a simple
curve has one entry in an open set and the others in open sets disjoint from it, the preimages in
that set form a sheet, and all preimages are in these sets. -/
theorem exists_sheet_of_tuple (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hT : IsTautological H.1 Pm Pp u v w) {t R : ℝ} (hR0 : 0 < R) (hR : R ≤ 1)
    {N : Fin H.genus → Set H.Surface} (hN : ∀ i, IsOpen (N i)) {i₀ : Fin H.genus}
    (hdis : ∀ i, i ≠ i₀ → Disjoint (N i₀) (N i))
    (hnear : ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im}, ∃ P,
      SymmetricProductSpace.mk P = atPoint H.1 w (eastPoint t ζ) ∧ ∀ i, P i ∈ N i) :
    ∃ σ, IsSheet Pm Pp v t R σ ∧ ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      u (σ ζ) ∈ N i₀ ∧ ∀ a, a ∉ Pm ∪ Pp → v a = eastPoint t ζ →
        (∃ i, u a ∈ N i) ∧ (u a ∈ N i₀ → σ ζ = a) := by
  classical
  have := h.source.1
  have := h.source.2
  set D : Set ℂ := ball (0 : ℂ) R ∩ {ζ | 0 ≤ ζ.im}
  obtain ⟨hf, hnc, hcount, hcirc⟩ := h.exists_fibre_count
  obtain ⟨w', hw', hpts, -⟩ := h.exists_isTautological
  obtain rfl := hT.unique hw'
  obtain ⟨B, hB, hBeq⟩ := hT
  have hre : ∀ ζ ∈ D, (eastPoint t ζ).re ∈ Icc (0 : ℝ) 1 := fun ζ hζ =>
    eastPoint_mem_strip t ((mem_ball_zero_iff.1 hζ.1).le.trans hR) hζ.2
  have hpts' : ∀ ζ ∈ D, ∀ a, a ∈ SymmetricProductSpace.points (atPoint H.1 w (eastPoint t ζ)) ↔
      ∃ q, q ∉ Pm ∪ Pp ∧ v q = eastPoint t ζ ∧ u q = a := fun ζ hζ a => by
    rw [atPoint, hpts _ (hre ζ hζ) a, Complex.re_add_im]
  have hPo : IsOpen (Pm ∪ Pp)ᶜ := (h.punctures.1.subset subset_union_left).isClosed.isOpen_compl
  -- the preimage in the set is unique
  have huniq : ∀ ζ ∈ D, ∀ a a', a ∉ Pm ∪ Pp → v a = eastPoint t ζ → u a ∈ N i₀ →
      a' ∉ Pm ∪ Pp → v a' = eastPoint t ζ → u a' ∈ N i₀ → a = a' := by
    intro ζ hζ a a' ha hva hua ha' hva' hua'
    by_contra hne
    obtain ⟨O, O', hO, hO', haO, haO', hdj⟩ := t2_separation hne
    have hfa : ∀ b, b ∉ Pm ∪ Pp → v b = eastPoint t ζ → StripCover.completion v Pm Pp b =
        StripCover.toDisc (eastPoint t ζ) := fun b hb hvb => by
      rw [StripCover.IsStripMap.completion_of_notMem hb, hvb]
    obtain ⟨n, hn, hloc⟩ := hf.exists_local_fibres hnc a
    obtain ⟨n', hn', hloc'⟩ := hf.exists_local_fibres hnc a'
    obtain ⟨U, hU, -, -, -, -, hev⟩ := hloc (O ∩ u ⁻¹' N i₀ ∩ (Pm ∪ Pp)ᶜ)
      (inter_mem (inter_mem (hO.mem_nhds haO)
        (h.continuous.1.continuousAt.preimage_mem_nhds ((hN i₀).mem_nhds hua))) (hPo.mem_nhds ha))
    obtain ⟨U', hU', -, -, -, -, hev'⟩ := hloc' (O' ∩ u ⁻¹' N i₀ ∩ (Pm ∪ Pp)ᶜ)
      (inter_mem (inter_mem (hO'.mem_nhds haO')
        (h.continuous.1.continuousAt.preimage_mem_nhds ((hN i₀).mem_nhds hua'))) (hPo.mem_nhds ha'))
    rw [hfa a ha hva] at hev
    rw [hfa a' ha' hva'] at hev'
    -- a nearby generic point above `ζ`
    set c : ℝ → ℂ := fun s => ζ + s * Complex.I
    have hc : Tendsto c (𝓝[>] 0) (𝓝 ζ) := by
      have : ContinuousAt c 0 := by fun_prop
      simpa [c] using this.tendsto.mono_left nhdsWithin_le_nhds
    have hcim : ∀ s, 0 < s → 0 < (c s).im := fun s hs => by
      simp only [c, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      linarith [show (0 : ℝ) ≤ ζ.im from hζ.2]
    have havoid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
        ((eastPoint t (c s)).re, (eastPoint t (c s)).im) ∉ B := by
      have hfin : {s : ℝ | ((eastPoint t (c s)).re, (eastPoint t (c s)).im) ∈ B}.Finite :=
        hB.preimage fun s _ s' _ e => by
          have := eastPoint_injective t (Complex.ext (Prod.ext_iff.1 e).1 (Prod.ext_iff.1 e).2)
          simpa [c] using this
      refine ((hfin.eventually_all (p := fun b s => s ≠ b)).2 fun b _ => ?_).mono
        fun s hs hsB => hs s hsB rfl
      rcases eq_or_ne b 0 with rfl | hb
      · filter_upwards [self_mem_nhdsWithin] with s hs using ne_of_gt hs
      · exact nhdsWithin_le_nhds (eventually_ne_nhds hb.symm)
    have hg : ContinuousAt (fun s => StripCover.toDisc (eastPoint t (c s))) 0 := by
      refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero (by simpa [c] using hre ζ hζ))
        <;> simp only [eastPoint, c] <;> fun_prop
    have hg' : Tendsto (fun s => StripCover.toDisc (eastPoint t (c s))) (𝓝[>] 0)
        (𝓝 (StripCover.toDisc (eastPoint t ζ))) := by
      simpa [c] using hg.tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨⟨hs, hs'⟩, hsD⟩, hsB, hspos⟩ := ((((hg'.eventually hev).and
      (hg'.eventually hev')).and (hc.eventually (isOpen_ball.mem_nhds hζ.1))).and
        (havoid.and self_mem_nhdsWithin)).exists
    have hcD : c s ∈ D := ⟨hsD, show (0 : ℝ) ≤ (c s).im from (hcim s hspos).le⟩
    have hne' : StripCover.toDisc (eastPoint t (c s)) ≠ StripCover.toDisc (eastPoint t ζ) :=
      fun e => by
        have h0 := eastPoint_injective t (StripCover.toDisc_inj (hre _ hcD) (hre ζ hζ) e)
        have h1 : (s : ℂ) = 0 := by simpa [c] using h0
        exact (ne_of_gt (show (0 : ℝ) < s from hspos)) (by exact_mod_cast h1)
    have hnorm := StripCover.norm_toDisc_le (hre _ hcD)
    obtain ⟨q, hq, hqf⟩ := nonempty_of_ncard_ne_zero (((hs hnorm hne').1).trans_ne hn.ne')
    obtain ⟨q', hq', hqf'⟩ := nonempty_of_ncard_ne_zero (((hs' hnorm hne').1).trans_ne hn'.ne')
    obtain ⟨S, hS, hSw⟩ := hBeq _ hsB ⟨by
        simp only [eastPoint_re]
        linarith [(le_abs_self (c s).im).trans (Complex.abs_im_le_norm (c s)),
          mem_ball_zero_iff.1 hsD], by
        simp only [eastPoint_re]
        linarith [hcim s hspos]⟩
    obtain ⟨P, hP, hmem⟩ := hnear _ hcD
    have hin : ∀ b, b ∈ U ∩ StripCover.completion v Pm Pp ⁻¹'
      {StripCover.toDisc (eastPoint t (c s))}
        ∪ U' ∩ StripCover.completion v Pm Pp ⁻¹' {StripCover.toDisc (eastPoint t (c s))} →
        b ∈ S.filter fun b => u b ∈ N i₀ := fun b hb => by
      rw [h.isStripMap.completion_fibre (hre _ hcD)] at hb
      refine Finset.mem_filter.2 ⟨(hS b).2 ?_, ?_⟩
      · rw [Complex.re_add_im]
        exact hb.elim (fun e => e.2) fun e => e.2
      · exact hb.elim (fun e => (hU e.1).1.2) fun e => (hU' e.1).1.2
    have h2 : 1 < (S.filter fun b => u b ∈ N i₀).card :=
      Finset.one_lt_card.2 ⟨q, hin q (Or.inl ⟨hq, hqf⟩), q', hin q' (Or.inr ⟨hq', hqf'⟩),
        fun e => disjoint_left.1 hdj (hU hq).1.1 (e ▸ (hU' hq').1.1)⟩
    rw [card_filter_eq_of_map_eq (u := u) (P := P) (by rw [hP, ← hSw]) (N i₀)] at h2
    obtain ⟨i, hi, i', hi', hii⟩ := Finset.one_lt_card.1 h2
    have : ∀ i ∈ Finset.univ.filter (fun i => P i ∈ N i₀), i = i₀ := fun i hi => by
      by_contra hne'
      exact disjoint_left.1 (hdis i hne') (Finset.mem_filter.1 hi).2 (hmem i)
    exact hii ((this i hi).trans (this i' hi').symm)
  have hex : ∀ ζ ∈ D, ∃ a, a ∉ Pm ∪ Pp ∧ v a = eastPoint t ζ ∧ u a ∈ N i₀ := fun ζ hζ => by
    obtain ⟨P, hP, hmem⟩ := hnear ζ hζ
    obtain ⟨a, h1, h2, h3⟩ := (hpts' ζ hζ (P i₀)).1
      (hP ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i₀, rfl⟩)
    exact ⟨a, h1, h2, h3 ▸ hmem i₀⟩
  have hall : ∀ ζ ∈ D, ∀ a, a ∉ Pm ∪ Pp → v a = eastPoint t ζ → ∃ i, u a ∈ N i :=
    fun ζ hζ a ha hva => by
      obtain ⟨P, hP, hmem⟩ := hnear ζ hζ
      have := (hpts' ζ hζ (u a)).2 ⟨a, ha, hva, rfl⟩
      rw [← hP, SymmetricProductSpace.mem_points_mk] at this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi ▸ hmem i⟩
  obtain ⟨a₀, -⟩ := hex 0 ⟨mem_ball_self hR0, le_refl (0 : ℝ)⟩
  have : Nonempty X := ⟨a₀⟩
  choose! σ hσP hσv hσu using hex
  refine ⟨σ, ⟨fun ζ hζ => ?_, fun ζ hζ => ⟨hσP ζ hζ, hσv ζ hζ⟩, fun ζ hζ => ?_⟩,
    fun ζ hζ => ⟨hσu ζ hζ, fun a ha hva => ⟨hall ζ hζ a ha hva,
      fun hua => huniq ζ hζ _ _ (hσP ζ hζ) (hσv ζ hζ) (hσu ζ hζ) ha hva hua⟩⟩⟩
  · refine tendsto_nhds_of_unique_mapClusterPt fun a hcl => ?_
    have hfa : StripCover.completion v Pm Pp a = StripCover.toDisc (eastPoint t ζ) := by
      refine eq_of_nhds_neBot
        (ClusterPt.mono (hcl.tendsto_comp (hf.continuous.tendsto a)) ?_)
      have hc : ContinuousWithinAt (fun ζ => StripCover.toDisc (eastPoint t ζ)) D ζ := by
        refine ContinuousAt.continuousWithinAt ?_
        refine ContinuousAt.div ?_ ?_ (StripCover.exp_add_I_ne_zero (hre ζ hζ))
          <;> simp only [eastPoint] <;> fun_prop
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ζ' hζ'
      rw [Function.comp_apply, StripCover.IsStripMap.completion_of_notMem (hσP ζ' hζ'), hσv ζ' hζ']
    obtain ⟨haP, hva⟩ := (h.isStripMap.completion_fibre (hre ζ hζ)).subset hfa
    obtain ⟨i, hi⟩ := hall ζ hζ a haP hva
    obtain ⟨ζ', h1, h2⟩ := ((hcl.frequently (h.continuous.1.continuousAt.preimage_mem_nhds
      ((hN i).mem_nhds hi))).and_eventually eventually_mem_nhdsWithin).exists
    have hii : i = i₀ := by
      by_contra hne
      exact disjoint_left.1 (hdis i hne) (hσu ζ' h2) h1
    exact huniq ζ hζ _ _ haP hva (hii ▸ hi) (hσP ζ hζ) (hσv ζ hζ) (hσu ζ hζ)
  · filter_upwards [hPo.mem_nhds (hσP ζ hζ),
      h.continuous.1.continuousAt.preimage_mem_nhds ((hN i₀).mem_nhds (hσu ζ hζ))]
      with a haP hau ζ' hζ' hva
    exact huniq ζ' hζ' _ _ (hσP ζ' hζ') (hσv ζ' hζ') (hσu ζ' hζ') haP hva hau

end BorderedFloer.Isotopy.East
