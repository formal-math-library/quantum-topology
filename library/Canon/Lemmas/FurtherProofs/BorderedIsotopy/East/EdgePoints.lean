/-
The tuples of a limit of tautological maps of twisted curves at east infinity.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.Cluster
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitPuncture

/-!
# Points on the edge at one

Over the line at one a limit of tautological maps of twisted curves repeats no point but the
puncture, as a curve meets an α-circle once and an arc at most once at each height.  Late tuples
over a small half disc at `1 + i t` have one entry near each entry of the limit.

## Main results

* `BorderedFloer.Isotopy.IsLimitMap.eventually_tuple_mem`: late tuples over a half disc.
* `BorderedFloer.Isotopy.IsLimitMap.eq_puncture_of_eq`: only the puncture repeats on the edge.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy.IsLimitMap

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {M : ℕ}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Set ℂ}

/-- **Late tuples over a small half disc** are near that of the limit at its centre, entry by
entry. -/
theorem eventually_tuple_mem (h : IsLimitMap H J M w W B) (t : ℝ) {P : Fin H.genus → H.Surface}
    (hP : SymmetricProductSpace.mk P = W (1, t)) {N : Fin H.genus → Set H.Surface}
    (hN : ∀ i, N i ∈ 𝓝 (P i)) :
    ∃ R > 0, R ≤ 1 ∧ ∀ᶠ n in atTop, ∀ ζ ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im},
      ∃ P', SymmetricProductSpace.mk P' = atPoint H.1 (w n) (East.eastPoint t ζ) ∧
        ∀ i, P' i ∈ N i := by
  set z := East.eastPoint t 0 with hz
  have hzre : z.re = 1 := by simp [hz]
  have hbox : SymmetricProductSpace.mk '' (univ.pi N) ∈ 𝓝 (W (z.re, z.im)) := by
    rw [show (z.re, z.im) = ((1 : ℝ), t) by simp [hz], ← hP]
    exact SymmetricProductSpace.isOpenMap_mk.image_mem_nhds
      (set_pi_mem_nhds finite_univ fun i _ => hN i)
  obtain ⟨A, hA, Q, hQ, hAQ⟩ := eventually_prod_iff.1
    ((h.tendsto_atPoint (z := z) (by simp [hzre])).eventually hbox)
  obtain ⟨δ, hδ, hδQ⟩ := Metric.mem_nhdsWithin_iff.1 hQ
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, hA.mono fun n hn ζ hζ => ?_⟩
  have hre := East.eastPoint_mem_strip t
    ((mem_ball_zero_iff.1 (ball_subset_ball (min_le_right _ _) hζ.1)).le) hζ.2
  have hd : East.eastPoint t ζ ∈ ball z δ := by
    rw [hz, mem_ball_iff_norm,
      show East.eastPoint t ζ - East.eastPoint t 0 = Complex.I * ζ by simp [East.eastPoint],
      norm_mul, Complex.norm_I, one_mul]
    exact mem_ball_zero_iff.1 (ball_subset_ball (min_le_left _ _) hζ.1)
  obtain ⟨P', hP', he⟩ := hAQ hn (hδQ ⟨hd, hre⟩)
  exact ⟨P', he, fun i => hP' i (mem_univ i)⟩

/-- **Only the puncture repeats on the edge at one.** -/
theorem eq_puncture_of_eq (h : IsLimitMap H J M w W B) (t : ℝ) {P : Fin H.genus → H.Surface}
    (hP : SymmetricProductSpace.mk P = W (1, t)) {i i' : Fin H.genus} (hne : i ≠ i')
    (he : P i = P i') : P i = H.puncture := by
  classical
  by_contra hp
  have hz : (East.eastPoint t 0).re = 1 := by simp
  have h0 : ∀ {R : ℝ}, 0 < R → (0 : ℂ) ∈ ball (0 : ℂ) R ∩ {ζ : ℂ | 0 ≤ ζ.im} := fun hR =>
    ⟨mem_ball_self hR, le_refl (0 : ℝ)⟩
  -- a neighbourhood of the repeated point in which only one curve runs
  have hα : P i ∈ H.alphaSet := by
    by_contra hα
    obtain ⟨R, hR, -, hev⟩ := h.eventually_tuple_mem t hP
      (N := fun j => if j = i then H.alphaSetᶜ else univ) fun j => by
        split_ifs with hj
        · subst hj
          exact (DomainFiniteness.isClosed_alphaSet H.1).isOpen_compl.mem_nhds hα
        · exact univ_mem
    obtain ⟨n, hn⟩ := hev.exists
    obtain ⟨P', hP', hmem⟩ := hn 0 (h0 hR)
    obtain ⟨T, c, f, x, y, ρs, hc⟩ := h.exists_curve n
    have hi := hmem i
    rw [if_pos rfl] at hi
    exact hi (hc.mem_alphaSet hz (hP' ▸ SymmetricProductSpace.mem_points_mk.2 ⟨i, rfl⟩))
  set curve := Sum.elim (fun j => range (H.alpha j)) fun j => range (H.arc j)
  obtain ⟨c, hc⟩ : ∃ c, P i ∈ curve c := by
    rcases hα with (hα | hα) | hα
    · exact absurd hα hp
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hα
      exact ⟨.inl j, hj⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hα
      exact ⟨.inr j, hj⟩
  have hclosed : ∀ c, IsClosed (curve c) := by
    rintro (j | j)
    · exact (isCompact_range (H.circle_spec.2.1 j).1.isEmbedding.continuous).isClosed
    · exact (isCompact_range (H.arc_spec.1 j).1.continuous).isClosed
  have honly : ∀ {c' a}, a ∈ curve c → a ∈ curve c' → a ≠ H.puncture → c' = c := by
    intro c' a hac hac' hap
    rcases c with j | j <;> rcases c' with j' | j'
    · by_contra hne'
      exact disjoint_left.1 (H.circle_spec.2.2.2 fun e => hne' (by rw [e])) hac' hac
    · exact absurd hac (disjoint_left.1 ((H.arc_spec.1 j').2.2.2 j) hac')
    · exact absurd hac' (disjoint_left.1 ((H.arc_spec.1 j).2.2.2 j') hac)
    · by_contra hne'
      exact hap ((H.arc_spec.2 j' j fun e => hne' (by rw [e])).subset ⟨hac', hac⟩)
  set O : Set H.Surface := {H.puncture}ᶜ ∩ ⋂ c' ∈ {c' | c' ≠ c}, (curve c')ᶜ
  have hO : IsOpen O := isClosed_singleton.isOpen_compl.inter
    ((toFinite _).isOpen_biInter fun c' _ => (hclosed c').isOpen_compl)
  have hPO : P i ∈ O :=
    ⟨hp, mem_iInter₂.2 fun c' hc' hmem => hc' (honly hc hmem hp)⟩
  obtain ⟨R, hR, -, hev⟩ := h.eventually_tuple_mem t hP
    (N := fun j => if j = i ∨ j = i' then O else univ) fun j => by
      split_ifs with hj
      · rcases hj with rfl | rfl
        exacts [hO.mem_nhds hPO, hO.mem_nhds (he ▸ hPO)]
      · exact univ_mem
  obtain ⟨n, hn⟩ := hev.exists
  obtain ⟨P', hP', hmem⟩ := hn 0 (h0 hR)
  obtain ⟨T, c₁, f, x, y, ρs, X, _, _, Pm, Pp, E, u, v, m, hcurve, -, -, hT⟩ := h.exists_curve n
  obtain ⟨w', hw', -, hedge, -⟩ := (isSimpleCurve_of_isCurve hcurve).exists_isTautological
  obtain ⟨s, hs, hsw⟩ := hedge ((East.eastPoint t 0).re, (East.eastPoint t 0).im) (Or.inr hz)
  rw [← hT.unique hw', ← atPoint, ← hP'] at hsw
  have hcard : 1 < (s.filter fun q => u q ∈ O).card := by
    rw [card_filter_eq_of_map_eq hsw O]
    refine Finset.one_lt_card.2 ⟨i, ?_, i', ?_, hne⟩ <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    · simpa using hmem i
    · simpa [hne.symm] using hmem i'
  obtain ⟨q, hq, q', hq', hqq⟩ := Finset.one_lt_card.1 hcard
  have key : ∀ q ∈ s.filter fun q => u q ∈ O,
      q ∉ Pm ∪ Pp ∧ v q = 1 + t * Complex.I ∧ q ∉ E ∧ u q ∈ curve c := fun q hq => by
    obtain ⟨hqs, hqO⟩ := Finset.mem_filter.1 hq
    obtain ⟨h1, h2⟩ := (hs q).1 hqs
    obtain ⟨T', c', f', x', y', ρs', hcm⟩ := h.exists_curve n
    have hmemp : u q ∈ SymmetricProductSpace.points (atPoint H.1 (w n) (East.eastPoint t 0)) := by
      rw [← hP', hsw]
      exact Multiset.mem_map.2 ⟨q, hqs, rfl⟩
    refine ⟨h1, by simpa using h2, fun hE => hqO.1 ((hcurve.eq_puncture_iff q).2 hE), ?_⟩
    have hcur : ∀ c', u q ∈ curve c' → u q ∈ curve c := fun c' hc' => by
      rcases eq_or_ne c' c with rfl | hne'
      · exact hc'
      · exact absurd hc' (mem_iInter₂.1 hqO.2 c' hne')
    rcases hcm.mem_alphaSet hz hmemp with (hα' | hα') | hα'
    · exact absurd hα' hqO.1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hα'
      exact hcur (.inl j) hj
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hα'
      exact hcur (.inr j) hj
  obtain ⟨a1, a2, a3, a4⟩ := key q hq
  obtain ⟨b1, b2, b3, b4⟩ := key q' hq'
  rcases c with j | j
  · exact hqq (((hcurve.monotone t).2.1 j).unique ⟨a1, a2, a4⟩ ⟨b1, b2, b4⟩)
  · exact hqq ((hcurve.monotone t).2.2 j ⟨fun e => e.elim a1 a3, a2, a4⟩
      ⟨fun e => e.elim b1 b3, b2, b4⟩)

end BorderedFloer.Isotopy.IsLimitMap
