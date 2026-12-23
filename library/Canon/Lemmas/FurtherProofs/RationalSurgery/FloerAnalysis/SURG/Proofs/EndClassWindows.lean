/-
The windows of the three top crossings of one step of the winding.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandTriangle
import Canon.Lemmas.FloerAnalysis.SURG.TriangleBands

/-!
# The windows of a step

In the bands about the winding family with `a` and `b + 1` turns the family with one turn moved
across the middle is, near the middle, a graph again: the step adds a multiple of itself to the
height.  With a wave whose top is in the middle the three families form in every band a window of
three crossings.  The ends of the window of the wound longitude are seen from the basepoint `w`,
those of the others are outside closed strips whose complement is connected, so the non-negative
triangle domain at the tops that misses `w` is unique.

## Main results

* `FloerAnalysis.Surgery.exists_strand_window`: a window from two zeros.
* `FloerAnalysis.Surgery.isPreconnected_compl_closed_strips`: outside closed strips.
-/

noncomputable section

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Manifold ContDiff Real

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis.Surgery
open FloerAnalysis.Isotopy (IsBand IsStrand IsPositiveAt)

/-- **A window from two zeros.**  If `g` is positive between its zeros `u` and `v`, negative just
before `u`, and `h` rises at `q` between them, then `h` meets `g` after `q`, and there is a window
with the order of a triangle at both ends. -/
theorem exists_strand_window {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h)
    {u q v ρ lo : ℝ} (huq : u < q) (hqv : q < v) (hvu : v < u + 2 * π) (hρ : ρ < 1) (hlo : lo < u)
    (hu : g u = 0) (hv : g v = 0) (hpos : ∀ t ∈ Ioo u v, 0 < g t)
    (hneg : ∀ᶠ t in 𝓝[<] u, g t < 0) (hq : h q = 0) (hneg' : ∀ t ∈ Ico u q, h t < 0)
    (hv' : 0 < h v) (hb : ∀ t ∈ Icc u v, |g t| < ρ ∧ |h t| < ρ) :
    ∃ p φ₁ φ₂, lo < φ₁ ∧ φ₁ < u ∧ p < φ₂ ∧ φ₂ < v ∧ φ₂ < φ₁ + 2 * π ∧ IsStrand u q p g h ∧
      (-ρ < h φ₁ ∧ h φ₁ < g φ₁ ∧ g φ₁ < 0) ∧ (0 < g φ₂ ∧ g φ₂ < h φ₂ ∧ h φ₂ < ρ) ∧
        ∀ t ∈ Icc φ₁ φ₂, |g t| < ρ ∧ |h t| < ρ := by
  have huv : u < v := huq.trans hqv
  -- the left fibre
  have hhu : h u < g u := by rw [hu]; exact hneg' u ⟨le_rfl, huq⟩
  have hev : ∀ᶠ t in 𝓝[<] u, lo < t ∧ v - 2 * π < t ∧ g t < 0 ∧ h t < g t ∧
      |g t| < ρ ∧ |h t| < ρ := by
    filter_upwards [hneg, nhdsWithin_le_nhds (lt_mem_nhds hlo),
      nhdsWithin_le_nhds (lt_mem_nhds (show v - 2 * π < u by linarith)),
      nhdsWithin_le_nhds ((hh.tendsto u).eventually_lt (hg.tendsto u) hhu),
      nhdsWithin_le_nhds ((hg.abs.tendsto u).eventually_lt_const (hb u ⟨le_rfl, huv.le⟩).1),
      nhdsWithin_le_nhds ((hh.abs.tendsto u).eventually_lt_const (hb u ⟨le_rfl, huv.le⟩).2)]
      with t a1 a2 a3 a4 a5 a6 using ⟨a2, a3, a1, a4, a5, a6⟩
  obtain ⟨l, hl, hlsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 hev
  obtain ⟨φ₁, hφ₁, hφ₁u⟩ := exists_between (mem_Iio.1 hl)
  obtain ⟨e1, e2, e3, e4, -, e5⟩ := hlsub ⟨hφ₁, hφ₁u⟩
  -- the right fibre
  obtain ⟨φ₂, hφ₂, hg₂, hgh₂⟩ : ∃ φ₂ ∈ Ioo q v, 0 < g φ₂ ∧ g φ₂ < h φ₂ := by
    have h1 : ∀ᶠ t in 𝓝[<] v, t ∈ Ioo q v ∧ 0 < g t ∧ g t < h t := by
      filter_upwards [Ioo_mem_nhdsLT hqv,
        nhdsWithin_le_nhds ((hg.tendsto v).eventually_lt (hh.tendsto v) (by rwa [hv]))]
        with t a1 a2 using ⟨a1, hpos t ⟨huq.trans a1.1, a1.2⟩, a2⟩
    obtain ⟨t, ht, h2⟩ := h1.exists
    exact ⟨t, ht, h2⟩
  -- the first crossing
  set s := {t ∈ Icc q φ₂ | g t ≤ h t} with hs
  have hsc : IsClosed s := isClosed_Icc.inter (isClosed_le hg hh)
  have hsne : s.Nonempty := ⟨φ₂, ⟨hφ₂.1.le, le_rfl⟩, hgh₂.le⟩
  have hsb : BddBelow s := ⟨q, fun t ht => ht.1.1⟩
  set p := sInf s
  have hp : p ∈ s := hsc.csInf_mem hsne hsb
  have hbefore : ∀ t ∈ Ico q p, h t < g t := fun t ht => by
    by_contra hc
    exact absurd (csInf_le hsb ⟨⟨ht.1, ht.2.le.trans hp.1.2⟩, not_lt.1 hc⟩) ht.2.not_ge
  have hgq : h q < g q := by rw [hq]; exact hpos q ⟨huq, hqv⟩
  have hqp : q < p := hp.1.1.lt_of_ne fun e => hgq.not_ge (e ▸ hp.2)
  have hgp : g p = h p := by
    refine hp.2.antisymm (not_lt.1 fun hlt => ?_)
    obtain ⟨t, ht, he⟩ := intermediate_value_Ioo' hqp.le (hg.sub hh).continuousOn
      (show (0 : ℝ) ∈ Ioo (g p - h p) (g q - h q) from ⟨by linarith, by linarith⟩)
    exact absurd (csInf_le hsb ⟨⟨ht.1.le, ht.2.le.trans hp.1.2⟩, by
      simp only [Pi.sub_apply] at he; linarith⟩) ht.2.not_ge
  have hpφ : p < φ₂ := hp.1.2.lt_of_ne fun e => hgh₂.ne (e ▸ hgp)
  have hball : ∀ t ∈ Icc φ₁ φ₂, |g t| < ρ ∧ |h t| < ρ := fun t ht => by
    rcases lt_or_ge t u with htu | htu
    · obtain ⟨-, -, -, -, a, b⟩ := hlsub ⟨hφ₁.trans_le ht.1, htu⟩
      exact ⟨a, b⟩
    · exact hb t ⟨htu, ht.2.trans hφ₂.2.le⟩
  refine ⟨p, φ₁, φ₂, e1, hφ₁u, hpφ, hφ₂.2, by linarith [hφ₂.2],
    ⟨huq, hqp, by linarith [hφ₂.2], hg.continuousOn, hh.continuousOn, fun t ht => ?_, hu, hq, hgp,
      fun t ht => hpos t ⟨ht.1, ht.2.trans_lt hqv⟩, hbefore, hneg'⟩,
    ⟨(abs_lt.1 e5).1, e4, e3⟩, ⟨hg₂, hgh₂, (abs_lt.1 (hb φ₂ ⟨by linarith [hφ₂.1], hφ₂.2.le⟩).2).2⟩,
    hball⟩
  obtain ⟨a, b⟩ := hb t ⟨ht.1, by linarith [ht.2, hφ₂.2]⟩
  exact ⟨a.trans hρ, b.trans hρ⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Outside closed strips.**  If the surface cut along the cores of disjoint bands is
preconnected, so is the surface cut along closed strips. -/
theorem isPreconnected_compl_closed_strips {d : ℕ} {G : Fin d → ℝ × ℝ → S}
    (hG : ∀ i, IsBand (G i))
    (hd : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → G i p = G j q → i = j) {r : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (hconn : IsPreconnected (⋃ i, range fun s => G i (s, 0))ᶜ) :
    IsPreconnected (⋃ i, G i '' (univ ×ˢ Icc (-r) r))ᶜ := by
  set K : ℝ → Set S := fun t => (⋃ i, G i '' {p | |p.2| < t})ᶜ
  have hK : (⋃ i, G i '' (univ ×ˢ Icc (-r) r))ᶜ = ⋃₀ (K '' Ioo r 1) := by
    ext x
    refine ⟨fun hx => ?_, fun hx hx' => ?_⟩
    · by_cases h : ∃ i p, |(p : ℝ × ℝ).2| < 1 ∧ G i p = x
      · obtain ⟨i, p, hp, rfl⟩ := h
        have hrp : r < |p.2| := not_le.1 fun hle =>
          hx (mem_iUnion.2 ⟨i, p, ⟨mem_univ _, abs_le.1 hle⟩, rfl⟩)
        refine ⟨_, mem_image_of_mem _ ⟨hrp, hp⟩, fun h' => ?_⟩
        obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h'
        obtain rfl := hd j i q p (hq.trans hp) hp he
        rw [mem_ofPred_eq, ((hG j).injective q p (hq.trans hp) hp he).1] at hq
        exact lt_irrefl _ hq
      · obtain ⟨t, ht⟩ := exists_between hr1
        refine ⟨_, mem_image_of_mem _ ht, fun h' => ?_⟩
        obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 h'
        exact h ⟨j, q, hq.trans ht.2, he⟩
    · obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := hx
      obtain ⟨j, q, hq, he⟩ := mem_iUnion.1 hx'
      exact hxt (mem_iUnion.2 ⟨j, q, (abs_le.2 hq.2).trans_lt ht.1, he⟩)
  rw [hK]
  refine IsPreconnected.sUnion_directed ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    exact ⟨K (min t t'), ⟨_, ⟨lt_min ht.1 ht'.1, (min_le_left _ _).trans_lt ht.2⟩, rfl⟩,
      compl_subset_compl.2 (iUnion_mono fun i => image_mono fun q (hq : |q.2| < min t t') =>
        hq.trans_le (min_le_left _ _)),
      compl_subset_compl.2 (iUnion_mono fun i => image_mono fun q (hq : |q.2| < min t t') =>
        hq.trans_le (min_le_right _ _))⟩
  · rintro _ ⟨t, ht, rfl⟩
    simpa [K] using isPreconnected_diff_strips hG hd (D := ∅) (fun _ _ _ => notMem_empty _)
      (hr.trans_lt ht.1) ht.2 (by simpa using hconn)

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
