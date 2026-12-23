/-
A half plane with bands and the ribbon graphs in it.
-/
import Canon.Lemmas.Manifold.SurjectiveMFDerivOpen
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.SlabModel.Basic
import Canon.Published2.BandGraph
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# A half plane with bands and the ribbon graphs in it

In the proofs a surface with marked points is described by a plane in it, through the marked points,
and by bands attached to a half plane of this plane.  The bands may cross each other.  A large
square of the half plane and strips along some of the bands are an official ribbon graph with one
vertex exactly when these strips do not cross.

In the other direction, a plane and bands are a half plane with bands in the sense of the proofs
exactly when

* every band alone gives official ribbon graphs, made of a square and a strip along the band, and
* the plane is smoothly embedded, with the marked points on its first axis, and the bands are smooth
  and begin and end straight, at separate feet.

## Main definitions and results

* `Published2.Links.BandGraph.PlaneBands`: a plane, bands and the places of their feet.
* `Published2.Links.BandGraph.IsGraph`: the ribbon graphs of squares and strips.
* `Published2.Links.BandGraph.exists_isGraph_iff`: the ribbon graphs in a half plane with bands.
* `Published2.Links.BandGraph.exists_planeBands_eq_iff`: half planes with bands from ribbon graphs.
* `Published2.Links.BandGraph.mem_core_iff`: the core is made of the surfaces of ribbon graphs.
* `Published2.Links.BandGraph.eventually_mem_disc`: the discs go through the marked points.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.BandGraph

open Canon

/-- A plane and finitely many bands in a space, with the places and half the width of the feet of
the bands, without conditions. -/
structure PlaneBands (S : Type*) where
  /-- The number of bands. -/
  numBands : ℕ
  /-- The plane. -/
  disc : ℂ → S
  /-- The bands. -/
  band : Fin numBands → ℂ → S
  /-- The places of the feet, `false` for the start. -/
  foot : Fin numBands → Bool → ℝ
  /-- Half the width of the feet. -/
  width : ℝ

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {n : ℕ} {x : Fin n → S}

/-- The plane and the bands of a half plane with bands. -/
def planeBands (B : BandSurface I x) : PlaneBands S :=
  ⟨B.numBands, B.disc, B.band, B.foot, B.width⟩

/-- The plane is smoothly embedded in the interior of the surface, with the marked points on its
first axis, and the bands are smooth and begin and end straight on the line at height one, at
separate feet.  The bands need not be embedded, and they may run into the half plane. -/
structure PlaneBands.IsStraight (I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
    (x : Fin n → S) (D : PlaneBands S) : Prop where
  disc_smooth : ContMDiff 𝓘(ℝ, ℂ) I ∞ D.disc
  disc_injective : Function.Injective D.disc
  disc_differential : ∀ z, Function.Injective (differential 𝓘(ℝ, ℂ) I D.disc z)
  disc_interior : ∀ z, I.IsInteriorPoint (D.disc z)
  disc_point : ∀ i : Fin n, D.disc ((i : ℂ) + 1) = x i
  width_pos : 0 < D.width
  foot_lt : ∀ q, D.foot q false < D.foot q true
  foot_separated : Pairwise fun a b : Fin D.numBands × Bool =>
    2 * D.width < |D.foot a.1 a.2 - D.foot b.1 b.2|
  band_smooth : ∀ q, ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (D.band q) bandStrip
  band_differential : ∀ q, ∀ z ∈ bandStrip,
    Function.Injective (differential 𝓘(ℝ, ℂ) I (D.band q) z)
  band_interior : ∀ q, ∀ z ∈ bandStrip, I.IsInteriorPoint (D.band q z)
  band_start : ∀ q, ∀ z ∈ bandStrip, z.re < 1 / 4 →
    D.band q z = D.disc ⟨D.foot q false - D.width * z.im, 1 + z.re⟩
  band_end : ∀ q, ∀ z ∈ bandStrip, 3 / 4 < z.re →
    D.band q z = D.disc ⟨D.foot q true + D.width * z.im, 2 - z.re⟩

/-- The ribbon graph `G` with one vertex has as its disc the square of side `2 * R` in the plane
with its upper side on the line at height one, and as its bands the strips of half width `t` along
the bands in `J`. -/
def IsGraph [T2Space S] {k : ℕ} (disc : ℂ → S) (band : Fin k → ℂ → S) (R t : ℝ) (J : Set (Fin k))
    (G : Published2.BandGraph Unit J S) : Prop :=
  (∀ p, G.disc () p = disc ⟨R * p.1, 1 - R + R * p.2⟩) ∧
    ∀ (q : J) p, G.band q p = band q ⟨p.1, t * p.2⟩

variable (B : BandSurface I x)

/-- A point of a square of side `2 * R` below the line at height one. -/
private def squarePoint (R : ℝ) (p : ℝ × ℝ) : ℂ := ⟨R * p.1, 1 - R + R * p.2⟩

/-- A point of the closed strip of half width `t` along a band. -/
private def bandPoint (t : ℝ) (p : ℝ × ℝ) : ℂ := ⟨p.1, t * p.2⟩

private theorem continuous_squarePoint (R : ℝ) : Continuous (squarePoint R) := by
  have h : squarePoint R = fun p => Complex.equivRealProdCLM.symm (R * p.1, 1 - R + R * p.2) :=
    funext fun p => rfl
  rw [h]
  fun_prop

private theorem continuous_bandPoint (t : ℝ) : Continuous (bandPoint t) := by
  have h : bandPoint t = fun p => Complex.equivRealProdCLM.symm (p.1, t * p.2) :=
    funext fun p => rfl
  rw [h]
  fun_prop

private theorem bandPoint_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {p : ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) : bandPoint t p ∈ bandStrip := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hp
  obtain ⟨h4, h5⟩ := ht
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [bandPoint] <;> nlinarith

/-- An end of a band is attached to the upper side of the square. -/
private theorem band_end {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (0 : ℝ) 1) (q : Fin B.numBands)
    (b : Bool) (h : |B.foot q b| + B.width ≤ R) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) :
    ∃ r ∈ Icc (-1 : ℝ) 1, B.band q (bandPoint t (if b then 1 else 0, s)) =
      B.disc (squarePoint R (r, 1)) := by
  have hw := B.width_pos
  obtain ⟨h1, h2⟩ := abs_le.1 (le_sub_iff_add_le.2 h)
  have key (c : ℝ) (hc : |c| ≤ B.width) : (B.foot q b + c) / R ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨h3, h4⟩ := abs_le.1 hc
    rw [mem_Icc, le_div_iff₀ hR, div_le_iff₀ hR]
    constructor <;> linarith
  have hs' : |B.width * (t * s)| ≤ B.width := by
    rw [abs_mul, abs_of_pos hw, abs_mul, abs_of_pos ht.1]
    have : |s| ≤ 1 := abs_le.2 hs
    nlinarith [abs_nonneg s, ht.1, ht.2, mul_le_one₀ ht.2.le (abs_nonneg s) this]
  cases b
  · refine ⟨_, key (-(B.width * (t * s))) (by rwa [abs_neg]), ?_⟩
    rw [B.band_start q _ (bandPoint_mem ht ⟨by simp, hs⟩) (by simp [bandPoint])]
    congr 1
    apply Complex.ext
    · simp only [bandPoint, squarePoint]
      field_simp
      ring
    · simp [bandPoint, squarePoint]
  · refine ⟨_, key (B.width * (t * s)) hs', ?_⟩
    rw [B.band_end q _ (bandPoint_mem ht ⟨by simp, hs⟩) (by norm_num [bandPoint])]
    congr 1
    apply Complex.ext
    · simp only [bandPoint, squarePoint]
      field_simp
    · norm_num [bandPoint, squarePoint]

private theorem bandPoint_image {t : ℝ} (ht : 0 < t) (q : Fin B.numBands) :
    (fun p => B.band q (bandPoint t p)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      B.band q '' (Icc (0 : ℝ) 1 ×ℂ Icc (-t) t) := by
  ext y
  constructor
  · rintro ⟨p, ⟨hp1, hp2, hp3⟩, rfl⟩
    refine ⟨_, ⟨hp1, ?_, ?_⟩, rfl⟩ <;> simp only [bandPoint] <;> nlinarith
  · rintro ⟨z, ⟨hz1, hz2, hz3⟩, rfl⟩
    refine ⟨(z.re, z.im / t), ⟨hz1, ?_, ?_⟩, congrArg (B.band q) (Complex.ext rfl ?_)⟩
    · rw [le_div_iff₀ ht]
      linarith
    · rw [div_le_iff₀ ht]
      linarith
    · simp only [bandPoint]
      field_simp

/-- **The ribbon graphs in a half plane with bands.**  The strips of half width `t` along some of
the bands, with a square of the half plane that is large enough for their feet, are a ribbon graph
exactly when the strips are disjoint. -/
theorem exists_isGraph_iff [T2Space S] {R t : ℝ} (hR : 0 < R) (ht : t ∈ Ioo (0 : ℝ) 1)
    {J : Set (Fin B.numBands)} (h : ∀ q ∈ J, ∀ b, |B.foot q b| + B.width ≤ R) :
    (∃ G, IsGraph B.disc B.band R t J G) ↔
      J.PairwiseDisjoint fun q => B.band q '' (Icc (0 : ℝ) 1 ×ℂ Icc (-t) t) := by
  constructor
  · rintro ⟨G, -, hG⟩ q hqJ q' hqJ' hq
    change Disjoint (B.band q '' _) (B.band q' '' _)
    rw [← bandPoint_image B ht.1, ← bandPoint_image B ht.1]
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', he⟩
    exact hq (congrArg Subtype.val (G.band_injective ⟨q, hqJ⟩ ⟨q', hqJ'⟩ p hp p' hp'
      ((hG ⟨q, hqJ⟩ p).trans (he.symm.trans (hG ⟨q', hqJ'⟩ p').symm))).1)
  · intro hd
    have hsq {p p' : ℝ × ℝ} (he : B.disc (squarePoint R p) = B.disc (squarePoint R p')) :
        p = p' := by
      have h1 := B.disc_injective he
      have h2 : R * p.1 = R * p'.1 := congrArg Complex.re h1
      have h3 : 1 - R + R * p.2 = 1 - R + R * p'.2 := congrArg Complex.im h1
      exact Prod.ext (mul_left_cancel₀ hR.ne' h2) (mul_left_cancel₀ hR.ne' (add_left_cancel h3))
    refine ⟨⟨inferInstance, inferInstance, fun _ _ => (), fun _ p => B.disc (squarePoint R p),
      fun (q : J) p => B.band q (bandPoint t p), fun _ => (B.disc_smooth.continuous.comp
        (continuous_squarePoint R)).continuousOn, fun (q : J) => (B.band_smooth q).continuousOn.comp
          (continuous_bandPoint t).continuousOn fun p hp => bandPoint_mem ht hp,
      fun _ _ p _ p' _ he => ⟨rfl, hsq he⟩, fun q q' p hp p' hp' he => ?_, fun q b s hs => ?_,
      fun q _ p hp p' hp' he => ?_⟩, fun _ => rfl, fun _ _ => rfl⟩
    · obtain ⟨q, hq⟩ := q
      obtain ⟨q', hq'⟩ := q'
      obtain rfl : q = q' := by
        by_contra hne
        have h1 : Disjoint (B.band q '' _) (B.band q' '' _) := hd hq hq' hne
        rw [← bandPoint_image B ht.1, ← bandPoint_image B ht.1] at h1
        exact h1.ne_of_mem ⟨p, hp, rfl⟩ ⟨p', hp', rfl⟩ he
      have h1 := B.band_injOn q (bandPoint_mem ht hp) (bandPoint_mem ht hp') he
      have h2 : t * p.2 = t * p'.2 := congrArg Complex.im h1
      exact ⟨rfl, Prod.ext (congrArg Complex.re h1) (mul_left_cancel₀ ht.1.ne' h2)⟩
    · obtain ⟨r, hr, he⟩ := band_end B hR ht q b (h q q.2 b) hs
      exact ⟨(r, 1), by simpa [Prod.norm_def, abs_le] using hr, he.symm⟩
    · obtain ⟨q, hq⟩ := q
      have hp2 : p'.2 ≤ 1 := by
        have := (abs_le.1 ((norm_snd_le p').trans (mem_closedBall_zero_iff.1 hp'))).2
        exact this
      obtain ⟨b, hb⟩ : ∃ b : Bool, p.1 = if b then 1 else 0 := by
        by_contra hne
        push Not at hne
        have h0 : p.1 ≠ 0 := by simpa using hne false
        have h1 : p.1 ≠ 1 := by simpa using hne true
        exact B.band_disc q _ (bandPoint_mem ht hp) ⟨hp.1.1.lt_of_ne' h0, hp.1.2.lt_of_ne h1⟩
          (squarePoint R p') (by simp only [squarePoint]; nlinarith) he
      refine ⟨by cases b <;> simp [hb], ?_⟩
      obtain ⟨r, hr, he'⟩ := band_end B hR ht q b (h q hq b) hp.2
      obtain rfl : p' = (r, 1) := hsq (he.symm.trans ((congrArg (fun c => B.band q
        (bandPoint t (c, p.2))) hb).trans he'))
      simpa [Prod.norm_def, abs_le] using hr

/-- **Half planes with bands from ribbon graphs.**  A plane and bands are a half plane with bands
exactly when the plane is smoothly embedded and the bands are smooth with straight ends at separate
feet, and every square with its upper side on the line at height one that is large enough for the
feet of a band forms a ribbon graph with each closed strip along this band. -/
theorem exists_planeBands_eq_iff [T2Space S] {D : PlaneBands S} :
    (∃ B : BandSurface I x, planeBands B = D) ↔ D.IsStraight I x ∧
      ∀ q, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ R, (∀ b, |D.foot q b| + D.width ≤ R) →
        ∃ G, IsGraph D.disc D.band R t {q} G := by
  constructor
  · rintro ⟨B, rfl⟩
    refine ⟨⟨B.disc_smooth, B.disc_injective, B.disc_differential, B.disc_interior, B.disc_point,
      B.width_pos, B.foot_lt, B.foot_separated, B.band_smooth, B.band_differential,
      B.band_interior, B.band_start, B.band_end⟩, fun q t ht R h => ?_⟩
    have hR : 0 < R := (add_pos_of_nonneg_of_pos (abs_nonneg _) B.width_pos).trans_le (h false)
    exact (exists_isGraph_iff B hR ht (by rintro _ rfl; exact h)).2 (pairwise_singleton q _)
  · rintro ⟨hD, hG⟩
    have hmem {z : ℂ} (h : z.re ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 < t) (hz : |z.im| ≤ t) :
        (z.re, z.im / t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨h, abs_le.1 (by rwa [abs_div, abs_of_pos ht, div_le_one ht])⟩
    have hstrip (z : ℂ) {t : ℝ} (ht : 0 < t) : (⟨z.re, t * (z.im / t)⟩ : ℂ) = z :=
      Complex.ext rfl (mul_div_cancel₀ _ ht.ne')
    have hfoot (q : Fin D.numBands) (b : Bool) :
        |D.foot q b| ≤ |D.foot q false| + |D.foot q true| := by
      cases b
      exacts [le_add_of_nonneg_right (abs_nonneg _), le_add_of_nonneg_left (abs_nonneg _)]
    -- the middle of a band misses the half plane
    have hdisc (q : Fin D.numBands) (z : ℂ) (hz : z ∈ bandStrip) (h : z.re ∈ Ioo (0 : ℝ) 1)
        (w : ℂ) (hw : w.im ≤ 1) : D.band q z ≠ D.disc w := by
      intro he
      obtain ⟨t, hzt, ht1⟩ := exists_between (abs_lt.2 hz.2)
      have ht0 := (abs_nonneg _).trans_lt hzt
      have hf := (abs_nonneg _).trans (hfoot q false)
      set R := |D.foot q false| + |D.foot q true| + D.width + |w.re| + |w.im| + 1 with hR
      have h1 := abs_nonneg w.re
      have h2 := neg_abs_le w.im
      have h3 := abs_nonneg w.im
      have h4 := hD.width_pos
      have hR0 : 0 < R := by linarith
      have hRne := hR0.ne'
      obtain ⟨G, hG1, hG2⟩ := hG q t ⟨ht0, ht1⟩ R fun b => by linarith [hfoot q b]
      refine (G.attach ⟨q, rfl⟩ () _ (hmem (Ioo_subset_Icc_self h) ht0 hzt.le)
        (w.re / R, (w.im - 1 + R) / R) ?_ ?_).1.elim h.1.ne' h.2.ne
      · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_div, abs_of_pos hR0, div_le_one hR0, abs_div, abs_of_pos hR0, div_le_one hR0]
        exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩
      · rw [hG1, hG2, hstrip z ht0, he]
        refine congrArg _ (Complex.ext ?_ ?_) <;> simp only <;> field_simp
        ring
    have hmid (q : Fin D.numBands) {z w : ℂ} (hz : z ∈ bandStrip) (h : z.re ∈ Icc (0 : ℝ) 1)
        (hw : w ∈ bandStrip) (h' : w.re ∈ Icc (0 : ℝ) 1) (he : D.band q z = D.band q w) :
        z = w := by
      obtain ⟨t, hzt, ht1⟩ := exists_between (max_lt (abs_lt.2 hz.2) (abs_lt.2 hw.2))
      obtain ⟨hzt, hwt⟩ := max_lt_iff.1 hzt
      have ht0 := (abs_nonneg _).trans_lt hzt
      obtain ⟨G, -, hG2⟩ := hG q t ⟨ht0, ht1⟩ _ fun b => add_le_add_left (hfoot q b) D.width
      have h1 := (G.band_injective ⟨q, rfl⟩ ⟨q, rfl⟩ _ (hmem h ht0 hzt.le) _ (hmem h' ht0 hwt.le)
        (by rw [hG2, hG2, hstrip z ht0, hstrip w ht0, he])).2
      exact Complex.ext (congrArg Prod.fst h1) ((div_left_inj' ht0.ne').1 (congrArg Prod.snd h1))
    -- an end of a band lies in the half plane, at a place that determines it
    let place (q : Fin D.numBands) (b : Bool) (z : ℂ) : ℂ :=
      ⟨D.foot q b + D.width * (if b then z.im else -z.im), if b then 2 - z.re else 1 + z.re⟩
    have hend (q : Fin D.numBands) {z : ℂ} (hz : z ∈ bandStrip) (h : z.re ∉ Ioo (0 : ℝ) 1) :
        ∃ b, D.band q z = D.disc (place q b z) ∧ (place q b z).im ≤ 1 := by
      rcases le_or_gt z.re 0 with h0 | h0
      · refine ⟨false, ?_, by simpa [place] using h0⟩
        rw [hD.band_start q z hz (by linarith)]
        exact congrArg _ (Complex.ext (by simp [place, sub_eq_add_neg]) (by simp [place]))
      · have h1 : 1 ≤ z.re := not_lt.1 fun h1 => h ⟨h0, h1⟩
        refine ⟨true, ?_, by simp only [place, if_true]; linarith⟩
        rw [hD.band_end q z hz (by linarith)]
        exact congrArg _ (Complex.ext (by simp [place]) (by simp [place]))
    refine ⟨⟨D.numBands, D.disc, D.band, D.foot, D.width, hD.disc_smooth, hD.disc_injective,
      hD.disc_differential, hD.disc_interior, hD.disc_point, hD.width_pos, hD.foot_lt,
      hD.foot_separated, hD.band_smooth, fun q z hz w hw he => ?_, hD.band_differential,
      hD.band_interior, hD.band_start, hD.band_end, hdisc⟩, rfl⟩
    by_cases h : z.re ∈ Ioo (0 : ℝ) 1
    · by_cases h' : w.re ∈ Ioo (0 : ℝ) 1
      · exact hmid q hz (Ioo_subset_Icc_self h) hw (Ioo_subset_Icc_self h') he
      · obtain ⟨b, hb, hb1⟩ := hend q hw h'
        exact (hdisc q z hz h _ hb1 (he.trans hb)).elim
    · obtain ⟨b, hb, hb1⟩ := hend q hz h
      by_cases h' : w.re ∈ Ioo (0 : ℝ) 1
      · exact (hdisc q w hw h' _ hb1 (he.symm.trans hb)).elim
      · obtain ⟨c, hc, -⟩ := hend q hw h'
        have h1 := hD.disc_injective (hb.symm.trans (he.trans hc))
        have h2 : D.foot q b + D.width * (if b then z.im else -z.im) =
          D.foot q c + D.width * (if c then w.im else -w.im) := congrArg Complex.re h1
        have h3 : (if b then 2 - z.re else 1 + z.re) = if c then 2 - w.re else 1 + w.re :=
          congrArg Complex.im h1
        obtain rfl : b = c := by
          by_contra hbc
          have hs {v : ℂ} (hv : v ∈ bandStrip) (b : Bool) : |if b then v.im else -v.im| < 1 := by
            cases b
            exacts [(abs_neg _).trans_lt (abs_lt.2 hv.2), abs_lt.2 hv.2]
          refine (hD.foot_separated (i := (q, b)) (j := (q, c)) fun h => hbc
            (congrArg Prod.snd h)).not_ge ?_
          have h4 := abs_lt.1 (hs hz b)
          have h5 := abs_lt.1 (hs hw c)
          have h6 := hD.width_pos
          exact abs_le.2 ⟨by nlinarith, by nlinarith⟩
        have h4 := mul_left_cancel₀ hD.width_pos.ne' (add_left_cancel h2)
        cases b
        · exact Complex.ext (add_left_cancel h3) (neg_injective h4)
        · exact Complex.ext (sub_right_injective h3) h4

/-- An immersion of an open part of the plane into the interior of a surface has open images. -/
private theorem isOpen_image {f : ℂ → S} {U : Set ℂ} (hU : IsOpen U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ f U)
    (hd : ∀ z ∈ U, Function.Injective (differential 𝓘(ℝ, ℂ) I f z)) : IsOpen (f '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hs : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) I f z) :=
    ((mfderiv 𝓘(ℝ, ℂ) I f z).toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (show Module.finrank ℝ ℂ = Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) by
        simp [Complex.finrank_real_complex])).1 (hd z hz)
  rw [← Manifold.map_nhds_eq_of_surjective_mfderiv (((hf z hz).contMDiffAt (hU.mem_nhds hz)).of_le
    (mod_cast le_top)) hs BoundarylessManifold.isInteriorPoint]
  exact image_mem_map (hU.mem_nhds hz)

/-- The surface of a ribbon graph of squares and strips. -/
private theorem surface_eq [T2Space S] {R t : ℝ} {J : Set (Fin B.numBands)}
    {G : Published2.BandGraph Unit J S} (hG : IsGraph B.disc B.band R t J G) (ht : 0 < t) :
    G.surface = (fun p => B.disc (squarePoint R p)) '' closedBall 0 1 ∪
      ⋃ q ∈ J, B.band q '' (Icc (0 : ℝ) 1 ×ℂ Icc (-t) t) := by
  rw [Published2.BandGraph.surface, biUnion_eq_iUnion]
  exact congrArg₂ (· ∪ ·) ((iSup_unique (f := fun v => G.disc v '' closedBall 0 1)).trans
    (congrArg (· '' _) (funext hG.1))) (iUnion_congr fun q =>
      (congrArg (· '' _) (funext (hG.2 q))).trans (bandPoint_image B ht q))

/-- **The core of a half plane with bands**, the open half plane with the open middle halves of the
bands, is the union of the interiors of the surfaces that the ribbon graphs with at most one band
have, for strips of half width `1 / 2`. -/
theorem mem_core_iff [T2Space S] {y : S} : y ∈ B.core ↔
    ∃ R > 0, ∃ (J : Set (Fin B.numBands)) (G : Published2.BandGraph Unit J S),
      J.Subsingleton ∧ IsGraph B.disc B.band R (1 / 2) J G ∧ y ∈ interior G.surface := by
  have ht : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have hsq {R : ℝ} (hR : 0 < R) {w : ℂ} (h1 : |w.re| ≤ R) (h2 : 1 - 2 * R ≤ w.im)
      (h3 : w.im ≤ 1) : B.disc w ∈ (fun p => B.disc (squarePoint R p)) '' closedBall 0 1 := by
    have hRne := hR.ne'
    refine ⟨(w.re / R, (w.im - 1 + R) / R), ?_, congrArg _ (Complex.ext ?_ ?_)⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_div, abs_of_pos hR, div_le_one hR, abs_div, abs_of_pos hR, div_le_one hR]
      exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩
    · simp only [squarePoint]
      field_simp
    · simp only [squarePoint]
      field_simp
      ring
  constructor
  · rintro (⟨z, hz, rfl⟩ | hy)
    · have hz : z.im < 1 := hz
      have h1 := neg_abs_le z.im
      have h2 := neg_abs_le z.re
      have h3 := le_abs_self z.re
      have h4 := abs_nonneg z.re
      have h5 := abs_nonneg z.im
      set R := |z.re| + |z.im| + 1
      have hR : 0 < R := by positivity
      obtain ⟨G, hG⟩ := (exists_isGraph_iff B hR ht (J := ∅) (by simp)).2 (by simp)
      refine ⟨R, hR, ∅, G, subsingleton_empty, hG, mem_interior.2
        ⟨B.disc '' (Ioo (-R) R ×ℂ Ioo (1 - 2 * R) 1), ?_, isOpen_image (isOpen_Ioo.reProdIm
          isOpen_Ioo) B.disc_smooth.contMDiffOn fun z _ => B.disc_differential z, z, ?_, rfl⟩⟩
      · rw [surface_eq B hG ht.1]
        rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
        exact .inl (hsq hR (abs_lt.2 hw1).le hw2.1.le hw2.2.le)
      · exact ⟨⟨by linarith, by linarith⟩, by linarith, hz⟩
    · obtain ⟨q, z, hz, rfl⟩ := mem_iUnion.1 hy
      have hw := B.width_pos
      set R := |B.foot q false| + |B.foot q true| + B.width + 1
      have hR : 1 ≤ R := by linarith [abs_nonneg (B.foot q false), abs_nonneg (B.foot q true)]
      have hR0 := zero_lt_one.trans_le hR
      have hf (b : Bool) : |B.foot q b| + B.width ≤ R := by
        cases b <;> linarith [abs_nonneg (B.foot q false), abs_nonneg (B.foot q true)]
      obtain ⟨G, hG⟩ := (exists_isGraph_iff B hR0 ht (J := {q})
        (by rintro _ rfl; exact hf)).2 (pairwise_singleton q _)
      refine ⟨R, hR0, {q}, G, subsingleton_singleton, hG, mem_interior.2
        ⟨B.band q '' (bandStrip ∩ {z | |z.im| < 1 / 2}), ?_, isOpen_image ((isOpen_Ioo.reProdIm
          isOpen_Ioo).inter (isOpen_lt Complex.continuous_im.abs continuous_const))
            ((B.band_smooth q).mono inter_subset_left) fun z hz => B.band_differential q z hz.1,
          z, hz, rfl⟩⟩
      rw [surface_eq B hG ht.1]
      rintro _ ⟨w, ⟨hw1, hw2⟩, rfl⟩
      have hw2 : |w.im| < 1 / 2 := hw2
      have hw3 : |B.width * w.im| ≤ B.width := by
        rw [abs_mul, abs_of_pos hw]
        nlinarith
      rcases lt_or_ge w.re 0 with h0 | h0
      · rw [B.band_start q w hw1 (by linarith)]
        exact .inl (hsq hR0 ((abs_sub _ _).trans ((add_le_add_right hw3 _).trans (hf false)))
          (by simp only; linarith [hw1.1.1]) (by simp only; linarith))
      · rcases lt_or_ge 1 w.re with h1 | h1
        · rw [B.band_end q w hw1 (by linarith)]
          exact .inl (hsq hR0 ((abs_add_le _ _).trans ((add_le_add_right hw3 _).trans (hf true)))
            (by simp only; linarith [hw1.1.2]) (by simp only; linarith))
        · exact .inr (mem_biUnion rfl ⟨w, ⟨⟨h0, h1⟩, abs_le.1 hw2.le⟩, rfl⟩)
  · rintro ⟨R, hR, J, G, hJ, hG, hy⟩
    rw [surface_eq B hG ht.1] at hy
    have hstrip : Icc (0 : ℝ) 1 ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ bandStrip := fun z hz =>
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hp {p : ℝ × ℝ} (hp : p ∈ closedBall (0 : ℝ × ℝ) 1) : (squarePoint R p).im ≤ 1 := by
      have h1 := (abs_le.1 ((norm_snd_le p).trans (mem_closedBall_zero_iff.1 hp))).2
      simp only [squarePoint]
      nlinarith
    -- an inner point of the surface in a band lies in the open middle half
    have hband {q : Fin B.numBands} (hq : q ∈ J) {z : ℂ}
        (hz : z ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2)) (h : B.band q z ∈ interior
          ((fun p => B.disc (squarePoint R p)) '' closedBall 0 1 ∪
            ⋃ q ∈ J, B.band q '' (Icc (0 : ℝ) 1 ×ℂ Icc (-(1 / 2)) (1 / 2)))) :
        B.band q z ∈ B.core := by
      refine .inr (mem_iUnion.2 ⟨q, z, ⟨hstrip hz, (abs_le.2 hz.2).lt_of_ne fun h0 => ?_⟩, rfl⟩)
      let v (s : ℝ) : ℂ := ⟨z.re + s * (1 / 2 - z.re), z.im * (1 + s)⟩
      have hv : Continuous v := Complex.equivRealProdCLM.symm.continuous.comp
        (show Continuous fun s : ℝ => (z.re + s * (1 / 2 - z.re), z.im * (1 + s)) by fun_prop)
      have h1 := ((B.band_smooth q).continuousOn.continuousAt ((isOpen_Ioo.reProdIm
        isOpen_Ioo).mem_nhds (hstrip hz))).tendsto.comp ((hv.tendsto' 0 z (by simp [v])).mono_left
          (nhdsWithin_le_nhds (s := Ioi 0)))
      obtain ⟨s, hs, hs0, hs1⟩ := ((h1.eventually (isOpen_interior.mem_nhds h)).and
        (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num))).exists
      have hre : (v s).re ∈ Ioo (0 : ℝ) 1 := by
        simp only [v]
        constructor <;> nlinarith [hz.1.1, hz.1.2]
      have him : |(v s).im| = (1 + s) / 2 := by
        simp only [v]
        rw [abs_mul, h0, abs_of_pos (by linarith)]
        ring
      have hvs : v s ∈ bandStrip :=
        ⟨⟨by linarith [hre.1], by linarith [hre.2]⟩, abs_lt.1 (by rw [him]; linarith)⟩
      rcases interior_subset hs with ⟨p, hp1, he⟩ | h2
      · exact B.band_disc q _ hvs hre _ (hp hp1) he.symm
      · obtain ⟨q', hq', w, hw, he⟩ := mem_iUnion₂.1 h2
        obtain rfl := hJ hq hq'
        rw [← B.band_injOn q (hstrip hw) hvs he] at him
        linarith [abs_le.2 hw.2]
    rcases interior_subset hy with ⟨p, hp1, rfl⟩ | h1
    · rcases (hp hp1).lt_or_eq with h2 | h2
      · exact .inl ⟨_, h2, rfl⟩
      · -- a point on the line is a limit of points above it, which lie in a band
        have hT : IsClosed (⋃ q ∈ J, B.band q '' (Icc (0 : ℝ) 1 ×ℂ Icc (-(1 / 2)) (1 / 2))) :=
          J.toFinite.isClosed_biUnion fun q _ => ((isCompact_Icc.reProdIm
            isCompact_Icc).image_of_continuousOn
              ((B.band_smooth q).continuousOn.mono hstrip)).isClosed
        have h3 : Tendsto (fun s : ℝ => B.disc (squarePoint R p + s * Complex.I)) (𝓝[>] 0)
            (𝓝 (B.disc (squarePoint R p))) := by
          refine (Continuous.tendsto' ?_ _ _ (by simp)).mono_left nhdsWithin_le_nhds
          exact B.disc_smooth.continuous.comp (by fun_prop)
        have h4 := hT.mem_of_tendsto h3 (by
          filter_upwards [h3.eventually (isOpen_interior.mem_nhds hy), self_mem_nhdsWithin]
            with s hs hs0
          refine (interior_subset hs).resolve_left ?_
          rintro ⟨p', hp', he⟩
          have h5 := congrArg Complex.im (B.disc_injective he)
          have h6 : (squarePoint R p + s * Complex.I).im = (squarePoint R p).im + s := by simp
          rw [h6, h2] at h5
          linarith [hp hp', mem_Ioi.1 hs0])
        obtain ⟨q, hq, z, hz, he⟩ := mem_iUnion₂.1 h4
        exact he.subst (motive := (· ∈ B.core)) (hband hq hz (he.symm.subst (motive := (· ∈ _)) hy))
    · obtain ⟨q, hq, z, hz, rfl⟩ := mem_iUnion₂.1 h1
      exact hband hq hz hy

/-- For large squares the marked points lie in the disc of the ribbon graph. -/
theorem eventually_mem_disc : ∀ᶠ R : ℝ in atTop, ∀ i : Fin n,
    x i ∈ (fun p : ℝ × ℝ => B.disc ⟨R * p.1, 1 - R + R * p.2⟩) '' ball 0 1 := by
  filter_upwards [eventually_gt_atTop ((n : ℝ) + 1)] with R hR i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hn : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hR0 : 0 < R := by linarith
  refine ⟨(((i : ℕ) + 1) / R, 1 - 1 / R), ?_, ?_⟩
  · rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    constructor
    · rw [Real.norm_of_nonneg (by positivity), div_lt_one hR0]
      linarith
    · have h1 : 0 < 1 / R := by positivity
      have h2 : 1 / R < 1 := by
        rw [div_lt_one hR0]
        linarith
      rw [Real.norm_of_nonneg (by linarith)]
      linarith
  · rw [← B.disc_point i]
    refine congrArg B.disc (Complex.ext ?_ ?_)
    · simp
      field_simp
    · simp
      field_simp
      ring

end Published2.Links.BandGraph
