/-
A solid torus with an annulus at its longitude is a lens with three sides glued.
-/
import Canon.Lemmas.FurtherProofs.NearSpheres.Proofs.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A solid torus with an annulus at its longitude

An annulus lies in a space so that one of its rims is the longitude of a solid torus.  Cut along
the meridian disc over `1` and the segment of the annulus that ends there, the union is a lens over
the unit square: it is flat over the left half, which is the annulus, and over the right half it is
the product of a disc and a segment.

## Main results

* `FurtherProofs.NearSpheres.exists_lens_of_annulus`
-/

open Set Metric Function Topology Real

noncomputable section

namespace FurtherProofs.NearSpheres

/-- The circle, run through once by the unit interval. -/
private def turn (t : ℝ) : Circle := Circle.exp (2 * π * t)

private theorem turn_eq_turn {s t : ℝ} : turn s = turn t ↔ ∃ m : ℤ, s = t + m := by
  refine Circle.exp_eq_exp.trans (exists_congr fun m => ?_)
  have := two_pi_pos
  constructor
  · intro h
    refine mul_left_cancel₀ this.ne' ?_
    linarith
  · rintro rfl
    ring

private theorem turn_eq_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : turn t = 1 ↔ t = 0 ∨ t = 1 := by
  have h0 : turn 0 = 1 := by simp [turn]
  rw [← h0, turn_eq_turn]
  constructor
  · rintro ⟨m, rfl⟩
    rw [zero_add] at ht ⊢
    have h1 : (0 : ℤ) ≤ m := by exact_mod_cast ht.1
    have h2 : m ≤ (1 : ℤ) := by exact_mod_cast ht.2
    obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    exacts [.inl Int.cast_zero, .inr Int.cast_one]
  · rintro (rfl | rfl)
    exacts [⟨0, by simp⟩, ⟨1, by simp⟩]

private theorem injOn_turn : InjOn turn (Ioo 0 1) := fun s hs t ht h => by
  obtain ⟨m, rfl⟩ := turn_eq_turn.1 h
  have h1 : (m : ℝ) < (1 : ℤ) := by push_cast; linarith [hs.2, ht.1]
  have h2 : ((-1 : ℤ) : ℝ) < m := by push_cast; linarith [hs.1, ht.2]
  obtain rfl : m = 0 := by
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  simp

private theorem exists_turn (u : Circle) : ∃ t ∈ Icc (0 : ℝ) 1, turn t = u := by
  obtain ⟨s, hs⟩ : ∃ s, turn s = u := ⟨(u : ℂ).arg / (2 * π), by
    rw [turn, mul_div_cancel₀ _ two_pi_pos.ne', Circle.exp_arg]⟩
  exact ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, hs ▸ turn_eq_turn.2
    ⟨-⌊s⌋, by rw [Int.fract]; push_cast; ring⟩⟩

/-- A solid torus with an annulus at its longitude is the image of a lens over the unit square,
which is injective off three sides; these go to the other rim of the annulus, to a segment of the
annulus and to a meridian disc. -/
theorem exists_lens_of_annulus {N : Type*} [TopologicalSpace N]
    (v : C(closedBall (0 : ℂ) 1 × Circle, N)) (hv : Injective v)
    (γ : C(Circle × Icc (0 : ℝ) 1, N)) (hγ : Injective γ)
    (h1 : ∀ (u : Circle) (z : closedBall (0 : ℂ) 1), (z : ℂ) = 1 → γ (u, 1) = v (z, u))
    (hγv : ∀ u r, γ (u, r) ∈ range v → r = 1) :
    ∃ (ρ : ℂ → ℝ) (F : ℂ × ℝ → N), Continuous ρ ∧ (∀ p, 0 ≤ ρ p) ∧
      ContinuousOn F (lens (Icc 0 1 ×ℂ Icc 0 1) ρ) ∧
      InjOn F {q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ | q.1.re ≠ 0 ∧ q.1.im ≠ 0 ∧ q.1.im ≠ 1} ∧
      F '' lens (Icc 0 1 ×ℂ Icc 0 1) ρ = range v ∪ range γ ∧
      ∀ q ∈ lens (Icc 0 1 ×ℂ Icc 0 1) ρ, (q.1.re = 0 ∨ q.1.im = 0 ∨ q.1.im = 1) ↔
        (∃ u, F q = γ (u, 0)) ∨ (∃ r, F q = γ (1, r)) ∨ ∃ z, F q = v (z, 1) := by
  classical
  -- the place in the disc, which is used over the right half
  let w : ℂ × ℝ → ℂ := fun q => ⟨3 - 4 * q.1.re, q.2⟩
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.sub (continuous_const.mul
      (Complex.continuous_re.comp continuous_fst))).prodMk
      continuous_snd)
  let ρ : ℂ → ℝ := fun p => √(1 - (3 - 4 * p.re) ^ 2)
  have hρ : Continuous ρ := continuous_sqrt.comp (continuous_const.sub
    ((continuous_const.sub (continuous_const.mul Complex.continuous_re)).pow 2))
  set L := lens (Icc 0 1 ×ℂ Icc 0 1) ρ
  have hleft : ∀ q ∈ L, q.1.re ≤ 1 / 2 → q.2 = 0 := fun q hq h => by
    have h0 : ρ q.1 = 0 := sqrt_eq_zero_of_nonpos (by nlinarith)
    exact abs_nonpos_iff.1 (h0 ▸ hq.2)
  have hright : ∀ q, q.1 ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 → 1 / 2 ≤ q.1.re →
      (|q.2| ≤ ρ q.1 ↔ w q ∈ closedBall (0 : ℂ) 1) := fun q hq h => by
    have hc : 0 ≤ 1 - (3 - 4 * q.1.re) ^ 2 := by nlinarith [hq.1.2]
    rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm,
      Complex.normSq_mk, Real.le_sqrt (abs_nonneg _) hc, sq_abs]
    constructor <;> intro h <;> nlinarith
  let F : ℂ × ℝ → N := fun q =>
    if q.1.re ≤ 1 / 2 then γ (turn q.1.im, projIcc 0 1 zero_le_one (2 * q.1.re))
    else if h : w q ∈ closedBall (0 : ℂ) 1 then v (⟨w q, h⟩, turn q.1.im) else γ (1, 1)
  have hFl : ∀ q, q.1.re ≤ 1 / 2 →
      F q = γ (turn q.1.im, projIcc 0 1 zero_le_one (2 * q.1.re)) := fun q h => if_pos h
  have hFr : ∀ q (hq : q ∈ L) (h : 1 / 2 ≤ q.1.re),
      F q = v (⟨w q, (hright q hq.1 h).1 hq.2⟩, turn q.1.im) := fun q hq h => by
    rcases h.eq_or_lt' with h' | h'
    · rw [hFl q h'.le, ← h1 (turn q.1.im) ⟨w q, (hright q hq.1 h).1 hq.2⟩]
      · rw [h', projIcc_of_right_le]
        · rfl
        · norm_num
      · exact Complex.ext (by simp [w, h']; norm_num) (hleft q hq h'.le)
    · exact (if_neg h'.not_ge).trans (dif_pos _)
  have hLc : IsClosed L := ((isClosed_Icc.reProdIm isClosed_Icc).preimage continuous_fst).inter
    (isClosed_le continuous_snd.abs (hρ.comp continuous_fst))
  have hre : Continuous fun q : ℂ × ℝ => q.1.re := Complex.continuous_re.comp continuous_fst
  have him : Continuous fun q : ℂ × ℝ => turn q.1.im := Circle.exp.continuous.comp
    (continuous_const.mul (Complex.continuous_im.comp continuous_fst))
  have hFc : ContinuousOn F L := by
    have hl : ContinuousOn F (L ∩ {q | q.1.re ≤ 1 / 2}) :=
      (γ.continuous.comp (him.prodMk (continuous_projIcc.comp
        (continuous_const.mul hre)))).continuousOn.congr fun q hq => hFl q hq.2
    have hr : ContinuousOn F (L ∩ {q | 1 / 2 ≤ q.1.re}) := by
      refine continuousOn_iff_continuous_domRestrict.2 ((v.continuous.comp
        (((hw.comp continuous_subtype_val).subtype_mk fun q =>
          (hright q.1 q.2.1.1 q.2.2).1 q.2.1.2).prodMk
            (him.comp continuous_subtype_val))).congr fun q => (hFr q q.2.1 q.2.2).symm)
    refine (hl.union_of_isClosed hr (hLc.inter (isClosed_le hre continuous_const))
      (hLc.inter (isClosed_le continuous_const hre))).mono fun q hq => ?_
    exact (le_total q.1.re (1 / 2)).imp (fun h => ⟨hq, h⟩) fun h => ⟨hq, h⟩
  have hproj : ∀ q ∈ L, q.1.re ≤ 1 / 2 →
      (projIcc 0 1 zero_le_one (2 * q.1.re) : ℝ) = 2 * q.1.re := fun q hq h =>
    congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [hq.1.1.1], by linarith⟩)
  -- a point over the left half that goes to the solid torus lies over the middle
  have hmid : ∀ q ∈ L, q.1.re ≤ 1 / 2 → F q ∈ range v → 1 / 2 ≤ q.1.re := fun q hq h hqv => by
    have h0 := hγv _ _ (hFl q h ▸ hqv)
    have h2 : (projIcc 0 1 zero_le_one (2 * q.1.re) : ℝ) = 2 * q.1.re :=
      congrArg Subtype.val (projIcc_of_mem _ ⟨by linarith [hq.1.1.1], by linarith⟩)
    rw [h0] at h2
    linarith [show ((1 : Icc (0 : ℝ) 1) : ℝ) = 1 from rfl]
  have hrr : ∀ q ∈ L, ∀ q' ∈ L, 1 / 2 ≤ q.1.re → 1 / 2 ≤ q'.1.re → F q = F q' →
      w q = w q' ∧ turn q.1.im = turn q'.1.im := fun q hq q' hq' h h' he => by
    rw [hFr q hq h, hFr q' hq' h'] at he
    have := Prod.ext_iff.1 (hv he)
    exact ⟨congrArg Subtype.val this.1, this.2⟩
  refine ⟨ρ, F, hρ, fun _ => sqrt_nonneg _, hFc, ?_, ?_, ?_⟩
  · rintro q ⟨hq, -, hq0, hq1⟩ q' ⟨hq', -, hq0', hq1'⟩ he
    have hI : q.1.im ∈ Ioo 0 1 := ⟨hq.1.2.1.lt_of_ne' hq0, hq.1.2.2.lt_of_ne hq1⟩
    have hI' : q'.1.im ∈ Ioo 0 1 := ⟨hq'.1.2.1.lt_of_ne' hq0', hq'.1.2.2.lt_of_ne hq1'⟩
    have hend : w q = w q' ∧ turn q.1.im = turn q'.1.im → q = q' := fun ⟨h1, h2⟩ => by
      have h3 : 3 - 4 * q.1.re = 3 - 4 * q'.1.re := congrArg Complex.re h1
      exact Prod.ext (Complex.ext (by linarith) (injOn_turn hI hI' h2)) (congrArg Complex.im h1)
    rcases le_total q.1.re (1 / 2) with h | h <;> rcases le_total q'.1.re (1 / 2) with h' | h'
    · rw [hFl q h, hFl q' h'] at he
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (hγ he)
      have h3 := congrArg Subtype.val h3
      rw [hproj q hq h, hproj q' hq' h'] at h3
      exact Prod.ext (Complex.ext (by linarith) (injOn_turn hI hI' h2))
        ((hleft q hq h).trans (hleft q' hq' h').symm)
    · exact hend (hrr q hq q' hq' (hmid q hq h (he ▸ hFr q' hq' h' ▸ mem_range_self _)) h' he)
    · exact hend (hrr q hq q' hq' h (hmid q' hq' h' (he ▸ hFr q hq h ▸ mem_range_self _)) he)
    · exact hend (hrr q hq q' hq' h h' he)
  · refine subset_antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨q, hq, rfl⟩
      rcases le_total q.1.re (1 / 2) with h | h
      exacts [.inr (hFl q h ▸ mem_range_self _), .inl (hFr q hq h ▸ mem_range_self _)]
    · rintro _ ⟨⟨z, u⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := exists_turn u
      have hz := abs_le.1 ((Complex.abs_re_le_norm _).trans (mem_closedBall_zero_iff.1 z.2))
      let q : ℂ × ℝ := (⟨(3 - (z : ℂ).re) / 4, t⟩, (z : ℂ).im)
      have hwq : w q = z := Complex.ext (by simp [w, q]; ring) rfl
      have hq1 : q.1 ∈ Icc (0 : ℝ) 1 ×ℂ Icc (0 : ℝ) 1 :=
        ⟨⟨by simp only [q]; linarith, by simp only [q]; linarith⟩, ht⟩
      have hq2 : 1 / 2 ≤ q.1.re := by simp only [q]; linarith
      have hq : q ∈ L := ⟨hq1, (hright q hq1 hq2).2 (hwq ▸ z.2)⟩
      exact ⟨q, hq, (hFr q hq hq2).trans (congrArg v (Prod.ext (Subtype.ext hwq) rfl))⟩
    · rintro _ ⟨⟨u, r⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := exists_turn u
      let q : ℂ × ℝ := (⟨r / 2, t⟩, 0)
      have hq2 : q.1.re ≤ 1 / 2 := by simp only [q]; linarith [r.2.2]
      have hq : q ∈ L := ⟨⟨⟨div_nonneg r.2.1 two_pos.le, by linarith⟩, ht⟩, by simp [q, ρ]⟩
      refine ⟨q, hq, (hFl q hq2).trans (congrArg γ (Prod.ext rfl (Subtype.ext ?_)))⟩
      rw [hproj q hq hq2]
      simp only [q]
      ring
  · intro q hq
    have him1 := turn_eq_one hq.1.2
    constructor
    · rintro (h | h)
      · refine .inl ⟨turn q.1.im, ?_⟩
        rw [hFl q (by linarith), h, mul_zero, projIcc_left]
        rfl
      · have h1 := him1.2 h
        rcases le_total q.1.re (1 / 2) with h' | h'
        exacts [.inr (.inl ⟨_, h1 ▸ hFl q h'⟩), .inr (.inr ⟨_, h1 ▸ hFr q hq h'⟩)]
    · have hdisc : 1 / 2 ≤ q.1.re → (∃ z, F q = v (z, 1)) → q.1.im = 0 ∨ q.1.im = 1 :=
        fun h ⟨z, hz⟩ => him1.1 (Prod.ext_iff.1 (hv ((hFr q hq h).symm.trans hz))).2
      rintro (⟨u, hu⟩ | ⟨r, hr⟩ | hz)
      · have hqv : F q ∉ range v := fun h => by simpa using hγv u 0 (hu ▸ h)
        have hq' : q.1.re ≤ 1 / 2 :=
          le_of_not_ge fun h => hqv (hFr q hq h ▸ mem_range_self _)
        have h2 := congrArg Subtype.val (Prod.ext_iff.1 (hγ ((hFl q hq').symm.trans hu))).2
        rw [hproj q hq hq'] at h2
        exact .inl (by simpa using h2)
      · refine .inr ?_
        rcases le_total q.1.re (1 / 2) with h' | h'
        · exact him1.1 (Prod.ext_iff.1 (hγ ((hFl q h').symm.trans hr))).1
        · have h1r := hγv 1 r (hr ▸ hFr q hq h' ▸ mem_range_self _)
          exact hdisc h' ⟨⟨1, by simp⟩, by rw [hr, h1r, h1 1 ⟨1, by simp⟩ rfl]⟩
      · refine .inr (hdisc ?_ hz)
        obtain ⟨z, hz⟩ := hz
        exact (le_total q.1.re (1 / 2)).elim (fun h => hmid q hq h (hz ▸ mem_range_self _)) id

end FurtherProofs.NearSpheres
