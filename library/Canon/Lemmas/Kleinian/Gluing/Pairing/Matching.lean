/-
Bent surfaces with one combinatorial pattern have matched complexes.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Corners
import Canon.Lemmas.Kleinian.Gluing.Pairing.FlagComplex
import Canon.Lemmas.Kleinian.Gluing.Pairing.Midpoints

/-!
# Matched triangulations

Two bent surfaces with centres and one pattern have the same flags.  A point of the first surface
is a combination of centres and corners of one flag; whether it is a corner, and on which planes
it lies, depends only on which of them occur, so any combination of the same ones on the second
surface is a point of the same kind.  So both the triangles and their subdivisions are matched.

## Main results

* `Kleinian.Gluing.Pairing.IsMatchedFrames.mem_of_support`: the comparison of supports.
* `Kleinian.Gluing.Pairing.IsMatchedFrames.isMatched_midCells`: the matched subdivisions.
-/

open Set
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι V : Type*} {P P' : RightAngledWalls ι} {A : Set ι} {C C' : ι → Fin 4 → ℝ}

/-- Every plane of a corner is orthogonal to another. -/
theorem IsCorner.exists_isOrth {s : Finset ι} (hs : IsCorner P A s) {i : ι} (hi : i ∈ s) :
    ∃ j ∈ s, IsOrth P i j := by
  obtain ⟨n, -, a, b, -, hna, hnb, -, hiff⟩ := hs
  rcases (hiff i).1 hi with rfl | rfl | rfl | ⟨-, hia, -⟩
  · exact ⟨a, (hiff a).2 (.inr (.inl rfl)), hna⟩
  · exact ⟨n, (hiff n).2 (.inl rfl), hna.symm⟩
  · exact ⟨n, (hiff n).2 (.inl rfl), hnb.symm⟩
  · exact ⟨a, (hiff a).2 (.inr (.inl rfl)), hia⟩

/-- A coordinate of a combination. -/
theorem point_apply (pos : V → Fin 4 → ℝ) (b : V →₀ ℝ) (k : Fin 4) :
    point pos b k = ∑ x ∈ b.support, b x * pos x k := by
  simp [point, Finsupp.linearCombination_apply, Finsupp.sum]

/-- A nonnegative combination of vectors nonnegative against one vanishes only with all of
them. -/
theorem lorentz_point_eq_zero_iff (pos : V → Fin 4 → ℝ) {b : V →₀ ℝ} (hb : ∀ x, 0 ≤ b x)
    {w : Fin 4 → ℝ} (hw : ∀ x ∈ b.support, 0 ≤ lorentz w (pos x)) :
    lorentz w (point pos b) = 0 ↔ ∀ x ∈ b.support, lorentz w (pos x) = 0 := by
  rw [lorentz_point, Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (hb x) (hw x hx)]
  exact forall₂_congr fun x hx => by simp [Finsupp.mem_support_iff.1 hx]

/-- A nonnegative combination of future causal vectors is causal, and null only if all are
orthogonal. -/
theorem lorentz_point_self (pos : V → Fin 4 → ℝ) {b : V →₀ ℝ} (hb : ∀ x, 0 ≤ b x)
    (hpos : ∀ x ∈ b.support, 0 < pos x 0 ∧ lorentz (pos x) (pos x) ≤ 0) :
    lorentz (point pos b) (point pos b) ≤ 0 ∧
      (lorentz (point pos b) (point pos b) = 0 →
        ∀ x ∈ b.support, ∀ y ∈ b.support, lorentz (pos x) (pos y) = 0) := by
  have hle : ∀ x ∈ b.support, ∀ y ∈ b.support, b x * (b y * lorentz (pos x) (pos y)) ≤ 0 :=
    fun x hx y hy => mul_nonpos_of_nonneg_of_nonpos (hb x) (mul_nonpos_of_nonneg_of_nonpos (hb y)
      (lorentz_nonpos_of_future (hpos x hx).2 (hpos x hx).1.le (hpos y hy).2 (hpos y hy).1.le))
  have e : lorentz (point pos b) (point pos b) =
      ∑ x ∈ b.support, ∑ y ∈ b.support, b x * (b y * lorentz (pos x) (pos y)) := by
    rw [lorentz_point]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [lorentz_comm (point pos b), lorentz_point, Finset.mul_sum]
  refine ⟨e ▸ Finset.sum_nonpos fun x hx => Finset.sum_nonpos (hle x hx), fun h x hx y hy => ?_⟩
  rw [e, Finset.sum_eq_zero_iff_of_nonpos fun x hx => Finset.sum_nonpos (hle x hx)] at h
  have h' := (Finset.sum_eq_zero_iff_of_nonpos (hle x hx)).1 (h x hx) y hy
  simpa [Finsupp.mem_support_iff.1 hx, Finsupp.mem_support_iff.1 hy] using h'

namespace IsFrame

variable (h : IsFrame P A C)
include h

open Classical in
/-- The vertices of a triangle are future causal vectors of the chamber on the plane of its
face. -/
theorem exists_face {c : Finset (ι ⊕ Finset ι)} (hc : c ∈ flagCells P A) :
    ∃ n ∈ A, ∀ x ∈ c, (0 < flagPos P C x 0 ∧ lorentz (flagPos P C x) (flagPos P C x) ≤ 0) ∧
      (∀ i, 0 ≤ lorentz (P.wall i).normalVector (flagPos P C x)) ∧
      lorentz (P.wall n).normalVector (flagPos P C x) = 0 ∧
      (x = Sum.inl n ∨ ∃ s, IsCorner P A s ∧ x = Sum.inr s) := by
  obtain ⟨n, s, t, hf, rfl⟩ := hc
  refine ⟨n, hf.1, fun x hx => ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.flagPos_spec hf hx
  exact ⟨⟨h₁, h₂⟩, h₃, h₄, hx.imp_right fun e =>
    e.elim (fun e => ⟨s, hf.2.1, e⟩) fun e => ⟨t, hf.2.2.1, e⟩⟩

/-- A weight with a null point has one vertex only. -/
theorem eq_of_lorentz_point_eq_zero (hL : IsComplex P A (flagCells P A) (flagPos P C))
    {c : Finset (ι ⊕ Finset ι)} (hc : c ∈ flagCells P A) {b : (ι ⊕ Finset ι) →₀ ℝ}
    (hb : ∀ x, 0 ≤ b x) (hbc : b.support ⊆ c)
    (h0 : lorentz (point (flagPos P C) b) (point (flagPos P C) b) = 0)
    {x y : ι ⊕ Finset ι} (hx : x ∈ b.support) (hy : y ∈ b.support) : x = y := by
  classical
  obtain ⟨n, -, hspec⟩ := h.exists_face hc
  have hp := (lorentz_point_self _ hb fun z hz => (hspec z (hbc hz)).1).2 h0
  have hprop := eq_smul_of_lorentz_eq_zero (hp x hx x hx).le (hspec x (hbc hx)).1.1
    (hp y hy y hy).le (hp x hx y hy)
  set r := flagPos P C y 0 / flagPos P C x 0
  have hr : 0 < r := div_pos (hspec y (hbc hy)).1.1 (hspec x (hbc hx)).1.1
  have hsingle : ∀ {z : ι ⊕ Finset ι} {q : ℝ}, z ∈ b.support → 0 ≤ q →
      Finsupp.single z q ∈ coords (flagCells P A) := fun {z q} hz hq =>
    ⟨fun w => by simp only [Finsupp.single_apply]; split <;> simp [hq], c, hc,
      Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (hbc hz))⟩
  have heq := hL.injOn (hsingle hx hr.le) (hsingle hy zero_le_one) (by
    simp only [point, Finsupp.linearCombination_single, one_smul]
    exact hprop.symm)
  exact ((Finsupp.single_eq_single_iff _ _ _ _).1 heq).elim (fun e => e.1)
    fun e => absurd e.2 one_ne_zero

end IsFrame

open Classical in
/-- Weights on a subdivided triangle give weights on the triangle with the same point, their
support being the vertices averaged. -/
theorem IsFrame.exists_flag_weights {Q : RightAngledWalls ι} {D : ι → Fin 4 → ℝ}
    (hQ : IsFrame Q A D) {c : Finset (ι ⊕ Finset ι) →₀ ℝ} (hc : c ∈ coords (midCells Q A)) :
    ∃ b ∈ coords (flagCells Q A), point (flagPos Q D) b = point (midPos Q D) c ∧
      b.support = c.support.biUnion id := by
  obtain ⟨hc0, m, hm, hcm⟩ := hc
  obtain ⟨n, s, t, hf, hsub⟩ := exists_flag_forall_subset hm
  refine ⟨flagWeight Q D c, (hQ.flagWeight_mem hf hm hsub hc0 hcm).2, point_flagWeight c, ?_⟩
  ext x
  rw [(hQ.flagWeight_spec hm hc0 hcm x).2, Finset.mem_biUnion]
  rfl

namespace IsMatchedFrames

variable (h : IsMatchedFrames P P' A C C')
include h

/-- Finite corners correspond. -/
theorem isFinite_iff (s : Finset ι) : IsFinite P s ↔ IsFinite P' s := by
  simp only [IsFinite, h.orth_iff]

open Classical in
/-- **Combinations of the same centres and corners** lie on the same planes of the two surfaces,
and are corners or timelike together. -/
theorem mem_of_support (hL : IsComplex P A (flagCells P A) (flagPos P C))
    (hR : IsComplex P' A (flagCells P' A) (flagPos P' C')) {b b' : (ι ⊕ Finset ι) →₀ ℝ}
    (hb : b ∈ coords (flagCells P A)) (hb' : ∀ x, 0 ≤ b' x) (hs : b'.support = b.support)
    (hv : point (flagPos P C) b ∈ feetDomain P A) :
    point (flagPos P' C') b' ∈ feetDomain P' A ∧
      (lorentz (point (flagPos P C) b) (point (flagPos P C) b) = 0 →
        lorentz (point (flagPos P' C') b') (point (flagPos P' C') b') = 0) ∧
      ∀ i, lorentz (P.wall i).normalVector (point (flagPos P C) b) = 0 →
        lorentz (P'.wall i).normalVector (point (flagPos P' C') b') = 0 := by
  obtain ⟨hb0, c, hc, hbc⟩ := hb
  set v := point (flagPos P C) b with hv_def
  set v' := point (flagPos P' C') b' with hv'_def
  obtain ⟨n, hn, hspec⟩ := h.left.exists_face hc
  have hc' : c ∈ flagCells P' A := h.cells_eq.1 ▸ hc
  obtain ⟨n', hn', hspec'⟩ := h.right.exists_face hc'
  have hbc' : b'.support ⊆ c := hs ▸ hbc
  have hne : b.support.Nonempty := by
    refine Finset.nonempty_of_ne_empty fun e => hv.1.ne' ?_
    rw [hv_def, point_apply, e, Finset.sum_empty]
  have hv'0 : 0 < v' 0 := by
    rw [hv'_def, point_apply]
    exact Finset.sum_pos (fun x hx => mul_pos ((hb' x).lt_of_ne'
      (Finsupp.mem_support_iff.1 hx)) (hspec' x (hbc' hx)).1.1) (hs ▸ hne)
  have hv'nonneg : ∀ i, 0 ≤ lorentz (P'.wall i).normalVector v' := fun i => by
    rw [hv'_def, lorentz_point]
    exact Finset.sum_nonneg fun x hx => mul_nonneg (hb' x) ((hspec' x (hbc' hx)).2.1 i)
  have hv'le := lorentz_point_self (flagPos P' C') hb' fun x hx => (hspec' x (hbc' hx)).1
  rcases hv.2.2 with ⟨hneg, -⟩ | ⟨hnull, hcorner⟩
  · have hn0 : lorentz (P.wall n).normalVector v = 0 :=
      (lorentz_point_eq_zero_iff _ hb0 fun x hx => (hspec x (hbc hx)).2.1 n).2
        fun x hx => (hspec x (hbc hx)).2.2.1
    have hzero : ∀ i, lorentz (P.wall i).normalVector v = 0 →
        lorentz (P'.wall i).normalVector v' = 0 := fun i hi => by
      rw [hv'_def, lorentz_point_eq_zero_iff _ hb' fun x hx => (hspec' x (hbc' hx)).2.1 i]
      intro x hx
      have hxs : x ∈ b.support := hs ▸ hx
      have hxi := (lorentz_point_eq_zero_iff _ hb0 fun x hx =>
        (hspec x (hbc hx)).2.1 i).1 hi x hxs
      rcases (hspec x (hbc hxs)).2.2.2 with rfl | ⟨s, hsc, rfl⟩
      · rcases eq_or_ne i n with rfl | hin
        · exact h.right.centre_eq_zero i hn
        · exact absurd hxi (h.left.centre_pos n hn i
            (inner_eq_zero_of_feet hneg hv.1 hin.symm hn0 hi)).ne'
      · exact ((h.isCorner_iff.1 hsc).lorentz_cornerVector_eq_zero_iff).2
          ((hsc.lorentz_cornerVector_eq_zero_iff).1 hxi)
    refine ⟨⟨hv'0, hv'nonneg, .inl ⟨lt_of_le_of_ne hv'le.1 fun h0 => hneg.ne ?_, n, hn,
      hzero n hn0⟩⟩, fun h0 => absurd h0 hneg.ne, hzero⟩
    obtain ⟨x, hx⟩ := hne
    have hxs : x ∈ b'.support := hs.symm ▸ hx
    have hsupp : b.support = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy =>
      h.right.eq_of_lorentz_point_eq_zero hR hc' hb' hbc' h0 (hs.symm ▸ hy) hxs⟩
    have hx0 := hv'le.2 h0 x hxs x hxs
    have hxx : lorentz (flagPos P C x) (flagPos P C x) = 0 := by
      rcases (hspec x (hbc hx)).2.2.2 with rfl | ⟨s, hsc, rfl⟩
      · exact (h.centre_null_iff n hn).2 hx0
      · change lorentz (cornerVector P s) (cornerVector P s) = 0
        change lorentz (cornerVector P' s) (cornerVector P' s) = 0 at hx0
        rw [(h.isCorner_iff.1 hsc).lorentz_cornerVector_self] at hx0
        rw [hsc.lorentz_cornerVector_self]
        simpa [h.isFinite_iff] using hx0
    rw [hv_def, lorentz_point, hsupp, Finset.sum_singleton, lorentz_comm, lorentz_point, hsupp,
      Finset.sum_singleton, hxx, mul_zero, mul_zero]
  · obtain ⟨s, hsc, hfin, hsA, hsq⟩ := h.left.mem_corners_iff.1 hcorner
    obtain ⟨k, hk, hks⟩ : ∃ k > (0 : ℝ), nullLift (nullPoint v) = k • cornerVector P s := by
      obtain ⟨r, hr, hr'⟩ := exists_smul_nullLift
        (hsc.lorentz_cornerVector_self_eq_zero_iff.2 hfin) hsc.cornerVector_zero_pos
      exact ⟨r⁻¹, inv_pos.2 hr, by rw [← hsq]; conv_rhs => rw [hr', inv_smul_smul₀ hr.ne']⟩
    obtain ⟨d, hd, hvd⟩ := exists_smul_nullLift hnull hv.1
    obtain ⟨x, hx⟩ := hne
    have hsupp : b.support = {x} := Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy =>
      h.left.eq_of_lorentz_point_eq_zero hL hc hb0 hbc hnull hy hx⟩
    have hsingle : ∀ (b₀ : (ι ⊕ Finset ι) →₀ ℝ), b₀.support = {x} →
        ∀ q : ι ⊕ Finset ι → Fin 4 → ℝ, point q b₀ = b₀ x • q x := fun b₀ e q => by
      rw [point, Finsupp.linearCombination_apply, Finsupp.sum, e, Finset.sum_singleton]
    have hbx : 0 < b x := (hb0 x).lt_of_ne' (Finsupp.mem_support_iff.1 hx)
    have hpx : flagPos P C x = ((b x)⁻¹ * (d * k)) • cornerVector P s := by
      have hvx : b x • flagPos P C x = (d * k) • cornerVector P s := by
        rw [← hsingle b hsupp, ← hv_def, hvd, hks, smul_smul]
      rw [mul_smul, ← hvx, inv_smul_smul₀ hbx.ne']
    have hxs : x = Sum.inr s := by
      rcases (hspec x (hbc hx)).2.2.2 with rfl | ⟨t, htc, rfl⟩
      · exfalso
        have h0n := (hspec _ (hbc hx)).2.2.1
        rw [hpx, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right (by positivity),
          hsc.lorentz_cornerVector_eq_zero_iff] at h0n
        obtain ⟨j, hj, hnj⟩ := hsc.exists_isOrth h0n
        have hpos := h.left.centre_pos n hn j hnj
        rw [show C n = _ from hpx, map_smul, smul_eq_mul,
          (hsc.lorentz_cornerVector_eq_zero_iff).2 hj, mul_zero] at hpos
        exact lt_irrefl _ hpos
      · exact congrArg Sum.inr (hsc.eq_of_smul htc (by positivity) hpx).symm
    have hsc' := h.isCorner_iff.1 hsc
    have hfin' : ¬ IsFinite P' s := fun e => hfin ((h.isFinite_iff s).2 e)
    have hbx' : 0 < b' x :=
      (hb' x).lt_of_ne' (Finsupp.mem_support_iff.1 (hs.symm ▸ hx : x ∈ b'.support))
    have hv'eq : v' = b' x • cornerVector P' s := by
      rw [hv'_def, hsingle b' (hs.trans hsupp), hxs]
      rfl
    have hnull' : lorentz v' v' = 0 := by
      simp [hv'eq, hsc'.lorentz_cornerVector_self, hfin']
    refine ⟨⟨hv'0, hv'nonneg, .inr ⟨hnull', ?_⟩⟩, fun _ => hnull', fun i hi => ?_⟩
    · rw [hv'eq, nullPoint_smul hbx'.ne']
      exact h.right.mem_corners_iff.2 ⟨s, hsc', hfin', hsA, rfl⟩
    · rw [hv'eq, map_smul, (hsc'.lorentz_cornerVector_eq_zero_iff).2 ?_, smul_zero]
      have hve : v = b x • cornerVector P s := by
        rw [hv_def, hsingle b hsupp, hxs]
        rfl
      rw [hve, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hbx.ne'] at hi
      exact (hsc.lorentz_cornerVector_eq_zero_iff).1 hi

/-- The subdivided triangulations go into each other. -/
theorem transfers_midCells (hL : IsComplex P A (flagCells P A) (flagPos P C))
    (hR : IsComplex P' A (flagCells P' A) (flagPos P' C')) :
    Transfers P P' A (midCells P A) (midPos P C) (midPos P' C') := by
  classical
  have key : ∀ c ∈ coords (midCells P A), point (midPos P C) c ∈ feetDomain P A →
      point (midPos P' C') c ∈ feetDomain P' A ∧
        (lorentz (point (midPos P C) c) (point (midPos P C) c) = 0 →
          lorentz (point (midPos P' C') c) (point (midPos P' C') c) = 0) ∧
        ∀ i, lorentz (P.wall i).normalVector (point (midPos P C) c) = 0 →
          lorentz (P'.wall i).normalVector (point (midPos P' C') c) = 0 := fun c hc hv => by
    obtain ⟨b, hb, he, hs⟩ := h.left.exists_flag_weights hc
    obtain ⟨b', hb', he', hs'⟩ := h.right.exists_flag_weights (h.cells_eq.2 ▸ hc)
    rw [← he, ← he']
    exact h.mem_of_support hL hR hb hb'.1 (hs'.trans hs.symm) (he.symm ▸ hv)
  exact ⟨fun c hc hv => (key c hc hv).1, fun c hc hv => (key c hc hv).2.1,
    fun c hc hv => (key c hc hv).2.2⟩

/-- **The subdivided triangulations are matched.** -/
theorem isMatched_midCells (hL : IsComplex P A (flagCells P A) (flagPos P C))
    (hR : IsComplex P' A (flagCells P' A) (flagPos P' C'))
    (hL' : IsComplex P A (midCells P A) (midPos P C))
    (hR' : IsComplex P' A (midCells P' A) (midPos P' C')) :
    IsMatched P P' A (midCells P A) (midPos P C) (midPos P' C') where
  left := hL'
  right := h.cells_eq.2 ▸ hR'
  transfers := h.transfers_midCells hL hR
  transfers' := by rw [h.cells_eq.2]; exact h.symm.transfers_midCells hR hL

end IsMatchedFrames

end Kleinian.Gluing.Pairing
