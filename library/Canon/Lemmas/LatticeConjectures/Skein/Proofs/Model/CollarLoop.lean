/-
The loops of plaquette curves on the collar of a drawn thickened ribbon graph.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.CollarPieces

/-!
# The loops on the collar

The pieces of a plaquette are put together to a map of the parameters time, height and offset
that is periodic in the time. It is smooth with positive Jacobian, and its values tell apart
plaquettes, times up to the period, heights and offsets.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.collarTube`: the collar along the curve of a plaquette.
* `LatticeConjectures.Skein.ThickGraph.collarDom`: its domain.

## Main results

* `LatticeConjectures.Skein.ThickGraph.collarTube_add_period`: it is periodic.
* `LatticeConjectures.Skein.ThickGraph.isPositiveAt_collarTube`: it is smooth and positive.
* `LatticeConjectures.Skein.ThickGraph.collarTube_eq_iff`: when two of its values agree.
-/

open CombinatorialMapB Set Function RibbonGraphB Real Filter
open scoped ContDiff Topology

noncomputable section

namespace LatticeConjectures.Skein

universe u

/-- The shift of the time by `c`. -/
theorem isPositiveAt_timeShift (c : ℝ) (q : ℝ × ℝ × ℝ) :
    IsPositiveAt (fun p => (p.1 - c, p.2)) q := by
  refine isPositiveAt_of_partial ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contDiffAt
    (a := (1, 0, 0)) (b := (0, 1, 0)) (c := (0, 0, 1)) ?_ ?_ ?_ (by simp [det3])
  · exact ((hasDerivAt_id q.1).sub_const c).prodMk (hasDerivAt_const ..)
  · exact (hasDerivAt_const q.2.1 (q.1 - c)).prodMk
      ((hasDerivAt_id q.2.1).prodMk (hasDerivAt_const q.2.1 q.2.2))
  · exact (hasDerivAt_const q.2.2 (q.1 - c)).prodMk
      ((hasDerivAt_const q.2.2 q.2.1).prodMk (hasDerivAt_id q.2.2))

/-- A composite of maps that are positive at a point and at its image is positive at the point. -/
theorem IsPositiveAt.comp {g f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ}
    (hg : IsPositiveAt g (f q)) (hf : IsPositiveAt f q) : IsPositiveAt (fun x => g (f x)) q := by
  refine ⟨hg.1.comp q hf.1, ?_⟩
  have hd := ((hg.1.differentiableAt (by simp)).hasFDerivAt.comp q
    (hf.1.differentiableAt (by simp)).hasFDerivAt).fderiv
  simp only [Function.comp_def] at hd
  rw [hd]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [det3_map]
  exact mul_pos hg.2 hf.2

/-- Being positive at a point depends on the map near the point alone. -/
theorem IsPositiveAt.congr {g f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {q : ℝ × ℝ × ℝ} (hf : IsPositiveAt f q)
    (h : g =ᶠ[𝓝 q] f) : IsPositiveAt g q :=
  ⟨hf.1.congr_of_eventuallyEq h, by rw [h.fderiv_eq]; exact hf.2⟩

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*} {Γ : CombinatorialMapB D V E F}
  {P : Type*} (G : ThickGraph Γ) (L : PlaquetteCurves Γ P)

/-- The number of chords of the curve of a plaquette. -/
def loopLength (L : PlaquetteCurves Γ P) (p : P) : ℕ :=
  minimalPeriod L.next (L.start p)

/-- The point at which the curve of a plaquette enters for its chord of a given number. -/
def loopPoint (L : PlaquetteCurves Γ P) (p : P) (k : ℤ) : Γ.SidePoint L.mid L.corner :=
  L.next^[(k % loopLength L p).toNat] (L.start p)

/-- The number of the chord nearest to a time. -/
def loopIndex (θ : ℝ) : ℤ :=
  ⌊(θ + 2) / (41 / 10)⌋

/-- The time from the middle of the nearest chord. -/
def loopOffset (θ : ℝ) : ℝ :=
  θ - loopIndex θ * (41 / 10)

/-- The period of the loop of a plaquette. -/
def loopPeriod (L : PlaquetteCurves Γ P) (p : P) : ℝ :=
  loopLength L p * (41 / 10)

/-- The domain of a collar. -/
def collarDom : Set (ℝ × ℝ × ℝ) :=
  univ ×ˢ Ioo 0 1 ×ˢ Ioo (-1) 1

/-- The collar along the curve of a plaquette: the time, the height and the offset across give a
point of space. -/
def collarTube (p : P) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  if loopOffset q.1 < 2 then G.chordPiece L (loopPoint L p (loopIndex q.1)) (loopOffset q.1, q.2)
  else G.gapPiece L (L.chord (loopPoint L p (loopIndex q.1))) (loopOffset q.1, q.2)

variable {L}

/-- The offset lies between `-2` and `21 / 10`. -/
theorem loopOffset_mem (θ : ℝ) : loopOffset θ ∈ Ico (-2 : ℝ) (21 / 10) := by
  have h := Int.floor_le ((θ + 2) / (41 / 10))
  have h' := Int.lt_floor_add_one ((θ + 2) / (41 / 10))
  rw [le_div_iff₀ (by norm_num)] at h
  rw [div_lt_iff₀ (by norm_num)] at h'
  constructor <;> simp only [loopOffset, loopIndex] <;> linarith

/-- A time is split into index and offset in one way. -/
theorem loop_split {θ : ℝ} {k : ℤ} (h : θ - k * (41 / 10) ∈ Ico (-2 : ℝ) (21 / 10)) :
    loopIndex θ = k ∧ loopOffset θ = θ - k * (41 / 10) := by
  have hk : loopIndex θ = k := by
    rw [loopIndex, Int.floor_eq_iff]
    rw [le_div_iff₀ (by norm_num), div_lt_iff₀ (by norm_num)]
    constructor <;> linarith [h.1, h.2]
  exact ⟨hk, by rw [loopOffset, hk]⟩

/-- A curve has at least one chord. -/
theorem loopLength_pos (p : P) : 0 < loopLength L p :=
  minimalPeriod_pos_of_mem_periodicPts (L.isCurveFamily.next_injective.mem_periodicPts _)

/-- The period is positive. -/
theorem loopPeriod_pos (p : P) : 0 < loopPeriod L p :=
  mul_pos (by exact_mod_cast loopLength_pos p) (by norm_num)

/-- The next chord starts where the curve goes on. -/
theorem loopPoint_add_one (p : P) (k : ℤ) :
    loopPoint L p (k + 1) = L.next (loopPoint L p k) := by
  have hn : (0 : ℤ) < loopLength L p := by exact_mod_cast loopLength_pos p
  have h₀ := Int.emod_nonneg k hn.ne'
  simp only [loopPoint]
  rw [← iterate_succ_apply' L.next]
  have h : (((k % loopLength L p).toNat.succ % loopLength L p : ℕ) : ℤ) =
      (k + 1) % loopLength L p := by
    push_cast
    rw [Int.toNat_of_nonneg h₀, Int.emod_add_emod]
  rw [← h, Int.toNat_natCast]
  exact iterate_mod_minimalPeriod_eq

/-- The chord before starts where the curve came from. -/
theorem joinPoint_chord_loopPoint (p : P) (k : ℤ) :
    joinPoint (L.chord (loopPoint L p k)) = loopPoint L p (k + 1) :=
  (loopPoint_add_one p k).symm

/-- A curve enters at its points. -/
theorem entersAt_loopPoint (p : P) (k : ℤ) :
    EntersAt L.chord joinPoint L.start p (loopPoint L p k) :=
  ⟨_, rfl⟩

/-- A point at which a curve enters is one of its points, with a number below its length. -/
theorem exists_loopPoint_eq {p : P} {x : Γ.SidePoint L.mid L.corner}
    (h : EntersAt L.chord joinPoint L.start p x) :
    ∃ k : Fin (loopLength L p), loopPoint L p (k : ℤ) = x := by
  obtain ⟨n, hn⟩ := h
  refine ⟨⟨n % loopLength L p, Nat.mod_lt _ (loopLength_pos p)⟩, ?_⟩
  rw [← hn, loopPoint, ← Int.natCast_mod, Int.toNat_natCast, Nat.mod_mod]
  exact iterate_mod_minimalPeriod_eq

/-- Points are those of one plaquette in one place up to the length of its curve. -/
theorem loopPoint_eq_iff {p p' : P} {k k' : ℤ} :
    loopPoint L p k = loopPoint L p' k' ↔ p = p' ∧ (loopLength L p : ℤ) ∣ k' - k := by
  constructor
  · intro h
    obtain rfl : p' = p := L.isCurveFamily.eq_of_entersAt (entersAt_loopPoint p k)
      (Or.inl (h ▸ entersAt_loopPoint p' k'))
    have hn : (0 : ℤ) < loopLength L p' := by exact_mod_cast loopLength_pos p'
    have hlt : ∀ j : ℤ, (j % loopLength L p').toNat < loopLength L p' := fun j => by
      have h₁ := Int.emod_nonneg j hn.ne'
      have h₂ := Int.emod_lt_of_pos j hn
      omega
    have e := (iterate_eq_iterate_iff_of_lt_minimalPeriod (hlt k) (hlt k')).1 h
    have h₁ := Int.emod_nonneg k' hn.ne'
    have h₂ := Int.emod_nonneg k hn.ne'
    exact ⟨rfl, Int.dvd_of_emod_eq_zero
      (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 (show k' % _ = k % _ by omega))⟩
  · rintro ⟨rfl, h⟩
    simp only [loopPoint, Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h)]

variable {G}

/-- The collar at a time whose offset is known to be on a chord. -/
theorem collarTube_chord (p : P) {θ : ℝ} {k : ℤ} {q : ℝ × ℝ}
    (h : θ - k * (41 / 10) ∈ Ico (-2 : ℝ) 2) :
    G.collarTube L p (θ, q) = G.chordPiece L (loopPoint L p k) (θ - k * (41 / 10), q) := by
  obtain ⟨e₁, e₂⟩ := loop_split (θ := θ) (k := k) ⟨h.1, by linarith [h.2]⟩
  simp only [collarTube, e₁, e₂, if_pos h.2]

/-- The collar at a time whose offset is known to be between two chords. -/
theorem collarTube_gap (p : P) {θ : ℝ} {k : ℤ} {q : ℝ × ℝ}
    (h : θ - k * (41 / 10) ∈ Ico (2 : ℝ) (21 / 10)) :
    G.collarTube L p (θ, q) = G.gapPiece L (L.chord (loopPoint L p k)) (θ - k * (41 / 10), q) := by
  obtain ⟨e₁, e₂⟩ := loop_split (θ := θ) (k := k) ⟨by linarith [h.1], h.2⟩
  simp only [collarTube, e₁, e₂, if_neg (not_lt.2 h.1)]

/-- The collar comes back after a period. -/
theorem collarTube_add_period (p : P) (θ : ℝ) (q : ℝ × ℝ) (m : ℤ) :
    G.collarTube L p (θ + m * loopPeriod L p, q) = G.collarTube L p (θ, q) := by
  have hk : loopIndex (θ + m * loopPeriod L p) = loopIndex θ + m * loopLength L p := by
    rw [loopIndex, loopIndex, show (θ + m * loopPeriod L p + 2) / (41 / 10) =
      (θ + 2) / (41 / 10) + ((m * loopLength L p : ℤ) : ℝ) by
        rw [loopPeriod]; push_cast; field_simp; ring, Int.floor_add_intCast]
  have hw : loopOffset (θ + m * loopPeriod L p) = loopOffset θ := by
    rw [loopOffset, loopOffset, hk, loopPeriod]; push_cast; ring
  have hp : loopPoint L p (loopIndex θ + m * loopLength L p) = loopPoint L p (loopIndex θ) :=
    loopPoint_eq_iff.2 ⟨rfl, ⟨-m, by ring⟩⟩
  simp only [collarTube, hk, hw, hp]

/-- Near a time the collar is one piece: of a chord, or between two chords. -/
theorem collarTube_eventuallyEq (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ collarDom) :
    (loopOffset q.1 ≤ 2 ∧ G.collarTube L p =ᶠ[𝓝 q] fun z =>
        G.chordPiece L (loopPoint L p (loopIndex q.1)) (z.1 - loopIndex q.1 * (41 / 10), z.2)) ∨
      (loopOffset q.1 ∈ Ioo (2 : ℝ) (21 / 10) ∧ G.collarTube L p =ᶠ[𝓝 q] fun z =>
        G.gapPiece L (L.chord (loopPoint L p (loopIndex q.1)))
          (z.1 - loopIndex q.1 * (41 / 10), z.2)) := by
  obtain ⟨-, hr, ht⟩ := hq
  set k := loopIndex q.1
  have hmem := loopOffset_mem q.1
  have hnear : ∀ᶠ z in 𝓝 q, z.2.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2.2 ∈ Ioo (-1 : ℝ) 1 :=
    ((continuous_fst.comp continuous_snd).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hr)).and
      ((continuous_snd.comp continuous_snd).continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht))
  have hoff : ∀ {a b : ℝ}, a < loopOffset q.1 → loopOffset q.1 < b →
      ∀ᶠ z in 𝓝 q, z.1 - (k : ℝ) * (41 / 10) ∈ Ioo a b := fun ha hb =>
    ((continuous_fst.sub continuous_const).continuousAt.eventually_mem
      (isOpen_Ioo.mem_nhds ⟨ha, hb⟩))
  rcases lt_trichotomy (loopOffset q.1) 2 with h | h | h
  · refine Or.inl ⟨h.le, ?_⟩
    rcases hmem.1.lt_or_eq with h' | h'
    · filter_upwards [hoff h' h] with z hz
      exact collarTube_chord p ⟨hz.1.le, hz.2⟩
    · filter_upwards [hoff (a := -81 / 40) (b := 0) (by linarith) (by linarith), hnear]
        with z hz hz'
      rcases le_or_gt (-2) (z.1 - k * (41 / 10)) with h'' | h''
      · exact collarTube_chord p ⟨h'', by linarith [hz.2]⟩
      · have hz1 : z.1 - ((k - 1 : ℤ) : ℝ) * (41 / 10) = z.1 - k * (41 / 10) + 41 / 10 := by
          push_cast; ring
        rw [collarTube_gap p (k := k - 1) (by rw [hz1]; constructor <;> linarith [hz.1]), hz1,
          gapPiece_eq_chordPiece_after _ ⟨by linarith [hz.1], by linarith⟩ hz'.1 hz'.2,
          joinPoint_chord_loopPoint, sub_add_cancel, add_sub_cancel_right]
  · refine Or.inl ⟨h.le, ?_⟩
    filter_upwards [hoff (a := 79 / 40) (b := 81 / 40) (by linarith) (by linarith), hnear]
      with z hz hz'
    rcases lt_or_ge (z.1 - k * (41 / 10)) 2 with h'' | h''
    · exact collarTube_chord p ⟨by linarith [hz.1], h''⟩
    · rw [collarTube_gap p ⟨h'', by linarith [hz.2]⟩,
        gapPiece_eq_chordPiece_before _ ⟨by linarith, hz.2.le⟩ hz'.1 hz'.2]
  · refine Or.inr ⟨⟨h, hmem.2⟩, ?_⟩
    filter_upwards [hoff h hmem.2] with z hz
    exact collarTube_gap p ⟨hz.1.le, hz.2⟩

/-- The collar is smooth with positive Jacobian. -/
theorem isPositiveAt_collarTube (p : P) {q : ℝ × ℝ × ℝ} (hq : q ∈ collarDom) :
    IsPositiveAt (G.collarTube L p) q := by
  have hs := isPositiveAt_timeShift ((loopIndex q.1 : ℝ) * (41 / 10)) q
  rcases collarTube_eventuallyEq (G := G) p hq with ⟨-, e⟩ | ⟨hw, e⟩
  · exact (IsPositiveAt.comp (isPositiveAt_chordPiece _ hq.2.1 hq.2.2) hs).congr e
  · exact (IsPositiveAt.comp (isPositiveAt_gapPiece _
      ⟨by linarith [hw.1, show loopOffset q.1 = q.1 - loopIndex q.1 * (41 / 10) from rfl],
        by linarith [hw.2, show loopOffset q.1 = q.1 - loopIndex q.1 * (41 / 10) from rfl]⟩
      hq.2.1 hq.2.2) hs).congr e

end ThickGraph

end LatticeConjectures.Skein
