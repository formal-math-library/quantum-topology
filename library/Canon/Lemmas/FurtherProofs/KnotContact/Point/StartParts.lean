/-
The part of space where thin knots round the origin agree at the beginnings of their blocks.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.LinkCopies
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Strands
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockStarts
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.CommonParts

/-!
# Thin knots at the beginnings of their blocks

Where a block begins all strands rest, whatever the letters are.  So all thin knots round the origin
agree there, and the chords at these slices have the same names.

## Main definition

* `KnotContact.Thin.startPart`: the part of space near the beginnings of the blocks.

## Main results

* `KnotContact.Thin.AxisKnot.IsThin.agreesOver_startPart`: the knots agree there.
* `KnotContact.Thin.AxisKnot.IsThin.carry_name`, `KnotContact.Thin.AxisKnot.IsThin.carry_toNarrow`,
  `KnotContact.Thin.AxisKnot.IsThin.carry_fromNarrow`: the names of the chords.
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact

/-- Chords of two links with the same ends. -/
theorem LinkChord.carry_eq_of_fst_eq {U : Set Space} {K K' : SpaceKnot} {p : Space}
    (h : AgreesOver U K K') {c : LinkChord K p} (hc : c.IsOver U) {c' : LinkChord K' p}
    (hs : c.start.1 = c'.start.1) (ht : c.finish.1 = c'.finish.1) : c.carry h hc = c' :=
  have h1 := eq_of_ends_eq c.length_pos c'.length_pos c.norm_start c'.norm_start hs ht
  LinkChord.ext h1.1 h1.2

namespace Thin

variable {n M q : ℕ} {δ b c ε : ℝ} {β β' : Blocks n}

/-- Near the beginning of a block the strands are at the same places for all words. -/
private theorem point_eq_of_dvd (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hβ : β.length = M)
    (hβ' : β'.length = M) (hq : 30 ≤ q) {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) {θ : ℝ}
    (hθ : |θ - narrowAngle s| ≤ 4 * (Real.pi / (2 * (M * q : ℕ)))) (i : Fin n) :
    point (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 fun i θ => β.height δ i θ + c)
      ε (β.strandAt q s i) θ =
    point (ripple (M * q) b (b ^ 2) (β'.radius δ))
      (ripple (M * q) b 0 fun i θ => β'.height δ i θ + c) ε (β'.strandAt q s i) θ := by
  have h1 : |θ - wideAngle s| ≤ (3 : ℕ) * Real.pi / (M * q : ℕ) := by
    have hm : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hM (by omega))
    have h2 : wideAngle s = narrowAngle s + Real.pi / (2 * (M * q : ℕ)) := by
      rw [wideAngle, narrowAngle]
      ring
    have h3 : (3 : ℕ) * Real.pi / (M * q : ℕ) = 6 * (Real.pi / (2 * (M * q : ℕ))) := by
      push_cast
      field_simp
      norm_num
    have h4 : 0 < Real.pi / (2 * (M * q : ℕ)) := by positivity
    rw [abs_le] at hθ ⊢
    rw [h2, h3]
    constructor <;> linarith [hθ.1, hθ.2]
  simp only [point, ripple, Blocks.radius, Blocks.height,
    Blocks.turn_strandAt_of_dvd hδ hM hβ hq hs h1, Blocks.turn_strandAt_of_dvd hδ hM hβ' hq hs h1]

/-- The origin and the parts of the strands near the beginnings of the blocks. -/
def startPart (M q : ℕ) (δ b c ε : ℝ) (β : Blocks n) : Set Space :=
  {0} ∪ {x | ∃ s : ZMod (2 * (M * q)), q ∣ s.val ∧
    x ∈ strandsOver (ripple (M * q) b (b ^ 2) (β.radius δ))
      (ripple (M * q) b 0 fun i θ => β.height δ i θ + c) ε
      (Icc (narrowAngle s - 13 / 4 * (Real.pi / (2 * (M * q : ℕ))))
        (narrowAngle s + 13 / 4 * (Real.pi / (2 * (M * q : ℕ)))))}

/-- The angles near the beginning of a block. -/
private theorem abs_sub_le {x y w : ℝ} (h : x ∈ Icc (y - 13 / 4 * w) (y + 13 / 4 * w)) :
    |x - y| ≤ 13 / 4 * w := by
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- This part of space stays away from the place where the knots are cut. -/
theorem le_abs_sub_of_mem_startPart (h : IsConfLoop (β.slot β.length)
      (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 fun i θ => β.height δ i θ + c))
    (hε : 0 < ε) (hm : 1 < M * q) (hq : 4 ≤ q) {p : ℝ × ℝ} {T : ℝ} (hp : 0 < p.1)
    (hT : ClosedBraid.cyl p T ∈ startPart M q δ b c ε β) (k : ℤ) :
    Real.pi / (8 * (M * q : ℕ)) ≤
      |T - (9 * Real.pi / (4 * (M * q : ℕ)) + k * (2 * Real.pi))| := by
  obtain h0 | ⟨s, hs, hx⟩ := hT
  · have h1 := (abs_fst_le_norm_cyl p T).trans_eq (norm_eq_zero.2 h0)
    exact absurd (abs_nonpos_iff.1 h1) hp.ne'
  obtain ⟨i, θ, hθ, hx⟩ := mem_strandsOver.1 hx
  obtain ⟨-, l, hl⟩ := ClosedBraid.cyl_eq_cyl hp (add_pos one_pos (mul_pos hε (h.pos i θ))) hx.symm
  have : NeZero (2 * (M * q)) := ⟨by omega⟩
  have hv := ZMod.val_lt s
  have hv' : s.val = 0 ∨ 4 ≤ s.val := (Nat.eq_zero_or_pos _).imp_right fun h1 =>
    hq.trans (Nat.le_of_dvd h1 hs)
  rw [narrowAngle] at hθ
  generalize s.val = v at hθ hv hv'
  generalize M * q = m at hm hθ hv ⊢
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨w, hw⟩ : ∃ w, w = Real.pi / (2 * m) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ by positivity
  have hpi : Real.pi = 2 * m * w := by rw [hw]; field_simp
  obtain ⟨y, rfl⟩ : ∃ y, θ = y * w := ⟨θ / w, by field_simp⟩
  rw [← hw] at hθ
  have h1 : 2 * v - 9 / 4 ≤ y := le_of_mul_le_mul_right (by linarith [hθ.1]) hw0
  have h2 : y ≤ 2 * v + 17 / 4 := le_of_mul_le_mul_right (by linarith [hθ.2]) hw0
  have e : T - (9 * Real.pi / (4 * m) + k * (2 * Real.pi)) =
      (y - 9 / 2 + 4 * m * (l - k : ℤ)) * w := by
    rw [eq_add_of_sub_eq hl, hpi]
    push_cast
    field_simp
    ring
  have e' : Real.pi / (8 * m) = 1 / 4 * w := by
    rw [hw]
    field_simp
    norm_num
  rw [e, e', abs_mul, abs_of_pos hw0]
  refine mul_le_mul_of_nonneg_right (le_abs'.2 ?_) hw0.le
  obtain hd | hd | hd := lt_trichotomy (l - k) 0
  · have h3 : ((l - k : ℤ) : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hd
    have h4 : (v : ℝ) + 1 ≤ 2 * m := by exact_mod_cast hv
    left
    nlinarith
  · rw [hd, Int.cast_zero, mul_zero, add_zero]
    obtain rfl | h3 := hv'
    · left
      rw [Nat.cast_zero] at h2
      linarith
    · right
      have h4 : (4 : ℝ) ≤ v := by exact_mod_cast h3
      linarith
  · have h3 : (1 : ℝ) ≤ (l - k : ℤ) := by exact_mod_cast hd
    right
    nlinarith [(Nat.cast_nonneg v : (0 : ℝ) ≤ v)]

section

variable (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hq : 30 ≤ q)
include hδ hM hq

/-- All words have the same part. -/
theorem startPart_eq (hβ : β.length = M) (hβ' : β'.length = M) :
    startPart M q δ b c ε β = startPart M q δ b c ε β' := by
  have key {β β' : Blocks n} (hβ : β.length = M) (hβ' : β'.length = M) :
      startPart M q δ b c ε β ⊆ startPart M q δ b c ε β' := by
    refine union_subset_union_right _ ?_
    rintro x ⟨s, hs, hx⟩
    obtain ⟨i, θ, hθ, rfl⟩ := mem_strandsOver.1 hx
    obtain ⟨i, rfl⟩ := (β.strandAt q s).surjective i
    have hw : 0 ≤ Real.pi / (2 * (M * q : ℕ)) := by positivity
    refine ⟨s, hs, mem_strandsOver.2 ⟨β'.strandAt q s i, θ, hθ, ?_⟩⟩
    exact (point_eq_of_dvd hδ hM hβ hβ' hq hs ((abs_sub_le hθ).trans (by linarith)) i).symm
  exact (key hβ hβ').antisymm (key hβ' hβ)

namespace AxisKnot

variable {A A' : AxisKnot n (M * q)} (hA : A.IsThin β q δ b c ε) (hA' : A'.IsThin β' q δ b c ε)
  (hβ : β.IsClosed M) (hβ' : β'.IsClosed M)
include hA hA' hβ hβ'

/-- **Thin knots round the origin agree at the beginnings of their blocks.** -/
theorem IsThin.agreesOver_startPart (hε : 0 < ε) :
    AgreesOver (startPart M q δ b c ε β) A.knot A'.knot := by
  have hw : 0 < Real.pi / (2 * (M * q : ℕ)) := by
    have : 0 < M * q := Nat.mul_pos hM (by omega)
    positivity
  intro a ha
  refine agreesOver_of_eventually hA.isSliced.toIsConfLoop hA'.isSliced.toIsConfLoop
    (hβ'.length_eq ▸ hβ'.sameCycle) hε ⟨_, hA.knot_eq⟩ ⟨_, hA'.knot_eq⟩ ?_ a
      (ha.resolve_left (A.coordinates.ne a))
  rintro x ⟨s, hs, hx⟩
  obtain ⟨i, θ, hθ, rfl⟩ := mem_strandsOver.1 hx
  obtain ⟨i, rfl⟩ := (β.strandAt q s).surjective i
  refine ⟨_, β'.strandAt q s i, θ, rfl, ?_⟩
  have h1 : Tendsto (fun a : ℝ => |a - narrowAngle s|) (𝓝 θ) (𝓝 |θ - narrowAngle s|) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  filter_upwards [h1.eventually_lt_const ((abs_sub_le hθ).trans_lt (by linarith :
    _ < 4 * (Real.pi / (2 * (M * q : ℕ)))))] with a ha
  exact point_eq_of_dvd hδ hM hβ.length_eq hβ'.length_eq hq hs ha.le i

omit hA hA' in
/-- The strands at the narrow slice where a block begins. -/
private theorem narrow_mem_startPart {s : ZMod (2 * (M * q))} (hs : q ∣ s.val) (i : Fin n) :
    point (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 fun i θ => β.height δ i θ + c)
        ε (β.strandAt q s i) (narrowAngle s) ∈ startPart M q δ b c ε β ∧
      point (ripple (M * q) b (b ^ 2) (β.radius δ))
          (ripple (M * q) b 0 fun i θ => β.height δ i θ + c) ε (β.strandAt q s i) (narrowAngle s) =
        point (ripple (M * q) b (b ^ 2) (β'.radius δ))
          (ripple (M * q) b 0 fun i θ => β'.height δ i θ + c) ε (β'.strandAt q s i)
          (narrowAngle s) := by
  have hw : 0 ≤ Real.pi / (2 * (M * q : ℕ)) := by positivity
  refine ⟨.inr ⟨s, hs, mem_strandsOver.2 ⟨_, _, ⟨?_, ?_⟩, rfl⟩⟩,
    point_eq_of_dvd hδ hM hβ.length_eq hβ'.length_eq hq hs ?_ i⟩
  · linarith
  · linarith
  · rw [sub_self, abs_zero]
    positivity

variable (h : AgreesOver (startPart M q δ b c ε β) A.knot A'.knot) {s : ZMod (2 * (M * q))}
  (hs : q ∣ s.val)
include hs

/-- The short chords there have the same names. -/
theorem IsThin.carry_name (p : NgDGA.OffDiag (Fin n)) :
    ∃ hc : ((A.name (.a s p)).toLinkChord 0).IsOver (startPart M q δ b c ε β),
      ((A.name (.a s p)).toLinkChord 0).carry h hc = (A'.name (.a s p)).toLinkChord 0 := by
  have key (i : Fin n) := narrow_mem_startPart (b := b) (c := c) (ε := ε) hδ hM hq hβ hβ' hs i
  have h1 := hA.isNaming.start (.a s p)
  have h2 := hA.isNaming.finish (.a s p)
  have h3 := hA'.isNaming.start (.a s p)
  have h4 := hA'.isNaming.finish (.a s p)
  exact ⟨⟨h1 ▸ (key _).1, h2 ▸ (key _).1⟩, LinkChord.carry_eq_of_fst_eq h _
    (h1.trans ((key _).2.trans h3.symm)) (h2.trans ((key _).2.trans h4.symm))⟩

/-- So do the chords from the origin. -/
theorem IsThin.carry_toNarrow (i : Fin n) :
    ∃ hc : (A.axisName (.toNarrow s i)).IsOver (startPart M q δ b c ε β),
      (A.axisName (.toNarrow s i)).carry h hc = A'.axisName (.toNarrow s i) := by
  have key := narrow_mem_startPart (b := b) (c := c) (ε := ε) hδ hM hq hβ hβ' hs i
  obtain ⟨h1, h2⟩ := hA.isAxisNaming.isToKnot (.toNarrow s i) trivial
  obtain ⟨h3, h4⟩ := hA'.isAxisNaming.isToKnot (.toNarrow s i) trivial
  exact ⟨⟨.inl h1.1.1, h2 ▸ key.1⟩, LinkChord.carry_eq_of_fst_eq h _
    (h1.1.1.trans h3.1.1.symm) (h2.trans (key.2.trans h4.symm))⟩

/-- So do the chords to the origin. -/
theorem IsThin.carry_fromNarrow (i : Fin n) :
    ∃ hc : (A.axisName (.fromNarrow s i)).IsOver (startPart M q δ b c ε β),
      (A.axisName (.fromNarrow s i)).carry h hc = A'.axisName (.fromNarrow s i) := by
  have key := narrow_mem_startPart (b := b) (c := c) (ε := ε) hδ hM hq hβ hβ' hs i
  obtain ⟨h1, h2⟩ := hA.isAxisNaming.isFromKnot (.fromNarrow s i) id
  obtain ⟨h3, h4⟩ := hA'.isAxisNaming.isFromKnot (.fromNarrow s i) id
  exact ⟨⟨h2 ▸ key.1, .inl h1.2.1⟩, LinkChord.carry_eq_of_fst_eq h _
    (h2.trans (key.2.trans h4.symm)) (h1.2.1.trans h3.2.1.symm)⟩

end AxisKnot

end

end Thin

end KnotContact

end
