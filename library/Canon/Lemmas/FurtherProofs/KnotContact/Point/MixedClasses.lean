/-
The classes of discs with a chord from the origin to a thin knot on top.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.MixedDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Point.AxisKnot
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedBuildings
import Canon.Lemmas.FurtherProofs.KnotContact.Point.MixedWords
import Canon.Lemmas.FurtherProofs.KnotContact.Point.ShortWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlockWords

/-!
# The classes of discs with a chord from the origin on top

A building of discs over a thin knot, with a chord from the origin to a strand at a wide slice on
top, ends at the same strand at a narrow slice next to it, and has no short chords.  If the strand
is the outer one of a letter, then it may also end at the inner one, with one short chord between
them.  The classes of its ways are those of the ways along the knot.

## Main results

* `KnotContact.Thin.AxisKnot.IsFramedBy`: coordinates in which classes are known.
* `KnotContact.Thin.AxisKnot.eventually_mixed_classes`: the words and the classes of buildings.
-/

open Filter Set Topology Braid Multiplicative
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)
open NgDGA

variable {n m M q : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The place of the strand `i` at the narrow slice before the step `s`, or after it, if `i` is its
number before the step. -/
def Blocks.placeAt (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) (i : Fin n) :
    Bool → ZMod (2 * m) × Fin n
  | false => (s, i)
  | true => (s + 1, β.renumber q s i)

/-- The chord from the point to this place. -/
def Blocks.toNarrow (β : Blocks n) (q : ℕ) (s : ZMod (2 * m)) (i : Fin n) (v : Bool) :
    AxisChord n m :=
  .toNarrow (β.placeAt q s i v).1 (β.placeAt q s i v).2

/-- Two places of a strand in one step, at one angle up to turns of the knot. -/
private theorem Blocks.HasNumber.exists_add_eq {β : Blocks n}
    (hρ : ∀ i j, (β.slot β.length).SameCycle i j) {i₀ i : Fin n} {s : ZMod (2 * m)} {T T' g g' : ℝ}
    (h : β.HasNumber q i₀ T s g i) (h' : β.HasNumber q i₀ T' s g' i) :
    ∃ A : ℤ, T' + 2 * Real.pi * n * A = T + (g' - g) := by
  obtain ⟨k, rfl, hk⟩ := h
  obtain ⟨l, rfl, hl⟩ := h'
  have h1 : (β.slot β.length).IsCycleOn (Finset.univ : Finset (Fin n)) :=
    ⟨by simp [Set.bijOn_univ], fun i _ j _ => hρ i j⟩
  have h2 := (h1.zpow_apply_eq_zpow_apply (Finset.mem_univ i₀)).1 (hl.trans hk.symm)
  rw [Finset.card_univ, Fintype.card_fin, Int.modEq_iff_dvd] at h2
  obtain ⟨A, hA⟩ := h2
  refine ⟨A, ?_⟩
  have h3 : (k : ℝ) - l = n * A := by exact_mod_cast hA
  linear_combination (-2 * Real.pi) * h3

/-- The ends of a short chord beside a step. -/
private theorem Blocks.Joins.short {β : Blocks n} (hm : β.length * q = m) (hm0 : 0 < m)
    {i₀ : Fin n} {s : ZMod (2 * m)} {p : OffDiag (Fin n)} {v : Bool} {S E : ℝ}
    (h : β.Joins q i₀ S E (β.short q s (p, v))) : ∃ g : ℝ, |g| = Real.pi / (2 * m) ∧
      (0 < g ↔ v) ∧ β.HasNumber q i₀ S s g p.1.2 ∧ β.HasNumber q i₀ E s g p.1.1 := by
  have hu : 0 < Real.pi / (2 * m) := by positivity
  cases v with
  | false => exact ⟨_, by rw [abs_neg, abs_of_pos hu], by simpa using hu.le, h⟩
  | true =>
    have h1 : -(Real.pi / (2 * m)) = Real.pi / (2 * m) - Real.pi / m := by
      field_simp
      norm_num
    refine ⟨_, abs_of_pos hu, by simpa using hu, ?_, ?_⟩ <;>
      rw [← Blocks.HasNumber.next hm hm0, ← h1]
    exacts [h.1, h.2]

/-- The framed chords `F` have the coordinates `coord` of the ends of chords, along the cut knot.
The covectors have angles between `-π` and `π` where chords end, and a short chord `x` begins with
`d x` turns more. -/
structure AxisKnot.IsFramedBy (A : AxisKnot n m) (coord : LinkChord A.knot 0 → Bool → ℝ × ℝ)
    (F : LinkChord A.knot 0 → A.coordinates.FramedChord) (d : SlicedChord n m → ℤ) : Prop where
  isEndCoordinates : IsEndCoordinates A.knot A.coordinates.normal 0 coord
  isChordFraming : A.coordinates.IsChordFraming coord F
  left_mem : ∀ c, c.finish ∈ unitConormal A.knot →
    n * (F c).left 0 ∈ Ico (9 * Real.pi / (4 * m)) (9 * Real.pi / (4 * m) + 2 * Real.pi * n) ∧
      A.angle (F c).left ∈ Ico (-Real.pi) Real.pi
  right_mem : ∀ c, c.start ∈ unitConormal A.knot →
    n * (F c).right 0 ∈ Ico (9 * Real.pi / (4 * m)) (9 * Real.pi / (4 * m) + 2 * Real.pi * n)
  angle_right : ∀ x, ¬ x.IsLong → A.angle (F ((A.name x).toLinkChord 0)).right =
    A.angle (F ((A.name x).toLinkChord 0)).left + 2 * Real.pi * d x

/-- **The classes of buildings with a chord from the origin on top.** -/
theorem AxisKnot.eventually_mixed_classes (n : ℕ) {M : ℕ} (hM : 0 < M) {δ : ℝ}
    (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (b c : ℝ) : ∀ᶠ q : ℕ in atTop, ∀ β : Blocks n, β.length = M →
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ A : AxisKnot n (M * q), A.IsThin β q δ b c ε → β.IsClosed M →
      HasMorseLinkChords A.knot 0 →
      ∀ coord F d, A.IsFramedBy coord F d → ∀ s i (l : ℕ) (e : Fin (l + 1) → LinkChord A.knot 0)
        (a : Fin (l + 2) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (A.coordinates.IsNegativeClass modelStructure F) (A.axisName (.toWide s i))
        (arcWord (wordClass _) a fun i => (chordLetter (e i), 1)) →
      (∀ i : Fin l, (e i.castSucc).IsPure) → (e (Fin.last l)).IsToKnot → (∀ i, (e i).degree = 0) →
      let way (i : Fin n) (v : Bool) : ℤ := if v ∧ s = 1 ∧ i.val = 0 then 1 else 0
      (l = 0 ∧ ∃ v, e 0 = A.axisName (β.toNarrow q s i v) ∧
        a 0 0 = way i v ∧ a 0 1 = β.exponent * a 0 0) ∨
      l = 1 ∧ ∃ f, β.letter q s = some f ∧ i = outer f ∧ ∃ v w,
        e 0 = (A.name (β.short q s (outward f, v))).toLinkChord 0 ∧
        e (Fin.last l) = A.axisName (β.toNarrow q s (inner f) w) ∧
        a 0 0 = way i v ∧ a 0 1 = β.exponent * a 0 0 ∧
        a 1 0 = way (inner f) w - way (inner f) v ∧
        a 1 1 = β.exponent * a 1 0 - d (β.short q s (outward f, v)) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · exact .of_forall fun q β _ => .of_forall fun ε A hA => absurd hA.pos (lt_irrefl 0)
  obtain ⟨D, g, hg, hstrands⟩ := Blocks.exists_strands n hM hδ b c
  obtain ⟨τ, hτ, hsmall⟩ := exists_isSmall hn D hg
  obtain ⟨η₁, hη₁, hslow⟩ :=
    exists_margin_of_slow_mixed_building n (D := D) hg (κ := min (τ / 8) 1) (by positivity)
  obtain ⟨η, ⟨hs, hη1⟩, hη : 0 < η⟩ := ((hsmall.and (mem_of_superset (Ioc_mem_nhdsGT hη₁)
    fun η h => h.2)).and self_mem_nhdsWithin).exists
  filter_upwards [hstrands η hη, eventually_gt_atTop 1] with q hq hq1 β hβM
  by_cases hsl : IsSliced (M * q) (β.slot M) (ripple (M * q) b (b ^ 2) (β.radius δ))
    (ripple (M * q) b 0 fun i θ => β.height δ i θ + c) ∧
      ∀ i, IsWave (M * q) (ripple (M * q) b (b ^ 2) (β.radius δ) i)
  swap
  · exact .of_forall fun ε A hA => absurd ⟨hβM ▸ hA.isSliced, hA.isWave⟩ hsl
  obtain ⟨hsl, hwave⟩ := hsl
  obtain rfl : β.length = M := hβM
  have hm0 : 1 < β.length * q := by nlinarith
  have hm0' : 0 < β.length * q := by omega
  obtain ⟨hD, hgap, hη', hP, -⟩ := hq β _ _ rfl rfl rfl
  obtain ⟨C, htame, hsteep⟩ := hsl.exists_isTame_of_isWave hm0' hwave
  have hk : ContDiff ℝ ∞ fun a : ℝ => Real.smoothTransition (5 - a) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hk₀ (a : ℝ) : Real.smoothTransition (5 - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hk₁ (a : ℝ) (ha : a ≤ 4) : Real.smoothTransition (5 - a) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  filter_upwards [self_mem_nhdsWithin, hslow hm0' C hk hk₀ hk₁,
    Blocks.eventually_hasEnds (β := β) (q := q) hm0' C (δ := τ / 8) (by positivity),
    eventually_all.2 fun i => hsl.eventually_slice_axis hm0' (hwave i),
    IsSteep.eventually_level (n := n) (m := β.length * q) C (δ := min (τ / 8) 1) (by positivity)]
    with ε (hε : 0 < ε) hslow hends hcrit hlevel A hA hβ hnd coord F d hF' s i l e a hw hpure
      hlast hdeg way
  obtain ⟨-, hF, hleft, hright, hd⟩ := hF'
  replace hF c := (hF c).2.1
  set r := ripple (β.length * q) b (b ^ 2) (β.radius δ) with hr
  set z := ripple (β.length * q) b 0 (fun i θ => β.height δ i θ + c) with hz
  set i₀ : Fin n := ⟨0, hA.pos⟩ with hi₀
  have hloop := hsl.toIsConfLoop
  have hnaming := hA.isNaming
  have haxis := hA.isAxisNaming
  replace hslow := hslow htame hD hgap (fun i θ θ' hθ => ⟨(hη' i θ θ' hθ).1.trans hη1,
    (hη' i θ θ' hθ).2.trans hη1⟩) hwave hsteep hcrit A.knot i₀ hA.knot_eq hnd A.coordinates A.angle
      hA.continuous_angle hA.hasAngle F hF _ l e a (haxis.isToKnot (.toWide s i) trivial).1 hw _ _
      rfl rfl
  replace hends := hends htame A.knot 0 i₀ hA.knot_eq A.name hnaming A.coordinates A.angle
    hA.continuous_angle hA.hasAngle (fun c => F (c.toReebChord.toLinkChord 0)) fun c => hF _
  -- the ends of the chords from the origin
  have hleft' {x : LinkChord A.knot 0} (hx : x.IsToKnot) (a : Fin 3 → ℤ) :
      torusPoint A.knot A.coordinates.normal (((F x).left + turns a) 0) (((F x).left + turns a) 1) =
        x.finish := by
    have h1 := (hF x).curve_ends.1
    rw [cond_false] at h1
    rw [← h1]
    refine (F x).torusPoint_left (fun h2 => ?_) a
    obtain ⟨t, ht, -⟩ := hx.2
    exact A.coordinates.ne t (ht.trans ((congrArg Prod.fst h1).symm.trans h2))
  have hpoint {x : LinkChord A.knot 0} (hx : x.IsToKnot) (a : Fin 3 → ℤ) :
      point r z ε i₀ (n * ((F x).left + turns a) 0) = x.finish.1 :=
    (hA.knot_eq _).symm.trans (congrArg Prod.fst (hleft' hx a))
  have h0 : turns 0 = 0 := turns_zero
  have hangle {x : LinkChord A.knot 0} (hx : x.IsToKnot) :
      |A.angle (F x).left| < min (τ / 8) 1 := by
    have h1 := hA.hasAngle (F x).left
    have h2 := hleft' hx 0
    have h3 := hpoint hx 0
    rw [h0, add_zero] at h2 h3
    rw [h2] at h1
    obtain ⟨ψ, hψ, k, hk⟩ := (hlevel htame.toIsSteep i₀ _ _ x.length x.start.2
      (Chord.ofLinkChord x).norm_start h1 (h3.trans (by
        rw [LinkChord.finish, reebFlow, hx.1.1, zero_add]))).1 x.length_pos
    obtain ⟨-, h4, h5⟩ := hleft x hx.2
    have h6 := abs_lt.1 (hψ.trans_le (min_le_right _ _))
    have hpi := Real.pi_gt_three
    obtain rfl : k = 0 := by
      by_contra h7
      obtain h7 | h7 := lt_or_gt_of_ne h7
      · have h8 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h7
        nlinarith
      · have h8 : (1 : ℝ) ≤ k := by exact_mod_cast h7
        nlinarith
    rw [hk, Int.cast_zero, mul_zero, add_zero]
    exact hψ
  -- the short chords
  have hy (i : Fin l) : ∃ s p, (A.name (.a s p)).toLinkChord 0 = e i.castSucc := by
    obtain ⟨y, hy⟩ := hnaming.bijective.surjective ((e i.castSucc).toReebChord (hpure i))
    have hy' : (A.name y).toLinkChord 0 = e i.castSucc := congrArg (ReebChord.toLinkChord 0) hy
    have h1 := hdeg i.castSucc
    rw [← hy', ReebChord.degree_toLinkChord, hnaming.degree] at h1
    rcases y with ⟨s, p⟩ | _ | _ | _
    · exact ⟨s, p, hy'⟩
    all_goals simp [SlicedChord.degree] at h1
  choose sy py hy using hy
  set c₀ := A.axisName (.toWide s i) with hc₀
  have hto : c₀.IsToKnot := (haxis.isToKnot (.toWide s i) trivial).1
  set S : Fin (l + 1) → Fin 3 → ℝ := Fin.cons (F c₀).left fun i : Fin l => (F (e i.castSucc)).right
    with hS
  set E : Fin (l + 1) → Fin 3 → ℝ := fun j => (F (e j)).left + turns (a j.castSucc) with hE
  obtain ⟨hslow, -⟩ := hslow
  have hS0 : β.HasNumber q i₀ (n * S 0 0) s 0 i := by
    refine .of_point hloop hε ?_
    have h1 := (hpoint hto 0).trans (haxis.isToKnot (.toWide s i) trivial).2
    rw [h0, add_zero] at h1
    rw [add_zero]
    exact h1
  have hyE (i : Fin l) : β.HasEnds q i₀ r z ε (τ / 8) A.name (.a (sy i) (py i)) (n * S i.succ 0)
      (n * E i.castSucc 0) (A.angle (S i.succ)) (A.angle (E i.castSucc)) := by
    have h1 := hends (.a (sy i) (py i)) 0 (a i.castSucc.castSucc)
    simp only [h0, add_zero] at h1
    have h2 : F (e i.castSucc) = F ((A.name (.a (sy i) (py i))).toLinkChord 0) :=
      congrArg F (hy i).symm
    simp only [hS, hE, Fin.cons_succ, h2]
    exact h1
  have hword := Blocks.mixedWord_of_hasEnds (N := A.name) rfl hm0' hloop hε hP hs hyE (fun i => id)
    (fun j => by simpa only [mul_sub] using (hslow j).2)
    (fun j => (hslow j).1.le.trans (min_le_left _ _)) hS0
    ((hangle hto).le.trans (min_le_left _ _)) rfl
  -- the last chord
  set u := Real.pi / (2 * (β.length * q : ℕ)) with hu
  have hu0 : 0 < u := by positivity
  have key {G : ℝ} {i : Fin n} {a : Fin 3 → ℤ} (hG : |G| ≤ u)
      (h : β.HasNumber q i₀ (n * ((F (e (Fin.last l))).left + turns a) 0) s G i) :
      ∃ v, e (Fin.last l) = A.axisName (β.toNarrow q s i v) ∧ |G| = u ∧ (0 < G ↔ v) ∧
        β.HasNumber q i₀ (n * (F (e (Fin.last l))).left 0) s G i := by
    have hG' : β.HasNumber q i₀ (n * (F (e (Fin.last l))).left 0) s G i := by
      have h1 := (hpoint hlast 0).trans ((hpoint hlast a).symm.trans (h.point_eq hloop ε))
      rw [h0, add_zero] at h1
      exact .of_point hloop hε h1
    obtain ⟨x, hx⟩ := haxis.surjective (e (Fin.last l)) fun h1 => by
      obtain ⟨t, ht, -⟩ := h1.1
      exact A.coordinates.ne t (ht.trans hlast.1.1)
    have h1 := hdeg (Fin.last l)
    rw [← hx, haxis.degree] at h1
    rcases x with ⟨s', i'⟩ | _ | _ | _
    · have h2 : β.HasNumber q i₀ (n * (F (e (Fin.last l))).left 0) s' (-u) i' := by
        have h3 := (hpoint hlast 0).trans ((congrArg (fun x => x.finish.1) hx).symm.trans
          (haxis.isToKnot (.toNarrow s' i') trivial).2)
        rw [h0, add_zero] at h3
        refine .of_point hloop hε (h3.trans (congrArg _ ?_))
        simp only [AxisChord.foot, narrowAngle, wideAngle, hu]
        ring
      obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, h3, -, rfl⟩ := hG'.eq_or_eq rfl hm0' hG h2 (.inl rfl)
      · exact ⟨false, hx.symm, by rw [abs_neg, abs_of_pos hu0], by simpa using hu0.le, hG'⟩
      · have h4 : G = u := by
          have h5 : Real.pi / (β.length * q : ℕ) = 2 * u := by
            rw [hu]
            field_simp
          linarith
        exact ⟨true, hx.symm, by rw [h4, abs_of_pos hu0], by simpa [h4] using hu0, hG'⟩
    all_goals simp [AxisChord.degree] at h1
  have hexp : β.loopClass 1 = β.exponent := BraidGroup.toAdd_exponentSum_mk _
  have hturns (v : Fin 3 → ℝ) (a : Fin 3 → ℤ) :
      n * (v + turns a) 0 = n * v 0 + 2 * Real.pi * n * a 0 := by
    simp [turns]
    ring
  have hzero {k : ℤ} (hk : |2 * Real.pi * k| < Real.pi + 2) : k = 0 := by
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at hk
    have h1 : |(k : ℝ)| < 1 := by
      by_contra! h1
      nlinarith [Real.pi_gt_three]
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  replace hslow (j : Fin (l + 1)) : |∑ i ∈ Finset.Iic j, (A.angle (E i) - A.angle (S i))| < 1 ∧
      |∑ i ∈ Finset.Iic j, (n * E i 0 - n * S i 0)| ≤ u :=
    ⟨(hslow j).1.trans_le (min_le_right _ _), by simpa only [mul_sub] using (hslow j).2⟩
  obtain ⟨rfl, h1⟩ | ⟨f, hf, hif, rfl, hmem, h1⟩ := hword
  · obtain ⟨h2, h3⟩ := hslow 0
    rw [show Finset.Iic (0 : Fin 1) = {0} from rfl, Finset.sum_singleton] at h2 h3
    rw [Fin.sum_univ_one] at h1
    obtain ⟨v, hv, hG, hG', h4⟩ := key h3 h1
    have h5 := hS0.class_eq hβ.sameCycle rfl hm0 hq1 (hleft _ hto.2).1 (hleft _ hlast.2).1 hG h4
      (A := a 0 0) ((hturns _ _).symm.trans (add_sub_cancel _ _).symm)
    simp only [hG'] at h5
    refine .inl ⟨rfl, v, hv, h5, ?_⟩
    have h6 := abs_lt.1 h2
    have h7 : _ ∧ A.angle (S 0) < _ := abs_lt.1 ((hangle hto).trans_le (min_le_right _ _))
    have h8 : _ ∧ A.angle (F (e 0)).left < _ :=
      abs_lt.1 ((hangle hlast).trans_le (min_le_right _ _))
    have h9 : A.angle (E 0) = A.angle (F (e 0)).left +
      2 * Real.pi * (β.loopClass 1 * a 0 0 - a 0 1) := hA.angle_add_turns _ _
    rw [← hexp, eq_comm, ← sub_eq_zero]
    refine hzero (abs_lt.2 ?_)
    push_cast
    constructor <;> linarith [Real.pi_gt_three, h7.1, h8.1]
  · obtain ⟨v, hv⟩ : ∃ v, SlicedChord.a (sy 0) (py 0) = β.short q s (outward f, v) := by
      obtain h2 | h2 | h2 := hmem 0
      exacts [⟨false, h2⟩, absurd h2 (by simp), ⟨true, h2⟩]
    have he : e 0 = (A.name (β.short q s (outward f, v))).toLinkChord 0 := hv ▸ (hy 0).symm
    obtain ⟨h2, h3⟩ := hslow 0
    obtain ⟨h4, h5⟩ := hslow 1
    rw [show Finset.Iic (0 : Fin 2) = {0} from rfl, Finset.sum_singleton] at h2 h3
    rw [show Finset.Iic (1 : Fin 2) = Finset.univ from rfl, Fin.sum_univ_two] at h4 h5
    rw [Fin.sum_univ_two] at h1
    obtain ⟨w, hw, hG, hG', h6⟩ := key h5 h1
    have h7 := (hends (β.short q s (outward f, v)) 0 0).joins
    simp only [h0, add_zero] at h7
    obtain ⟨g, hg, hg', h8, h9⟩ := h7.short rfl hm0'
    -- the numbers of the first way
    set L := F ((A.name (β.short q s (outward f, v))).toLinkChord 0) with hL
    have hL' : F (e 0) = L := congrArg F he
    change β.HasNumber q i₀ (n * L.right 0) s g (inner f) at h8
    change β.HasNumber q i₀ (n * L.left 0) s g (outer f) at h9
    have hE0 : E 0 = L.left + turns (a 0) := congrArg (fun f => f.left + turns (a 0)) hL'
    have hS1 : S 1 = L.right := congrArg (fun f => f.right) hL'
    have hE0' : n * E 0 0 = n * L.left 0 + 2 * Real.pi * n * a 0 0 := by rw [hE0, hturns]
    rw [hE0'] at h3
    have h10 := hS0.add_eq hm0 hg h9 h3
    have hpure₀ : ((A.name (β.short q s (outward f, v))).toLinkChord 0).IsPure :=
      ReebChord.isPure_toLinkChord _
    have h11 := hS0.class_eq hβ.sameCycle rfl hm0 hq1 (hleft _ hto.2).1 (hleft _ hpure₀.2).1 hg
      (hif ▸ h9) h10
    -- the second way, from the wide slice
    set c₁ := A.axisName (.toWide s (inner f)) with hc₁
    have hto₁ : c₁.IsToKnot := (haxis.isToKnot (.toWide s (inner f)) trivial).1
    have hS₁ : β.HasNumber q i₀ (n * (F c₁).left 0) s 0 (inner f) := by
      refine .of_point hloop hε ?_
      have h1 := (hpoint hto₁ 0).trans (haxis.isToKnot (.toWide s (inner f)) trivial).2
      rw [h0, add_zero] at h1
      rw [add_zero]
      exact h1
    obtain ⟨B, hB⟩ := hS₁.exists_add_eq hβ.sameCycle h8
    rw [sub_zero] at hB
    have h12 := hS₁.class_eq hβ.sameCycle rfl hm0 hq1 (hleft _ hto₁.2).1 (hright _ hpure₀.1) hg h8
      hB
    have hE1 : n * E 1 0 = n * (F (e (Fin.last 1))).left 0 + 2 * Real.pi * n * a 1 0 := hturns _ _
    have h13 := hS₁.class_eq hβ.sameCycle rfl hm0 hq1 (hleft _ hto₁.2).1 (hleft _ hlast.2).1 hG h6
      (A := a 1 0 + B) (by
        rw [hS1, Int.cast_add]
        linear_combination hB - h10 - hE0' - hE1)
    simp only [hG'] at h13
    simp only [hg'] at h11 h12
    have h14 := abs_lt.1 h2
    have h15 := abs_lt.1 h4
    have h16 : _ ∧ A.angle (S 0) < _ := abs_lt.1 ((hangle hto).trans_le (min_le_right _ _))
    have h17 := abs_lt.1 ((hangle hlast).trans_le (min_le_right _ _))
    have h18 : A.angle (E 0) = A.angle L.left + 2 * Real.pi * (β.loopClass 1 * a 0 0 - a 0 1) :=
      hE0 ▸ hA.angle_add_turns _ _
    have h19 : A.angle (E 1) = A.angle (F (e (Fin.last 1))).left +
      2 * Real.pi * (β.loopClass 1 * a 1 0 - a 1 1) := hA.angle_add_turns _ _
    have h20 := hd (β.short q s (outward f, v)) (by cases v <;> exact id)
    have h21 := (hleft _ hpure₀.2).2
    have h22 : β.loopClass 1 * a 0 0 - a 0 1 = 0 := by
      refine hzero (abs_lt.2 ?_)
      push_cast
      constructor <;> linarith [h16.1, h21.1, h21.2]
    have h23 : β.loopClass 1 * a 1 0 - a 1 1 - d (β.short q s (outward f, v)) = 0 := by
      rw [show (β.loopClass 1 * a 0 0 - a 0 1 : ℝ) = 0 by exact_mod_cast h22, mul_zero,
        add_zero] at h18
      refine hzero (abs_lt.2 ?_)
      rw [hS1] at h15
      push_cast
      constructor <;> linarith [h16.1, h17.1, Real.pi_gt_three]
    rw [hexp] at h22 h23
    refine .inr ⟨rfl, f, hf, hif, v, w, he, hw, hif ▸ h11, by omega, ?_, by omega⟩
    simp only [way]
    omega

end KnotContact.Thin

end
