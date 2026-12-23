/-
Cable braids whose strands of opposite directions stay apart.
-/
import Canon.Lemmas.StatementNotions.Lasagna.BraidClasses
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Homotopy.Lifting

/-!
# Split braids of a cable

A geometric braid of a cable may wind strands of opposite directions around each other.  It is
split when the strands directed like their component stay in the right half of the disc and those
directed against it in the left half.  Up to homotopy the split braids of a component with `p`
copies of one direction and `n` of the other are the elements of `Br_p × Br_n`; a full twist of
two strands of opposite directions is not homotopic to a split braid.

## Main definitions and results

* `FurtherNotions.SplitCableBraid.IsSplit`: split braids.
* `FurtherNotions.SplitCableBraid.exists_isSplit_elements_eq` and
  `FurtherNotions.SplitCableBraid.exists_isHomotopy_of_elements_eq`: their homotopy classes are the
  elements of the products of the braid groups of the two directions.
* `FurtherNotions.SplitCableBraid.not_isHomotopy_fullTwist`: the full twist of opposite strands.
-/

open Metric Set Function Lasagna StatementNotions.BraidClasses
open Braid (BraidGroup)
open scoped ContDiff

noncomputable section

namespace FurtherNotions.SplitCableBraid

variable {m : ℕ} {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-! ### The squeeze of the disc into its right half -/

/-- An increasing smooth function that is positive above `-1` and the identity above `1/2`. -/
def squeezeReal (x : ℝ) : ℝ :=
  (x + 1) / 4 + Real.smoothTransition (6 * x - 2) * ((3 * x - 1) / 4)

/-- Above `1/2` the function is the identity. -/
theorem squeezeReal_of_ge {x : ℝ} (hx : 1 / 2 ≤ x) : squeezeReal x = x := by
  rw [squeezeReal, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- The function is increasing. -/
theorem strictMono_squeezeReal : StrictMono squeezeReal := fun x y h => by
  have h1 : Real.smoothTransition (6 * x - 2) * ((3 * x - 1) / 4) ≤
      Real.smoothTransition (6 * y - 2) * ((3 * y - 1) / 4) := by
    rcases le_or_gt x (1 / 3) with hx | hx
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      rcases le_or_gt y (1 / 3) with hy | hy
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
      · exact mul_nonneg (Real.smoothTransition.nonneg _) (by linarith)
    · exact mul_le_mul (Real.smoothTransition.monotone (by linarith)) (by linarith) (by linarith)
        (Real.smoothTransition.nonneg _)
  unfold squeezeReal
  linarith

/-- Above `-1` the function is positive. -/
theorem squeezeReal_pos {x : ℝ} (hx : -1 < x) : 0 < squeezeReal x := by
  rcases le_or_gt x (1 / 3) with h | h
  · rw [squeezeReal, Real.smoothTransition.zero_of_nonpos (by linarith)]
    linarith
  · have := mul_nonneg (Real.smoothTransition.nonneg (6 * x - 2))
      (show 0 ≤ (3 * x - 1) / 4 by linarith)
    unfold squeezeReal
    linarith

/-- The function is smooth. -/
theorem contDiff_squeezeReal : ContDiff ℝ ∞ squeezeReal :=
  ((contDiff_id.add contDiff_const).div_const 4).add
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (((contDiff_const.mul contDiff_id).sub contDiff_const).div_const 4))

/-- The straight way from the identity, at `w = 0`, to the squeeze of the disc into its half of
the sign `d`, at `w = 1`. -/
def squeeze (d w : ℝ) (z : ℂ) : ℂ :=
  ⟨(1 - w) * z.re + w * (d * squeezeReal (d * z.re)), (1 - w / 2) * z.im⟩

/-- At `w = 0` nothing is squeezed. -/
theorem squeeze_zero (d : ℝ) (z : ℂ) : squeeze d 0 z = z := by
  simp [squeeze]

/-- The squeeze is a smooth map of the plane at each time. -/
theorem contDiff_squeeze (d w : ℝ) : ContDiff ℝ ∞ (squeeze d w) := by
  have h : squeeze d w = fun z => Complex.equivRealProdCLM.symm
      ((1 - w) * z.re + w * (d * squeezeReal (d * z.re)), (1 - w / 2) * z.im) := by
    funext z
    rfl
  rw [h]
  exact Complex.equivRealProdCLM.symm.contDiff.comp
    (((contDiff_const.mul Complex.reCLM.contDiff).add (contDiff_const.mul (contDiff_const.mul
      (contDiff_squeezeReal.comp (contDiff_const.mul Complex.reCLM.contDiff))))).prodMk
        (contDiff_const.mul Complex.imCLM.contDiff))

/-- The squeeze is continuous in the time and the point together. -/
theorem continuous_squeeze (d : ℝ) : Continuous fun x : ℝ × ℂ => squeeze d x.1 x.2 := by
  have h : (fun x : ℝ × ℂ => squeeze d x.1 x.2) = fun x => Complex.equivRealProdCLM.symm
      ((1 - x.1) * x.2.re + x.1 * (d * squeezeReal (d * x.2.re)), (1 - x.1 / 2) * x.2.im) := by
    funext z
    rfl
  rw [h]
  have := contDiff_squeezeReal.continuous
  fun_prop

variable {d w : ℝ} {z z' : ℂ}

/-- The squeeze keeps the points of the half of the sign `d` that are real and far out. -/
theorem squeeze_of_real (hd : d = 1 ∨ d = -1) {p : ℝ} (hp : 1 / 2 ≤ p) :
    squeeze d w ((d * p : ℝ) : ℂ) = ((d * p : ℝ) : ℂ) := by
  have h : d * (d * p) = p := by rcases hd with rfl | rfl <;> ring
  refine Complex.ext ?_ (by simp [squeeze])
  simp only [squeeze, Complex.ofReal_re, h, squeezeReal_of_ge hp]
  ring

/-- The squeeze is injective at each time. -/
theorem squeeze_injective (hd : d = 1 ∨ d = -1) (hw : w ∈ Icc (0 : ℝ) 1)
    (h : squeeze d w z = squeeze d w z') : z = z' := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [squeeze] at hre him
  have hm : StrictMono fun x : ℝ => (1 - w) * x + w * (d * squeezeReal (d * x)) := fun x y hxy => by
    have h1 : d * squeezeReal (d * x) < d * squeezeReal (d * y) := by
      rcases hd with rfl | rfl
      · simpa using strictMono_squeezeReal hxy
      · have := strictMono_squeezeReal (show -1 * y < -1 * x by linarith)
        linarith
    dsimp only
    rcases eq_or_lt_of_le hw.1 with rfl | h0
    · linarith
    · have := mul_lt_mul_of_pos_left h1 h0
      have := mul_le_mul_of_nonneg_left hxy.le (sub_nonneg.2 hw.2)
      linarith
  exact Complex.ext (hm.injective hre)
    (mul_left_cancel₀ (by linarith [hw.2] : (1 - w / 2 : ℝ) ≠ 0) him)

/-- On the way the points of the half disc stay there, and the squeeze takes the disc into it. -/
theorem squeeze_re_pos (hd : d = 1 ∨ d = -1) (hw : w ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ < 1)
    (h : w = 1 ∨ 0 < d * z.re) : 0 < d * (squeeze d w z).re := by
  have h1 : 0 < squeezeReal (d * z.re) := squeezeReal_pos (by
    have := (abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz))
    rcases hd with rfl | rfl <;> linarith)
  have e : d * (squeeze d w z).re = (1 - w) * (d * z.re) + w * squeezeReal (d * z.re) := by
    simp only [squeeze]
    rcases hd with rfl | rfl <;> ring
  rw [e]
  rcases h with rfl | h
  · linarith
  · rcases eq_or_lt_of_le hw.1 with rfl | h0
    · linarith
    · have := mul_pos h0 h1
      have := mul_nonneg (sub_nonneg.2 hw.2) h.le
      linarith

/-- The squeeze keeps the open unit disc at each time. -/
theorem norm_squeeze_lt (hd : d = 1 ∨ d = -1) (hw : w ∈ Icc (0 : ℝ) 1) (hz : ‖z‖ < 1) :
    ‖squeeze d w z‖ < 1 := by
  have hz2 : z.re ^ 2 + z.im ^ 2 < 1 := by
    have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
    rw [Complex.sq_norm, Complex.normSq_apply] at this
    nlinarith
  have h1 : ‖squeeze d 1 z‖ < 1 := by
    have hx := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
    have hpos : 0 < squeezeReal (d * z.re) := squeezeReal_pos (by
      rcases hd with rfl | rfl <;> linarith)
    have hsq : ‖squeeze d 1 z‖ ^ 2 < 1 := by
      have e : ‖squeeze d 1 z‖ ^ 2 = squeezeReal (d * z.re) ^ 2 + (z.im / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [squeeze]
        rcases hd with rfl | rfl <;> ring
      rw [e]
      rcases le_or_gt (1 / 2) (d * z.re) with h | h
      · rw [squeezeReal_of_ge h]
        rcases hd with rfl | rfl <;> nlinarith [sq_nonneg z.im]
      · have := strictMono_squeezeReal h
        rw [squeezeReal_of_ge le_rfl] at this
        nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    nlinarith [norm_nonneg (squeeze d 1 z)]
  have e : squeeze d w z = (1 - w) • z + w • squeeze d 1 z := by
    refine Complex.ext ?_ ?_ <;>
      simp only [squeeze, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] <;>
      ring
  rw [e, ← mem_ball_zero_iff]
  exact convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 hz) (mem_ball_zero_iff.2 h1)
    (sub_nonneg.2 hw.2) hw.1 (sub_add_cancel 1 w)

/-! ### The strands of one direction -/

/-- The place of a strand is its direction times a real number from `1/2` on. -/
theorem exists_point_eq (a : Strand k) :
    ∃ p : ℝ, 1 / 2 ≤ p ∧ a.point = ((a.direction * p : ℝ) : ℂ) := by
  have h : ∀ j : ℕ, 1 / 2 ≤ copyRadius j := fun j => by
    rw [copyRadius, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  obtain ⟨i, j | j⟩ := a
  · exact ⟨copyRadius j, h j, by simp [Strand.point, Strand.direction]⟩
  · exact ⟨copyRadius j, h j, by simp [Strand.point, Strand.direction]⟩

/-- The places where the strands of a cable begin are not moved by the squeeze into the half of
their direction. -/
theorem squeeze_point (a : Strand k) : squeeze a.direction w a.point = a.point := by
  obtain ⟨p, hp, e⟩ := exists_point_eq a
  rw [e]
  exact squeeze_of_real a.direction_eq hp

/-- The copies directed like their component, in the cable of these copies alone. -/
def ofPos (a : Strand (k.1, (0 : Fin m → ℕ))) : Strand k :=
  ⟨a.1, .inl (a.2.elim id fun x : Fin 0 => x.elim0)⟩

/-- The copies directed against their component, in the cable of these copies alone. -/
def ofNeg (a : Strand ((0 : Fin m → ℕ), k.2)) : Strand k :=
  ⟨a.1, .inr (a.2.elim (fun x : Fin 0 => x.elim0) id)⟩

/-- A copy directed like its component has its place and direction in the cable of these copies
alone as well. -/
theorem ofPos_point (a : Strand (k.1, (0 : Fin m → ℕ))) :
    (ofPos a : Strand k).point = a.point ∧ (ofPos a : Strand k).direction = 1 ∧
      a.direction = 1 := by
  obtain ⟨i, j | j⟩ := a
  · exact ⟨rfl, rfl, rfl⟩
  · exact (show Fin 0 from j).elim0

/-- A copy directed against its component has its place and direction in the cable of these copies
alone as well. -/
theorem ofNeg_point (a : Strand ((0 : Fin m → ℕ), k.2)) :
    (ofNeg a : Strand k).point = a.point ∧ (ofNeg a : Strand k).direction = -1 ∧
      a.direction = -1 := by
  obtain ⟨i, j | j⟩ := a
  · exact (show Fin 0 from j).elim0
  · exact ⟨rfl, rfl, rfl⟩

/-- The paths of some of the strands of a braid make a braid. -/
theorem isBraidPath_restrict {k' : (Fin m → ℕ) × (Fin m → ℕ)} {σ : CablePerm k} {σ' : CablePerm k'}
    {γ : Strand k → ℝ → ℂ} (h : IsBraidPath σ γ) (ι : Strand k' → Strand k)
    (h1 : ∀ a, (ι a).1 = a.1) (hp : ∀ a, (ι a).point = a.point)
    (hσ : ∀ a, ι (σ'.onStrands a) = σ.onStrands (ι a)) : IsBraidPath σ' fun a => γ (ι a) :=
  ⟨fun a => h.1 _, fun a => ⟨(h.2.1 _).1.trans (hp a), (h.2.1 _).2.trans
    (by rw [← hσ, hp])⟩, fun a => h.2.2.1 _, fun a b ρ hρ hi e =>
      Strand.point_injective hi (by
        rw [← hp a, ← hp b, h.2.2.2 _ _ ρ hρ ((h1 a).trans (hi.trans (h1 b).symm)) e])⟩

/-- The braid of the copies directed like their component. -/
def posPart (b : CableBraid k) : CableBraid (k.1, (0 : Fin m → ℕ)) where
  perm i := ((b.perm i).1, 1)
  path a := b.path (ofPos a)
  isBraidPath := isBraidPath_restrict b.isBraidPath ofPos (fun _ => rfl)
    (fun a => (ofPos_point a).1) fun a => by
      obtain ⟨i, j | j⟩ := a
      · rfl
      · exact (show Fin 0 from j).elim0

/-- The braid of the copies directed against their component. -/
def negPart (b : CableBraid k) : CableBraid ((0 : Fin m → ℕ), k.2) where
  perm i := (1, (b.perm i).2)
  path a := b.path (ofNeg a)
  isBraidPath := isBraidPath_restrict b.isBraidPath ofNeg (fun _ => rfl)
    (fun a => (ofNeg_point a).1) fun a => by
      obtain ⟨i, j | j⟩ := a
      · exact (show Fin 0 from j).elim0
      · rfl

/-! ### Homotopies of braids -/

/-- The family `H` is a homotopy of braids from `b` to `b'` that keeps the ends. -/
def IsHomotopy (b b' : CableBraid k) (H : ℝ × ℝ → Strand k → ℂ) : Prop :=
  Continuous H ∧
    (∀ ρ ∈ Icc (1 / 2 : ℝ) 1, ∀ a, H (0, ρ) a = b.path a ρ ∧ H (1, ρ) a = b'.path a ρ) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, (∀ a, H (s, 1 / 2) a = a.point ∧ H (s, 1) a = b.path a 1) ∧
      ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, H (s, ρ) ∈ strandConfigurations k

/-- The copies directed like their components are in the right half of the disc, the others in the
left half. -/
def IsSplitPlace (Q : Strand k → ℂ) : Prop :=
  ∀ a, 0 < a.direction * (Q a).re

/-- The braid `b` is **split**: the strands of opposite directions stay in the two halves of the
disc. -/
def IsSplit (b : CableBraid k) : Prop :=
  ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, IsSplitPlace fun a => b.path a ρ

variable {b b' : CableBraid k}

/-- A homotopy of braids of a cable is one of the braids of the copies directed like their
component. -/
theorem isHomotopy_posPart {H : ℝ × ℝ → Strand k → ℂ} (h : IsHomotopy b b' H) :
    IsHomotopy (posPart b) (posPart b') fun x a => H x (ofPos a) :=
  ⟨continuous_pi fun a => (continuous_apply (ofPos a)).comp h.1, fun ρ hρ a => h.2.1 ρ hρ _,
    fun s hs => ⟨fun a => ⟨((h.2.2 s hs).1 _).1.trans (ofPos_point a).1, ((h.2.2 s hs).1 _).2⟩,
      fun ρ hρ => ⟨fun a => ((h.2.2 s hs).2 ρ hρ).1 _, fun a c hi e => Strand.point_injective hi
        (by rw [← (ofPos_point a).1, ← (ofPos_point c).1,
          ((h.2.2 s hs).2 ρ hρ).2 (ofPos a) (ofPos c) hi e])⟩⟩⟩

/-- A homotopy of braids of a cable is one of the braids of the copies directed against their
component. -/
theorem isHomotopy_negPart {H : ℝ × ℝ → Strand k → ℂ} (h : IsHomotopy b b' H) :
    IsHomotopy (negPart b) (negPart b') fun x a => H x (ofNeg a) :=
  ⟨continuous_pi fun a => (continuous_apply (ofNeg a)).comp h.1, fun ρ hρ a => h.2.1 ρ hρ _,
    fun s hs => ⟨fun a => ⟨((h.2.2 s hs).1 _).1.trans (ofNeg_point a).1, ((h.2.2 s hs).1 _).2⟩,
      fun ρ hρ => ⟨fun a => ((h.2.2 s hs).2 ρ hρ).1 _, fun a c hi e => Strand.point_injective hi
        (by rw [← (ofNeg_point a).1, ← (ofNeg_point c).1,
          ((h.2.2 s hs).2 ρ hρ).2 (ofNeg a) (ofNeg c) hi e])⟩⟩⟩

/-! ### Braids put together from those of the two directions -/

/-- Places of the copies of the two directions as places of all copies. -/
def joinPlaces (P : Strand (k.1, (0 : Fin m → ℕ)) → ℂ) (N : Strand ((0 : Fin m → ℕ), k.2) → ℂ)
    (a : Strand k) : ℂ :=
  a.2.elim (fun j => P ⟨a.1, .inl j⟩) fun j => N ⟨a.1, .inr j⟩

/-- Places of all copies are put together from those of the two directions. -/
theorem joinPlaces_parts (Q : Strand k → ℂ) :
    joinPlaces (fun a => Q (ofPos a)) (fun a => Q (ofNeg a)) = Q := by
  funext ⟨i, j⟩
  rcases j with j | j <;> rfl

/-- Squeezed into the two halves of the disc, places of the copies of the two directions are places
of all copies that never meet. -/
theorem squeeze_joinPlaces_mem {P : Strand (k.1, (0 : Fin m → ℕ)) → ℂ}
    {N : Strand ((0 : Fin m → ℕ), k.2) → ℂ} (hP : P ∈ strandConfigurations _)
    (hN : N ∈ strandConfigurations _) (hw : w ∈ Icc (0 : ℝ) 1)
    (h : w = 1 ∨ IsSplitPlace (joinPlaces P N)) :
    (fun a : Strand k => squeeze a.direction w (joinPlaces P N a)) ∈ strandConfigurations k ∧
      IsSplitPlace fun a : Strand k => squeeze a.direction w (joinPlaces P N a) := by
  have hn : ∀ a : Strand k, ‖joinPlaces P N a‖ < 1 := by
    rintro ⟨i, j | j⟩
    exacts [hP.1 _, hN.1 _]
  have hs : IsSplitPlace fun a : Strand k => squeeze a.direction w (joinPlaces P N a) := fun a =>
    squeeze_re_pos a.direction_eq hw (hn a) (h.imp_right fun h => h a)
  refine ⟨⟨fun a => norm_squeeze_lt a.direction_eq hw (hn a), fun a c hi e => ?_⟩, hs⟩
  have ha := hs a
  have hc := hs c
  dsimp only at e ha hc
  rw [← e] at hc
  obtain ⟨i, x⟩ := a
  obtain ⟨j, y⟩ := c
  obtain rfl : i = j := hi
  rcases x with x | x <;> rcases y with y | y <;>
    simp only [Strand.direction, Sum.elim_inl, Sum.elim_inr] at e ha hc
  · have := hP.2 ⟨i, .inl x⟩ ⟨i, .inl y⟩ rfl (squeeze_injective (Or.inl rfl) hw e)
    simpa using this
  · linarith
  · linarith
  · have := hN.2 ⟨i, .inr x⟩ ⟨i, .inr y⟩ rfl (squeeze_injective (Or.inr rfl) hw e)
    simpa using this

/-- The middle third of the unit interval, run over the whole of it. -/
def midTime (s : ℝ) : ℝ := max 0 (min 1 (3 * s - 1))

/-- The function that is `1` on the middle third of the unit interval and `0` at its ends. -/
def midBump (s : ℝ) : ℝ := max 0 (min 1 (min (3 * s) (3 - 3 * s)))

/-- The time and the weight on the middle third lie between zero and one. -/
theorem mid_mem (s : ℝ) : midTime s ∈ Icc (0 : ℝ) 1 ∧ midBump s ∈ Icc (0 : ℝ) 1 :=
  ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩

/-- The weight is one unless the time stands still at its beginning or its end. -/
theorem mid_cases (s : ℝ) : midBump s = 1 ∨ midTime s = 0 ∨ midTime s = 1 := by
  rcases le_or_gt s (1 / 3) with h | h
  · exact Or.inr (Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith))))
  · rcases le_or_gt (2 / 3) s with h' | h'
    · refine Or.inr (Or.inr ?_)
      rw [midTime, min_eq_left (by linarith), max_eq_right zero_le_one]
    · refine Or.inl ?_
      rw [midBump, min_eq_left (le_min (by linarith) (by linarith)), max_eq_right zero_le_one]

/-- **Split braids with homotopic parts are homotopic through split braids.** -/
theorem exists_isHomotopy_of_parts (hb : IsSplit b) (hb' : IsSplit b')
    {P : ℝ × ℝ → Strand (k.1, (0 : Fin m → ℕ)) → ℂ} (hP : IsHomotopy (posPart b) (posPart b') P)
    {N : ℝ × ℝ → Strand ((0 : Fin m → ℕ), k.2) → ℂ}
    (hN : IsHomotopy (negPart b) (negPart b') N) :
    ∃ H, IsHomotopy b b' H ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, IsSplitPlace (H (s, ρ)) := by
  let Q : ℝ × ℝ → Strand k → ℂ := fun x => joinPlaces (P x) (N x)
  have hQ : Continuous Q := continuous_pi fun a => by
    obtain ⟨i, j | j⟩ := a
    exacts [(continuous_apply (⟨i, .inl j⟩ : Strand (k.1, (0 : Fin m → ℕ)))).comp hP.1,
      (continuous_apply (⟨i, .inr j⟩ : Strand ((0 : Fin m → ℕ), k.2))).comp hN.1]
  have hQ0 : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, Q (0, ρ) = fun a => b.path a ρ := fun ρ hρ => by
    rw [← joinPlaces_parts fun a => b.path a ρ]
    exact congrArg₂ joinPlaces (funext fun a => (hP.2.1 ρ hρ a).1)
      (funext fun a => (hN.2.1 ρ hρ a).1)
  have hQ1 : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, Q (1, ρ) = fun a => b'.path a ρ := fun ρ hρ => by
    rw [← joinPlaces_parts fun a => b'.path a ρ]
    exact congrArg₂ joinPlaces (funext fun a => (hP.2.1 ρ hρ a).2)
      (funext fun a => (hN.2.1 ρ hρ a).2)
  let H : ℝ × ℝ → Strand k → ℂ := fun x a =>
    squeeze a.direction (midBump x.1) (Q (midTime x.1, x.2) a)
  have hmid : Continuous midTime ∧ Continuous midBump := by
    constructor
    · unfold midTime
      fun_prop
    · unfold midBump
      fun_prop
  have hmem : ∀ s : ℝ, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1,
      H (s, ρ) ∈ strandConfigurations k ∧ IsSplitPlace (H (s, ρ)) := fun s ρ hρ => by
    refine squeeze_joinPlaces_mem ((hP.2.2 _ (mid_mem s).1).2 ρ hρ)
      ((hN.2.2 _ (mid_mem s).1).2 ρ hρ) (mid_mem s).2 ((mid_cases s).imp_right fun h => ?_)
    rcases h with h | h <;> rw [h]
    · rw [show joinPlaces (P (0, ρ)) (N (0, ρ)) = _ from hQ0 ρ hρ]
      exact hb ρ hρ
    · rw [show joinPlaces (P (1, ρ)) (N (1, ρ)) = _ from hQ1 ρ hρ]
      exact hb' ρ hρ
  refine ⟨H, ⟨continuous_pi fun a => ?_, fun ρ hρ a => ⟨?_, ?_⟩, fun s hs => ⟨fun a => ?_,
    fun ρ hρ => (hmem s ρ hρ).1⟩⟩, fun s _ ρ hρ => (hmem s ρ hρ).2⟩
  · exact (continuous_squeeze a.direction).comp ((hmid.2.comp continuous_fst).prodMk
      ((continuous_apply a).comp (hQ.comp ((hmid.1.comp continuous_fst).prodMk continuous_snd))))
  · have h0 : midBump 0 = 0 ∧ midTime 0 = 0 := by norm_num [midBump, midTime]
    show squeeze _ (midBump 0) (Q (midTime 0, ρ) a) = _
    rw [h0.1, h0.2, squeeze_zero, hQ0 ρ hρ]
  · have h1 : midBump 1 = 0 ∧ midTime 1 = 1 := by norm_num [midBump, midTime]
    show squeeze _ (midBump 1) (Q (midTime 1, ρ) a) = _
    rw [h1.1, h1.2, squeeze_zero, hQ1 ρ hρ]
  · have key : ∀ ρ : ℝ, ∀ c : Strand k, c.direction = a.direction →
        Q (midTime s, ρ) a = c.point → H (s, ρ) a = c.point := fun ρ c hc e => by
      show squeeze _ _ (Q (midTime s, ρ) a) = _
      rw [e, ← hc, squeeze_point]
    have hends := fun i (j : Fin (k.1 i)) => (hP.2.2 _ (mid_mem s).1).1 ⟨i, .inl j⟩
    have hends' := fun i (j : Fin (k.2 i)) => (hN.2.2 _ (mid_mem s).1).1 ⟨i, .inr j⟩
    refine ⟨key _ a rfl ?_, ?_⟩
    · obtain ⟨i, j | j⟩ := a
      exacts [(hends i j).1, (hends' i j).1]
    · rw [(b.isBraidPath.2.1 a).2]
      refine key _ _ (CablePerm.direction_onStrands _ a) (Eq.trans ?_ (b.isBraidPath.2.1 a).2)
      obtain ⟨i, j | j⟩ := a
      exacts [(hends i j).2, (hends' i j).2]

/-- Braids of the copies of the two directions, squeezed into the two halves of the disc. -/
def join (p : CableBraid (k.1, (0 : Fin m → ℕ))) (n : CableBraid ((0 : Fin m → ℕ), k.2)) :
    CableBraid k where
  perm i := ((p.perm i).1, (n.perm i).2)
  path a ρ := squeeze a.direction 1 (joinPlaces (fun a => p.path a ρ) (fun a => n.path a ρ) a)
  isBraidPath := by
    refine isBraidPath_of_mem (fun a => ?_) (fun a => ?_) fun ρ hρ =>
      (squeeze_joinPlaces_mem (p.isBraidPath.mem_strandConfigurations hρ)
        (n.isBraidPath.mem_strandConfigurations hρ) ⟨zero_le_one, le_rfl⟩ (Or.inl rfl)).1
    · refine (contDiff_squeeze _ 1).comp ?_
      obtain ⟨i, j | j⟩ := a
      exacts [p.isBraidPath.1 _, n.isBraidPath.1 _]
    · obtain ⟨i, j | j⟩ := a
      · exact ⟨(congrArg _ (p.isBraidPath.2.1 ⟨i, .inl j⟩).1).trans
            (squeeze_point (⟨i, .inl j⟩ : Strand k)),
          (congrArg _ (p.isBraidPath.2.1 ⟨i, .inl j⟩).2).trans
            (squeeze_point (⟨i, .inl ((p.perm i).1 j)⟩ : Strand k))⟩
      · exact ⟨(congrArg _ (n.isBraidPath.2.1 ⟨i, .inr j⟩).1).trans
            (squeeze_point (⟨i, .inr j⟩ : Strand k)),
          (congrArg _ (n.isBraidPath.2.1 ⟨i, .inr j⟩).2).trans
            (squeeze_point (⟨i, .inr ((n.perm i).2 j)⟩ : Strand k))⟩

/-- Two braids squeezed into the two halves of the disc form a split braid. -/
theorem isSplit_join (p : CableBraid (k.1, (0 : Fin m → ℕ)))
    (n : CableBraid ((0 : Fin m → ℕ), k.2)) : IsSplit (join p n) := fun _ hρ =>
  (squeeze_joinPlaces_mem (p.isBraidPath.mem_strandConfigurations hρ)
    (n.isBraidPath.mem_strandConfigurations hρ) ⟨zero_le_one, le_rfl⟩ (Or.inl rfl)).2

/-! ### The elements of the braid groups of the two directions -/

/-- The elements of the braid groups of the copies of the two directions that a braid of a cable
gives, for each component. -/
def elements (b : CableBraid k) (i : Fin m) : BraidGroup (k.1 i) × BraidGroup (k.2 i) :=
  (MulEquiv.cast (M := BraidGroup) (Nat.zero_add (k.1 i)) (classValue i (braidClass (posPart b))),
    MulEquiv.cast (M := BraidGroup) (Nat.add_zero (k.2 i)) (classValue i (braidClass (negPart b))))

/-- Two braids of a cable have the same elements exactly when their parts of each direction have the
same braid classes. -/
theorem elements_eq_iff : elements b = elements b' ↔
    (∀ i, classValue i (braidClass (posPart b)) = classValue i (braidClass (posPart b'))) ∧
      ∀ i, classValue i (braidClass (negPart b)) = classValue i (braidClass (negPart b')) := by
  rw [funext_iff, ← forall_and]
  refine forall_congr' fun i => ?_
  rw [elements, elements, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq,
    EmbeddingLike.apply_eq_iff_eq]

/-- Homotopic braids have the same elements. -/
theorem elements_eq_of_isHomotopy {H : ℝ × ℝ → Strand k → ℂ} (h : IsHomotopy b b' H) :
    elements b = elements b' :=
  elements_eq_iff.2 ⟨(classValue_eq_iff _ _).2 ⟨_, isHomotopy_posPart h⟩,
    (classValue_eq_iff _ _).2 ⟨_, isHomotopy_negPart h⟩⟩

/-- Split braids with the same elements are homotopic through split braids. -/
theorem exists_isHomotopy_of_elements_eq (hb : IsSplit b) (hb' : IsSplit b')
    (h : elements b = elements b') :
    ∃ H, IsHomotopy b b' H ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, IsSplitPlace (H (s, ρ)) := by
  obtain ⟨hp, hn⟩ := elements_eq_iff.1 h
  obtain ⟨P, hP⟩ := (classValue_eq_iff _ _).1 hp
  obtain ⟨N, hN⟩ := (classValue_eq_iff _ _).1 hn
  exact exists_isHomotopy_of_parts hb hb' hP hN

/-- A braid that runs through `b` and then through `b'` has the products of their elements. -/
theorem elements_of_runPath {c : CableBraid k} {θ : ℝ → ℝ} (hθ : Continuous θ)
    (h0 : θ (1 / 2) = 1 / 2) (h1 : θ 1 = 3 / 2)
    (hm : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, θ ρ ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (h : ∀ a, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, c.path a ρ = runPath b b' θ a ρ) :
    elements c = elements b * elements b' := by
  funext i
  refine Prod.ext ?_ ?_
  · refine (congrArg _ (classValue_of_runPath (b := posPart b) (b' := posPart b') hθ h0 h1 hm
      (fun a ρ hρ => (h (ofPos a) ρ hρ).trans ?_) i)).trans (map_mul _ _ _)
    obtain ⟨i, j | j⟩ := a
    · rfl
    · exact (show Fin 0 from j).elim0
  · refine (congrArg _ (classValue_of_runPath (b := negPart b) (b' := negPart b') hθ h0 h1 hm
      (fun a ρ hρ => (h (ofNeg a) ρ hρ).trans ?_) i)).trans (map_mul _ _ _)
    obtain ⟨i, j | j⟩ := a
    · exact (show Fin 0 from j).elim0
    · rfl

/-- Squeezing the copies of one direction into their half of the disc does not change their
elements. -/
theorem elements_join (p : CableBraid (k.1, (0 : Fin m → ℕ)))
    (n : CableBraid ((0 : Fin m → ℕ), k.2)) (i : Fin m) :
    elements (join p n) i =
      (MulEquiv.cast (M := BraidGroup) (Nat.zero_add (k.1 i)) (classValue i (braidClass p)),
        MulEquiv.cast (M := BraidGroup) (Nat.add_zero (k.2 i)) (classValue i (braidClass n))) := by
  have key : ∀ {l : (Fin m → ℕ) × (Fin m → ℕ)} (d : ℝ), (d = 1 ∨ d = -1) →
      (∀ a : Strand l, a.direction = d) → ∀ (c c' : CableBraid l),
      (∀ a ρ, c'.path a ρ = squeeze d 1 (c.path a ρ)) → ∀ i,
        classValue i (braidClass c') = classValue i (braidClass c) := by
    intro l d hd hdir c c' h
    have hw : ∀ s ∈ Icc (0 : ℝ) 1, 1 - s ∈ Icc (0 : ℝ) 1 := fun s hs =>
      ⟨sub_nonneg.2 hs.2, sub_le_self 1 hs.1⟩
    refine (classValue_eq_iff c' c).2 ⟨fun x a => squeeze d (1 - x.1) (c.path a x.2),
      continuous_pi fun a => (continuous_squeeze d).comp ((continuous_const.sub
        continuous_fst).prodMk ((c.isBraidPath.1 a).continuous.comp continuous_snd)),
      fun ρ hρ a => ⟨?_, ?_⟩, fun s hs => ⟨fun a => ⟨?_, ?_⟩, fun ρ hρ =>
        ⟨fun a => norm_squeeze_lt hd (hw s hs) (c.isBraidPath.2.2.1 a ρ hρ), fun a e hi he =>
          c.isBraidPath.2.2.2 a e ρ hρ hi (squeeze_injective hd (hw s hs) he)⟩⟩⟩
    · simp only [h, sub_zero]
    · simp only [sub_self, squeeze_zero]
    · show squeeze d (1 - s) (c.path a (1 / 2)) = _
      rw [(c.isBraidPath.2.1 a).1, ← hdir a, squeeze_point]
    · show squeeze d (1 - s) (c.path a 1) = c'.path a 1
      rw [h, (c.isBraidPath.2.1 a).2, ← hdir a, ← CablePerm.direction_onStrands c.perm a,
        squeeze_point, squeeze_point]
  rw [elements, key 1 (Or.inl rfl) (fun a => (ofPos_point a).2.2) p (posPart (join p n)),
    key (-1) (Or.inr rfl) (fun a => (ofNeg_point a).2.2) n (negPart (join p n))]
  · rintro ⟨i, j | j⟩ ρ
    · exact (show Fin 0 from j).elim0
    · rfl
  · rintro ⟨i, j | j⟩ ρ
    · rfl
    · exact (show Fin 0 from j).elim0

/-- Every family of elements of the braid groups of the two directions comes from a split
braid. -/
theorem exists_isSplit_elements_eq (β : ∀ i, BraidGroup (k.1 i) × BraidGroup (k.2 i)) :
    ∃ b : CableBraid k, IsSplit b ∧ elements b = β := by
  obtain ⟨σ, q, hq⟩ := exists_class (k := (k.1, (0 : Fin m → ℕ)))
    (fun i => (MulEquiv.cast (M := BraidGroup) (Nat.zero_add (k.1 i))).symm (β i).1)
    fun _ _ hi => absurd hi (Nat.not_lt_zero _)
  obtain ⟨γ, hγ, rfl⟩ := exists_isBraidPath_mk_eq q
  obtain ⟨τ, r, hr⟩ := exists_class (k := ((0 : Fin m → ℕ), k.2))
    (fun i => (MulEquiv.cast (M := BraidGroup) (Nat.add_zero (k.2 i))).symm (β i).2)
    fun _ _ _ => Fin.is_lt _
  obtain ⟨δ, hδ, rfl⟩ := exists_isBraidPath_mk_eq r
  refine ⟨join ⟨σ, γ, hγ⟩ ⟨τ, δ, hδ⟩, isSplit_join _ _, funext fun i => ?_⟩
  rw [elements_join]
  exact Prod.ext ((congrArg _ (hq i)).trans (MulEquiv.apply_symm_apply _ _))
    ((congrArg _ (hr i)).trans (MulEquiv.apply_symm_apply _ _))

/-! ### Strands of opposite directions that wind around each other -/

/-- In a family of curves of nonzero complex numbers with fixed ends the change of a logarithm
along the first curve is that along the last. -/
theorem log_sub_log_eq {F : ℝ × ℝ → ℂ} (hF : Continuous F)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, F (s, ρ) ≠ 0)
    (he : ∀ s ∈ Icc (0 : ℝ) 1, F (s, 1 / 2) = F (0, 1 / 2) ∧ F (s, 1) = F (0, 1))
    {g g' : ℝ → ℂ} (hg : Continuous g) (hg' : Continuous g')
    (h : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, Complex.exp (g ρ) = F (0, ρ))
    (h' : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, Complex.exp (g' ρ) = F (1, ρ)) :
    g 1 - g (1 / 2) = g' 1 - g' (1 / 2) := by
  let u : ℝ → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one s
  let v : ℝ → ℝ := fun ρ => projIcc (1 / 2 : ℝ) 1 (by norm_num) ρ
  have hu : Continuous u := continuous_subtype_val.comp continuous_projIcc
  have hv : Continuous v := continuous_subtype_val.comp continuous_projIcc
  have hu' : ∀ s, u s ∈ Icc (0 : ℝ) 1 := fun s => (projIcc (0 : ℝ) 1 zero_le_one s).2
  have hv' : ∀ ρ, v ρ ∈ Icc (1 / 2 : ℝ) 1 := fun ρ => (projIcc (1 / 2 : ℝ) 1 _ ρ).2
  have hne : ∀ x : ℝ × ℝ, F (u x.1, v x.2) ≠ 0 := fun x => h0 _ (hu' _) _ (hv' _)
  obtain ⟨f, ⟨-, hf⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨fun x : ℝ × ℝ => F (u x.1, v x.2), hF.comp ((hu.comp continuous_fst).prodMk
      (hv.comp continuous_snd))⟩ (Complex.exp_log (hne (0, 0))) hne
  have hf' : ∀ x : ℝ × ℝ, Complex.exp (f x) = F (u x.1, v x.2) := fun x => congrFun hf x
  have hconst : ∀ {φ : ℝ → ℂ}, Continuous φ → (∀ x y, Complex.exp (φ x) = Complex.exp (φ y)) →
      ∀ x y, φ x = φ y := fun hφ e =>
    Complex.isCoveringMap_exp.const_of_comp hφ fun x y => Subtype.ext (e x y)
  have hu0 : u 0 = 0 := congrArg Subtype.val (projIcc_left (h := zero_le_one))
  have hu1 : u 1 = 1 := congrArg Subtype.val (projIcc_right (h := zero_le_one))
  have hv0 : v (1 / 2) = 1 / 2 := congrArg Subtype.val (projIcc_left (h := by norm_num))
  have hv1 : v 1 = 1 := congrArg Subtype.val (projIcc_right (h := by norm_num))
  have e1 := hconst (φ := fun s => f (s, 1) - f (s, 1 / 2)) (by fun_prop) (fun x y => by
    simp only [Complex.exp_sub, hf', hv0, hv1, (he _ (hu' _)).1, (he _ (hu' _)).2]) 0 1
  have e2 := hconst (φ := fun ρ => f (0, ρ) - g (v ρ)) (by fun_prop) (fun x y => by
    simp only [Complex.exp_sub, hf', hu0, h _ (hv' _)]
    rw [div_self (h0 0 ⟨le_rfl, zero_le_one⟩ _ (hv' _)),
      div_self (h0 0 ⟨le_rfl, zero_le_one⟩ _ (hv' _))]) 1 (1 / 2)
  have e3 := hconst (φ := fun ρ => f (1, ρ) - g' (v ρ)) (by fun_prop) (fun x y => by
    simp only [Complex.exp_sub, hf', hu1, h' _ (hv' _)]
    rw [div_self (h0 1 ⟨zero_le_one, le_rfl⟩ _ (hv' _)),
      div_self (h0 1 ⟨zero_le_one, le_rfl⟩ _ (hv' _))]) 1 (1 / 2)
  simp only [hv0, hv1] at e1 e2 e3
  linear_combination e1 - e2 + e3

/-- The full twist of a cable: all strands turn once around the centre of the disc. -/
def fullTwist (k : (Fin m → ℕ) × (Fin m → ℕ)) : CableBraid k where
  perm := 1
  path a ρ := a.point * Complex.exp ((4 * Real.pi * (ρ - 1 / 2) : ℝ) * Complex.I)
  isBraidPath := by
    refine ⟨fun a => ?_, fun a => ⟨by simp, ?_⟩, fun a ρ _ => ?_, fun a c ρ _ hi e =>
      Strand.point_injective hi (mul_right_cancel₀ (Complex.exp_ne_zero _) e)⟩
    · exact contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul contDiff_const).cexp
    · rw [CablePerm.onStrands_one]
      dsimp only
      rw [show (4 * Real.pi * (1 - 1 / 2) : ℝ) = 2 * Real.pi by ring]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact norm_point_lt_one a

/-- **The full twist is not split**: when a component has copies of both directions, no family of
braids joins the full twist to a split braid. -/
theorem not_isHomotopy_fullTwist {a c : Strand k} (hi : a.1 = c.1) (ha : a.direction = 1)
    (hc : c.direction = -1) (hb' : IsSplit b') (H : ℝ × ℝ → Strand k → ℂ) :
    ¬ IsHomotopy (fullTwist k) b' H := by
  intro h
  obtain ⟨p, hp, ep⟩ := exists_point_eq a
  obtain ⟨q, hq, eq⟩ := exists_point_eq c
  have hpq : a.point - c.point = ((p + q : ℝ) : ℂ) := by
    rw [ep, eq, ha, hc]
    push_cast
    ring
  have hne : a ≠ c := fun e => by
    rw [e, hc] at ha
    norm_num at ha
  have hv : Continuous fun ρ => ((projIcc (1 / 2 : ℝ) 1 (by norm_num) ρ : Icc (1 / 2 : ℝ) 1) : ℝ) :=
    continuous_subtype_val.comp continuous_projIcc
  have hends : ∀ s ∈ Icc (0 : ℝ) 1, H (s, 1 / 2) a - H (s, 1 / 2) c = ((p + q : ℝ) : ℂ) ∧
      H (s, 1) a - H (s, 1) c = ((p + q : ℝ) : ℂ) := fun s hs => by
    obtain ⟨h1, -⟩ := h.2.2 s hs
    rw [(h1 a).1, (h1 c).1, (h1 a).2, (h1 c).2, ((fullTwist k).isBraidPath.2.1 a).2,
      ((fullTwist k).isBraidPath.2.1 c).2]
    exact ⟨hpq, (congrArg₂ (fun x y : Strand k => x.point - y.point) (CablePerm.onStrands_one a)
      (CablePerm.onStrands_one c)).trans hpq⟩
  have hH : Continuous fun x => H x a - H x c :=
    ((continuous_apply a).comp h.1).sub ((continuous_apply c).comp h.1)
  have hpos : ∀ ρ ∈ Icc (1 / 2 : ℝ) 1, 0 < (H (1, ρ) a - H (1, ρ) c).re := fun ρ hρ => by
    rw [(h.2.1 ρ hρ a).2, (h.2.1 ρ hρ c).2, Complex.sub_re]
    have h1 := hb' ρ hρ a
    have h2 := hb' ρ hρ c
    dsimp only at h1 h2
    rw [ha] at h1
    rw [hc] at h2
    linarith
  have key := log_sub_log_eq hH
    (fun s hs ρ hρ e => hne (((h.2.2 s hs).2 ρ hρ).2 a c hi (sub_eq_zero.1 e)))
    (fun s hs => ⟨(hends s hs).1.trans (hends 0 ⟨le_rfl, zero_le_one⟩).1.symm,
      (hends s hs).2.trans (hends 0 ⟨le_rfl, zero_le_one⟩).2.symm⟩)
    (g := fun ρ => Real.log (p + q) + (4 * Real.pi * (ρ - 1 / 2) : ℝ) * Complex.I)
    (g' := fun ρ => Complex.log (H (1, (projIcc (1 / 2 : ℝ) 1 (by norm_num) ρ : Icc _ _)) a -
      H (1, (projIcc (1 / 2 : ℝ) 1 (by norm_num) ρ : Icc _ _)) c))
    (by fun_prop) ((hH.comp (continuous_const.prodMk hv)).clog fun ρ =>
      Or.inl (hpos _ (Subtype.prop _)))
    (fun ρ hρ => ?_) fun ρ hρ => ?_
  · have e1 : (projIcc (1 / 2 : ℝ) 1 (by norm_num) 1 : Icc (1 / 2 : ℝ) 1) = (1 : ℝ) :=
      congrArg Subtype.val (projIcc_right (h := by norm_num))
    have e2 : (projIcc (1 / 2 : ℝ) 1 (by norm_num) (1 / 2) : Icc (1 / 2 : ℝ) 1) = (1 / 2 : ℝ) :=
      congrArg Subtype.val (projIcc_left (h := by norm_num))
    simp only [e1, e2, (hends 1 ⟨zero_le_one, le_rfl⟩).1, (hends 1 ⟨zero_le_one, le_rfl⟩).2] at key
    have := congrArg Complex.im key
    norm_num at this
  · rw [(h.2.1 ρ hρ a).1, (h.2.1 ρ hρ c).1]
    show _ = a.point * _ - c.point * _
    rw [← sub_mul, hpq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log (by linarith)]
  · rw [projIcc_of_mem _ hρ, Complex.exp_log fun e => by simpa [e] using hpos ρ hρ]

end FurtherNotions.SplitCableBraid

end
