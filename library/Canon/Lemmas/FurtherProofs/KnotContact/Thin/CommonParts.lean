/-
The part of space where thin knots along two words in blocks agree.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.BlockStrands
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.FasterCopies
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Sums
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatBoundary

/-!
# Common parts of thin knots

If two words in blocks have the same letter in a step, then the thin knots along them agree near
this step, with the numbers of the strands and so with the names of the chords.  Parts of the
differentials whose discs lie there are equal.

## Main definitions

* `KnotContact.Thin.KnotFamily.commonPart M q δ b ε β β'`: the part of space where the knots agree.
* `KnotContact.Thin.KnotFamily.IsCommon T δ b ε β β' y`: the chord `y` has its ends there.

## Main results

* `KnotContact.Thin.runsOver_of_eventually`, `KnotContact.Thin.agreesOver_of_eventually`: knots
  along the same strands agree.
* `KnotContact.Thin.KnotFamily.part_eq_of_isLocal`: parts of the differentials agree.
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact.Thin

open NgDGA

variable {n m q : ℕ}

/-- Two chords with the same ends are equal. -/
theorem chord_ext {K : SpaceKnot} {c c' : ReebChord K} (hs : c.start.1 = c'.start.1)
    (ht : c.finish.1 = c'.finish.1) : c = c' := by
  have key : c.length • c.start.2 = c'.length • c'.start.2 := by
    simpa [ReebChord.finish, reebFlow, hs] using ht
  obtain ⟨-, -, hn, -⟩ := c.start_mem
  obtain ⟨-, -, hn', -⟩ := c'.start_mem
  have hl : c.length = c'.length := by
    simpa [norm_smul, hn, hn', abs_of_pos c.length_pos, abs_of_pos c'.length_pos] using
      congrArg norm key
  rw [hl] at key
  exact ReebChord.ext (Prod.ext hs (smul_right_injective Space c'.length_pos.ne' key)) hl

/-- At each of its points a thin knot follows a strand. -/
theorem IsKnot.isAt_of_eq {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot}
    (h : IsConfLoop ρ r z) (hε : 0 < ε) (hK : IsKnot r z ε K) {s θ : ℝ} {i : Fin n}
    (e : K 0 s = point r z ε i θ) : IsAt r z ε K s i θ := by
  obtain ⟨j, t, ht, hj⟩ := hK.exists_isAt h s (θ - Real.pi)
  obtain ⟨⟨h1, h2⟩, k, hk⟩ := eq_of_point_eq h hε (e.symm.trans hj.apply)
  obtain rfl : k = 0 := by
    have h3 : (-1 : ℝ) < k := by nlinarith [ht.2, Real.pi_pos]
    have h4 : (k : ℝ) < 1 := by nlinarith [ht.1, Real.pi_pos]
    have h5 : -1 < k := by exact_mod_cast h3
    have h6 : k < 1 := by exact_mod_cast h4
    omega
  obtain rfl : θ = t := by simpa [sub_eq_zero] using hk
  exact h.inj _ _ _ h1 h2 ▸ hj

/-- Knots that follow the same strands near a set agree there, up to their speeds. -/
theorem runsOver_of_eventually {n' : ℕ} {ρ : Equiv.Perm (Fin n)} {ρ' : Equiv.Perm (Fin n')}
    {r z : Fin n → ℝ → ℝ} {r' z' : Fin n' → ℝ → ℝ} {ε : ℝ} (h : IsConfLoop ρ r z)
    (h' : IsConfLoop ρ' r' z') (hρ' : ∀ i j, ρ'.SameCycle i j) (hε : 0 < ε) {K K' : SpaceKnot}
    (hK : IsKnot r z ε K) (hK' : IsKnot r' z' ε K') {a : ℝˣ} (ha : a * (n' : ℝ) = n) {U : Set Space}
    (hU : ∀ x ∈ U, ∃ i i' θ, point r z ε i θ = x ∧
      ∀ᶠ b in 𝓝 θ, point r z ε i b = point r' z' ε i' b) : RunsOver a U K K' := by
  intro s hs
  obtain ⟨i, i', θ, hx, hθ⟩ := hU _ hs
  have hj := hK.isAt_of_eq h hε hx.symm
  obtain ⟨s', hs'⟩ := hK'.exists_parameter h' hρ' i' θ
  refine ⟨s', ?_⟩
  have h3 : Tendsto (fun b : ℝ => θ + n * b) (𝓝 0) (𝓝 θ) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h3.eventually hθ] with b hb
  rw [hs', hj]
  dsimp only
  rw [show (n' : ℝ) * (s' + a * b) + (θ - n' * s') = θ + n * b by rw [← ha]; ring,
    show (n : ℝ) * (s + b) + (θ - n * s) = θ + n * b by ring, hb]

/-- Knots that follow the same strands near a set agree there. -/
theorem agreesOver_of_eventually {ρ ρ' : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ} {ε : ℝ}
    (h : IsConfLoop ρ r z) (h' : IsConfLoop ρ' r' z') (hρ' : ∀ i j, ρ'.SameCycle i j) (hε : 0 < ε)
    {K K' : SpaceKnot} (hK : IsKnot r z ε K) (hK' : IsKnot r' z' ε K') {U : Set Space}
    (hU : ∀ x ∈ U, ∃ i i' θ, point r z ε i θ = x ∧
      ∀ᶠ a in 𝓝 θ, point r z ε i a = point r' z' ε i' a) : AgreesOver U K K' := by
  simpa [RunsOver, AgreesOver] using runsOver_of_eventually h h' hρ' hε hK hK' (a := 1) (by simp) hU

namespace KnotFamily

variable {M : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n}

/-- The place of the strand with the number `i` in the step `s`, at the distance `g` from its wide
slice. -/
def place (δ b ε : ℝ) (β : Blocks n) (s : ZMod (2 * (M * q))) (g : ℝ) (i : Fin n) :
    Space :=
  point (ripple (M * q) b (b ^ 2) (β.radius δ)) (ripple (M * q) b 0 (β.height δ)) ε
    (β.strandAt q s i) (wideAngle s + g)

/-- Near a step with the same letter the places are the same. -/
private theorem place_eq (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hβ : β.IsClosed M)
    (hβ' : β'.IsClosed M) (hq : 24 ≤ q) {s : ZMod (2 * (M * q))} (hs : β.letter q s = β'.letter q s)
    {g : ℝ} (hg : |g| ≤ 3 * Real.pi / (M * q : ℕ)) (i : Fin n) :
    place δ b ε β s g i = place δ b ε β' s g i := by
  have h1 := Blocks.turn_strandAt_congr hδ hM hβ.length_eq hβ'.length_eq (l := 3) hq hs
    (θ := wideAngle s + g) (by simpa using hg) i
  simp only [place, point, ripple, Blocks.radius, Blocks.height, h1]

/-- The places in the steps with the same letters. -/
def commonPart (M q : ℕ) (δ b ε : ℝ) (β β' : Blocks n) : Set Space :=
  {x | ∃ s : ZMod (2 * (M * q)), β.letter q s = β'.letter q s ∧
    ∃ (g : ℝ) (i : Fin n), |g| ≤ 2 * Real.pi / (M * q : ℕ) ∧ place δ b ε β s g i = x}

section

variable (hT : T.IsThin δ b ε) (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hq : 24 ≤ q)
  (hε : 0 < ε) (hβ : β.IsClosed M) (hβ' : β'.IsClosed M)
include hδ hM hq hβ hβ'

private theorem commonPart_comm : commonPart M q δ b ε β' β = commonPart M q δ b ε β β' := by
  have hm : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hM (by omega))
  have key {g : ℝ} (hg : |g| ≤ 2 * Real.pi / (M * q : ℕ)) : |g| ≤ 3 * Real.pi / (M * q : ℕ) :=
    hg.trans (by gcongr; norm_num)
  ext x
  constructor
  · rintro ⟨s, hs, g, i, hg, rfl⟩
    exact ⟨s, hs.symm, g, i, hg, place_eq hδ hM hβ hβ' hq hs.symm (key hg) i⟩
  · rintro ⟨s, hs, g, i, hg, rfl⟩
    exact ⟨s, hs.symm, g, i, hg, place_eq hδ hM hβ' hβ hq hs.symm (key hg) i⟩

include hT hε

/-- The two knots agree there. -/
private theorem agreesOver : AgreesOver (commonPart M q δ b ε β β') (T.knot β) (T.knot β') := by
  have hm : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hM (by omega))
  refine agreesOver_of_eventually (hT.isSliced β hβ).toIsConfLoop (hT.isSliced β' hβ').toIsConfLoop
    (hβ'.length_eq ▸ hβ'.sameCycle) hε ⟨_, hT.knot_eq β hβ⟩ ⟨_, hT.knot_eq β' hβ'⟩ ?_
  rintro _ ⟨s, hs, g, i, hg, rfl⟩
  refine ⟨β.strandAt q s i, β'.strandAt q s i, wideAngle s + g, rfl, ?_⟩
  have h1 : Tendsto (fun a : ℝ => |a - wideAngle s|) (𝓝 (wideAngle s + g)) (𝓝 |g|) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  filter_upwards [h1.eventually_lt_const (hg.trans_lt (by gcongr; norm_num :
    2 * Real.pi / (M * q : ℕ) < 3 * Real.pi / (M * q : ℕ)))] with a ha
  simpa [place] using place_eq (b := b) (ε := ε) hδ hM hβ hβ' hq hs ha.le i

end

end KnotFamily

/-- A narrow slice lies before the wide one. -/
private theorem narrowAngle_eq (s : ZMod (2 * m)) :
    narrowAngle s = wideAngle s + -(Real.pi / (2 * m)) := by
  rw [narrowAngle, wideAngle]
  ring

private theorem opposite_add_one (s : ZMod (2 * m)) : opposite (s + 1) = opposite s + 1 := by
  rw [opposite, opposite, add_right_comm]

/-- The distances of the slices of a step. -/
private theorem abs_slice_le (hm : 0 < m) : |(0 : ℝ)| ≤ 2 * Real.pi / m ∧
    |Real.pi / (2 * m)| ≤ 2 * Real.pi / m ∧ |-(Real.pi / (2 * m))| ≤ 2 * Real.pi / m := by
  have h1 : |Real.pi / (2 * m)| ≤ 2 * Real.pi / m := by
    rw [abs_of_nonneg (by positivity)]
    gcongr <;> linarith [Real.pi_pos]
  exact ⟨by rw [abs_zero]; positivity, h1, by rwa [abs_neg]⟩

private theorem renumber_congr {β β' : Blocks n} {s : ZMod (2 * m)}
    (hs : β.letter q s = β'.letter q s) : β.renumber q s = β'.renumber q s := by
  rw [Blocks.renumber, Blocks.renumber, hs]

namespace KnotFamily

variable {M : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n}

/-- The chord `y` begins at the place `i` of the step `s` and ends at the place `i'` of the step
`s'`, both at the distance `g` from the wide slices. -/
def Joins (T : KnotFamily n M q) (δ b ε : ℝ) (β : Blocks n) (y : SlicedChord n (M * q))
    (g : ℝ) (s : ZMod (2 * (M * q))) (i : Fin n) (s' : ZMod (2 * (M * q))) (i' : Fin n) : Prop :=
  (T.name β y).start.1 = place δ b ε β s g i ∧ (T.name β y).finish.1 = place δ b ε β s' g i'

section

variable (hT : T.IsThin δ b ε) (hβ : β.IsClosed M) (s : ZMod (2 * (M * q)))
include hT hβ

theorem joins_a (p : OffDiag (Fin n)) :
    T.Joins δ b ε β (.a s p) (-(Real.pi / (2 * (M * q : ℕ)))) s p.1.2 s p.1.1 := by
  rw [Joins, (hT.isNaming β hβ).start, (hT.isNaming β hβ).finish, place, place, ← narrowAngle_eq]
  exact ⟨rfl, rfl⟩

theorem joins_b (p : OffDiag (Fin n)) : T.Joins δ b ε β (.b s p) 0 s p.1.2 s p.1.1 := by
  rw [Joins, (hT.isNaming β hβ).start, (hT.isNaming β hβ).finish, place, place, add_zero]
  exact ⟨rfl, rfl⟩

theorem joins_c (i j : Fin n) :
    T.Joins δ b ε β (.c s i j) (-(Real.pi / (2 * (M * q : ℕ)))) s j (opposite s) i := by
  rw [Joins, (hT.isNaming β hβ).start, (hT.isNaming β hβ).finish, place, place, ← narrowAngle_eq,
    ← narrowAngle_eq]
  exact ⟨rfl, rfl⟩

theorem joins_e (i j : Fin n) : T.Joins δ b ε β (.e s i j) 0 s j (opposite s) i := by
  rw [Joins, (hT.isNaming β hβ).start, (hT.isNaming β hβ).finish, place, place, add_zero, add_zero]
  exact ⟨rfl, rfl⟩

variable (hm : 0 < M * q)
include hm

/-- The places near a step in the numbers of the next one. -/
theorem place_next (g : ℝ) (i : Fin n) :
    place δ b ε β (s + 1) (g - Real.pi / (M * q : ℕ)) (β.renumber q s i) =
      place δ b ε β s g i := by
  obtain rfl := hβ.length_eq
  have h := (hT.isSliced β hβ).toIsConfLoop
  obtain ⟨k, hk⟩ := hβ.sameCycle ⟨0, hT.pos⟩ (β.strandAt q s i)
  have h1 : β.HasNumber q ⟨0, hT.pos⟩ (wideAngle s + g + k * (2 * Real.pi)) s g i := ⟨k, rfl, hk⟩
  have h2 := ((Blocks.HasNumber.next rfl hm).2 h1).point_eq h ε
  rw [h1.point_eq h ε] at h2
  exact h2.symm

/-- The narrow slice after a step. -/
private theorem place_narrow (i : Fin n) :
    place δ b ε β (s + 1) (-(Real.pi / (2 * (M * q : ℕ)))) (β.renumber q s i) =
      place δ b ε β s (Real.pi / (2 * (M * q : ℕ))) i := by
  rw [← place_next hT hβ s hm]
  congr 1
  ring

theorem joins_next_a (p : OffDiag (Fin n)) :
    T.Joins δ b ε β (.a (s + 1) (pairMap (β.renumber q s) p)) (Real.pi / (2 * (M * q : ℕ)))
      s p.1.2 s p.1.1 := by
  have h := joins_a hT hβ (s + 1) (pairMap (β.renumber q s) p)
  exact ⟨h.1.trans (place_narrow hT hβ s hm _), h.2.trans (place_narrow hT hβ s hm _)⟩

theorem joins_next_c (i j : Fin n) :
    T.Joins δ b ε β (.c (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j))
      (Real.pi / (2 * (M * q : ℕ))) s j (opposite s) i := by
  have h := joins_c hT hβ (s + 1) (β.renumber q (opposite s) i) (β.renumber q s j)
  rw [opposite_add_one] at h
  exact ⟨h.1.trans (place_narrow hT hβ s hm _), h.2.trans (place_narrow hT hβ _ hm _)⟩

end

/-- The chord `y` joins the same two places in both knots, in steps with the same letters. -/
def IsCommon (T : KnotFamily n M q) (δ b ε : ℝ) (β β' : Blocks n)
    (y : SlicedChord n (M * q)) : Prop :=
  ∃ g s i s' i', |g| ≤ 2 * Real.pi / (M * q : ℕ) ∧ β.letter q s = β'.letter q s ∧
    β.letter q s' = β'.letter q s' ∧ T.Joins δ b ε β y g s i s' i' ∧ T.Joins δ b ε β' y g s i s' i'

section

variable (hT : T.IsThin δ b ε) (hβ : β.IsClosed M) (hβ' : β'.IsClosed M) (hm : 0 < M * q)
  {s : ZMod (2 * (M * q))} (hs : β.letter q s = β'.letter q s)
include hT hβ hβ' hm hs

/-- The short chords of a step with the same letter. -/
theorem isCommon_of_mem_beside {p : OffDiag (Fin n)} {y : SlicedChord n (M * q)}
    (hy : y ∈ β.beside q s p) : T.IsCommon δ b ε β β' y := by
  obtain ⟨h0, h1, h2⟩ := abs_slice_le hm
  rcases hy with rfl | rfl | rfl
  · exact ⟨_, s, _, s, _, h2, hs, hs, joins_a hT hβ s p, joins_a hT hβ' s p⟩
  · exact ⟨_, s, _, s, _, h0, hs, hs, joins_b hT hβ s p, joins_b hT hβ' s p⟩
  · exact ⟨_, s, _, s, _, h1, hs, hs, joins_next_a hT hβ s hm p,
      renumber_congr hs ▸ joins_next_a hT hβ' s hm p⟩

/-- The long chords of a step with the same letters at both ends. -/
theorem isCommon_of_mem_besideLong
    (hs' : β.letter q (opposite s) = β'.letter q (opposite s)) {i j : Fin n}
    {y : SlicedChord n (M * q)} (hy : y ∈ β.besideLong q s i j) : T.IsCommon δ b ε β β' y := by
  obtain ⟨h0, h1, h2⟩ := abs_slice_le hm
  rcases hy with rfl | rfl | rfl
  · exact ⟨_, s, _, _, _, h2, hs, hs', joins_c hT hβ s i j, joins_c hT hβ' s i j⟩
  · exact ⟨_, s, _, _, _, h0, hs, hs', joins_e hT hβ s i j, joins_e hT hβ' s i j⟩
  · exact ⟨_, s, _, _, _, h1, hs, hs', joins_next_c hT hβ s hm i j,
      renumber_congr hs ▸ renumber_congr hs' ▸ joins_next_c hT hβ' s hm i j⟩

end

section

variable (hT : T.IsThin δ b ε) (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M) (hq : 24 ≤ q)
  (hε : 0 < ε) (hβ : β.IsClosed M) (hβ' : β'.IsClosed M)
include hδ hM hq hβ hβ'

omit hδ hM hq hβ hβ' in
/-- The common chords have their ends there. -/
private theorem IsCommon.isOver {y : SlicedChord n (M * q)} (h : T.IsCommon δ b ε β β' y) :
    (T.name β y).IsOver (commonPart M q δ b ε β β') := by
  obtain ⟨g, s, i, s', i', hg, hs, hs', h, -⟩ := h
  exact ⟨⟨s, hs, g, i, hg, h.1.symm⟩, ⟨s', hs', g, i', hg, h.2.symm⟩⟩

/-- The common chords have the same names. -/
private theorem IsCommon.carry_eq {y : SlicedChord n (M * q)} (h : T.IsCommon δ b ε β β' y)
    (hA : AgreesOver (commonPart M q δ b ε β β') (T.knot β) (T.knot β')) :
    (T.name β y).carry hA h.isOver = T.name β' y := by
  have hm : (0 : ℝ) < (M * q : ℕ) := Nat.cast_pos.2 (Nat.mul_pos hM (by omega))
  obtain ⟨g, s, i, s', i', hg, hs, hs', h1, h2⟩ := id h
  replace hg := hg.trans (by gcongr; norm_num :
    2 * Real.pi / (M * q : ℕ) ≤ 3 * Real.pi / (M * q : ℕ))
  exact chord_ext (h1.1.trans ((place_eq hδ hM hβ hβ' hq hs hg i).trans h2.1.symm))
    (h1.2.trans ((place_eq hδ hM hβ hβ' hq hs' hg i').trans h2.2.symm))

end

end KnotFamily

/-- The value of a word in the names of the chords. -/
private theorem lift_rename {K : SpaceKnot} {N : SlicedChord n m → ReebChord K}
    (hN : Function.Bijective N) (a : FreeAlgebra Coefficient (SlicedChord n m)) :
    FreeAlgebra.lift Coefficient
      (fun c => FreeAlgebra.ι Coefficient ((Equiv.ofBijective N hN).symm c))
      (NgDGA.rename Coefficient N a) = a := by
  have h : (FreeAlgebra.lift Coefficient fun c =>
      FreeAlgebra.ι Coefficient ((Equiv.ofBijective N hN).symm c)).comp
        (NgDGA.rename Coefficient N) = AlgHom.id _ _ :=
    FreeAlgebra.hom_ext (funext fun y => by
      have h1 : (Equiv.ofBijective N hN).symm (N y) = y := Equiv.ofBijective_symm_apply_apply N hN y
      simp [NgDGA.rename, h1])
  exact AlgHom.congr_fun h a

namespace KnotFamily

variable {M : ℕ} {T : KnotFamily n M q} {δ b ε : ℝ} {β β' : Blocks n}
  {J : Phase → Phase →L[ℝ] Phase} {cap : ∀ β, ReebChord (T.knot β) → EndOperator}

/-- The disc counts for the chord `x`, with the turn `α` round the axis. -/
def Counts (T : KnotFamily n M q) (β : Blocks n) (x : SlicedChord n (M * q)) (α : ℝ)
    (D : ConeDisc (T.knot β) J) : Prop :=
  (D.positive = T.name β x ∧ D.IsRigid) ∧ D.RotatesBy α

/-- The disc lies over the common part of two knots, with its chords. -/
def IsLocal (T : KnotFamily n M q) (δ b ε : ℝ) (β β' : Blocks n)
    (D : ConeDisc (T.knot β) J) : Prop :=
  D.IsOver (commonPart M q δ b ε β β') ∧ ∀ i y, D.negative i = T.name β y → T.IsCommon δ b ε β β' y

/-- **Parts of the differentials of two knots agree**, if their discs lie over the common part. -/
theorem part_eq_of_isLocal (hT : T.IsThin δ b ε) (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (hM : 0 < M)
    (hq : 24 ≤ q) (hε : 0 < ε) (hβ : β.IsClosed M) (hβ' : β'.IsClosed M) (hcap : T.IsCapping cap J)
    {x : SlicedChord n (M * q)} (hx : T.IsCommon δ b ε β β' x) {α : ℝ}
    (hD : ∀ D : ConeDisc (T.knot β) J, T.Counts β x α D → T.IsLocal δ b ε β β' D)
    (hD' : ∀ D : ConeDisc (T.knot β') J, T.Counts β' x α D → T.IsLocal δ b ε β' β D)
    (hw : ∀ (D : ConeDisc (T.knot β) J) (D' : ConeDisc (T.knot β') J),
      T.Counts β x α D → T.Counts β' x α D' →
      (∀ g a, D'.HasArgChange g a ↔ D.HasArgChange g a) → ∀ m,
      D.HasFramedWeight (T.coordinates β).isSeifertNormal (T.path β) m →
      D'.HasFramedWeight (T.coordinates β').isSeifertNormal (T.path β') m)
    {a a' : FreeAlgebra Coefficient (SlicedChord n (M * q))}
    (ha : T.IsPart cap J β (fun D => D.RotatesBy α) x a)
    (ha' : T.IsPart cap J β' (fun D => D.RotatesBy α) x a') : a = a' := by
  obtain ⟨C, hC, ha⟩ := ha
  obtain ⟨C', hC', ha'⟩ := ha'
  have hN := (hT.isNaming β hβ).bijective
  have hN' := (hT.isNaming β' hβ').bijective
  have hA := agreesOver hT hδ hM hq hε hβ hβ'
  have hA' := agreesOver hT hδ hM hq hε hβ' hβ
  rw [commonPart_comm hδ hM hq hβ hβ'] at hA'
  have hcount (D : ConeDisc (T.knot β) J) (hO : D.IsOver (commonPart M q δ b ε β β')) :
      T.Counts β' x α (D.carry hA hO) ↔ T.Counts β x α D := by
    have h1 : D.positive.carry hA hO.positive = T.name β' x ↔ D.positive = T.name β x := by
      rw [← hx.carry_eq hδ hM hq hβ hβ' hA, ReebChord.carry_inj]
    simp only [Counts, D.isRigid_carry hA hO]
    exact and_congr (and_congr h1 Iff.rfl) Iff.rfl
  have key := IsSumOverClasses.lift_carry_eq hA hA' (cap := C) (cap' := C')
    (fun c hc => by rw [hC', hC, hcap.carry β β' hβ hβ' _ hA c hc])
    (counted := T.Counts β x α) (counted' := T.Counts β' x α)
    (fun D h => (hD D h).1)
    (fun D h => commonPart_comm (b := b) (ε := ε) hδ hM hq hβ hβ' ▸ (hD' D h).1) hcount
    (fun D hO h m hm => hw D _ h ((hcount D hO).2 h) (fun _ _ => D.hasArgChange_carry hA hO) m hm)
    (f := fun c => FreeAlgebra.ι Coefficient ((Equiv.ofBijective _ hN).symm c))
    (f' := fun c => FreeAlgebra.ι Coefficient ((Equiv.ofBijective _ hN').symm c))
    (fun D hO h i => by
      obtain ⟨y, hy⟩ := hN.surjective (D.negative i)
      have h1 := (hD D h).2 i y hy.symm
      have h2 : (D.negative i).carry hA (hO.negative i) = T.name β' y := by
        rw [← h1.carry_eq hδ hM hq hβ hβ' hA, ReebChord.carry_inj, hy]
      rw [h2, ← hy]
      exact congrArg _ ((Equiv.ofBijective_symm_apply_apply _ hN' y).trans
        (Equiv.ofBijective_symm_apply_apply _ hN y).symm)) ha ha'
  rwa [lift_rename, lift_rename] at key

end KnotFamily

end KnotContact.Thin

end
