/-
The chords of the round circle and frames along their capping paths, for tests and refutations of
weights of discs.
-/
import Canon.Knot.Standard
import Canon.KnotContact.CylindricalStructure
import Canon.Lemmas.KnotContact.UnknotCapping
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Separation.Lemmas

/-!
# Turned capping frames of the round circle

Every chord of the round circle is a diameter.  The frames over the capping path of the diameter
at parameter zero, turned about the axis of the circle, serve for all of them.
-/

noncomputable section

namespace KnotContact.UnknotTurn

open scoped RealInnerProductSpace
open Real

/-- The rotation by `a` about the axis of the circle. -/
def turn (a : ℝ) (v : Space) : Space :=
  !₂[cos a * v 0 - sin a * v 1, sin a * v 0 + cos a * v 1, v 2]

/-- A rotation keeps the product of vectors and that of scalars. -/
theorem inner_turn (a : ℝ) (v w : Space) : ⟪turn a v, turn a w⟫ = ⟪v, w⟫ := by
  simp [turn, PiLp.inner_apply, Fin.sum_univ_three]
  linear_combination (v 0 * w 0 + v 1 * w 1) * sin_sq_add_cos_sq a

/-- A rotation keeps lengths. -/
theorem norm_turn (a : ℝ) (v : Space) : ‖turn a v‖ = ‖v‖ := by
  simp only [norm_eq_sqrt_real_inner, inner_turn]

/-- A rotation carries cross products to cross products. -/
theorem cross_turn (a : ℝ) (v w : Space) : cross (turn a v) (turn a w) = turn a (cross v w) := by
  ext i
  fin_cases i <;> simp [turn, cross, crossProduct] <;> [ring; ring;
    linear_combination (v 0 * w 1 - v 1 * w 0) * sin_sq_add_cos_sq a]

/-- A rotation is linear. -/
theorem turn_smul_add (a x y : ℝ) (v w : Space) :
    turn a (x • v + y • w) = x • turn a v + y • turn a w := by
  ext i
  fin_cases i <;> simp [turn] <;> ring

/-- A rotation is continuous. -/
theorem continuous_turn (a : ℝ) : Continuous (turn a) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The frames over the capping path of the diameter at `a`. -/
def frame (a : ℝ) (x : ℝ × ℝ) : Space × Space :=
  (turn a (UnknotCapping.frame x).1, turn a (UnknotCapping.frame x).2)

theorem continuousOn_frame (a : ℝ) :
    ContinuousOn (frame a) (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
  (((continuous_turn a).comp continuous_fst).prodMk
    ((continuous_turn a).comp continuous_snd)).comp_continuousOn UnknotCapping.continuousOn_frame

theorem orthonormal_frame (a : ℝ) {x : ℝ × ℝ}
    (h : x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :
    ‖(frame a x).1‖ = 1 ∧ ‖(frame a x).2‖ = 1 ∧ ⟪(frame a x).1, (frame a x).2⟫ = 0 := by
  simp only [frame, norm_turn, inner_turn]
  exact UnknotCapping.orthonormal_frame h

theorem frame_edges (a r : ℝ) : frame a (0, r) = frame a (0, 0) ∧
    frame a (1, r) = frame a (0, 0) ∧ frame a (r, 1) = frame a (0, 0) := by
  obtain ⟨h1, h2, h3⟩ := UnknotCapping.frame_edges r
  simp [frame, h1, h2, h3]

/-- Along the bottom edge: the first vector, and the angle `s` of the tangent with the second. -/
theorem frame_bottom (a t : ℝ) :
    (frame a (t, 0)).1 = !₂[-(cos ((1 - t) * π) * cos (a + (1 - t) * π)),
        -(cos ((1 - t) * π) * sin (a + (1 - t) * π)), sin ((1 - t) * π)] ∧
      (!₂[-sin (a + (1 - t) * π), cos (a + (1 - t) * π), 0] : Space) =
        cos ((1 - t) * π) • (frame a (t, 0)).2 +
          sin ((1 - t) * π) • cross (frame a (t, 0)).1 (frame a (t, 0)).2 := by
  simp only [frame, UnknotCapping.frame, UnknotCapping.first_bottom, UnknotCapping.second_bottom]
  generalize (1 - t) * π = s
  have es := sin_sq_add_cos_sq s
  have e : (!₂[-sin s, cos s, 0] : Space) =
      cos s • (!₂[-(cos s * sin s) + sin s * sin s * cos s,
        cos s * cos s + sin s * sin s * sin s, sin s * cos s] : Space) +
      sin s • cross (!₂[-(cos s * cos s), -(cos s * sin s), sin s] : Space)
        (!₂[-(cos s * sin s) + sin s * sin s * cos s,
          cos s * cos s + sin s * sin s * sin s, sin s * cos s] : Space) := by
    ext i
    fin_cases i <;> simp [cross, crossProduct]
    · linear_combination (sin s + sin s ^ 3) * es
    · linear_combination (-cos s - cos s * sin s ^ 2) * es
    · linear_combination (cos s ^ 2 * sin s) * es
  constructor
  · ext i
    fin_cases i <;> simp [turn, cos_add, sin_add] <;> ring
  · rw [cross_turn, ← turn_smul_add, ← e]
    ext i
    fin_cases i <;> simp [turn, cos_add, sin_add] <;> ring

/-- Every chord of the round circle runs along a diameter. -/
theorem exists_diameter (c : ReebChord Knot.unknot) : ∃ a,
    c.start = (!₂[cos a, sin a, 0], !₂[-cos a, -sin a, 0]) ∧ c.length = 2 := by
  obtain ⟨s, hs, hn, hp⟩ := c.start_mem
  obtain ⟨s', hs', -, -⟩ := c.finish_mem
  have hd : deriv (Knot.unknot 0) s = !₂[-sin s, cos s, 0] :=
    (Knot.hasDerivAt_unknotCurve s).deriv
  have hK : ∀ t, Knot.unknot 0 t = !₂[cos t, sin t, 0] := fun _ => rfl
  rw [hd] at hp
  simp [PiLp.inner_apply, Fin.sum_univ_three] at hp
  rw [hK] at hs hs'
  have hq : ∀ i, (!₂[cos s, sin s, 0] : Space) i + c.length * c.start.2 i =
      (!₂[cos s', sin s', 0] : Space) i := fun i => by
    rw [hs, hs']
    simp [reebFlow]
  have q0 := hq 0
  have q1 := hq 1
  have q2 := hq 2
  simp at q0 q1 q2
  have hp2 : c.start.2 2 = 0 := q2.resolve_left c.length_pos.ne'
  have hsq : c.start.2 0 ^ 2 + c.start.2 1 ^ 2 + c.start.2 2 ^ 2 = 1 := by
    have := congrArg (· ^ 2) hn
    simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three] using this
  rw [hp2] at hsq
  set α := cos s * c.start.2 0 + sin s * c.start.2 1 with hα
  have es := sin_sq_add_cos_sq s
  have hα2 : α ^ 2 = 1 := by
    linear_combination hsq + (c.start.2 0 ^ 2 + c.start.2 1 ^ 2) * es -
      (-sin s * c.start.2 0 + cos s * c.start.2 1) * (by linarith : -sin s * c.start.2 0 +
        cos s * c.start.2 1 = 0)
  have hℓ : c.length * (c.length + 2 * α) = 0 := by
    have := sin_sq_add_cos_sq s'
    rw [← q0, ← q1] at this
    linear_combination this - es - c.length ^ 2 * hsq
  have hℓ' : c.length = -(2 * α) := by
    linarith [(mul_eq_zero.1 hℓ).resolve_left c.length_pos.ne']
  have hα1 : α = -1 := by
    rcases sq_eq_one_iff.1 hα2 with h | h
    · linarith [c.length_pos]
    · exact h
  refine ⟨s, Prod.ext hs.symm ?_, by rw [hℓ', hα1]; norm_num⟩
  ext i
  fin_cases i <;> simp
  · linear_combination (-c.start.2 0) * es + (-sin s) * hp + cos s * hα1
  · linear_combination (-c.start.2 1) * es + cos s * hp + sin s * hα1
  · exact hp2

/-- A continuous parameter over one point of the circle is constant on a connected set. -/
theorem parameter_const {S : Set ℝ} (hS : IsPreconnected S) {g : ℝ → ℝ} (hg : ContinuousOn g S)
    {q : Space} (hq : ∀ s ∈ S, Knot.unknot 0 (g s) = q) {s s' : ℝ} (hs : s ∈ S) (hs' : s' ∈ S) :
    g s = g s' := by
  have hc : (g '' S).Countable := by
    refine (Set.countable_range fun k : ℤ => g s + k * (2 * π)).mono ?_
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨-, k, hk⟩ := Knot.unknot.injective (show Knot.unknot 0 (g t) = Knot.unknot 0 (g s) by
      rw [hq t ht, hq s hs])
    exact ⟨k, by linarith⟩
  exact Set.Countable.isTotallyDisconnected hc _ subset_rfl (hS.image _ hg) ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩

end KnotContact.UnknotTurn

end
