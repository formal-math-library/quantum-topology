/-
Two opposite points that turn by half a turn are a loop of Artin's generator.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.Slice
import Canon.Lemmas.Topology.UnorderedConfiguration
import Canon.SymplecticKhovanov.Braid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# The half twist of two points

The fibres of the slice for one arc over two opposite points that turn by `exp (i w s)` are
quadrics of the conjugate transpose.  For `w = -π` the points are a braid loop of Artin's generator.

## Main results

* `KhovanovStudies.SymplecticKhovanov.fibre_turn`: the fibres.
* `KhovanovStudies.SymplecticKhovanov.isBraidLoop_halfTwist`: the braid.
-/

open Set Braid SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

/-- Two opposite points turning with the speed `w`. -/
def turn (w s : ℝ) : Fin 2 → ℂ :=
  ![-Complex.exp ((w * s : ℝ) * Complex.I), Complex.exp ((w * s : ℝ) * Complex.I)]

/-- The fibres over turning opposite points are quadrics. -/
theorem fibre_turn (w s : ℝ) : fibre 1 (turn w s) =
    quadric (E := Slice 1) adjointMap (2 * Complex.exp ((w * s : ℝ) * Complex.I) ^ 2) := by
  rw [fibre_one]
  congr 1
  simp only [turn, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem contDiff_turn (w : ℝ) : ContDiff ℝ ∞ (turn w) := by
  have h : ContDiff ℝ ∞ fun s : ℝ => Complex.exp ((w * s : ℝ) * Complex.I) :=
    Complex.contDiff_exp.comp
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const)
  refine contDiff_pi.2 fun k => ?_
  fin_cases k
  · exact h.neg
  · exact h

theorem injective_pair {x y : ℂ} (h : x ≠ y) : Function.Injective ![x, y] := fun a b e => by
  fin_cases a <;> fin_cases b <;> simp_all [eq_comm]

theorem injective_turn (w s : ℝ) : Function.Injective (turn w s) :=
  injective_pair fun h => Complex.exp_ne_zero _ (by linear_combination -(1 / 2 : ℂ) * h)

/-- The configuration of two points at opposite sides of a centre that moves from `0` to `3/2`,
the distance going from `1` to `1/2`. -/
def sweep (x : ℝ × ℝ) : UnorderedConfigurationSpace (Fin 2) ℂ :=
  let r : ℝ := Set.projIcc 0 1 zero_le_one x.1
  UnorderedConfigurationSpace.mk
    ⟨![(3 / 2 * r : ℝ) - (1 - r / 2 : ℝ) * Complex.exp ((-Real.pi * x.2 : ℝ) * Complex.I),
      (3 / 2 * r : ℝ) + (1 - r / 2 : ℝ) * Complex.exp ((-Real.pi * x.2 : ℝ) * Complex.I)],
      injective_pair fun h => by
        have hr : r ≤ 1 := (Set.projIcc 0 1 zero_le_one x.1).2.2
        have h0 : ((1 - r / 2 : ℝ) : ℂ) * Complex.exp ((-Real.pi * x.2 : ℝ) * Complex.I) = 0 := by
          linear_combination (-(1 / 2 : ℂ)) * h
        rcases mul_eq_zero.1 h0 with h1 | h1
        · have := Complex.ofReal_eq_zero.1 h1; linarith
        · exact Complex.exp_ne_zero _ h1⟩

theorem continuous_sweep : Continuous sweep := by
  refine UnorderedConfigurationSpace.continuous_mk.comp
    (UnorderedConfigurationSpace.continuous_tuple fun k => ?_)
  fin_cases k <;> simp <;> fun_prop

theorem mk_pair {a b c d : ℂ} (hab : Function.Injective ![a, b])
    (hcd : Function.Injective ![c, d]) (h : (a = c ∧ b = d) ∨ (a = d ∧ b = c)) :
    UnorderedConfigurationSpace.mk ⟨![a, b], hab⟩ =
      UnorderedConfigurationSpace.mk ⟨![c, d], hcd⟩ := by
  refine UnorderedConfigurationSpace.mk_eq_mk_iff.2 ?_
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨Equiv.swap 0 1, funext fun k => by fin_cases k <;> simp⟩

theorem exp_neg_pi_mul_I : Complex.exp ((-Real.pi : ℝ) * Complex.I) = -1 := by
  rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]

/-- Turning two opposite points clockwise by half a turn represents Artin's generator. -/
theorem isBraidLoop_halfTwist :
    IsBraidLoop (![-1, 1] : Fin 2 → ℝ) (BraidGroup.σ ⟨0, Nat.one_pos⟩) (turn (-Real.pi)) := by
  have hE0 : Complex.exp ((-Real.pi * 0 : ℝ) * Complex.I) = 1 := by simp
  have hE1 : Complex.exp ((-Real.pi * 1 : ℝ) * Complex.I) = -1 := by
    rw [mul_one, exp_neg_pi_mul_I]
  refine ⟨⟨contDiff_turn _, funext fun k => by fin_cases k <;> simp [turn],
    ?_, fun s _ => ⟨injective_turn _ s, by simp [turn]⟩⟩, ?_⟩
  · rw [turn, hE1]
    simp [Matrix.range_cons, Matrix.range_empty]
    ext z
    simp [Fin.exists_fin_two, eq_comm, or_comm]
  -- the corners of the square
  have h01 : sweep (0, 1) = sweep (0, 0) :=
    mk_pair _ _ (.inr ⟨by simp, by simp⟩)
  have h10 : sweep (1, 0) = planeBase 2 :=
    UnorderedConfigurationSpace.mk_eq_mk_iff.2
      ⟨1, funext fun k => by fin_cases k <;> simp [orderedBase, slot] <;> norm_num⟩
  have hR' : ∀ r : ℝ, sweep (r, 1) = sweep (r, 0) := fun r =>
    mk_pair _ _ (.inr ⟨by rw [hE1, hE0]; ring, by rw [hE1, hE0]; ring⟩)
  have hT' : ∀ s : unitInterval,
      sweep (1, s) = halfTwistLoop (0 : Fin (2 - 1)) (unitInterval.symm s) := fun s => by
    have hx : Complex.exp (Real.pi * ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I) =
        -Complex.exp ((-Real.pi * s : ℝ) * Complex.I) := by
      rw [show (Real.pi : ℂ) * ((1 - (s : ℝ) : ℝ) : ℂ) * Complex.I =
        Real.pi * Complex.I + ((-Real.pi * s : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    refine UnorderedConfigurationSpace.mk_eq_mk_iff.2 ⟨Equiv.swap 0 1, funext fun k => ?_⟩
    fin_cases k <;>
      simp [halfTwistPoints, slot, unitInterval.coe_symm_eq] <;>
      (rw [show ((1 : ℂ) - (s : ℝ)) = ((1 - (s : ℝ) : ℝ) : ℂ) by push_cast; rfl, hx]
       push_cast
       ring_nf)
  have hpath : ∀ a b : ℝ × ℝ, ∃ P : Path a b, ∀ t, P t = (1 - (t : ℝ)) • a + (t : ℝ) • b :=
    fun a b => ⟨⟨⟨fun t => (1 - (t : ℝ)) • a + (t : ℝ) • b, by fun_prop⟩, by simp, by simp⟩,
      fun _ => rfl⟩
  obtain ⟨B, hB⟩ := hpath (0, 0) (0, 1)
  obtain ⟨S, hS⟩ := hpath (0, 0) (1, 0)
  obtain ⟨T, hT⟩ := hpath (1, 0) (1, 1)
  obtain ⟨R, hR⟩ := hpath (0, 1) (1, 1)
  let p : Path (sweep (0, 0)) (sweep (0, 0)) := (B.map continuous_sweep).cast rfl h01.symm
  let seg : Path (sweep (0, 0)) (planeBase 2) := (S.map continuous_sweep).cast rfl h10.symm
  refine ⟨_, p, seg, [(⟨0, Nat.one_pos⟩, true)],
    ⟨(contDiff_turn _).continuous.continuousOn, fun s => ?_⟩, ⟨by fun_prop, fun s => ?_⟩, rfl, ?_⟩
  · refine ⟨injective_turn _ s, ?_⟩
    simp only [p, Path.cast_coe, Path.map_coe, Function.comp_apply, hB]
    exact mk_pair _ _ (.inl ⟨by simp, by simp⟩)
  · have hi : Function.Injective fun k : Fin 2 => (1 - ((s : ℝ) : ℂ)) * (![-1, 1] : Fin 2 → ℝ) k +
        ((s : ℝ) : ℂ) * ((k.val : ℂ) + 1) := by
      intro a b h
      have hs := s.2.2
      fin_cases a <;> fin_cases b <;> try rfl
      all_goals
        have h' := congrArg Complex.re h
        simp at h'
        linarith
    refine ⟨hi, ?_⟩
    simp only [seg, Path.cast_coe, Path.map_coe, Function.comp_apply, hS]
    refine UnorderedConfigurationSpace.mk_eq_mk_iff.2 ⟨1, funext fun k => ?_⟩
    fin_cases k <;> simp [Set.projIcc_of_mem zero_le_one s.2] <;> ring
  · have hh := ((SimplyConnectedSpace.paths_homotopic B
      ((S.trans ((Path.refl _).trans T)).trans R.symm)).map ⟨sweep, continuous_sweep⟩)
    refine (hh.pathCast rfl h01.symm).trans ⟨(Path.Homotopy.refl _).cast rfl
      (Path.ext (funext fun t => ?_))⟩
    simp only [seg, Path.cast_coe, Path.map_coe, ContinuousMap.coe_mk, Function.comp_apply,
      Path.trans_apply, Path.symm_apply, Path.refl_apply, wordLoop, if_true, apply_dite sweep]
    split_ifs <;> simp [hS, hT, hR, hR', h10]
    exact hT' ⟨_, _⟩

end KhovanovStudies.SymplecticKhovanov

end
