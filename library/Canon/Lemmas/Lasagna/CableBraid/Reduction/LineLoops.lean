/-
Turns of neighbours on the line in the fundamental group of ordered configurations.
-/
import Canon.Lemmas.ConfigurationSpace.PureFundamentalGroup
import Canon.Lemmas.Lasagna.CableBraid.Reduction.DiscTurns
import Canon.Lemmas.Lasagna.CableBraid.Reduction.MixedPure

/-!
# Loops of ordered configurations at `1, …, n`

The half turn of two neighbours goes to the configuration with their labels exchanged; a loop
carried along it and relabelled gives, in the pure braid group, a conjugate by the generator, and
the full turn gives its square.  With the mixed criterion for pure braids this shows that a
subgroup of loops which contains the full turns and is stable under these conjugations, for all
neighbours but one, is everything.

## Main definitions and results

* `Lasagna.lineHalfTurn`, `Lasagna.lineFullTurn`: the turns.
* `Lasagna.swapLabels`: the relabelling.
* `Lasagna.eq_top_of_lineTurns`: the criterion.
-/

open Function
open Braid (BraidGroup PureBraidGroup)
open ConfigurationSpace (natTuple mkMap halfTurnPoint)

noncomputable section

namespace Lasagna

variable {n : ℕ}

/-- The first of two neighbours. -/
def lineFst (i : Fin (n - 1)) : Fin n := ⟨i, by omega⟩

/-- The second of two neighbours. -/
def lineSnd (i : Fin (n - 1)) : Fin n := ⟨i + 1, by omega⟩

theorem lineFst_ne_lineSnd (i : Fin (n - 1)) : lineFst i ≠ lineSnd i := fun h => by
  simpa [lineFst, lineSnd] using congrArg Fin.val h

/-- The places `1, …, n` as real numbers. -/
def linePlaces (k : Fin n) : ℝ := (k : ℕ) + 1

theorem injective_linePlaces : Injective (linePlaces (n := n)) := fun _ _ h =>
  Fin.val_injective (Nat.cast_injective (R := ℝ) (add_right_cancel h))

theorem linePlaces_lt (i : Fin (n - 1)) : linePlaces (lineFst i) < linePlaces (lineSnd i) := by
  simp [linePlaces, lineFst, lineSnd]

/-- The place of the circle at the angle `π t`. -/
def circlePlace (t : ℝ) : ℂ := Complex.exp (Real.pi * t * Complex.I)

theorem norm_circlePlace (t : ℝ) : ‖circlePlace t‖ = 1 := by
  rw [circlePlace, ← Complex.ofReal_mul]
  exact Complex.norm_exp_ofReal_mul_I _

/-- The configuration at the angle `π t` of the turn of two neighbours. -/
def lineTurn (i : Fin (n - 1)) (t : ℝ) : TopCat.configurationSpace (Fin n) ℂ :=
  ⟨exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace t),
    injective_exchangePoint injective_linePlaces (linePlaces_lt i) (norm_circlePlace t)⟩

theorem continuous_lineTurn (i : Fin (n - 1)) : Continuous (lineTurn i) := by
  refine UnorderedConfigurationSpace.continuous_tuple fun c => ?_
  have hc : Continuous circlePlace := Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  show Continuous fun t => exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace t) c
  unfold exchangePoint
  split_ifs
  exacts [continuous_const.sub (hc.mul continuous_const),
    continuous_const.add (hc.mul continuous_const), continuous_const]

/-- The relabelling by the exchange of two neighbours. -/
def swapLabels (i : Fin (n - 1)) :
    C(TopCat.configurationSpace (Fin n) ℂ, TopCat.configurationSpace (Fin n) ℂ) :=
  ⟨fun w => ⟨w.1 ∘ Equiv.swap (lineFst i) (lineSnd i), w.2.comp (Equiv.injective _)⟩,
    UnorderedConfigurationSpace.continuous_tuple fun _ =>
      UnorderedConfigurationSpace.continuous_entry _⟩

theorem swapLabels_swapLabels (i : Fin (n - 1)) (w : TopCat.configurationSpace (Fin n) ℂ) :
    swapLabels i (swapLabels i w) = w :=
  Subtype.ext (funext fun c => congrArg w.1 (Equiv.swap_apply_self _ _ c))

theorem mkMap_swapLabels (i : Fin (n - 1)) (w : TopCat.configurationSpace (Fin n) ℂ) :
    mkMap n (swapLabels i w) = mkMap n w :=
  (Quot.sound ⟨Equiv.swap (lineFst i) (lineSnd i), rfl⟩).symm

theorem lineTurn_zero (i : Fin (n - 1)) : lineTurn i 0 = natTuple n :=
  Subtype.ext (funext fun c => by
    simp [lineTurn, circlePlace, exchangePoint_one, linePlaces, natTuple])

theorem lineTurn_one (i : Fin (n - 1)) : lineTurn i 1 = swapLabels i (natTuple n) :=
  Subtype.ext (funext fun c => by
    show exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace 1) c =
      (natTuple n).1 (Equiv.swap (lineFst i) (lineSnd i) c)
    simp [circlePlace, exchangePoint_neg_one, linePlaces, natTuple])

theorem lineTurn_add_one (i : Fin (n - 1)) (t : ℝ) :
    lineTurn i (t + 1) = swapLabels i (lineTurn i t) :=
  Subtype.ext (funext fun c => by
    show exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace (t + 1)) c = _
    rw [show circlePlace (t + 1) = -circlePlace t by
      simp [circlePlace, mul_add, add_mul, Complex.exp_add], exchangePoint_neg]
    rfl)

/-- The half turn of two neighbours. -/
def lineHalfTurn (i : Fin (n - 1)) : Path (natTuple n) (swapLabels i (natTuple n)) where
  toFun u := lineTurn i u
  continuous_toFun := (continuous_lineTurn i).comp continuous_subtype_val
  source' := lineTurn_zero i
  target' := lineTurn_one i

/-- The full turn of two neighbours. -/
def lineFullTurn (i : Fin (n - 1)) : Path (natTuple n) (natTuple n) where
  toFun u := lineTurn i (2 * u)
  continuous_toFun := (continuous_lineTurn i).comp (continuous_const.mul continuous_subtype_val)
  source' := by simpa using lineTurn_zero i
  target' := by
    show lineTurn i (2 * 1) = natTuple n
    rw [show (2 : ℝ) * 1 = 1 + 1 by norm_num, lineTurn_add_one, lineTurn_one,
      swapLabels_swapLabels]

/-- **The criterion.**  A subgroup of loops with all full turns, stable under conjugation by the
paths from `1, …, n` to the configurations with two neighbours exchanged, all but one pair, is
everything. -/
theorem eq_top_of_lineTurns {q : ℕ}
    (H : Subgroup (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) (natTuple n)))
    (hfull : ∀ i, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (lineFullTurn i)) ∈ H)
    (hconj : ∀ i : Fin (n - 1), i.val + 1 ≠ q →
      ∀ (δ : Path (natTuple n) (swapLabels i (natTuple n))),
      ∀ y ∈ H, FundamentalGroup.fromPath (((Path.Homotopic.Quotient.mk δ).trans
        ((FundamentalGroup.toPath y).map (swapLabels i))).trans
          (Path.Homotopic.Quotient.mk δ).symm) ∈ H) :
    H = ⊤ := by
  obtain ⟨φ, ψ, -, hψ, hcomp, hhalf⟩ := ConfigurationSpace.exists_pure_hom_bijective_natTuple n
  have hinj := ConfigurationSpace.map_mk_injective (natTuple n)
  have hcomp' : ∀ b, FundamentalGroup.map (mkMap n) (natTuple n) (ψ b).unop = (φ b.1).unop :=
    fun b => congrArg MulOpposite.unop (hcomp b)
  let Γ : (i : Fin (n - 1)) → Path (mkMap n (natTuple n)) (mkMap n (natTuple n)) := fun i =>
    ((lineHalfTurn i).map (mkMap n).continuous).cast rfl (mkMap_swapLabels i _).symm
  have hΓ : ∀ i, φ (BraidGroup.σ i) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Γ i))) := fun i =>
    hhalf i (Γ i) fun t => ⟨lineTurn i t, rfl, fun c => by
      show exchangePoint linePlaces (lineFst i) (lineSnd i) (circlePlace t) c = halfTurnPoint i c t
      simp only [exchangePoint, halfTurnPoint, linePlaces, lineFst, lineSnd, circlePlace,
        Fin.ext_iff]
      split_ifs with h h' <;> push_cast <;> ring⟩
  let K : Subgroup (BraidGroup n) := (H.op.comap ψ).map (PureBraidGroup n).subtype
  have hK : ∀ b : BraidGroup n, b ∈ PureBraidGroup n → ∀ p, p ∈ H →
      FundamentalGroup.map (mkMap n) (natTuple n) p = (φ b).unop → b ∈ K := by
    intro b hb p hp he
    refine ⟨⟨b, hb⟩, ?_, rfl⟩
    show (ψ ⟨b, hb⟩).unop ∈ H
    rwa [show (ψ ⟨b, hb⟩).unop = p from hinj ((hcomp' ⟨b, hb⟩).trans he.symm)]
  have hmap : ∀ {q₁ q₂ : TopCat.configurationSpace (Fin n) ℂ} (p : Path q₁ q₂) (u : unitInterval),
      (p.map (mkMap n).continuous) u = mkMap n (p u) := fun p u => rfl
  have hle : PureBraidGroup n ≤ K := by
    refine Braid.PureBraidGroup.le_of_conj_of_sq_mem (q := q) (fun i => ?_) (fun i hi x hx => ?_)
    · refine hK _ ?_ _ (hfull i) ?_
      · rw [PureBraidGroup.mem_iff, map_pow, Braid.BraidGroup.toPerm_σ, pow_two]
        exact Equiv.swap_mul_self _ _
      rw [map_pow, hΓ, pow_two, ← MulOpposite.op_mul, MulOpposite.unop_op,
        FundamentalGroup.mul_def]
      refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
      show mkMap n (lineTurn i (2 * u)) = ((Γ i).trans (Γ i)) u
      rw [Path.trans_apply]
      split_ifs with h
      · rfl
      · show mkMap n (lineTurn i (2 * u)) = mkMap n (lineTurn i (2 * u - 1))
        rw [← mkMap_swapLabels i (lineTurn i (2 * u - 1)), ← lineTurn_add_one, sub_add_cancel]
    · obtain ⟨⟨x, hxp⟩, hxH, rfl⟩ := hx
      have hn : ∀ y : BraidGroup n, y * x * y⁻¹ ∈ PureBraidGroup n := fun y =>
        (inferInstance : (PureBraidGroup n).Normal).conj_mem _ hxp y
      set p := (ψ ⟨x, hxp⟩).unop
      have hp : p ∈ H := hxH
      let δ' : Path (natTuple n) (swapLabels i (natTuple n)) :=
        ((lineHalfTurn i).symm.map (swapLabels i).continuous).cast
          (swapLabels_swapLabels i _).symm rfl
      refine ⟨hK _ (hn _) _ (hconj i hi (lineHalfTurn i) p hp) ?_,
        hK _ (by simpa using hn (BraidGroup.σ i)⁻¹) _ (hconj i hi δ' p hp) ?_⟩
      all_goals
        simp only [map_mul, map_inv, hΓ, MulOpposite.unop_mul, MulOpposite.unop_inv,
          MulOpposite.unop_op, Subgroup.subtype_apply, ← hcomp' ⟨x, hxp⟩,
          FundamentalGroup.mul_def, FundamentalGroup.inv_def]
        induction h : p using Path.Homotopic.Quotient.ind with
        | mk g => ?_
      · rw [show (ψ ⟨x, hxp⟩).unop = _ from h]
        refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
        show mkMap n ((((lineHalfTurn i).trans (g.map (swapLabels i).continuous)).trans
          (lineHalfTurn i).symm) u) = _
        simp only [Path.trans_apply]
        split_ifs <;> simp [Γ, mkMap_swapLabels, hmap]
      · rw [show (ψ ⟨x, hxp⟩).unop = _ from h]
        refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => ?_))
        show mkMap n (((δ'.trans (g.map (swapLabels i).continuous)).trans δ'.symm) u) = _
        simp only [Path.trans_apply]
        split_ifs <;> simp [δ', Γ, mkMap_swapLabels, hmap]
  refine eq_top_iff.2 fun p _ => ?_
  obtain ⟨b, hb⟩ := hψ.2 (MulOpposite.op p)
  obtain ⟨b', hb', e⟩ := hle b.2
  rw [Subtype.ext e] at hb'
  have : (ψ b).unop ∈ H := hb'
  rwa [hb] at this

end Lasagna

end
