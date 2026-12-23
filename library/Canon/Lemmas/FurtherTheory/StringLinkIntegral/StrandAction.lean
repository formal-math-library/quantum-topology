/-
Series of chord diagrams on a circle that act on the strands of a string link.
-/
import Canon.Kontsevich.StringLink
import Canon.Lemmas.Jacobi.Forest.SelfChords
import Canon.Lemmas.Jacobi.OfChordSpace
import Canon.Lemmas.Jacobi.SlideApart
import Canon.Lemmas.Jacobi.Wheeling.ModulePlumbing

/-!
# The action of closed diagrams on strands

A chord diagram on a circle acts on a strand of a Jacobi diagram on strands by connected sum. This
is the multiplication by a central element, the closed diagram put on the strand, so that the
action of a series of chord diagrams on a product of two series can be shared out between the two
factors.

## Main results

* `FurtherTheory.StringLinkIntegral.connSum_eq_mul`, `commute_onStrand`: the action is the
  multiplication by a central element.
* `FurtherTheory.StringLinkIntegral.mk_foldr_joinAt_mul`: the action on a product of series.
-/

noncomputable section

namespace FurtherTheory.StringLinkIntegral

open Jacobi Jacobi.TangleDiagram Kontsevich Kontsevich.stringLinkIntegral ChordDiagram

variable {m : ℕ}

/-- The map that puts a closed diagram on the `i`-th of `m` strands. -/
def onStrand (i : Fin m) :
    ClosedSpace ℂ →ₗ[ℂ] TangleSpace ℂ (fun _ : Fin m => SiteKind.interval) :=
  (TangleSpace.connSum ℂ _ i (Or.inl rfl)).flip 1

theorem onStrand_of (i : Fin m) (C : TangleDiagram Unit) :
    onStrand i (TangleSpace.of ℂ _ C) = TangleSpace.of ℂ _ (C.placeAt i) := by
  change TangleSpace.connSum ℂ _ i (Or.inl rfl) (TangleSpace.of ℂ _ C)
    (TangleSpace.of ℂ _ (TangleDiagram.empty (Fin m))) = _
  rw [TangleSpace.connSum_of_of, unionAt_eq_placeAt_stack, ← TangleSpace.of_mul_of_eq_of_stack]
  exact mul_one _

/-- The connected sum with a closed diagram along a strand is the multiplication by the closed
diagram put on the strand. -/
theorem connSum_eq_mul (i : Fin m) (a : ClosedSpace ℂ)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    TangleSpace.connSum ℂ _ i (Or.inl rfl) a y = onStrand i a * y := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof C =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hof D =>
      rw [onStrand_of, TangleSpace.connSum_of_of, TangleSpace.of_mul_of_eq_of_stack,
        unionAt_eq_placeAt_stack]
    | hadd x y hx hy => rw [map_add, hx, hy, mul_add]
    | hsmul r x hx => rw [map_smul, hx, mul_smul_comm]
  | hadd x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_mul]
  | hsmul r x hx => rw [map_smul, LinearMap.smul_apply, hx, map_smul, smul_mul_assoc]

/-- A closed diagram put on a strand commutes with every diagram on the strands. -/
theorem commute_onStrand (i : Fin m) (a : ClosedSpace ℂ)
    (y : TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) : Commute (onStrand i a) y := by
  induction a using TangleSpace.induction_on with
  | h0 => simp
  | hof C =>
    induction y using TangleSpace.induction_on with
    | h0 => simp
    | hof D =>
      rw [commute_iff_eq, ← connSum_eq_mul, onStrand_of, TangleSpace.connSum_of_of,
        TangleSpace.of_mul_of_eq_of_stack,
        ← TangleSpace.of_unionAt_setLegs_snd i (Or.inl rfl) C D (D.legs i) []
          (List.append_nil _).symm]
      refine TangleSpace.of_iso ⟨Equiv.sumComm D.V C.V, Equiv.sumComm D.L C.L,
        Diagram.sum_comm D.graph C.graph, fun s => SiteKind.SameLegs.of_eq _ ?_⟩
      refine Eq.trans ?_ (legs_sumComm (D.legs s) ((C.placeAt i).legs s)).symm
      by_cases hs : s = i
      · subst hs
        rw [placeAt_legs_self]
        refine (setLegs_legs_self _ ?_).trans
          (congrArg ((D.legs s).map Sum.inr ++ ·) (List.append_nil ((C.legs ()).map Sum.inl)))
        rw [unionAt_legs_self, List.map_nil, List.append_nil]
        exact List.perm_append_comm
      · rw [placeAt_legs_of_ne i C hs]
        refine (setLegs_legs_of_ne _ _ hs).trans ?_
        change (if s = i then (C.legs ()).map Sum.inl else []) ++ (D.legs s).map Sum.inr = _
        rw [if_neg hs]
        exact (List.append_nil _).symm
    | hadd x y hx hy => exact hx.add_right hy
    | hsmul r x hx => exact hx.smul_right r
  | hadd x y hx hy =>
    rw [map_add]
    exact hx.add_left hy
  | hsmul r x hx =>
    rw [map_smul]
    exact hx.smul_left r

/-- The product of two closed diagrams put on a strand. -/
theorem onStrand_mul (i : Fin m) (a b : ClosedSpace ℂ) :
    onStrand i (a * b) = onStrand i a * onStrand i b := by
  rw [← connSum_eq_mul]
  exact TangleSpace.connSum_connSum ℂ _ i (Or.inl rfl) a b 1

/-- A series of chord diagrams on a circle put on the `i`-th of `m` strands. -/
def seriesOnStrand (i : Fin m) (x : Space.Completed ℂ 1) :
    PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :=
  PowerSeries.mk fun e => onStrand i (ofChordSpace ℂ (x e : ChordDiagram.Space ℂ 1))

theorem seriesOnStrand_mul (i : Fin m) (x x' : Space.Completed ℂ 1) :
    seriesOnStrand i (x * x') = seriesOnStrand i x * seriesOnStrand i x' := by
  ext e
  simp only [seriesOnStrand, PowerSeries.coeff_mul, PowerSeries.coeff_mk, Space.Completed.mul_apply,
    map_sum, ofChordSpace_mul, onStrand_mul]

/-- A series of chord diagrams put on a strand commutes with every series of diagrams on the
strands. -/
theorem commute_seriesOnStrand (i : Fin m) (x : Space.Completed ℂ 1)
    (y : PowerSeries (TangleSpace ℂ (fun _ : Fin m => SiteKind.interval))) :
    Commute (seriesOnStrand i x) y := by
  rw [commute_iff_eq]
  ext d
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [seriesOnStrand, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  exact commute_onStrand i _ _

/-- The action of a series of chord diagrams on a strand is a multiplication. -/
theorem mk_joinAt (i : Fin m) (x : Space.Completed ℂ 1)
    (y : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)) :
    PowerSeries.mk (joinAt i x y) = seriesOnStrand i x * PowerSeries.mk y := by
  ext d
  simp only [seriesOnStrand, PowerSeries.coeff_mul, PowerSeries.coeff_mk, joinAt, connSum_eq_mul]

/-- Series of chord diagrams that act on the strands can be shared out between the two factors of a
product. -/
theorem mk_foldr_joinAt_mul (l : List (Fin m)) (x x' : Fin m → Space.Completed ℂ 1)
    {y y' z : ℕ → TangleSpace ℂ (fun _ : Fin m => SiteKind.interval)}
    (h : PowerSeries.mk z = PowerSeries.mk y * PowerSeries.mk y') :
    PowerSeries.mk (l.foldr (fun i y => joinAt i (x i * x' i) y) z) =
      PowerSeries.mk (l.foldr (fun i y => joinAt i (x i) y) y) *
        PowerSeries.mk (l.foldr (fun i y => joinAt i (x' i) y) y') := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, mk_joinAt, mk_joinAt, mk_joinAt, ih,
      seriesOnStrand_mul]
    exact (commute_seriesOnStrand i (x' i) _).mul_mul_mul_comm _ _

end FurtherTheory.StringLinkIntegral

end
