import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IsoOperations
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Product
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.PullBack

/-!
# Families of framed manifolds with walls are constant

A fibre bundle of framed manifolds with walls over a space of parameters is isomorphic to the
constant family of one of its fibres.

## Main results

* `HigherFusion.FramedFamily.exists_iso_constant`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.FramedFamily

open ParameterSpace (cube IsSmooth)

variable {P : ParameterSpace}

/-- Parts that contain everything over the values of a map of the parameters. -/
theorem inter_pull {Q R : ParameterSpace} (W : FramedFamily Q) {S : Set (Q.Points W.dim)}
    {g : R.Point → Q.Point} (h : ∀ x : R.Points W.dim, (x.1, g x.2) ∈ S) :
    (W.inter S).pull g = W.pull g :=
  FramedFamily.ext rfl (heq_of_eq (Set.ext fun x => and_iff_left (h x)))
    (heq_of_eq (Set.ext fun x => and_iff_left (h x)))
      (heq_of_eq (funext fun x => indicator_of_mem (h x) W.frame))

/-- The way to a parameter: at time `1/2` it is at `p`, and at time `1` at the parameter. -/
def wayTo (p : P.Point) (b : (P.prod (cube 1)).Point) : P.Point :=
  P.retract ((2 * b.2 0 - 1) • P.vec b.1 + (2 - 2 * b.2 0) • P.vec p)

/-- It is smooth. -/
theorem isSmooth_wayTo (p : P.Point) : IsSmooth (P := P.prod (cube 1)) (wayTo p) := by
  have h : ContDiff ℝ ∞ fun v : P.Vec × (Fin 1 → ℝ) =>
      (2 * v.2 0 - 1) • P.vec (P.retract v.1) + (2 - 2 * v.2 0) • P.vec p := by
    have h₁ : ContDiff ℝ ∞ fun v : P.Vec × (Fin 1 → ℝ) => P.vec (P.retract v.1) :=
      ContDiff.comp (g := fun v => P.vec (P.retract v)) P.contDiff_vec_retract contDiff_fst
    have h₂ : ContDiff ℝ ∞ fun v : P.Vec × (Fin 1 → ℝ) => v.2 0 :=
      (contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd
    exact (((contDiff_const.mul h₂).sub contDiff_const).smul h₁).add
      ((contDiff_const.sub (contDiff_const.mul h₂)).smul contDiff_const)
  exact ContDiff.comp (g := fun v => P.vec (P.retract v)) P.contDiff_vec_retract h

/-- **A fibre bundle of framed manifolds with walls is constant.** -/
theorem exists_iso_constant [FiniteDimensional ℝ P.Vec] (W : FramedFamily P)
    (hW : W.IsManifold univ) (hB : W.IsFibreBundle univ) (p : P.Point) :
    Nonempty ((W.pull fun _ : P.Point => p).Iso W univ) := by
  let S : Set ((P.prod (cube 1)).Points W.dim) := {x | x.2 ∈ overCube P 1}
  let W' : FramedFamily (P.prod (cube 1)) := (W.pull (wayTo p)).inter S
  have hW' : W'.IsManifold (overCube P 1) := by
    have h := (hW.pull (isSmooth_wayTo p)).inter (C := overCube P 1) (S := S)
      fun _ _ => .of_forall fun _ => Iff.rfl
    rwa [preimage_univ, univ_inter] at h
  have hB' : W'.IsFibreBundle (overStratum P 1) :=
    (hB.pull (isSmooth_wayTo p)).inter (subset_univ _) fun w _ hw k => Ioc_subset_Icc_self (hw k)
  obtain ⟨U, -, hU, ⟨Φ⟩⟩ := W'.exists_iso_product hW' hB'
  have hq : IsSmooth (P := P) (Q := P.prod (cube 1)) fun s => (s, fun _ => 1 / 2) :=
    P.contDiff_vec_retract.prodMk contDiff_const
  have h₁ : ∀ s : P.Point, wayTo p (s, fun _ => 1 / 2) = p := fun s => by
    have h : (2 * (1 / 2) - 1 : ℝ) • P.vec s + (2 - 2 * (1 / 2 : ℝ)) • P.vec p = P.vec p := by
      norm_num
    exact (congrArg P.retract h).trans (P.retract_vec p)
  have h₂ : ∀ s : P.Point, wayTo p (s, 1) = s := fun s => by
    have h : (2 * 1 - 1 : ℝ) • P.vec s + (2 - 2 * (1 : ℝ)) • P.vec p = P.vec s := by
      norm_num
    exact (congrArg P.retract h).trans (P.retract_vec s)
  have hS : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x : P.Points W.dim,
    ((x.1, x.2, fun _ => u) : (P.prod (cube 1)).Points W.dim) ∈ S := fun _ hu _ _ => hu
  have hU' : ∀ x : P.Points W.dim, ((x.1, x.2, fun _ => 1 / 2) : (P.prod (cube 1)).Points W.dim) ∈
      U ∩ {x | x.2 ∈ overCube P 1} := fun x => ⟨hU _ fun _ => by norm_num, fun _ => by norm_num⟩
  have e₁ : W'.pull (fun s : P.Point => (s, fun _ => 1 / 2)) = W.pull fun _ : P.Point => p :=
    (inter_pull (W.pull (wayTo p)) (hS (1 / 2) (by norm_num))).trans (congrArg W.pull (funext h₁))
  have e₂ : ((W'.pull fun b : (P.prod (cube 1)).Point => (b.1, 1)).inter
      (U ∩ {x | x.2 ∈ overCube P 1})).pull (fun s : P.Point => (s, fun _ => 1 / 2)) = W :=
    have h : W.pull (fun s => wayTo p (s, 1)) = W := congrArg W.pull (funext h₂)
    have h' : W'.pull (fun s : P.Point => (s, 1)) = W.pull fun s => wayTo p (s, 1) :=
      inter_pull (W.pull (wayTo p)) (hS 1 (by norm_num))
    (inter_pull (W'.pull fun b : (P.prod (cube 1)).Point => (b.1, 1)) hU').trans (h'.trans h)
  have Ψ := Φ.pull hq hW'.subset fun _ hw => ⟨hW'.subset hw.1, hw.2⟩
  rw [e₁, e₂] at Ψ
  exact ⟨Ψ.mono (fun _ _ _ => by norm_num) (fun _ hw => hW.subset hw) hW.subset⟩

end HigherFusion.FramedFamily

end
