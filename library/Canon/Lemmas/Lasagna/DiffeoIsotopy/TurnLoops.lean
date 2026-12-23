/-
A functor on isotopies that forgets full turns about the vertical axis forgets all motions' paths.
-/
import Canon.Lemmas.Analysis.SphereGeneralPosition
import Canon.Lemmas.Lasagna.DiffeoIsotopy.LinearMaps
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion
import Canon.Lemmas.QuantumTrace.Unique.SmoothAngle
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Motions with the same ends move a link alike

Let the values of isotopies of links of `ℝ³` forget the full turns about the vertical axis.  A
loop of linear maps is joined, by swinging the image of the axis back and straightening the
block, to a loop of such turns, so it is forgotten; and every motion is joined to its linear
parts by shrinking.  So two motions from the identity to one map give the same value.

## Main results

* `Lasagna.ForgetsTurns`: the hypothesis;
* `Lasagna.segTo_linear_loop`: loops of linear maps are forgotten;
* `Lasagna.segTo_motion_eq`: motions with the same ends have one value.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Real Knot Function Set CategoryTheory

noncomputable section

namespace Lasagna

variable {n : ℕ} {C : Type*} [Category C]
  (Ψ : Link.IsotopyFunctor (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n C)

/-- The motion by turns about the vertical axis. -/
def turnMotion : SpaceMotion ℝ := SpaceMotion.linear axisTurn contDiff_axisTurn injective_axisTurn

/-- The values forget the full turns about the vertical axis. -/
def ForgetsTurns : Prop :=
  ∀ (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (k : ℤ) (h₀ : turnMotion.move M 0 = M)
    (h₁ : turnMotion.move M (2 * π * k) = M),
    Ψ.segTo (turnMotion.isLinkFamily_move M) 0 (2 * π * k) h₀ h₁ = 𝟙 _

variable {Ψ}

theorem turnMotion_move_int (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (k : ℤ) :
    turnMotion.move M (2 * π * k) = M :=
  SpaceMotion.move_eq_self _ _ (axisTurn_of_int k)

/-- Turns from one multiple of a full turn to another are forgotten. -/
theorem ForgetsTurns.segTo_int (h : ForgetsTurns Ψ)
    (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (m k : ℤ) :
    Ψ.segTo (turnMotion.isLinkFamily_move M) (2 * π * m) (2 * π * k) (turnMotion_move_int M m)
      (turnMotion_move_int M k) = 𝟙 _ := by
  have h0 : turnMotion.move M 0 = M := by simpa using turnMotion_move_int M 0
  rw [← Ψ.segTo_comp _ (turnMotion_move_int M m) h0 (turnMotion_move_int M k), h M k h0,
    Category.comp_id]
  have e := Ψ.segTo_comp (turnMotion.isLinkFamily_move M) h0 (turnMotion_move_int M m) h0
  rw [Ψ.segTo_self _ h0, h M m h0, Category.id_comp] at e
  exact e

section Paths

variable {M M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Two motions with the same maps on the unit interval have one value. -/
theorem segTo_motion_congr {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (G : SpaceMotion ℝ) (G' : SpaceMotion P) (a b : P)
    (h : ∀ t x, G.toFun t x = G'.toFun (a + t • (b - a)) x)
    (h₀ : G.move M 0 = M) (h₁ : G.move M 1 = M') (h₀' : G'.move M a = M)
    (h₁' : G'.move M b = M') :
    Ψ.segTo (G.isLinkFamily_move M) 0 1 h₀ h₁ =
      Ψ.segTo (G'.isLinkFamily_move M) a b h₀' h₁' :=
  Ψ.segTo_congr _ _
    (fun t => by simpa using SpaceMotion.move_congr G G' M (p := t) (p' := a + t • (b - a)) (h t))
    h₀ h₁ h₀' h₁'

/-- Deforming a motion with fixed ends keeps its value. -/
theorem segTo_motion_square (G G' : SpaceMotion ℝ) (H : SpaceMotion (ℝ × ℝ))
    (hG : ∀ t x, G.toFun t x = H.toFun (0, t) x) (hG' : ∀ t x, G'.toFun t x = H.toFun (1, t) x)
    (hH₀ : ∀ s x, H.toFun (s, 0) x = x) (hH₁ : ∀ s, H.move M (s, 1) = M')
    (h₀ : G.move M 0 = M) (h₁ : G.move M 1 = M') (h₀' : G'.move M 0 = M)
    (h₁' : G'.move M 1 = M') :
    Ψ.segTo (G.isLinkFamily_move M) 0 1 h₀ h₁ = Ψ.segTo (G'.isLinkFamily_move M) 0 1 h₀' h₁' := by
  rw [segTo_motion_congr G H (0, 0) (0, 1) (fun t x => by simpa using hG t x) h₀ h₁
      (H.move_eq_self M (hH₀ 0)) (hH₁ 0),
    segTo_motion_congr G' H (1, 0) (1, 1) (fun t x => by simpa using hG' t x) h₀' h₁'
      (H.move_eq_self M (hH₀ 1)) (hH₁ 1)]
  exact Ψ.segTo_square (H.isLinkFamily_move M) (fun s => H.move_eq_self M (hH₀ s)) hH₁

end Paths

/-- Loops of linear maps that fix the vertical axis are forgotten. -/
theorem segTo_block_loop (h : ForgetsTurns Ψ) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (G : SpaceMotion ℝ) {u w : ℝ → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ ∞ u)
    (hw : ContDiff ℝ ∞ w) (hG : ∀ t x, G.toFun t x = blockMap (u t) (w t) x)
    (h₀ : ∀ x, G.toFun 0 x = x) (h₁ : ∀ x, G.toFun 1 x = x) :
    Ψ.segTo (G.isLinkFamily_move M) 0 1 (G.move_eq_self M h₀) (G.move_eq_self M h₁) = 𝟙 _ := by
  have hδ0 : ∀ t, planeDet (u t) (w t) ≠ 0 := fun t => planeDet_ne_zero (by
    have hfun : G.toFun t = blockMap (u t) (w t) := funext (hG t)
    rw [← hfun]
    exact G.injective' t)
  have hcol : ∀ t : ℝ, (∀ x, G.toFun t x = x) →
      u t = EuclideanSpace.single 0 1 ∧ w t = EuclideanSpace.single 1 1 := fun t ht => by
    constructor
    · simpa [blockMap_apply] using (hG t (EuclideanSpace.single 0 1)).symm.trans (ht _)
    · simpa [blockMap_apply] using (hG t (EuclideanSpace.single 1 1)).symm.trans (ht _)
  have hu' : ∀ i, ContDiff ℝ ∞ fun t => u t i := fun i => contDiff_euclidean.1 hu i
  have hw' : ∀ i, ContDiff ℝ ∞ fun t => w t i := fun i => contDiff_euclidean.1 hw i
  have hδ : ∀ t, 0 < planeDet (u t) (w t) := by
    intro t
    have hc : Continuous fun t => planeDet (u t) (w t) :=
      ((hu' 0).mul (hw' 1) |>.sub ((hu' 1).mul (hw' 0))).continuous
    by_contra ht
    have hone : planeDet (u 0) (w 0) = 1 := by
      rw [(hcol 0 h₀).1, (hcol 0 h₀).2]
      simp [planeDet]
    obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ 0)
      hc.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 ht, hone ▸ zero_le_one⟩)
    exact hδ0 z hz
  have hne : ∀ t, u t 0 ≠ 0 ∨ u t 1 ≠ 0 := fun t => by
    by_contra hc
    push Not at hc
    exact hδ0 t (by simp [planeDet, hc.1, hc.2])
  obtain ⟨θ, hθ, hθeq⟩ := Skein.exists_contDiff_angle (hu' 0) (hu' 1) hne
  have hint : ∀ t : ℝ, (∀ x, G.toFun t x = x) → ∃ m : ℤ, θ t = 2 * π * m := fun t ht => by
    obtain ⟨r, hr, e0, e1⟩ := hθeq t
    rw [(hcol t ht).1] at e0 e1
    simp at e0 e1
    have hc : cos (θ t) ^ 2 = 1 := by
      simpa [e1.resolve_left hr.ne'] using sin_sq_add_cos_sq (θ t)
    obtain ⟨m, hm⟩ := (cos_eq_one_iff (θ t)).1 (by
      rcases sq_eq_one_iff.1 hc with h1 | h1
      · exact h1
      · rw [h1] at e0; linarith)
    exact ⟨m, by linarith⟩
  obtain ⟨m, hm⟩ := hint 0 h₀
  obtain ⟨k, hk⟩ := hint 1 h₁
  set ρ : ℝ → ℝ := Real.smoothTransition with hρ
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hρI : ∀ s, ρ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let uu : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 - ρ p.1) • u p.2 + ρ p.1 • turnColumn (θ p.2)
  let ww : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 - ρ p.1) • w p.2 + ρ p.1 • turnColumn' (θ p.2)
  have hcols : ContDiff ℝ ∞ turnColumn ∧ ContDiff ℝ ∞ turnColumn' := by
    constructor <;> rw [contDiff_euclidean] <;> intro i <;> fin_cases i <;>
      simp [turnColumn, turnColumn'] <;> fun_prop
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => 1 - ρ p.1 := contDiff_const.sub (hρs.comp contDiff_fst)
  have huu : ContDiff ℝ ∞ uu := (hh.smul (hu.comp contDiff_snd)).add
    ((hρs.comp contDiff_fst).smul (hcols.1.comp (hθ.comp contDiff_snd)))
  have hww : ContDiff ℝ ∞ ww := (hh.smul (hw.comp contDiff_snd)).add
    ((hρs.comp contDiff_fst).smul (hcols.2.comp (hθ.comp contDiff_snd)))
  have hinj : ∀ p : ℝ × ℝ, Injective (blockMap (uu p) (ww p)) := fun p => by
    refine injective_blockMap (ne_of_gt ?_)
    obtain ⟨r, hr, e0, e1⟩ := hθeq p.2
    set a := 1 - ρ p.1 with ha
    set b := ρ p.1 with hb
    have hab : 0 ≤ a ∧ 0 ≤ b := ⟨sub_nonneg.2 (hρI p.1).2, (hρI p.1).1⟩
    have key : planeDet (uu p) (ww p) =
        (a * r + b) * (a * (planeDet (u p.2) (w p.2) / r) + b) := by
      simp [planeDet, uu, ww, turnColumn, turnColumn', ← ha, ← hb, e0, e1]
      field_simp
      linear_combination b * (a * r + b) * sin_sq_add_cos_sq (θ p.2)
    rw [key]
    have hab1 : a + b = 1 := by rw [ha]; exact sub_add_cancel _ _
    rcases hab.2.eq_or_lt with h0 | h0
    · rw [← h0, show a = 1 by linarith]
      simp only [one_mul, add_zero]
      exact mul_pos hr (div_pos (hδ p.2) hr)
    · have h3 : 0 ≤ a * (planeDet (u p.2) (w p.2) / r) :=
        mul_nonneg hab.1 (div_nonneg (hδ p.2).le hr.le)
      have h4 : 0 ≤ a * r := mul_nonneg hab.1 hr.le
      exact mul_pos (add_pos_of_nonneg_of_pos h4 h0) (add_pos_of_nonneg_of_pos h3 h0)
  let H := SpaceMotion.linear (fun p => blockMap (uu p) (ww p)) (contDiff_blockMap huu hww) hinj
  let T := turnMotion.reparam θ hθ
  have hT0 : ∀ x, T.toFun 0 x = x := fun x => by
    show axisTurn (θ 0) x = x
    rw [hm, axisTurn_of_int]
  have hT1 : ∀ x, T.toFun 1 x = x := fun x => by
    show axisTurn (θ 1) x = x
    rw [hk, axisTurn_of_int]
  have hend : ∀ t : ℝ, (∀ x, G.toFun t x = x) → (∀ x, T.toFun t x = x) → ∀ s x,
      H.toFun (s, t) x = x := fun t hGt hTt s x => by
    have e : H.toFun (s, t) x = (1 - ρ s) • G.toFun t x + ρ s • T.toFun t x := by
      show blockMap (uu (s, t)) (ww (s, t)) x =
        (1 - ρ s) • G.toFun t x + ρ s • blockMap (turnColumn (θ t)) (turnColumn' (θ t)) x
      rw [hG, blockMap_apply, blockMap_apply, blockMap_apply]
      simp only [uu, ww]
      module
    rw [e, hGt, hTt, ← add_smul, sub_add_cancel, one_smul]
  rw [segTo_motion_square G T H
    (fun t x => by simp [H, SpaceMotion.linear, uu, ww, hG, hρ])
    (fun t x => by simp [T, H, SpaceMotion.linear, SpaceMotion.reparam, turnMotion, axisTurn, uu,
      ww, hρ])
    (fun s => hend 0 h₀ hT0 s) (fun s => H.move_eq_self M (hend 1 h₁ hT1 s))
    _ _ (T.move_eq_self M hT0) (T.move_eq_self M hT1)]
  let L : SpaceMotion ℝ := turnMotion.reparam (fun t => θ 0 + t • (θ 1 - θ 0))
    (contDiff_const.add (contDiff_id.smul contDiff_const))
  let K : SpaceMotion (ℝ × ℝ) := turnMotion.reparam
    (fun p => (1 - p.1) * θ p.2 + p.1 * (θ 0 + p.2 • (θ 1 - θ 0)))
    (((contDiff_const.sub contDiff_fst).mul (hθ.comp contDiff_snd)).add
      (contDiff_fst.mul (contDiff_const.add (contDiff_snd.smul contDiff_const))))
  rw [segTo_motion_square T L K (fun t x => by simp [T, K, SpaceMotion.reparam])
    (fun t x => by simp [L, K, SpaceMotion.reparam])
    (fun s x => by
      show axisTurn ((1 - s) * θ 0 + s * (θ 0 + (0 : ℝ) • (θ 1 - θ 0))) x = x
      rw [zero_smul, add_zero, ← add_mul, sub_add_cancel, one_mul, hm, axisTurn_of_int])
    (fun s => K.move_eq_self M fun x => by
      show axisTurn ((1 - s) * θ 1 + s * (θ 0 + (1 : ℝ) • (θ 1 - θ 0))) x = x
      rw [one_smul, add_sub_cancel, ← add_mul, sub_add_cancel, one_mul, hk, axisTurn_of_int])
    _ _ (L.move_eq_self M fun x => by simp [L, SpaceMotion.reparam, turnMotion,
      SpaceMotion.linear, hm, axisTurn_of_int])
    (L.move_eq_self M fun x => by simp [L, SpaceMotion.reparam, turnMotion, SpaceMotion.linear,
      hk, axisTurn_of_int])]
  refine (segTo_motion_congr L turnMotion (2 * π * m) (2 * π * k) (fun t x => ?_) _ _
    (turnMotion_move_int M m) (turnMotion_move_int M k)).trans (h.segTo_int M m k)
  show axisTurn (θ 0 + t • (θ 1 - θ 0)) x = axisTurn _ x
  rw [hm, hk]

/-- **Loops of linear maps are forgotten.** -/
theorem segTo_linear_loop (h : ForgetsTurns Ψ) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (D : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hD : ContDiff ℝ ∞ D)
    (hinj : ∀ t, Injective (D t)) (h₀ : D 0 = ContinuousLinearMap.id ℝ _)
    (h₁ : D 1 = ContinuousLinearMap.id ℝ _) :
    Ψ.segTo ((SpaceMotion.linear D hD hinj).isLinkFamily_move M) 0 1
      (SpaceMotion.move_eq_self _ M fun x => by simp [SpaceMotion.linear, h₀])
      (SpaceMotion.move_eq_self _ M fun x => by simp [SpaceMotion.linear, h₁]) = 𝟙 _ := by
  set v : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => D t axisVec with hv
  have hvs : ContDiff ℝ ∞ v := hD.clm_apply contDiff_const
  have hv0 : ∀ t, v t ≠ 0 := fun t h0 => by
    have := hinj t (h0.trans (map_zero (D t)).symm)
    simpa [axisVec] using congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 2) this
  obtain ⟨p, hp, -, hpmiss⟩ := GeneralPosition.exists_mem_sphere_notMem_range (F := ℝ)
    (G := fun (_ : Unit) t => ‖v t‖⁻¹ • v t)
    (fun _ => (((hvs.norm ℝ hv0).inv fun t => norm_ne_zero_iff.2 (hv0 t)).smul hvs).of_le (by simp))
    (by rw [Module.finrank_self, finrank_euclideanSpace_fin]; norm_num) (x := axisVec) norm_axisVec
    one_pos
  have hq : ‖-p‖ = 1 := by rw [norm_neg, hp]
  have hoff : ∀ t, IsOffRay (-p) (v t) := fun t r hr e => by
    rw [neg_neg] at e
    refine hpmiss () ⟨t, ?_⟩
    have hnorm : ‖v t‖ = r := by rw [e, norm_smul, hp, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
    have hr0 : r ≠ 0 := fun h0 => hv0 t (by rw [e, h0, zero_smul])
    show ‖v t‖⁻¹ • v t = p
    rw [hnorm, e, inv_smul_smul₀ hr0]
  set ρ : ℝ → ℝ := Real.smoothTransition with hρ
  let va : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => v x.2 + ρ x.1 • (-p - v x.2)
  have hρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have hva : ContDiff ℝ ∞ va := (hvs.comp contDiff_snd).add
    ((hρs.comp contDiff_fst).smul (contDiff_const.sub (hvs.comp contDiff_snd)))
  have hvaoff : ∀ x, IsOffRay (-p) (va x) := fun x => (hoff x.2).segment hq
    ⟨Real.smoothTransition.nonneg x.1, Real.smoothTransition.le_one x.1⟩
  have hbase : ContDiff ℝ ∞ fun x : ℝ × ℝ => va (x.1, 0) :=
    hva.comp (contDiff_fst.prodMk contDiff_const)
  let Z : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    (axisSwing (-p) (v 0)).comp ((axisSwingInv (-p) (v t)).comp (D t))
  let F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun x =>
    (axisSwing (-p) (va x)).comp ((axisSwingInv (-p) (va (x.1, 0))).comp (Z x.2))
  have hZs : ContDiff ℝ ∞ Z :=
    contDiff_const.clm_comp ((contDiff_axisSwingInv hvs hoff).clm_comp hD)
  have hF : ContDiff ℝ ∞ F := (contDiff_axisSwing hva hvaoff).clm_comp
    ((contDiff_axisSwingInv hbase fun x => hvaoff _).clm_comp (hZs.comp contDiff_snd))
  have hsw : ∀ {w : EuclideanSpace ℝ (Fin 3)}, IsOffRay (-p) w →
      Injective (axisSwing (-p) w) ∧ Injective (axisSwingInv (-p) w) := fun hw =>
    ⟨LeftInverse.injective (axisSwingInv_axisSwing hq hw),
      LeftInverse.injective (axisSwing_axisSwingInv hq hw)⟩
  have hZinj : ∀ t, Injective (Z t) := fun t =>
    (hsw (hoff 0)).1.comp ((hsw (hoff t)).2.comp (hinj t))
  have hFinj : ∀ x, Injective (F x) := fun x =>
    (hsw (hvaoff x)).1.comp ((hsw (hvaoff _)).2.comp (hZinj x.2))
  have hend : ∀ t : ℝ, D t = ContinuousLinearMap.id ℝ _ →
      v t = v 0 ∧ (∀ x, Z t x = x) ∧ ∀ s x, F (s, t) x = x := fun t ht => by
    have hvt : v t = v 0 := by simp [hv, ht, h₀]
    have hZt : ∀ x, Z t x = x := fun x => by
      simp [Z, ht, hvt, axisSwing_axisSwingInv hq (hoff 0)]
    refine ⟨hvt, hZt, fun s x => ?_⟩
    have hvs' : va (s, t) = va (s, 0) := by simp [va, hvt]
    simp [F, hZt, hvs', axisSwing_axisSwingInv hq (hvaoff _)]
  have hZax : ∀ t, Z t axisVec = axisVec := fun t => by
    have e : axisSwingInv (-p) (v t) (v t) = -p := by
      conv_lhs => arg 2; rw [← axisSwing_self hq (hoff t)]
      rw [axisSwingInv_axisSwing hq (hoff t)]
    show axisSwing (-p) (v 0) (axisSwingInv (-p) (v t) (v t)) = axisVec
    rw [e, axisSwing_self hq (hoff 0)]
    simp [hv, h₀]
  rw [segTo_motion_square (SpaceMotion.linear D hD hinj) (SpaceMotion.linear Z hZs hZinj)
    (SpaceMotion.linear F hF hFinj)
    (fun t x => by simp [SpaceMotion.linear, F, Z, va, hρ, axisSwingInv_axisSwing hq (hoff 0),
      axisSwing_axisSwingInv hq (hoff t)])
    (fun t x => by
      have e : va (1, 0) = va (1, t) := by simp [va, hρ]
      simp [SpaceMotion.linear, F, e, axisSwing_axisSwingInv hq (hvaoff (1, t))])
    (hend 0 h₀).2.2 (fun s => SpaceMotion.move_eq_self _ M ((hend 1 h₁).2.2 s))
    _ _ (SpaceMotion.move_eq_self _ M (hend 0 h₀).2.1)
    (SpaceMotion.move_eq_self _ M (hend 1 h₁).2.1)]
  exact segTo_block_loop h M _ (hZs.clm_apply contDiff_const) (hZs.clm_apply contDiff_const)
    (fun t x => congrArg (fun L : _ →L[ℝ] _ => L x) (eq_blockMap (hZax t)))
    (hend 0 h₀).2.1 (hend 1 h₁).2.1

/-- **Two paths of linear maps with the same ends move a link alike.** -/
theorem segTo_linear_eq (h : ForgetsTurns Ψ) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (D D' : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) (hD : ContDiff ℝ ∞ D)
    (hD' : ContDiff ℝ ∞ D') (hinj : ∀ t, Injective (D t)) (hinj' : ∀ t, Injective (D' t))
    (h₀ : D 0 = ContinuousLinearMap.id ℝ _) (h₀' : D' 0 = ContinuousLinearMap.id ℝ _)
    (h₁ : D 1 = D' 1) (hM : (SpaceMotion.linear D hD hinj).move M 1 = M')
    (hM' : (SpaceMotion.linear D' hD' hinj').move M 1 = M') :
    Ψ.segTo ((SpaceMotion.linear D hD hinj).isLinkFamily_move M) 0 1
        (SpaceMotion.move_eq_self _ M fun x => by simp [SpaceMotion.linear, h₀]) hM =
      Ψ.segTo ((SpaceMotion.linear D' hD' hinj').isLinkFamily_move M) 0 1
        (SpaceMotion.move_eq_self _ M fun x => by simp [SpaceMotion.linear, h₀']) hM' := by
  have hbij : ∀ t, Bijective (D t) := fun t =>
    ⟨hinj t, LinearMap.surjective_of_injective (f := (D t).toLinearMap) (hinj t)⟩
  let e : ∀ t, EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    (LinearEquiv.ofBijective (D t).toLinearMap (hbij t)).toContinuousLinearEquiv
  have he : ∀ t, ((e t : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) = D t :=
    fun t => ContinuousLinearMap.ext fun x => rfl
  let E : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    ((e t).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp (D' t)
  have hE : ContDiff ℝ ∞ E := by
    have hi : ∀ t, ((e t).symm : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) =
        ContinuousLinearMap.inverse (D t) := fun t => by
      rw [← he t, ContinuousLinearMap.inverse_equiv]
    have hs : ContDiff ℝ ∞ fun t => ContinuousLinearMap.inverse (D t) :=
      contDiff_iff_contDiffAt.2 fun t =>
        (he t ▸ contDiffAt_map_inverse (e t)).comp t hD.contDiffAt
    exact ((funext hi : (fun t => ((e t).symm :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))) = _) ▸ hs).clm_comp hD'
  have hDE : ∀ t x, D t (E t x) = D' t x := fun t x => (e t).apply_symm_apply (D' t x)
  have hE0 : ∀ t, D t = D' t → E t = ContinuousLinearMap.id ℝ _ := fun t ht =>
    ContinuousLinearMap.ext fun x => (e t).symm_apply_eq.2 (by simp [← ht, ← he])
  have hEinj : ∀ t, Injective (E t) := fun t => (e t).symm.injective.comp (hinj' t)
  let GD := SpaceMotion.linear D hD hinj
  let GE := SpaceMotion.linear E hE hEinj
  let H : SpaceMotion (ℝ × ℝ) := SpaceMotion.comp GD GE
  have hE00 := hE0 0 (h₀.trans h₀'.symm)
  have hE11 := hE0 1 h₁
  have p00 : H.move M (0, 0) = M := H.move_eq_self M fun x => by
    simp [H, GD, GE, SpaceMotion.comp, SpaceMotion.linear, hE00, h₀]
  have p01 : H.move M (0, 1) = M := H.move_eq_self M fun x => by
    simp [H, GD, GE, SpaceMotion.comp, SpaceMotion.linear, hE11, h₀]
  have p11 : H.move M (1, 1) = M' := (H.move_congr (SpaceMotion.linear D hD hinj) M
    (p := (1, 1)) (p' := 1) fun x => by
      simp [H, GD, GE, SpaceMotion.comp, SpaceMotion.linear, hE11]).trans hM
  rw [segTo_motion_congr (SpaceMotion.linear D' hD' hinj') H (0, 0) (1, 1)
      (fun t x => by simp [H, GD, GE, SpaceMotion.comp, SpaceMotion.linear, hDE]) _ hM' p00 p11,
    ← Ψ.segTo_comp _ p00 p01 p11,
    ← segTo_motion_congr GE H (0, 0) (0, 1)
      (fun t x => by simp [H, GD, GE, SpaceMotion.comp, SpaceMotion.linear, h₀])
      (GE.move_eq_self M fun x => by simp [GE, SpaceMotion.linear, hE00])
      (GE.move_eq_self M fun x => by simp [GE, SpaceMotion.linear, hE11]) p00 p01,
    segTo_linear_loop h M E hE hEinj hE00 hE11, Category.id_comp]
  exact segTo_motion_congr GD H (0, 1) (1, 1)
    (fun t x => by simp [H, GD, GE, SpaceMotion.comp, SpaceMotion.linear, hE11]) _ hM p01 p11

/-- The linear parts of a motion at the origin. -/
def SpaceMotion.linearPart (G : SpaceMotion ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  fderiv ℝ (G.toFun t) 0

theorem SpaceMotion.injective_linearPart (G : SpaceMotion ℝ) (t : ℝ) :
    Injective (G.linearPart t) :=
  G.fderiv_injective' t 0

theorem SpaceMotion.contDiff_linearPart (G : SpaceMotion ℝ) : ContDiff ℝ ∞ G.linearPart :=
  ContDiff.fderiv (f := G.toFun) (g := fun _ => (0 : EuclideanSpace ℝ (Fin 3))) G.contDiff'
    contDiff_const (by simp)

/-- **Two motions with the same ends move a link alike.** -/
theorem segTo_motion_eq (h : ForgetsTurns Ψ) (M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    {M' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (G G' : SpaceMotion ℝ)
    (h₀ : ∀ x, G.toFun 0 x = x) (h₀' : ∀ x, G'.toFun 0 x = x)
    (h₁ : ∀ x, G.toFun 1 x = G'.toFun 1 x) (hM : G.move M 1 = M') (hM' : G'.move M 1 = M') :
    Ψ.segTo (G.isLinkFamily_move M) 0 1 (G.move_eq_self M h₀) hM =
      Ψ.segTo (G'.isLinkFamily_move M) 0 1 (G'.move_eq_self M h₀') hM' := by
  have split : ∀ (K : SpaceMotion ℝ) (k₀ : ∀ x, K.toFun 0 x = x) (kM : K.move M 1 = M')
      (N : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
      (hN : (SpaceMotion.linear K.linearPart K.contDiff_linearPart
        K.injective_linearPart).move M 1 = N)
      (hN' : K.shrink.move M (0, 1) = N),
      Ψ.segTo (K.isLinkFamily_move M) 0 1 (K.move_eq_self M k₀) kM =
        Ψ.segTo ((SpaceMotion.linear K.linearPart K.contDiff_linearPart
            K.injective_linearPart).isLinkFamily_move M) 0 1
          (SpaceMotion.move_eq_self _ M fun x => by
            simp [SpaceMotion.linear, SpaceMotion.linearPart, funext k₀]) hN ≫
        Ψ.segTo (K.shrink.isLinkFamily_move M) (0, 1) (1, 1) hN'
          ((SpaceMotion.move_congr _ _ M fun x => K.shrink_one 1 x).trans kM) := by
    intro K k₀ kM N hN hN'
    have hid : K.toFun 0 = id := funext k₀
    have q00 : ∀ s : ℝ, K.shrink.move M (s, 0) = M := fun s =>
      K.shrink.move_eq_self M (K.shrink_of_eq_id hid s)
    have q11 : K.shrink.move M (1, 1) = M' :=
      (SpaceMotion.move_congr _ _ M fun x => K.shrink_one 1 x).trans kM
    rw [segTo_motion_congr K K.shrink (1, 0) (1, 1)
        (fun t x => by simpa using (K.shrink_one t x).symm) _ kM (q00 1) q11,
      segTo_motion_congr (SpaceMotion.linear K.linearPart K.contDiff_linearPart _) K.shrink
        (0, 0) (0, 1) (fun t x => by
          simpa [SpaceMotion.linear, SpaceMotion.linearPart] using (K.shrink_zero t x).symm)
        _ hN (q00 0) hN',
      Ψ.segTo_comp _ (q00 0) hN' q11, ← Ψ.segTo_comp _ (q00 0) (q00 1) q11]
    rw [Ψ.segTo_congr (K.shrink.isLinkFamily_move M) (K.shrink.isLinkFamily_move M)
      (a' := ((1 : ℝ), (0 : ℝ))) (b' := (1, 0)) (fun s => by
        simpa using (q00 s).trans (q00 1).symm) (q00 0) (q00 1) (q00 1) (q00 1),
      Ψ.segTo_self, Category.id_comp]
  have hfun : G.toFun 1 = G'.toFun 1 := funext h₁
  have hl : G.linearPart 1 = G'.linearPart 1 := by simp [SpaceMotion.linearPart, hfun]
  let N := (SpaceMotion.linear G.linearPart G.contDiff_linearPart G.injective_linearPart).move M 1
  have hN : (SpaceMotion.linear G'.linearPart G'.contDiff_linearPart
      G'.injective_linearPart).move M 1 = N :=
    SpaceMotion.move_congr _ _ M fun x => congrArg (fun L : _ →L[ℝ] _ => L x) hl.symm
  rw [split G h₀ hM N rfl (SpaceMotion.move_congr _ _ M fun x => G.shrink_zero 1 x),
    split G' h₀' hM' N hN
      ((SpaceMotion.move_congr _ _ M fun x => G'.shrink_zero 1 x).trans hN)]
  congr 1
  · exact segTo_linear_eq h M _ _ _ _ _ _ (by simp [SpaceMotion.linearPart, funext h₀])
      (by simp [SpaceMotion.linearPart, funext h₀']) hl rfl hN
  · refine Ψ.segTo_congr _ _ (fun s => SpaceMotion.move_congr _ _ M fun x => ?_) _ _ _ _
    show G.shrinkFun _ x = G'.shrinkFun _ x
    simp [SpaceMotion.shrinkFun, SpaceMotion.meanDeriv, hfun]

end Lasagna

end
