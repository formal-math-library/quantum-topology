/-
Transitions of corner parametrisations.
-/
import Canon.Lemmas.Jacobi.Compactification.Slice
import Canon.Lemmas.Jacobi.Invariance.Orthant
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Transitions of corner parametrisations

Two parametrisations of a set by open parts of orthants differ by a map whose derivative is
invertible and sends inward directions to inward directions.  So the numbers of vanishing
coordinates agree.

## Main definitions

* `Jacobi.Invariance.CornerChart`

## Main results

* `Jacobi.Invariance.CornerChart.exists_chart`
* `Jacobi.Invariance.CornerChart.card_zero_le`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Compactification (CornerSlice)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : Type*} [Fintype H] {C : Set V}

/-- A parametrisation of a part of a set by a convex open part of the orthant. -/
structure CornerChart (H : Type*) [Fintype H] (C : Set V) where
  /-- The coordinates. -/
  g : V → H → ℝ
  /-- The parametrisation. -/
  e : (H → ℝ) → V
  /-- The part of the space described. -/
  O : Set V
  /-- The coordinates used. -/
  U : Set (H → ℝ)
  isOpen_O : IsOpen O
  isOpen_U : IsOpen U
  convex_U : Convex ℝ U
  contDiffOn_g : ContDiffOn ℝ ∞ g O
  contDiffOn_e : ContDiffOn ℝ ∞ e U
  g_mem : ∀ z ∈ C ∩ O, g z ∈ U ∧ g z ∈ orthant H
  e_g : ∀ z ∈ C ∩ O, e (g z) = z
  e_mem : ∀ w ∈ U, w ∈ orthant H → e w ∈ C ∩ O ∧ g (e w) = w

namespace CornerChart

/-- A parametrisation about a point gives a convex one in named coordinates. -/
theorem exists_chart {n : ℕ} {z₀ : V} (hz₀ : z₀ ∈ C) (S : CornerSlice n C z₀) (idx : H ≃ Fin n) :
    ∃ K : CornerChart H C, z₀ ∈ K.O ∧ K.O ⊆ S.O ∧ ∀ z h, K.g z h = S.g z (idx h) := by
  set toH : EuclideanSpace ℝ (Fin n) → H → ℝ := fun w h => w (idx h)
  set fromH : (H → ℝ) → EuclideanSpace ℝ (Fin n) := fun x =>
    (WithLp.equiv 2 _).symm fun i => x (idx.symm i)
  have h1 : ∀ w, fromH (toH w) = w := fun w => by ext i; simp [toH, fromH]
  have h2 : ∀ x, toH (fromH x) = x := fun x => by funext h; simp [toH, fromH]
  have ht : ContDiff ℝ ∞ toH := contDiff_pi.2 fun h => by
    simp only [toH]
    fun_prop
  have hf : ContDiff ℝ ∞ fromH := contDiff_euclidean.2 fun i => by
    simp only [fromH, WithLp.equiv_symm_apply, PiLp.toLp_apply]
    fun_prop
  obtain ⟨hU₀, -⟩ := S.g_mem z₀ ⟨hz₀, S.mem_O⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    ((S.isOpen_U.preimage hf.continuous).mem_nhds
      (show toH (S.g z₀) ∈ fromH ⁻¹' S.U by rwa [mem_preimage, h1]))
  set B := Metric.ball (toH (S.g z₀)) δ
  have hO : IsOpen (S.O ∩ (fun z => toH (S.g z)) ⁻¹' B) :=
    ((ht.comp_contDiffOn S.contDiffOn_g).continuousOn).isOpen_inter_preimage S.isOpen_O
      Metric.isOpen_ball
  refine ⟨{
    g := fun z => toH (S.g z)
    e := fun x => S.e (fromH x)
    O := S.O ∩ (fun z => toH (S.g z)) ⁻¹' B
    U := B
    isOpen_O := hO
    isOpen_U := Metric.isOpen_ball
    convex_U := convex_ball _ _
    contDiffOn_g := (ht.comp_contDiffOn S.contDiffOn_g).mono inter_subset_left
    contDiffOn_e := S.contDiffOn_e.comp hf.contDiffOn hball
    g_mem := fun z hz => ⟨hz.2.2, fun h => (S.g_mem z ⟨hz.1, hz.2.1⟩).2 _⟩
    e_g := fun z hz => by
      simp only [h1]
      exact S.e_g z ⟨hz.1, hz.2.1⟩
    e_mem := fun w hw hpos => ?_ }, ⟨S.mem_O, Metric.mem_ball_self hδ⟩, inter_subset_left, fun _ _ => rfl⟩
  obtain ⟨⟨hC, hO'⟩, hg⟩ := S.e_mem _ (hball hw) fun i => by simpa [fromH] using hpos _
  have he : toH (S.g (S.e (fromH w))) = w := by rw [hg, h2]
  exact ⟨⟨hC, hO', by rw [mem_preimage, he]; exact hw⟩, he⟩

variable (K L : CornerChart H C)

omit [Fintype H] in
theorem convex_orthant : Convex ℝ (orthant H) := fun x hx y hy a b ha hb _ i => by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))

theorem uniqueDiffWithinAt_orthant {x : H → ℝ} (hx : x ∈ orthant H) :
    UniqueDiffWithinAt ℝ (orthant H) x := by
  refine uniqueDiffWithinAt_convex convex_orthant ⟨fun _ => 1, ?_⟩ (subset_closure hx)
  refine interior_maximal (t := {y : H → ℝ | ∀ i, 0 < y i}) (fun y hy i => (hy i).le) ?_
    fun _ => one_pos
  simp only [ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

/-- The transition between two parametrisations. -/
def transition (x : H → ℝ) : H → ℝ := L.g (K.e x)

/-- The facts about a transition at a common point. -/
theorem transition_facts {x : H → ℝ} (hx : x ∈ K.U) (hxp : x ∈ orthant H) (hL : K.e x ∈ L.O) :
    DifferentiableAt ℝ (K.transition L) x ∧ K.transition L x ∈ L.U ∧
      K.transition L x ∈ orthant H ∧ L.e (K.transition L x) = K.e x ∧
      L.transition K (K.transition L x) = x := by
  have hC := (K.e_mem x hx hxp).1.1
  refine ⟨?_, (L.g_mem _ ⟨hC, hL⟩).1, (L.g_mem _ ⟨hC, hL⟩).2, L.e_g _ ⟨hC, hL⟩, ?_⟩
  · exact ((L.contDiffOn_g.contDiffAt (L.isOpen_O.mem_nhds hL)).comp x
      (K.contDiffOn_e.contDiffAt (K.isOpen_U.mem_nhds hx))).differentiableAt (by simp)
  · show K.g (L.e (L.g (K.e x))) = x
    rw [L.e_g _ ⟨hC, hL⟩, (K.e_mem x hx hxp).2]

/-- The derivatives of opposite transitions are inverse. -/
theorem fderiv_transition_left_inverse {x : H → ℝ} (hx : x ∈ K.U) (hxp : x ∈ orthant H)
    (hL : K.e x ∈ L.O) (v : H → ℝ) :
    fderiv ℝ (L.transition K) (K.transition L x) (fderiv ℝ (K.transition L) x v) = v := by
  obtain ⟨hd, hy, hyp, hey, -⟩ := K.transition_facts L hx hxp hL
  have hK : L.e (K.transition L x) ∈ K.O := hey ▸ (K.e_mem x hx hxp).1.2
  obtain ⟨hd', -, -, -, -⟩ := L.transition_facts K hy hyp hK
  have hcomp := (hd'.hasFDerivAt.comp x hd.hasFDerivAt).hasFDerivWithinAt (s := orthant H)
  have hid : HasFDerivWithinAt (fun x => x) (ContinuousLinearMap.id ℝ (H → ℝ)) (orthant H) x :=
    (hasFDerivAt_id x).hasFDerivWithinAt
  have hopen : IsOpen (K.U ∩ K.e ⁻¹' L.O) :=
    K.contDiffOn_e.continuousOn.isOpen_inter_preimage K.isOpen_U L.isOpen_O
  have heq : L.transition K ∘ K.transition L =ᶠ[𝓝[orthant H] x] fun x => x := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds ⟨hx, hL⟩)]
      with y hy₁ hy₂
    exact (K.transition_facts L hy₂.1 hy₁ hy₂.2).2.2.2.2
  have h := (uniqueDiffWithinAt_orthant hxp).eq hcomp
    (hid.congr_of_eventuallyEq heq (heq.eq_of_nhdsWithin hxp))
  exact DFunLike.congr_fun h v

/-- A transition sends inward directions to inward directions. -/
theorem fderiv_transition_inward {x : H → ℝ} (hx : x ∈ K.U) (hxp : x ∈ orthant H)
    (hL : K.e x ∈ L.O) {i : H} (hi : K.transition L x i = 0) {v : H → ℝ}
    (hv : ∀ k, x k = 0 → 0 ≤ v k) : 0 ≤ fderiv ℝ (K.transition L) x v i := by
  obtain ⟨hd, -⟩ := K.transition_facts L hx hxp hL
  obtain ⟨r, hr, hrv⟩ : ∃ r : ℝ, 0 < r ∧ x + r • v ∈ orthant H := by
    have hev : ∀ k, ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 ≤ x k + r * v k := fun k => by
      rcases eq_or_lt_of_le (hxp k) with h | h
      · exact eventually_nhdsWithin_of_forall fun r hr => by
          simpa [← h] using mul_nonneg (le_of_lt hr) (hv k h.symm)
      · have hc : Continuous fun r : ℝ => x k + r * v k := by fun_prop
        exact nhdsWithin_le_nhds (Eventually.mono
          (hc.continuousAt.eventually (isOpen_Ioi.mem_nhds (by simpa using h))) fun r hr => hr.le)
    obtain ⟨r, hr, hr'⟩ := ((eventually_all.2 hev).and self_mem_nhdsWithin).exists
    exact ⟨r, hr', hr⟩
  have hmin : IsLocalMinOn (fun y => K.transition L y i) (orthant H) x := by
    have hopen : IsOpen (K.U ∩ K.e ⁻¹' L.O) :=
      K.contDiffOn_e.continuousOn.isOpen_inter_preimage K.isOpen_U L.isOpen_O
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hopen.mem_nhds ⟨hx, hL⟩)]
      with y hy₁ hy₂
    rw [hi]
    exact (K.transition_facts L hy₂.1 hy₁ hy₂.2).2.2.1 i
  have hf : HasFDerivWithinAt (fun y => K.transition L y i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (K.transition L) x)) (orthant H) x :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : H => ℝ) i).hasFDerivAt).comp x
      hd.hasFDerivAt).hasFDerivWithinAt
  have h := hmin.hasFDerivWithinAt_nonneg hf (mem_posTangentConeAt_of_segment_subset
    (y := r • v) (convex_orthant.segment_subset hxp hrv))
  rw [ContinuousLinearMap.comp_apply, map_smul, ContinuousLinearMap.proj_apply, Pi.smul_apply,
    smul_eq_mul] at h
  exact nonneg_of_mul_nonneg_right h hr

/-- A vanishing new coordinate varies only with the vanishing old ones. -/
theorem fderiv_transition_of_ne {x : H → ℝ} (hx : x ∈ K.U) (hxp : x ∈ orthant H)
    (hL : K.e x ∈ L.O) {i : H} (hi : K.transition L x i = 0) {v : H → ℝ}
    (hv : ∀ k, x k = 0 → v k = 0) : fderiv ℝ (K.transition L) x v i = 0 := by
  have h1 := K.fderiv_transition_inward L hx hxp hL hi fun k hk => (hv k hk).ge
  have h2 := K.fderiv_transition_inward L hx hxp hL hi (v := -v) fun k hk => by simp [hv k hk]
  rw [map_neg, Pi.neg_apply] at h2
  linarith

/-- **The number of vanishing coordinates does not grow.** -/
theorem card_zero_le {x : H → ℝ} (hx : x ∈ K.U) (hxp : x ∈ orthant H) (hL : K.e x ∈ L.O) :
    (Finset.univ.filter fun i => K.transition L x i = 0).card ≤
      (Finset.univ.filter fun k => x k = 0).card := by
  set A := fderiv ℝ (K.transition L) x
  obtain ⟨-, hy, hyp, hey, hback⟩ := K.transition_facts L hx hxp hL
  have hK : L.e (K.transition L x) ∈ K.O := hey ▸ (K.e_mem x hx hxp).1.2
  have hright : ∀ w, A (fderiv ℝ (L.transition K) (K.transition L x) w) = w := fun w => by
    have h := L.fderiv_transition_left_inverse K hy hyp hK w
    rwa [hback] at h
  let f : ({k // x k = 0} → ℝ) →ₗ[ℝ] ({i // K.transition L x i = 0} → ℝ) :=
    { toFun := fun v i => A (fun k => if h : x k = 0 then v ⟨k, h⟩ else 0) i.1
      map_add' := fun v v' => by
        funext i
        rw [Pi.add_apply, ← Pi.add_apply (A _) (A _), ← map_add]
        refine congrFun (congrArg A (funext fun k => ?_)) _
        simp only [Pi.add_apply]
        split <;> simp
      map_smul' := fun c v => by
        funext i
        rw [RingHom.id_apply, Pi.smul_apply, ← Pi.smul_apply c (A _), ← map_smul]
        refine congrFun (congrArg A (funext fun k => ?_)) _
        simp only [Pi.smul_apply]
        split <;> simp }
  have hf : Function.Surjective f := fun w => by
    set v := fderiv ℝ (L.transition K) (K.transition L x)
      (fun i => if h : K.transition L x i = 0 then w ⟨i, h⟩ else 0)
    refine ⟨fun k => v k.1, funext fun i => ?_⟩
    show A (fun k => if x k = 0 then v k else 0) i.1 = w i
    have hsplit : (fun k => if x k = 0 then v k else 0) =
        v - fun k => if x k = 0 then 0 else v k := by
      funext k
      simp only [Pi.sub_apply]
      split <;> simp
    rw [hsplit, map_sub, Pi.sub_apply,
      K.fderiv_transition_of_ne L hx hxp hL i.2 (v := fun k => if x k = 0 then 0 else v k)
        (fun k hk => by simp [hk]), sub_zero, hright]
    simp [i.2]
  have h := LinearMap.finrank_le_finrank_of_surjective hf
  rw [Module.finrank_pi, Module.finrank_pi, Fintype.card_subtype, Fintype.card_subtype] at h
  exact h

/-- The vanishing coordinates of two parametrisations are equally many. -/
theorem card_zero_eq {x : H → ℝ} (hx : x ∈ K.U) (hxp : x ∈ orthant H) (hL : K.e x ∈ L.O) :
    (Finset.univ.filter fun i => K.transition L x i = 0).card =
      (Finset.univ.filter fun k => x k = 0).card := by
  refine le_antisymm (K.card_zero_le L hx hxp hL) ?_
  obtain ⟨-, hy, hyp, hey, hback⟩ := K.transition_facts L hx hxp hL
  have h := L.card_zero_le K hy hyp (hey ▸ (K.e_mem x hx hxp).1.2)
  rwa [hback] at h

end CornerChart

end Jacobi.Invariance
