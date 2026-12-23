/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.GoldmanTuraev.Expansion.BasedCrossings
import Canon.Lemmas.FurtherTheory.GoldmanTuraev.BasedLoops.TransversePaths

/-!
# Pairs of based loops that cross transversally

Any two elements of the fundamental group of a planar surface are those of immersed loops, one at
the side point and one at the base point, that cross transversally.  So the crossings of such pairs
determine the double bracket.

## Main results

* `GoldmanTuraev.velocity_eq_deriv`: the velocity of a path given by a smooth map of the line.
* `GoldmanTuraev.exists_meetTransversally_element`: transverse pairs of immersed loops.
* `GoldmanTuraev.eq_of_forall_crossingSum`: at most one map is given by the crossings.
-/

open Filter Metric Set Topology
open scoped ContDiff unitInterval RealInnerProductSpace
open Diagram (planeDet)

noncomputable section

namespace GoldmanTuraev

open PlanarSurface

variable {n : ℕ} {P : PlanarSurface n} {p q : P.carrier} {γ : Path p q}
  {c : ℝ → EuclideanSpace ℝ (Fin 2)}

theorem extend_eq_of_forall (h : ∀ t : I, (γ t : EuclideanSpace ℝ (Fin 2)) = c t) :
    EqOn (fun u => (γ.extend u : EuclideanSpace ℝ (Fin 2))) c (Icc 0 1) := fun u hu => by
  show (γ.extend u : EuclideanSpace ℝ (Fin 2)) = c u
  rw [Path.extend_apply _ hu]
  exact h ⟨u, hu⟩

/-- The velocity of a path given by a smooth map of the line. -/
theorem velocity_eq_deriv (hc : ContDiff ℝ ∞ c)
    (h : ∀ t : I, (γ t : EuclideanSpace ℝ (Fin 2)) = c t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    velocity γ t = deriv c t := by
  rw [velocity, derivWithin_congr (extend_eq_of_forall h) (extend_eq_of_forall h ht)]
  exact ((hc.differentiable (by simp)) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

theorem isImmersedPath_of_deriv_ne_zero (hc : ContDiff ℝ ∞ c)
    (h : ∀ t : I, (γ t : EuclideanSpace ℝ (Fin 2)) = c t)
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, deriv c t ≠ 0) : IsImmersedPath γ :=
  ⟨hc.contDiffOn.congr (extend_eq_of_forall h), fun t => by
    rw [velocity_eq_deriv hc h t.2]
    exact himm t t.2⟩

theorem dist_sidePoint_centre (δ : ℝ) :
    dist (P.sidePoint δ : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius :=
  dist_circlePoint _ _ _ P.radius_pos.le

theorem dist_basePoint_centre :
    dist (P.basePoint : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius :=
  dist_circlePoint _ _ _ P.radius_pos.le

/-- For a small angle the side point is not the base point. -/
theorem sidePoint_ne_basePoint {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) :
    P.sidePoint δ ≠ P.basePoint := fun h => by
  have h' : circlePoint P.centre P.radius (P.baseAngle - δ) =
      circlePoint P.centre P.radius P.baseAngle := congrArg Subtype.val h
  have h2 := smul_right_injective _ P.radius_pos.ne' (add_left_cancel h')
  have hc : Real.cos (P.baseAngle - δ) = Real.cos P.baseAngle :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h2
  have hs : Real.sin (P.baseAngle - δ) = Real.sin P.baseAngle :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h2
  have h3 : Real.cos δ = 1 := by
    have h4 : Real.cos (P.baseAngle - (P.baseAngle - δ)) = 1 := by
      rw [Real.cos_sub, hc, hs, ← sq, ← sq, Real.cos_sq_add_sin_sq]
    simpa using h4
  exact h0.ne' ((Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith)).1 h3)

/-- A point of the interior is not on the outer circle. -/
theorem dist_ne_radius_of_mem_openPart {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P.openPart) :
    dist x P.centre ≠ P.radius :=
  (mem_ball.1 hx.1).ne

/-- A path with ends on the outer circle meets another one that runs in the interior between its
ends only at an inner parameter, if no ends agree. -/
theorem mem_Ioo_of_eq {p' q' : P.carrier} {γ' : Path p' q'}
    (hp : dist (p : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius)
    (hq : dist (q : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius)
    (hin : ∀ t : I, (t : ℝ) ∈ Ioo (0 : ℝ) 1 → (γ' t : EuclideanSpace ℝ (Fin 2)) ∈ P.openPart)
    {s t : I} (h : γ s = γ' t) (hne : s = 0 ∨ s = 1 → t = 0 ∨ t = 1 → γ s ≠ γ' t) :
    (s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have key : ∀ t : I, (t : ℝ) ∉ Ioo (0 : ℝ) 1 → t = 0 ∨ t = 1 := fun t ht => by
    rcases eq_or_lt_of_le t.2.1 with h' | h'
    · exact .inl (Subtype.ext h'.symm)
    · exact .inr (Subtype.ext (t.2.2.antisymm (not_lt.1 fun h'' => ht ⟨h', h''⟩)))
  by_contra hs
  refine hne (key s hs) (key t fun ht => dist_ne_radius_of_mem_openPart (hin t ht) ?_) h
  rcases key s hs with rfl | rfl
  · rw [← h, γ.source, hp]
  · rw [← h, γ.target, hq]

theorem localSign_ne_zero {p' q' : P.carrier} {γ' : Path p' q'} {s t : ℝ}
    (h : planeDet (velocity γ s) (velocity γ' t) ≠ 0) : localSign γ γ' s t ≠ 0 := by
  rw [localSign]
  rcases lt_or_gt_of_ne h with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

/-- A multiple of the radius to the centre points into the surface. -/
theorem isInward_smul_radius {x : EuclideanSpace ℝ (Fin 2)} (hx : dist x P.centre = P.radius)
    {r : ℝ} (hr : 0 < r) : P.IsInward x (r • (P.centre - x)) := by
  refine isInward_of_inner_pos hx ?_
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm, hx]
  have := P.radius_pos
  positivity

/-- **Transverse pairs.**  Two loops at the side point and at the base point are homotopic to
immersed loops that cross transversally. -/
theorem exists_meetTransversally {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi)
    (X : Path (P.sidePoint δ) (P.sidePoint δ)) (Y : Path P.basePoint P.basePoint) :
    ∃ (α : Path (P.sidePoint δ) (P.sidePoint δ)) (β : Path P.basePoint P.basePoint),
      IsImmersedPath α ∧ IsImmersedPath β ∧ MeetTransversally α β ∧ α.Homotopic X ∧
        β.Homotopic Y := by
  let x : Bool → P.carrier := fun i => match i with | false => P.sidePoint δ | true => P.basePoint
  have hx : ∀ i, dist (x i : EuclideanSpace ℝ (Fin 2)) P.centre = P.radius := fun i => by
    cases i
    exacts [dist_sidePoint_centre δ, dist_basePoint_centre]
  let Z : ∀ i, Path (x i) (x i) := fun i => match i with | false => X | true => Y
  have hv : ∀ i, ∀ r > (0 : ℝ), P.IsInward (x i) (r • (P.centre - x i)) := fun i r hr =>
    isInward_smul_radius (hx i) hr
  have hv1 : ∀ i, P.IsInward (x i) (P.centre - x i) := fun i => by simpa using hv i 1 one_pos
  choose g r s d hg hr hs hg0 hg1 hgin hd hdZ using fun i =>
    exists_smooth_path (hv1 i).eventually (hv1 i).eventually (Z i)
  obtain ⟨c, γ, hc, hc0, hc1, -, himm, htrans, hcin, hγ, hγd⟩ :=
    exists_transverse_paths (fun i => hv i _ (hr i)) (fun i => hv i _ (hs i)) hg
      (by norm_num : (0 : ℝ) < 1 / 8) hg0 (fun i t ht => hg1 i t (by linarith)) hgin hd one_pos
  have hne : ∀ i, ∀ r > (0 : ℝ), r • (P.centre - x i) ≠ 0 := fun i r hr h => by
    have h' := (smul_eq_zero.1 h).resolve_left hr.ne'
    rw [sub_eq_zero] at h'
    exact P.radius_pos.ne' ((hx i).symm.trans (dist_eq_zero.2 h'.symm))
  have himm' : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (c i) t ≠ 0 := fun i t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | h0'
    · rw [hc0]
      exact hne i _ (hr i)
    rcases eq_or_lt_of_le ht.2 with rfl | h1'
    · rw [hc1]
      exact neg_ne_zero.2 (hne i _ (hs i))
    exact himm i t ⟨h0', h1'⟩
  -- a common point is not an end of either path
  have hcirc : ∀ i j (s t : I), i ≠ j → γ i s = γ j t → (s : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    intro i j s t hij h
    refine mem_Ioo_of_eq (hx i) (hx i) (fun t ht => by rw [hγ]; exact hcin j t ht) h
      fun hs' ht' => ?_
    have hxx : x i ≠ x j := by
      have := sidePoint_ne_basePoint (P := P) h0 h1
      cases i <;> cases j
      exacts [absurd rfl hij, this, this.symm, absurd rfl hij]
    rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl <;> simpa using hxx
  refine ⟨γ false, γ true, isImmersedPath_of_deriv_ne_zero (hc _) (hγ _) (himm' _),
    isImmersedPath_of_deriv_ne_zero (hc _) (hγ _) (himm' _), fun s t h => ?_,
    (hγd false).trans (hdZ false), (hγd true).trans (hdZ true)⟩
  have hs' := hcirc false true s t (by decide) h
  have ht' := hcirc true false t s (by decide) h.symm
  refine ⟨hs', ht', localSign_ne_zero ?_⟩
  rw [velocity_eq_deriv (hc _) (hγ _) s.2, velocity_eq_deriv (hc _) (hγ _) t.2]
  refine htrans false true s hs' t ht' (by simp) ?_
  rw [← hγ, ← hγ]
  exact congrArg Subtype.val h

theorem exists_element_eq (x : P.Pi) : ∃ X : Path P.basePoint P.basePoint, element X = x := by
  obtain ⟨X, hX⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x.unop)
  exact ⟨X, MulOpposite.unop_injective (congrArg FundamentalGroup.fromPath hX)⟩

theorem element_congr {X Y : Path P.basePoint P.basePoint} (h : X.Homotopic Y) :
    element X = element Y :=
  congrArg (fun Z => MulOpposite.op (FundamentalGroup.fromPath Z))
    (Path.Homotopic.Quotient.eq.2 h)

/-- Any two elements of the fundamental group are those of a transverse pair of immersed loops. -/
theorem exists_meetTransversally_element {δ : ℝ} (h0 : 0 < δ) (h1 : δ < Real.pi) (x y : P.Pi) :
    ∃ (α : Path (P.sidePoint δ) (P.sidePoint δ)) (β : Path P.basePoint P.basePoint),
      IsImmersedPath α ∧ IsImmersedPath β ∧ MeetTransversally α β ∧
        element ((P.sideArc δ).symm.trans (α.trans (P.sideArc δ))) = x ∧ element β = y := by
  obtain ⟨X, rfl⟩ := exists_element_eq x
  obtain ⟨Y, rfl⟩ := exists_element_eq y
  obtain ⟨α, β, hα, hβ, hαβ, hαX, hβY⟩ := exists_meetTransversally h0 h1
    ((P.sideArc δ).trans (X.trans (P.sideArc δ).symm)) Y
  refine ⟨α, β, hα, hβ, hαβ, element_congr (Path.Homotopic.Quotient.exact ?_), element_congr hβY⟩
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hαX,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- **The crossings determine the double bracket**: two maps on pairs of elements that are minus the
sum over the crossings, for all transverse pairs and all small angles of the side point, are
equal. -/
theorem eq_of_forall_crossingSum {K : Type*} [Field K] {κ κ' : P.Pi → P.Pi → (P.Pi × P.Pi →₀ K)}
    (h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (α : Path (P.sidePoint δ) (P.sidePoint δ))
      (β : Path P.basePoint P.basePoint), IsImmersedPath α → IsImmersedPath β →
      MeetTransversally α β → κ (element ((P.sideArc δ).symm.trans (α.trans (P.sideArc δ))))
        (element β) = -crossingSum K α β)
    (h' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (α : Path (P.sidePoint δ) (P.sidePoint δ))
      (β : Path P.basePoint P.basePoint), IsImmersedPath α → IsImmersedPath β →
      MeetTransversally α β → κ' (element ((P.sideArc δ).symm.trans (α.trans (P.sideArc δ))))
        (element β) = -crossingSum K α β) : κ = κ' := by
  obtain ⟨δ, ⟨hδ, hδ'⟩, h0, h1⟩ := ((h.and h').and (Ioo_mem_nhdsGT Real.pi_pos)).exists
  funext x y
  obtain ⟨α, β, hα, hβ, hαβ, rfl, rfl⟩ := exists_meetTransversally_element h0 h1 x y
  rw [hδ α β hα hβ hαβ, hδ' α β hα hβ hαβ]

end GoldmanTuraev

end
