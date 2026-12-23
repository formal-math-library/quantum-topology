/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Comparison.SphereGeneration
import Canon.Lemmas.FurtherProofs.LevelVacua.Torus.PointTwist

/-!
# The mapping classes of the sphere with three points

The rotations of the sphere which permute the three standard points, with turns of small caps by
half turns and full turns, form a group, and the half twist of two points is isotopic to one of
them.  So every diffeomorphism of the sphere with three points is isotopic to one of them, and one
which fixes the points is isotopic to a product of twists at the points.  A modular functor takes
it to a multiple by factors of the three labels.

## Main results

* `BordismB.MarkedSurface.exists_isotopic_pointTurn`: the diffeomorphisms which fix the points.
* `LevelVacua.exists_map_threeSphere`: they act by factors of the labels.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Filter

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

noncomputable section

namespace BordismB

namespace MarkedSurface

/-! ### The rigid motions of the three points -/

/-- The turn of the small cap of one of three points as a permutation of the sphere. -/
private def cap (j : Fin 3) (c : ℝ) :
    _root_.Equiv.Perm (ClosedOrientedManifold.sphere 2).carrier :=
  (pointCap 3 j c).toEquiv

/-- The turns of the three small caps. -/
private def caps (c : Fin 3 → ℝ) :
    _root_.Equiv.Perm (ClosedOrientedManifold.sphere 2).carrier :=
  cap 2 (c 2) * cap 1 (c 1) * cap 0 (c 0)

/-- The rotation by one step as a permutation of the sphere. -/
private def step : _root_.Equiv.Perm (ClosedOrientedManifold.sphere 2).carrier :=
  (stepTurn 3).toEquiv

/-- The middle between the first two points. -/
private def mid : ℝ := standardAngle 3 0 + Real.pi / (3 : ℕ)

/-- The half turn of the sphere about the middle between the first two points. -/
private def flip : _root_.Equiv.Perm (ClosedOrientedManifold.sphere 2).carrier :=
  (Manifold.sphereEquatorTurn mid (fun _ => Real.pi) contDiff_const).toEquiv

/-- The half turn on a point of three-space. -/
private theorem flip_val (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (flip x).1 = Surface.equatorHalfTurn mid x.1 :=
  (Manifold.sphereEquatorTurn_val mid (fun _ => Real.pi) contDiff_const x).trans
    (Surface.equatorTurn_of_cos_eq_neg_one Real.cos_pi)

/-- The rotation by one step on a point of three-space. -/
private theorem step_val (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (step x).1 = Surface.rotAxis (2 * Real.pi / (3 : ℕ)) x.1 :=
  stepTurn_val 3 x

/-- The turn of a cap on a point of three-space. -/
private theorem cap_val (j : Fin 3) (c : ℝ) (x : (ClosedOrientedManifold.sphere 2).carrier) :
    (cap j c x).1 = Surface.equatorTurn (standardAngle 3 j)
      (capAngle (Real.pi / (4 * (3 : ℕ))) (Real.pi / (2 * (3 : ℕ))) c) x.1 :=
  pointCap_val 3 j c x

/-- The turns of one cap add. -/
private theorem cap_add (j : Fin 3) (c d : ℝ) : cap j (c + d) = cap j c * cap j d :=
  _root_.Equiv.ext fun x => (pointCap_pointCap 3 j c d x).symm

/-- The turns of the caps commute. -/
private theorem cap_comm (i j : Fin 3) (c d : ℝ) : Commute (cap i c) (cap j d) := by
  by_cases h : i = j
  · subst h
    rw [Commute, SemiconjBy, ← cap_add, ← cap_add, add_comm]
  · exact _root_.Equiv.ext fun x => commute_pointCap h c d x

/-- The turns of the three caps add. -/
private theorem caps_add (c d : Fin 3 → ℝ) : caps (c + d) = caps c * caps d := by
  have h₀ := (cap_comm 0 2 (c 0) (d 2)).mul_right (cap_comm 0 1 (c 0) (d 1))
  simp only [caps, Pi.add_apply, cap_add]
  rw [h₀.mul_mul_mul_comm, (cap_comm 1 2 (c 1) (d 2)).mul_mul_mul_comm]

/-- The turn by no angles is the identity. -/
private theorem caps_zero : caps 0 = 1 := by
  have h := caps_add 0 0
  rwa [add_zero, left_eq_mul] at h

/-- The rotation carries the cap of each point to that of the next. -/
private theorem step_cap (j : Fin 3) (c : ℝ) : step * cap j c = cap (j + 1) c * step :=
  _root_.Equiv.ext fun x => stepTurn_pointCap 3 j c x

/-- The half turn exchanges the first two angles. -/
private theorem two_mid_sub (j : Fin 3) : ((2 * mid - standardAngle 3 j : ℝ) : Real.Angle) =
    standardAngle 3 (_root_.Equiv.swap 0 1 j) := by
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
  fin_cases j
  · exact ⟨0, by simp [mid, standardAngle]; ring⟩
  · exact ⟨0, by simp [mid, standardAngle]; ring⟩
  · exact ⟨-1, by simp [mid, standardAngle, _root_.Equiv.swap_apply_def]; ring⟩

/-- The half turn exchanges the caps of the first two points. -/
private theorem flip_cap (j : Fin 3) (c : ℝ) :
    flip * cap j c = cap (_root_.Equiv.swap 0 1 j) c * flip := by
  refine _root_.Equiv.ext fun x => Subtype.ext ?_
  have h := Surface.equatorTurn_equatorHalfTurn mid (standardAngle 3 j)
    (capAngle (Real.pi / (4 * (3 : ℕ))) (Real.pi / (2 * (3 : ℕ))) c) x.1
  rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, flip_val, cap_val, cap_val,
    flip_val, ← h]
  exact congrFun (Surface.equatorTurn_congr_angle (two_mid_sub j) _) _

/-- The half turn is its own inverse. -/
private theorem flip_mul_flip : flip * flip = 1 :=
  _root_.Equiv.ext fun x => Subtype.ext (by
    show (flip (flip x)).1 = x.1
    rw [flip_val, flip_val, Surface.equatorHalfTurn_equatorHalfTurn_self])

/-- The half turn carries the rotation to its inverse. -/
private theorem flip_step : flip * step = step⁻¹ * flip := by
  rw [eq_inv_mul_iff_mul_eq]
  refine _root_.Equiv.ext fun x => Subtype.ext ?_
  rw [_root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, step_val, flip_val, flip_val,
    step_val]
  have h := Real.sin_sq_add_cos_sq (2 * Real.pi / (3 : ℕ))
  ext i
  fin_cases i <;> simp [Surface.equatorHalfTurn, Surface.rotAxis_apply]
  · linear_combination (Real.cos (2 * mid) * x.1 1 + Real.sin (2 * mid) * x.1 2) * h
  · linear_combination (Real.sin (2 * mid) * x.1 1 - Real.cos (2 * mid) * x.1 2) * h

/-- Three steps are a full turn. -/
private theorem step_pow : step ^ (3 : ℤ) = 1 := by
  refine _root_.Equiv.ext fun x => Subtype.ext ?_
  have h : ∀ (a b : ℝ) (p : EuclideanSpace ℝ (Fin 3)),
      Surface.rotAxis a (Surface.rotAxis b p) = Surface.rotAxis (a + b) p := fun a b p =>
    congrArg (fun f => f p) (Surface.rotAxisLinear_comp a b)
  have h₀ : step ^ (3 : ℤ) = step * (step * step) := by
    rw [← mul_assoc]
    exact pow_three' step
  rw [h₀, _root_.Equiv.Perm.mul_apply, _root_.Equiv.Perm.mul_apply, step_val, step_val, step_val,
    h, h, show 2 * Real.pi / (3 : ℕ) + 2 * Real.pi / (3 : ℕ) + 2 * Real.pi / (3 : ℕ) =
      2 * Real.pi by push_cast; ring]
  ext i
  fin_cases i <;> simp [Surface.rotAxis_apply]

/-- The permutations of the sphere which carry the three caps to one another. -/
private def carrying : Subgroup (_root_.Equiv.Perm (ClosedOrientedManifold.sphere 2).carrier) where
  carrier := {g | ∃ τ : _root_.Equiv.Perm (Fin 3), ∀ c, caps c * g = g * caps (c ∘ τ)}
  mul_mem' := by
    rintro g h ⟨τ, hg⟩ ⟨τ', hh⟩
    exact ⟨τ * τ', fun c => by rw [← mul_assoc, hg, mul_assoc, hh, ← mul_assoc]; rfl⟩
  one_mem' := ⟨1, fun c => by rw [mul_one, one_mul]; rfl⟩
  inv_mem' := by
    rintro g ⟨τ, hg⟩
    refine ⟨τ⁻¹, fun c => ?_⟩
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, hg, inv_mul_cancel_left]
    congr 1
    funext j
    simp

/-- The rotation carries the caps to one another. -/
private theorem step_mem : step ∈ carrying := by
  refine ⟨_root_.Equiv.addRight 1, fun c => ?_⟩
  have h := (cap_comm 2 1 (c 0) (c 2)).mul_right (cap_comm 2 0 (c 0) (c 1))
  have h₀ : cap 0 (c 0) * step = step * cap 2 (c 0) := (step_cap 2 (c 0)).symm
  have h₁ : cap 1 (c 1) * step = step * cap 0 (c 1) := (step_cap 0 (c 1)).symm
  have h₂ : cap 2 (c 2) * step = step * cap 1 (c 2) := (step_cap 1 (c 2)).symm
  calc caps c * step = step * (cap 1 (c 2) * cap 0 (c 1) * cap 2 (c 0)) := by
        rw [caps, mul_assoc, h₀, ← mul_assoc, mul_assoc (cap 2 (c 2)), h₁, ← mul_assoc, h₂]
        simp only [mul_assoc]
    _ = step * (cap 2 (c 0) * cap 1 (c 2) * cap 0 (c 1)) := by rw [← h.eq, mul_assoc]
    _ = _ := rfl

/-- The half turn carries the caps to one another. -/
private theorem flip_mem : flip ∈ carrying := by
  refine ⟨_root_.Equiv.swap 0 1, fun c => ?_⟩
  have h₀ : cap 0 (c 0) * flip = flip * cap 1 (c 0) := (flip_cap 1 (c 0)).symm
  have h₁ : cap 1 (c 1) * flip = flip * cap 0 (c 1) := (flip_cap 0 (c 1)).symm
  have h₂ : cap 2 (c 2) * flip = flip * cap 2 (c 2) := (flip_cap 2 (c 2)).symm
  calc caps c * flip = flip * (cap 2 (c 2) * (cap 0 (c 1) * cap 1 (c 0))) := by
        rw [caps, mul_assoc, h₀, ← mul_assoc, mul_assoc (cap 2 (c 2)), h₁, ← mul_assoc, h₂]
        simp only [mul_assoc]
    _ = flip * (cap 2 (c 2) * cap 1 (c 0) * cap 0 (c 1)) := by
        rw [(cap_comm 0 1 (c 1) (c 0)).eq, mul_assoc]
    _ = _ := rfl

/-- The rotations carry the powers of the half turn past them. -/
private theorem exists_flip_mul (b i : ℤ) :
    ∃ i' : ℤ, flip ^ b * step ^ i = step ^ i' * flip ^ b := by
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ := Int.even_or_odd b
  · refine ⟨i, ?_⟩
    rw [← two_mul, zpow_mul, zpow_two, flip_mul_flip, one_zpow, one_mul, mul_one]
  · refine ⟨-i, ?_⟩
    rw [zpow_add, zpow_mul, zpow_two, flip_mul_flip, one_zpow, one_mul, zpow_one, zpow_neg,
      ← inv_zpow, ← mul_inv_eq_iff_eq_mul, ← conj_zpow, flip_step, mul_inv_cancel_right]

/-- The products of a rigid motion of the three points and turns of their caps by multiples of a
half turn, even or odd as the motion is. -/
private def motions : Subgroup (_root_.Equiv.Perm (ClosedOrientedManifold.sphere 2).carrier) where
  carrier := {g | ∃ (i b : ℤ) (k : Fin 3 → ℤ),
    g = step ^ i * flip ^ b * caps fun j => Real.pi * (b + 2 * k j)}
  mul_mem' := by
    rintro _ _ ⟨i, b, k, rfl⟩ ⟨i', b', k', rfl⟩
    obtain ⟨τ, hτ⟩ :=
      carrying.mul_mem (carrying.zpow_mem step_mem i') (carrying.zpow_mem flip_mem b')
    obtain ⟨i'', h⟩ := exists_flip_mul b i'
    refine ⟨i + i'', b + b', k ∘ τ + k', ?_⟩
    rw [show (fun j => Real.pi * (((b + b' : ℤ) : ℝ) + 2 * ((k ∘ τ + k') j : ℤ))) =
        (fun j => Real.pi * (b + 2 * k j)) ∘ τ + fun j => Real.pi * (b' + 2 * k' j) by
          funext j
          simp
          ring,
      caps_add, mul_assoc, ← mul_assoc (caps _), hτ, zpow_add, zpow_add]
    simp only [mul_assoc]
    rw [← mul_assoc (flip ^ b), h]
    simp only [mul_assoc]
  one_mem' := ⟨0, 0, 0, by
    rw [zpow_zero, zpow_zero, one_mul, one_mul, ← caps_zero]
    congr 1
    funext j
    simp⟩
  inv_mem' := by
    rintro _ ⟨i, b, k, rfl⟩
    obtain ⟨i', h⟩ := exists_flip_mul (-b) (-i)
    obtain ⟨τ, hτ⟩ :=
      carrying.mul_mem (carrying.zpow_mem step_mem i') (carrying.zpow_mem flip_mem (-b))
    refine ⟨i', -b, -(k ∘ τ), ?_⟩
    rw [show (fun j => Real.pi * (((-b : ℤ) : ℝ) + 2 * ((-(k ∘ τ)) j : ℤ))) =
        (-fun j => Real.pi * (b + 2 * k j)) ∘ τ by
          funext j
          simp
          ring, ← hτ, ← h, inv_eq_iff_mul_eq_one]
    have hc : caps (fun j => Real.pi * (b + 2 * k j)) * caps (-fun j => Real.pi * (b + 2 * k j)) =
        1 := by rw [← caps_add, add_neg_cancel, caps_zero]
    rw [← mul_assoc, mul_assoc _ (caps _) (caps _), hc, mul_one, mul_assoc, ← mul_assoc (flip ^ b),
      ← zpow_add, add_neg_cancel, zpow_zero, one_mul, ← zpow_add, add_neg_cancel, zpow_zero]

/-- **The half twist is isotopic to the half turn** about the middle of its two points, with the
three caps turned by half turns. -/
private theorem exists_isotopic_flip (hn : 2 ≤ 3) :
    ∃ f : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3),
      Morphism.Isotopic (halfTurn 3 hn 0) f ∧ f.1.toEquiv ∈ motions := by
  have hπ := Real.pi_pos
  have hA : Real.cos (7 * Real.pi / (4 * (3 : ℕ))) < Real.cos (3 * Real.pi / (2 * (3 : ℕ))) :=
    cos_pairRadius (by norm_num)
  have hA0 : Real.cos (3 * Real.pi / (2 * (3 : ℕ))) = 0 := by
    rw [show 3 * Real.pi / (2 * (3 : ℕ)) = Real.pi / 2 by push_cast; ring, Real.cos_pi_div_two]
  have hP : Real.cos (Real.pi / (2 * (3 : ℕ))) < Real.cos (Real.pi / (4 * (3 : ℕ))) :=
    cos_pointRadius 3
  have hP0 : 0 < Real.cos (Real.pi / (2 * (3 : ℕ))) :=
    Real.cos_pos_of_mem_Ioo ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hlt : ∀ {r : ℝ}, 0 ≤ r → r < Real.pi → -1 < Real.cos r := fun h0 h => by
    rw [← Real.cos_pi]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi h0 le_rfl h
  set η : ℝ → ℝ := fun t => Real.pi -
    capAngle (Real.pi / (4 * (3 : ℕ))) (Real.pi / (2 * (3 : ℕ))) Real.pi (-t)
  set θ : ℝ → ℝ := fun t => η t +
    capAngle (3 * Real.pi / (2 * (3 : ℕ))) (7 * Real.pi / (4 * (3 : ℕ))) (-Real.pi) t
  have hη : ContDiff ℝ ∞ η := contDiff_const.sub ((contDiff_capAngle _ _ _).comp contDiff_neg)
  have hθ : ContDiff ℝ ∞ θ := hη.add (contDiff_capAngle _ _ _)
  have hlow : ∀ᶠ t in 𝓝 (-1 : ℝ), θ t = 0 := by
    filter_upwards [ge_mem_nhds (hlt (r := 7 * Real.pi / (4 * (3 : ℕ))) (by positivity)
        (by push_cast; linarith)),
      ge_mem_nhds (show (-1 : ℝ) < -Real.cos (Real.pi / (4 * (3 : ℕ))) by
        have := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := Real.pi / (4 * (3 : ℕ))) le_rfl
          (by push_cast; linarith) (by positivity)
        rw [Real.cos_zero] at this
        linarith)] with t ha hb
    simp only [θ, η, capAngle_of_ge hA ha, capAngle_of_le hP (le_neg_of_le_neg hb), sub_self,
      add_zero]
  have hmark : ∀ l, ∀ᶠ t in 𝓝 (Real.cos (mid - standardAngle 3 l)), θ t = 0 := fun l => by
    by_cases hl : l = 2
    · subst hl
      rwa [show Real.cos (mid - standardAngle 3 2) = -1 by
        rw [← Real.cos_pi, ← Real.cos_neg, neg_sub]
        congr 1
        simp [mid, standardAngle]
        ring]
    · have he : Real.cos (mid - standardAngle 3 l) = Real.cos (Real.pi / (3 : ℕ)) := by
        have hl' : l = 0 ∨ l = 0 + 1 := by fin_cases l <;> simp_all
        rcases hl' with rfl | rfl
        exacts [(cos_middle_sub 0).1, (cos_middle_sub 0).2]
      have hpos : (0 : ℝ) < Real.cos (Real.pi / (3 : ℕ)) := by
        rw [show Real.pi / (3 : ℕ) = Real.pi / 3 by norm_num, Real.cos_pi_div_three]
        norm_num
      rw [he]
      filter_upwards [lt_mem_nhds hpos] with t ht
      simp only [θ, η, capAngle_of_le hA (hA0.le.trans ht.le),
        capAngle_of_ge hP (show -t ≤ _ by linarith), sub_zero, add_neg_cancel]
  obtain ⟨g, hgx⟩ : ∃ g : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3),
      ∀ x : (ClosedOrientedManifold.sphere 2).carrier,
        (g.1 x).1 = Surface.equatorTurn mid θ x.1 := by
    refine ⟨markedDiffeoOfMeridians (Manifold.sphereEquatorTurn mid θ hθ)
      (Manifold.preserves_sphereEquatorTurn hθ (hlow.mono fun t h => by rw [h, Real.cos_zero]))
      (_root_.Equiv.refl (Fin 3)) fun l => ?_, Manifold.sphereEquatorTurn_val mid θ hθ⟩
    have hc : Tendsto (fun t => ⟪Surface.equatorPoint mid, meridian (standardAngle 3 l) t⟫)
        (𝓝 (0 : ℝ)) (𝓝 (Real.cos (mid - standardAngle 3 l))) := by
      simp only [inner_meridian]
      exact (Real.continuous_cos.mul continuous_const).tendsto' 0 _ (by simp)
    filter_upwards [hc.eventually (hmark l)] with t ht
    refine Subtype.ext ((Manifold.sphereEquatorTurn_val _ _ _ _).trans ?_)
    rw [standardMeridian_val, Surface.equatorTurn_of_cos_eq_one (by rw [ht, Real.cos_zero])]
    rfl
  have hg := (isotopic_of_turns mid (θ₀ := fun _ => 0) contDiff_const hθ
    (hlow.mono fun t h => ⟨h, Real.cos_zero⟩)
    (fun l => (hmark l).mono fun t h => ⟨h, Real.cos_zero⟩)
    (φ := ⟨Diffeomorph.refl (𝓡 2) _ ∞, Morphism.isMarkedDiffeo_refl _⟩) (ψ := g)
    (fun x => (Surface.equatorTurn_zero mid x.1).symm) hgx).trans_left (halfTurn 3 hn 0)
  have he : ∀ f : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3),
      f.trans ⟨Diffeomorph.refl (𝓡 2) _ ∞, Morphism.isMarkedDiffeo_refl _⟩ = f := fun f =>
    Morphism.MarkedDiffeo.ext_apply fun _ => rfl
  rw [he] at hg
  refine ⟨_, hg, 0, 1, ![-1, -1, 0], ?_⟩
  have hc : (fun j => Real.pi * (((1 : ℤ) : ℝ) + 2 * ((![-1, -1, 0] : Fin 3 → ℤ) j : ℤ))) =
      ![-Real.pi, -Real.pi, Real.pi] := by
    funext j
    fin_cases j <;> simp <;> ring
  rw [zpow_zero, one_mul, zpow_one, hc]
  refine _root_.Equiv.ext fun (x : (ClosedOrientedManifold.sphere 2).carrier) => Subtype.ext ?_
  have h₁ : ∀ y : (ClosedOrientedManifold.sphere 2).carrier,
      (g.1 (pairCap 3 0 Real.pi y)).1 = (flip (cap 2 Real.pi y)).1 := fun y => by
    rw [hgx, pairCap_val, flip_val, cap_val,
      ← Surface.equatorTurn_of_cos_eq_neg_one (θ := fun _ => Real.pi) Real.cos_pi,
      show standardAngle 3 2 = mid + Real.pi by simp [mid, standardAngle]; ring,
      Surface.equatorTurn_add_pi, Surface.equatorTurn_equatorTurn]
    refine (Surface.equatorTurn_equatorTurn mid _ _ _).trans
      (congrFun (congrArg _ (funext fun t => ?_)) _)
    simp only [θ, η, capAngle]
    ring
  exact h₁ (cap 1 (-Real.pi) (cap 0 (-Real.pi) x))

/-- The rotation is one of the motions. -/
private theorem step_mem_motions : step ∈ motions := by
  refine ⟨1, 0, 0, ?_⟩
  rw [show (fun j => Real.pi * (((0 : ℤ) : ℝ) + 2 * ((0 : Fin 3 → ℤ) j : ℤ))) = 0 by
    funext j
    simp, caps_zero, zpow_one, zpow_zero, mul_one, mul_one]

/-- The twists at the points are among the motions. -/
private theorem cap_mem_motions (j : Fin 3) (k : ℤ) : cap j (2 * Real.pi * k) ∈ motions := by
  have h₀ : ∀ l, cap l 0 = 1 := fun l => by
    have h := cap_add l 0 0
    rwa [add_zero, left_eq_mul] at h
  refine ⟨0, 0, Pi.single j k, ?_⟩
  rw [zpow_zero, zpow_zero, one_mul, one_mul]
  have hc : (fun l => Real.pi * (((0 : ℤ) : ℝ) + 2 * ((Pi.single j k : Fin 3 → ℤ) l : ℤ))) =
      Pi.single j (2 * Real.pi * k) := by
    funext l
    by_cases h : l = j
    · subst h
      simp
      ring
    · simp [h]
  rw [hc]
  fin_cases j <;> simp [caps, h₀]

/-- Every diffeomorphism of the sphere with three points is isotopic to a rigid motion of the
points with turns of their caps. -/
private theorem exists_isotopic_motion
    {φ : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3)} (h : IsWord φ) :
    ∃ ψ : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3),
      Morphism.Isotopic φ ψ ∧ ψ.1.toEquiv ∈ motions := by
  induction h with
  | point j k => exact ⟨_, .refl _, cap_mem_motions j k⟩
  | half hn j hj =>
    obtain ⟨f, hf, hfm⟩ := exists_isotopic_flip hn
    obtain rfl | rfl : j = 0 ∨ j = 0 + 1 := by fin_cases j <;> simp_all
    · exact ⟨f, hf, hfm⟩
    · have e : ∀ {R f g : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3)},
          f.trans R = R.trans g →
            (Morphism.MarkedDiffeo.trans ⟨R.1.symm, R.2.symm⟩ f).trans R = g := fun {R f g} h =>
        Morphism.MarkedDiffeo.ext_apply fun x =>
          (congrArg (fun f => f.1 (R.1.symm x)) h).trans (congrArg g.1 (R.1.apply_symm_apply x))
      rw [← e (halfTurn_trans_rigidStep hn 0)]
      exact ⟨_, (hf.trans_left _).trans_right _, motions.mul_mem step_mem_motions
        (motions.mul_mem hfm (motions.inv_mem step_mem_motions))⟩
  | comp _ _ ih ih' =>
    obtain ⟨φ', h, hφ⟩ := ih
    obtain ⟨ψ', h', hψ⟩ := ih'
    exact ⟨φ'.trans ψ', (h.trans_right _).trans (h'.trans_left _), motions.mul_mem hψ hφ⟩
  | inv _ ih =>
    obtain ⟨ψ, h, hψ⟩ := ih
    exact ⟨⟨ψ.1.symm, ψ.2.symm⟩, h.inv, motions.inv_mem hψ⟩
  | isotopic h _ ih =>
    obtain ⟨ψ, h', hψ⟩ := ih
    exact ⟨ψ, h.symm.trans h', hψ⟩

/-- A diffeomorphism which turns the three caps by full turns is a product of twists. -/
private theorem eq_turns {ψ : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3)}
    {k : Fin 3 → ℤ} (h : ψ.1.toEquiv = caps fun j => 2 * Real.pi * (k j : ℝ)) :
    ψ = ((pointTurn 3 0 (k 0)).trans (pointTurn 3 1 (k 1))).trans (pointTurn 3 2 (k 2)) := by
  have ht : ∀ f g : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3),
      (f.trans g).1.toEquiv = g.1.toEquiv * f.1.toEquiv := fun _ _ => rfl
  have hp : ∀ (j : Fin 3) (a : ℤ), (pointTurn 3 j a).1.toEquiv = cap j (2 * Real.pi * a) :=
    fun _ _ => rfl
  refine Subtype.ext (Diffeomorph.toEquiv_injective (h.trans ?_))
  rw [ht, ht, hp, hp, hp, caps, mul_assoc]
  rfl

/-- **A diffeomorphism of the sphere with three points which fixes them is isotopic to a product of
twists at the points.** -/
theorem exists_isotopic_pointTurn (φ : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3))
    (hφ : ∀ x : (standardSphere 3).points, φ.1 x = x) :
    ∃ k : Fin 3 → ℤ, Morphism.Isotopic φ
      (((pointTurn 3 0 (k 0)).trans (pointTurn 3 1 (k 1))).trans (pointTurn 3 2 (k 2))) := by
  obtain ⟨ψ, h, i, b, k, hψ⟩ := exists_isotopic_motion (isWord φ)
  have hcap : ∀ j c l, cap j c (standardPoint 3 l) = standardPoint 3 l := fun j c l => by
    refine Subtype.ext ((cap_val j c _).trans ?_)
    by_cases hj : j = l
    · rw [hj, standardPoint_val, Surface.equatorTurn_equatorPoint]
    · exact (eventually_pointCap_of_ne hj c).self_of_nhds
  have hs : ∀ l, step (standardPoint 3 l) = standardPoint 3 (l + 1) := rigidStep_apply 3
  have hf : ∀ l, flip (standardPoint 3 l) = standardPoint 3 (_root_.Equiv.swap 0 1 l) := fun l => by
    refine Subtype.ext ((flip_val _).trans ?_)
    rw [standardPoint_val, standardPoint_val]
    have e : ∀ α, Surface.equatorHalfTurn mid (Surface.equatorPoint α) =
        Surface.equatorPoint (2 * mid - α) := fun α => by
      ext i
      fin_cases i <;> simp [Surface.equatorHalfTurn, Surface.equatorPoint, Real.cos_sub,
        Real.sin_sub]
    have hc := congrArg Real.Angle.cos (two_mid_sub l)
    have hs := congrArg Real.Angle.sin (two_mid_sub l)
    simp only [Real.Angle.cos_coe, Real.Angle.sin_coe] at hc hs
    rw [e, Surface.equatorPoint, Surface.equatorPoint, hc, hs]
  have hfix : ∀ l, (step ^ i) ((flip ^ b) (standardPoint 3 l)) = standardPoint 3 l := fun l => by
    have hl : standardPoint 3 l ∈ (standardSphere 3).points := (standardNumbering 3 l).2
    have h₁ : (step ^ i * flip ^ b * caps fun j => Real.pi * (b + 2 * k j)) (standardPoint 3 l) =
        standardPoint 3 l := (congrArg (fun g : _root_.Equiv.Perm _ => g (standardPoint 3 l)) hψ
      ).symm.trans ((h.apply_eq hl).symm.trans (hφ ⟨_, hl⟩))
    simpa only [_root_.Equiv.Perm.mul_apply, caps, hcap] using h₁
  rw [zpow_eq_zpow_emod i step_pow] at hfix hψ
  have hne : ∀ {a b : Fin 3}, a ≠ b → standardPoint 3 a ≠ standardPoint 3 b := fun h h' =>
    h (standardPoint_injective 3 h')
  have hi : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2 := by omega
  have h2 : (flip ^ (2 : ℤ)) = 1 := (zpow_two flip).trans flip_mul_flip
  obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' b
  · rw [zpow_mul, h2, one_zpow] at hfix hψ
    rcases hi with hi | hi | hi
    · rw [hi, zpow_zero, one_mul, one_mul,
        show (fun j => Real.pi * (((2 * m : ℤ) : ℝ) + 2 * k j)) =
          fun j => 2 * Real.pi * ((m + k j : ℤ) : ℝ) by
            funext j
            push_cast
            ring] at hψ
      exact ⟨fun j => m + k j, eq_turns hψ ▸ h⟩
    · have h₁ := hfix 0
      rw [hi, zpow_one, _root_.Equiv.Perm.one_apply, hs] at h₁
      exact absurd h₁ (hne (by decide))
    · have h₁ := hfix 0
      rw [hi, zpow_two, _root_.Equiv.Perm.one_apply, _root_.Equiv.Perm.mul_apply, hs, hs] at h₁
      exact absurd h₁ (hne (by decide))
  · rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one] at hfix
    rcases hi with hi | hi | hi
    · have h₁ := hfix 0
      rw [hi, zpow_zero, _root_.Equiv.Perm.one_apply, hf] at h₁
      exact absurd h₁ (hne (by decide))
    · have h₁ := hfix 2
      rw [hi, zpow_one, hf, hs] at h₁
      exact absurd h₁ (hne (by decide))
    · have h₁ := hfix 2
      rw [hi, zpow_two, _root_.Equiv.Perm.mul_apply, hf, hs, hs] at h₁
      exact absurd h₁ (hne (by decide))

end MarkedSurface

end BordismB

namespace LevelVacua

open CategoryTheory BordismB BordismB.MarkedSurface
open FarTopology.ConformalBlocks
open ModularFunctor (LabelSet)

/-- **A mapping class of the sphere with three points which fixes them acts by factors of the three
labels.** -/
theorem exists_map_threeSphere {Λ : Type} [LabelSet Λ] [Finite Λ] (V : BordismB.ModularFunctor Λ)
    (φ : Morphism.MarkedDiffeo (standardSphere 3) (standardSphere 3))
    (hφ : ∀ x : (standardSphere 3).points, φ.1 x = x) :
    ∃ t : Fin 3 → Λ → ℂ, (∀ i v, t i v ≠ 0) ∧
      ∀ (l : (standardSphere 3).points → Λ) (x : V.obj (Labeled.mk (standardSphere 3) l)),
        V.map (fixHom φ hφ l) x = (∏ i, t i (l (standardNumbering 3 i))) • x := by
  obtain ⟨k, hk⟩ := exists_isotopic_pointTurn φ hφ
  choose t ht h using fun j => exists_map_pointTurn V j (k j)
  have hp : ∀ (j : Fin 3) (x : (standardSphere 3).points), (pointTurn 3 j (k j)).1 x = x :=
    fun j x => by
      obtain ⟨l, rfl⟩ := (standardNumbering 3).surjective x
      exact pointTurn_apply 3 j l (k j)
  refine ⟨t, ht, fun l x => ?_⟩
  have hw : ∀ g f : Morphism (standardSphere 3) (standardSphere 3),
      (g.comp f).weight = g.weight + f.weight := Morphism.comp_weight_of_subsingleton
  have e : fixHom φ hφ l = (fixHom _ (hp 0) l ≫ fixHom _ (hp 1) l) ≫ fixHom _ (hp 2) l :=
    Labeled.Hom.ext (Morphism.ext (Quot.sound hk)
      ((hw _ _).trans (congrArg (0 + ·) (hw _ _))).symm)
  have hs : ∀ (j : Fin 3) (c : ℂ) (y : V.obj (Labeled.mk (standardSphere 3) l)),
      V.map (fixHom _ (hp j) l) (c • y) = (t j (l (standardNumbering 3 j)) * c) • y :=
    fun j c y => by rw [h j (hp j) l, smul_smul]
  rw [e, map_comp_apply, map_comp_apply, ← one_smul ℂ x, hs, hs, hs, Fin.prod_univ_three,
    smul_smul]
  congr 1
  ring

end LevelVacua
