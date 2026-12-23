/-
Polar coordinates for the product of the line and the two-sphere with three cone points.
-/
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.FurtherProofs.WebHomology.Turnover

/-!
# Cones over the link of a vertex

By polar coordinates the product of an interval and the two-sphere with three cone points is the
quotient of space without the origin by the half turns round the axes.  Each orbit off the axes
meets one of two convex cones, and each of these meets the orbits in at most one point.

## Main definitions

* `FurtherProofs.WebHomology.Turnover.polar`: polar coordinates.
* `FurtherProofs.WebHomology.Turnover.place`: the quotient map.
* `FurtherProofs.WebHomology.Turnover.halfTurn`: the half turns.
* `FurtherProofs.WebHomology.Turnover.upperCone`,
  `FurtherProofs.WebHomology.Turnover.lowerCone`: the cones.

## Main results

* `FurtherProofs.WebHomology.Turnover.place_eq_iff`: the orbits.
* `FurtherProofs.WebHomology.Turnover.exists_mem_cone`: they meet the cones.
-/

open scoped Manifold ContDiff
open Set Metric Manifold
open InstantonWeb (signAct)

noncomputable section

namespace FurtherProofs.WebHomology.Turnover

open TightWeb

/-- A point of the unit sphere. -/
private def pole : sphere (0 : Space) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- Polar coordinates: space without the origin is the product of an interval and the sphere. -/
def polar : OpenPartialHomeomorph Space (ℝ × sphere (0 : Space) 1) where
  toFun y := (2 * (‖y‖ - 1) / (‖y‖ + 1), SphereCone.radial pole y)
  invFun p := ((2 + p.1) / (2 - p.1)) • p.2.1
  source := {0}ᶜ
  target := Ioo (-2) 2 ×ˢ univ
  map_source' y hy := by
    have h : 0 < ‖y‖ := norm_pos_iff.2 hy
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · rw [lt_div_iff₀ (by positivity)]
      linarith
    · rw [div_lt_iff₀ (by positivity)]
      linarith
  map_target' p hp := smul_ne_zero (div_pos (by linarith [hp.1.1]) (by linarith [hp.1.2])).ne'
    (ne_zero_of_mem_unit_sphere p.2)
  left_inv' y hy := by
    have h : 0 < ‖y‖ := norm_pos_iff.2 hy
    have h1 : (2 + 2 * (‖y‖ - 1) / (‖y‖ + 1)) / (2 - 2 * (‖y‖ - 1) / (‖y‖ + 1)) = ‖y‖ := by
      field_simp
      ring
    beta_reduce
    rw [h1, SphereCone.norm_smul_radial pole hy]
  right_inv' p hp := by
    have h1 : 0 < 2 + p.1 := by linarith [hp.1.1]
    have h2 : 0 < 2 - p.1 := by linarith [hp.1.2]
    refine Prod.ext ?_ (SphereCone.radial_smul pole (div_pos h1 h2) p.2)
    beta_reduce
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (div_pos h1 h2).le]
    field_simp
    ring
  open_source := isOpen_compl_singleton
  open_target := isOpen_Ioo.prod isOpen_univ
  continuousOn_toFun := by
    refine ContinuousOn.prodMk (Continuous.continuousOn ?_) (SphereCone.continuousOn_radial pole)
    exact Continuous.div (by fun_prop) (by fun_prop) fun y => by positivity
  continuousOn_invFun := by
    refine ContinuousOn.smul (f := fun p : ℝ × sphere (0 : Space) 1 => (2 + p.1) / (2 - p.1))
      (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
      (continuous_subtype_val.comp continuous_snd).continuousOn
    linarith [hp.1.2]

theorem contMDiffOn_polar :
    ContMDiffOn 𝓘(ℝ, Space) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ polar polar.source := by
  have := fact_finrank_euclideanSpace_succ 2
  refine ContMDiffOn.prodMk (ContDiffOn.contMDiffOn fun y hy => ContDiffAt.contDiffWithinAt ?_)
    (SphereCone.contMDiffOn_radial pole)
  have h1 := contDiffAt_norm ℝ (n := ∞) (x := y) hy
  exact (contDiffAt_const.mul (h1.sub contDiffAt_const)).div (h1.add contDiffAt_const)
    (by positivity)

theorem contMDiffOn_polar_symm :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, Space) ∞ polar.symm polar.target := by
  have := fact_finrank_euclideanSpace_succ 2
  have h1 : ContDiffOn ℝ ∞ (fun t : ℝ => (2 + t) / (2 - t)) (Ioo (-2) 2) :=
    (contDiff_const.add contDiff_id).contDiffOn.div (contDiff_const.sub contDiff_id).contDiffOn
      fun t ht => by linarith [ht.2]
  exact (h1.contMDiffOn.comp contMDiffOn_fst fun p hp => hp.1).smul
    (contMDiff_coe_sphere.comp contMDiff_snd).contMDiffOn

/-- The quotient map from space to the product of the line and the two-sphere with three cone
points. -/
def place (y : Space) : ℝ × Turnover := ((polar y).1, map (polar y).2)

/-- The half turn round an axis. -/
def halfTurn (k : Fin 3) (y : Space) : Space := signAct (fun i => if i = k then 1 else -1) y

theorem halfTurn_apply (k : Fin 3) (y : Space) (i : Fin 3) :
    halfTurn k y i = if i = k then y i else -y i := by
  rw [halfTurn, InstantonWeb.FlatModel.signAct_apply]
  split_ifs <;> simp

theorem halfTurn_smul (k : Fin 3) (t : ℝ) (y : Space) :
    halfTurn k (t • y) = t • halfTurn k y := by
  ext i
  simp only [halfTurn_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem halfTurn_halfTurn (k : Fin 3) (y : Space) : halfTurn k (halfTurn k y) = y := by
  ext i
  simp only [halfTurn_apply]
  split_ifs <;> simp

theorem norm_halfTurn (k : Fin 3) (y : Space) : ‖halfTurn k y‖ = ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 2 with i
  rw [halfTurn_apply]
  split_ifs <;> simp

theorem contDiff_halfTurn (k : Fin 3) : ContDiff ℝ ∞ (halfTurn k) := by
  refine contDiff_euclidean.2 fun i => ?_
  simp only [halfTurn_apply]
  split_ifs <;> fun_prop

/-- The group consists of the identity and the half turns. -/
theorem exists_evenFlip_eq (k : Fin 3) : ∃ g ≠ 1, ∀ y, evenFlip g y = halfTurn k y := by
  have h : ∀ k : Fin 3, ∃ g : ℤˣ × ℤˣ, g ≠ 1 ∧
      ![g.2, g.1, g.1 * g.2] = fun i => if i = k then 1 else -1 := by decide
  obtain ⟨g, hg, hgk⟩ := h k
  exact ⟨g, hg, fun y => (evenFlip_apply g y).trans (by rw [hgk]; rfl)⟩

/-- The group consists of the identity and the half turns. -/
theorem exists_halfTurn_eq {g : ℤˣ × ℤˣ} (hg : g ≠ 1) : ∃ k, ∀ y, halfTurn k y = evenFlip g y := by
  have h : ∀ g : ℤˣ × ℤˣ, g ≠ 1 → ∃ k : Fin 3,
      ![g.2, g.1, g.1 * g.2] = fun i => if i = k then 1 else -1 := by decide
  obtain ⟨k, hk⟩ := h g hg
  exact ⟨k, fun y => .symm ((evenFlip_apply g y).trans (by rw [hk]; rfl))⟩

private theorem vertexMap_eq_iff_halfTurn {y z : Space} :
    vertexMap y = vertexMap z ↔ z = y ∨ ∃ k, z = halfTurn k y := by
  rw [vertexMap_eq_iff_exists_evenFlip]
  constructor
  · rintro ⟨g, rfl⟩
    obtain rfl | hg := eq_or_ne g 1
    · exact .inl ((evenFlip_apply 1 y).trans (PiLp.ext fun k => by fin_cases k <;> simp [signAct]))
    · exact .inr ((exists_halfTurn_eq hg).imp fun k hk => (hk y).symm)
  · rintro (rfl | ⟨k, rfl⟩)
    · exact ⟨1, (evenFlip_apply 1 z).trans (PiLp.ext fun k => by fin_cases k <;> simp [signAct])⟩
    · exact (exists_evenFlip_eq k).imp fun g hg => hg.2 y

/-- **The fibres of the quotient map** are the orbits. -/
theorem place_eq_iff {y z : Space} (hy : y ≠ 0) (hz : z ≠ 0) :
    place y = place z ↔ z = y ∨ ∃ k, z = halfTurn k y := by
  have h1 {y : Space} (hy : y ≠ 0) : (map (polar y).2).point = vertexMap (‖y‖⁻¹ • y) :=
    congrArg vertexMap (SphereCone.coe_radial pole hy)
  have h2 (hyz : ‖y‖ = ‖z‖) : place y = place z ↔ z = y ∨ ∃ k, z = halfTurn k y := by
    have h3 : ‖z‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 hz)
    have h4 : place y = place z ↔ (map (polar y).2).point = (map (polar z).2).point :=
      Prod.ext_iff.trans ((and_iff_right (show (polar y).1 = (polar z).1 by
        simp [polar, hyz])).trans injective_point.eq_iff.symm)
    rw [h4, h1 hy, h1 hz, vertexMap_eq_iff_halfTurn, hyz]
    simp only [halfTurn_smul, (smul_right_injective Space h3).eq_iff]
  refine ⟨fun h => (h2 ?_).1 h, fun h => (h2 ?_).2 h⟩
  · have h5 : 2 * (‖y‖ - 1) / (‖y‖ + 1) = 2 * (‖z‖ - 1) / (‖z‖ + 1) := congrArg Prod.fst h
    rw [div_eq_div_iff (by positivity) (by positivity)] at h5
    linarith
  · rcases h with rfl | ⟨k, rfl⟩
    exacts [rfl, (norm_halfTurn k y).symm]

theorem place_halfTurn {y : Space} (hy : y ≠ 0) (k : Fin 3) : place (halfTurn k y) = place y :=
  ((place_eq_iff hy (by rwa [← norm_ne_zero_iff, norm_halfTurn, norm_ne_zero_iff])).2
    (.inr ⟨k, rfl⟩)).symm

/-- The sums of any two coordinates are positive. -/
def upperCone : Set Space := {y | ∀ k, y k < ∑ i, y i}

/-- The coordinates are negative. -/
def lowerCone : Set Space := {y | ∀ k, y k < 0}

theorem isOpen_upperCone : IsOpen upperCone := by
  simp only [upperCone, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) (by fun_prop)

theorem isOpen_lowerCone : IsOpen lowerCone := by
  simp only [lowerCone, ofPred_forall]
  exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) (by fun_prop)

theorem convex_upperCone : Convex ℝ upperCone := by
  have h (k : Fin 3) : Convex ℝ {y : Space | y k - ∑ i, y i < 0} :=
    convex_halfSpace_lt ⟨fun x y => by simp [Finset.sum_add_distrib]; ring,
      fun c x => by simp [← Finset.mul_sum]; ring⟩ 0
  simpa [upperCone, ofPred_forall] using convex_iInter h

theorem convex_halfSpace_apply (k : Fin 3) : Convex ℝ {y : Space | y k < 0} :=
  convex_halfSpace_lt (f := fun y : Space => y k) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0

theorem convex_lowerCone : Convex ℝ lowerCone := by
  simpa [lowerCone, ofPred_forall] using convex_iInter convex_halfSpace_apply

theorem zero_notMem_upperCone : (0 : Space) ∉ upperCone := fun h => by simpa using h 0

theorem zero_notMem_lowerCone : (0 : Space) ∉ lowerCone := fun h => by simpa using h 0

private theorem halfTurn_notMem_upperCone {y : Space} (hy : y ∈ upperCone) (k : Fin 3) :
    halfTurn k y ∉ upperCone := fun h => by
  have h1 := hy k
  have h2 := h k
  fin_cases k <;> simp [Fin.sum_univ_three, halfTurn_apply] at h1 h2 <;> linarith

theorem halfTurn_notMem_lowerCone {y : Space} (hy : y ∈ lowerCone) (k : Fin 3) :
    halfTurn k y ∉ lowerCone := fun h => by
  have h1 := hy (k + 1)
  have h2 := h (k + 1)
  rw [halfTurn_apply, if_neg (by simp)] at h2
  linarith

theorem halfTurn_mem_lowerCone {y : Space} (hy : y ∈ upperCone) {k : Fin 3} (hk : y k < 0) :
    halfTurn k y ∈ lowerCone := fun i => by
  rw [halfTurn_apply]
  split_ifs with hi
  · rwa [hi]
  · have h2 := hy 0
    have h3 := hy 1
    have h4 := hy 2
    simp only [Fin.sum_univ_three] at h2 h3 h4
    fin_cases k <;> fin_cases i <;> simp at hi hk ⊢ <;> linarith

/-- Each cone meets an orbit at most once. -/
theorem injOn_place_upperCone : InjOn place upperCone := fun y hy z hz h => by
  obtain h1 | ⟨k, h1⟩ := (place_eq_iff (ne_of_mem_of_not_mem hy zero_notMem_upperCone)
    (ne_of_mem_of_not_mem hz zero_notMem_upperCone)).1 h
  · exact h1.symm
  · exact absurd (h1 ▸ hz) (halfTurn_notMem_upperCone hy k)

/-- Each cone meets an orbit at most once. -/
theorem injOn_place_lowerCone : InjOn place lowerCone := fun y hy z hz h => by
  obtain h1 | ⟨k, h1⟩ := (place_eq_iff (ne_of_mem_of_not_mem hy zero_notMem_lowerCone)
    (ne_of_mem_of_not_mem hz zero_notMem_lowerCone)).1 h
  · exact h1.symm
  · exact absurd (h1 ▸ hz) (halfTurn_notMem_lowerCone hy k)

private theorem exists_signs {a b c : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (h' : a ≠ 0 ∨ c ≠ 0)
    (h'' : b ≠ 0 ∨ c ≠ 0) :
    (0 < a + b ∧ 0 < a + c ∧ 0 < b + c ∨ a < 0 ∧ b < 0 ∧ c < 0) ∨
    (0 < a + -b ∧ 0 < a + -c ∧ 0 < -b + -c ∨ a < 0 ∧ -b < 0 ∧ -c < 0) ∨
    (0 < -a + b ∧ 0 < -a + -c ∧ 0 < b + -c ∨ -a < 0 ∧ b < 0 ∧ -c < 0) ∨
    (0 < -a + -b ∧ 0 < -a + c ∧ 0 < -b + c ∨ -a < 0 ∧ -b < 0 ∧ c < 0) := by
  obtain ha | rfl | ha := lt_trichotomy a 0 <;> obtain hb | rfl | hb := lt_trichotomy b 0 <;>
    obtain hc | rfl | hc := lt_trichotomy c 0 <;>
    first
    | simp at h h' h''; done
    | exact .inl (.inr ⟨ha, hb, hc⟩)
    | exact .inl (.inl ⟨by linarith, by linarith, by linarith⟩)
    | exact .inr (.inl (.inl ⟨by linarith, by linarith, by linarith⟩))
    | exact .inr (.inr (.inl (.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact .inr (.inr (.inr (.inl ⟨by linarith, by linarith, by linarith⟩)))
    | exact .inr (.inl (.inr ⟨by linarith, by linarith, by linarith⟩))
    | exact .inr (.inr (.inl (.inr ⟨by linarith, by linarith, by linarith⟩)))
    | exact .inr (.inr (.inr (.inr ⟨by linarith, by linarith, by linarith⟩)))

/-- **The orbits off the axes** meet one of the cones. -/
theorem exists_mem_cone {y : Space} (hy : ∀ k, halfTurn k y ≠ y) :
    ∃ z, (z = y ∨ ∃ k, z = halfTurn k y) ∧ z ∈ upperCone ∪ lowerCone := by
  have h1 (i j k : Fin 3) (h : ∀ l, l ≠ k → l = i ∨ l = j) : y i ≠ 0 ∨ y j ≠ 0 := by
    by_contra! h'
    refine hy k (PiLp.ext fun l => ?_)
    rw [halfTurn_apply]
    split_ifs with hl
    · rfl
    · obtain rfl | rfl := h l hl <;> simp [h']
  have h2 {z : Space} (h : 0 < z 0 + z 1 ∧ 0 < z 0 + z 2 ∧ 0 < z 1 + z 2 ∨
      z 0 < 0 ∧ z 1 < 0 ∧ z 2 < 0) : z ∈ upperCone ∪ lowerCone :=
    h.imp (fun h k => by rw [Fin.sum_univ_three]; fin_cases k <;> simp <;> linarith)
      fun h k => by fin_cases k <;> simp [h]
  obtain h | h | h | h := exists_signs (h1 0 1 2 (by decide)) (h1 0 2 1 (by decide))
    (h1 1 2 0 (by decide))
  · exact ⟨y, .inl rfl, h2 h⟩
  · exact ⟨_, .inr ⟨0, rfl⟩, h2 (by simpa [halfTurn_apply] using h)⟩
  · exact ⟨_, .inr ⟨1, rfl⟩, h2 (by simpa [halfTurn_apply] using h)⟩
  · exact ⟨_, .inr ⟨2, rfl⟩, h2 (by simpa [halfTurn_apply] using h)⟩

end FurtherProofs.WebHomology.Turnover
