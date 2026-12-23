/-
The ovals of the column level and their crossings with the walls.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Clean.Window
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Stage.Discs

/-!
# The crossings of the ovals

In coordinates the core of the oval of a row runs at the phase zero round the point of the row
between its holes and meets the row at the two ends only, outside the holes.  So it crosses each
wall of its row once and no other wall, and it avoids the circles and the pole.

## Main results

* `HandleCalculus.Calculus.IsOvalSystem.exists_core`
* `HandleCalculus.Calculus.IsColumnLevel.secondCoord_oval_mem_sideSegment_iff`
* `HandleCalculus.Calculus.crosses_ovals`
-/

noncomputable section

open Set Metric Function Real
open scoped Manifold ContDiff Topology
open Canon (ClosedOrientedManifold SphereThree)
open Kirby (secondCoord firstCoord)
open Kirby.Straightening (join)

namespace HandleCalculus.Calculus

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {k : ℕ} {ε e : ℝ} {Y : ClosedOrientedManifold 3} {j : Y.carrier → E4}
  {A : E4 ≃ₗᵢ[ℝ] E4} {ψ : SphereThree → Y.carrier} {σ : Fin (k + k) → ℝ × ℂ → Y.carrier}
  {α β m : ℝ → ℝ}

/-- The drawing into the interval has slope one at zero. -/
theorem hasDerivAt_squashReal_zero : HasDerivAt squashReal 1 0 := by
  have h := (hasDerivAt_id (0 : ℝ)).div
    (((hasDerivAt_pow 2 (0 : ℝ)).const_add 1).sqrt (by norm_num)) (by norm_num)
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => rfl)).congr_deriv ?_
  simp

/-- The circle of the chart goes into the domain. -/
theorem ovalPoint_circleExp_mem_planeDomain (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) (t : ℝ) :
    ovalPoint k ε l (Circle.exp t) ∈ planeDomain k :=
  ovalPoint_mem_planeDomain hε l (by rw [Circle.norm_coe]; norm_num)

/-- **The cores of the ovals in coordinates.** -/
theorem IsOvalSystem.exists_core {b : Fin k → ℝ × ℂ → Y.carrier} (hb : IsOvalSystem k A ψ b) :
    ∃ ε ∈ Ioc (0 : ℝ) 1, ∀ l t,
      b l (t, 0) = ψ (planePoint A (0, ovalPoint k ε l (Circle.exp t))) := by
  obtain ⟨ε, hε, hb⟩ := hb
  refine ⟨ε, hε, fun l t => hb l t 0 _ (by simp) ?_⟩
  rw [planePoint, dif_pos (norm_two_smul_lt (ovalPoint_circleExp_mem_planeDomain hε l t)).le]
  simp [ovalChart, Cerf.planarTube]

/-- The circle reaches the segment of a side at its point of that side only, in its own row. -/
theorem ovalPoint_circleExp_mem_sideSegment_iff (hε : ε ∈ Ioc (0 : ℝ) 1) (he : e = 1 ∨ e = -1)
    (l l' : Fin k) (t : ℝ) :
    ovalPoint k ε l' (Circle.exp t) ∈ sideSegment k e l ↔
      l' = l ∧ ∃ z : ℤ, t = e * (π / 2) + z * (2 * π) := by
  have he' : (Circle.exp (e * (π / 2)) : ℂ) = ⟨0, e⟩ := by
    rw [Circle.coe_exp]
    apply Complex.ext <;> simp only [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      rcases he with rfl | rfl <;> simp
  rw [← Circle.exp_eq_exp, ← Circle.coe_inj, he']
  refine (and_congr_left' (im_ovalPoint_eq_iff hε)).trans ?_
  show (l' = l ∧ _) ∧ 1 / 8 ≤ e * (9 / 20 * squashReal (Circle.exp t : ℂ).im) ↔ _
  rw [and_assoc, Complex.ext_iff]
  refine and_congr_right fun _ => and_congr_right fun hre => ?_
  have hsq : (Circle.exp t : ℂ).im ^ 2 = 1 := by
    have h := Complex.sq_norm (Circle.exp t : ℂ)
    rw [Circle.norm_coe, Complex.normSq_apply, hre] at h
    linarith
  have h2 : squashReal 1 = 1 / √2 := by norm_num [squashReal]
  have h3 : squashReal (-1) = -(1 / √2) := by norm_num [squashReal, neg_div]
  have h4 : 2 / 3 ≤ 1 / √2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rcases sq_eq_one_iff.1 hsq with h | h <;> rcases he with rfl | rfl <;>
    simp only [h, h2, h3] <;> constructor <;> intro <;> first | trivial | linarith

/-- Where the circle meets its row it crosses it at a nonzero speed. -/
theorem im_deriv_ovalPoint_circleExp_ne_zero (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) {t : ℝ}
    (ht : cos t = 0) :
    (deriv (fun s => ovalPoint k ε l (Circle.exp s)) t).im ≠ 0 := by
  have hc : DifferentiableAt ℝ (fun s => ovalPoint k ε l (Circle.exp s)) t :=
    ((contDiff_ovalPoint ε l).comp Cerf.contDiff_circleExp).differentiable (by simp) t
  have h1 : HasDerivAt (fun s => rowHeight k l + ε * (rowGap k / 4) * squashReal (cos s))
      (ε * (rowGap k / 4) * (1 * -sin t)) t :=
    (((ht ▸ hasDerivAt_squashReal_zero : HasDerivAt squashReal 1 (cos t)).comp t
      (hasDerivAt_cos t)).const_mul _).const_add _
  have h2 : HasDerivAt (fun s => rowHeight k l + ε * (rowGap k / 4) * squashReal (cos s))
      (deriv (fun s => ovalPoint k ε l (Circle.exp s)) t).im t := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hc.hasDerivAt).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => ?_)
    simp [ovalPoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  rw [h2.unique h1]
  have hs : sin t ≠ 0 := fun h => by nlinarith [sin_sq_add_cos_sq t]
  exact mul_ne_zero (mul_pos hε.1 (div_pos (rowGap_mem k).1 four_pos)).ne'
    (mul_ne_zero one_ne_zero (neg_ne_zero.2 hs))

/-- The centre of a side of a row. -/
theorem exists_pairCentre_side (he : e = 1 ∨ e = -1) (l : Fin k) :
    ∃ i, pairCentre k i = ⟨e / 8, rowHeight k l⟩ := by
  rcases he with rfl | rfl
  · exact ⟨Fin.natAdd k l, (Fin.append_right ..).trans (by norm_num)⟩
  · refine ⟨Fin.castAdd k l, (Fin.append_left ..).trans ?_⟩
    rw [rowCentre]
    norm_num

namespace IsColumnLevel

variable (h : IsColumnLevel k (pairCentre k) Y j A ψ σ α β m)

include h

/-- Over the domain the surgery map keeps the segments. -/
theorem secondCoord_planePoint_mem_sideSegment_iff (he : e = 1 ∨ e = -1) (l : Fin k) {p : ℝ × ℂ}
    (hp : p.2 ∈ planeDomain k) :
    secondCoord (j (ψ (planePoint A p))) ∈ sideSegment k e l ↔ p.2 ∈ sideSegment k e l := by
  obtain ⟨i, hi⟩ := exists_pairCentre_side he l
  rw [h.mem_sideSegment_iff (fun i => ?_) he hi (h.planePoint_notMem hp)]
  · rw [planeCoord, symm_planePoint (norm_two_smul_lt hp).le,
      Kirby.Straightening.secondCoord_join, smul_smul]
    norm_num
  · obtain ⟨a, l', ha, e'⟩ := pairCentre_eq i
    exact ⟨a, l', by rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num, e'⟩

/-- **The ovals meet the sides of the rows at one time in a period, each in its own row.** -/
theorem secondCoord_oval_mem_sideSegment_iff (hε : ε ∈ Ioc (0 : ℝ) 1) (he : e = 1 ∨ e = -1)
    (l l' : Fin k) (φ t : ℝ) :
    secondCoord (j (ψ (planePoint A (φ, ovalPoint k ε l' (Circle.exp t))))) ∈ sideSegment k e l ↔
      l' = l ∧ ∃ z : ℤ, t = e * (π / 2) + z * (2 * π) :=
  (h.secondCoord_planePoint_mem_sideSegment_iff he l
    (ovalPoint_circleExp_mem_planeDomain hε l' t)).trans
      (ovalPoint_circleExp_mem_sideSegment_iff hε he l l' t)

/-- Where an oval meets its row the height changes at a nonzero speed. -/
theorem deriv_planeHeight_oval_ne_zero (hε : ε ∈ Ioc (0 : ℝ) 1) (l : Fin k) (φ : ℝ) {t : ℝ}
    (ht : cos t = 0) :
    deriv (fun s => planeHeight j (ψ (planePoint A (φ, ovalPoint k ε l (Circle.exp s))))) t
      ≠ 0 := by
  have hmem := ovalPoint_circleExp_mem_planeDomain hε l
  rw [show (fun s => planeHeight j (ψ (planePoint A (φ, ovalPoint k ε l (Circle.exp s))))) =
      fun s => (planePush k α (ovalPoint k ε l (Circle.exp s))).im from
    funext fun s => congrArg Complex.im (h.secondCoord_planePoint (p := (φ, _)) (hmem s))]
  have hc : DifferentiableAt ℝ (fun s => ovalPoint k ε l (Circle.exp s)) t :=
    ((contDiff_ovalPoint ε l).comp Cerf.contDiff_circleExp).differentiable (by simp) t
  have hF := ((h.contDiffAt_planePush (hmem t)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun s => (planePush k α (ovalPoint k ε l (Circle.exp s))).im)
      (fderiv ℝ (planePush k α) (ovalPoint k ε l (Circle.exp t))
        (deriv (fun s => ovalPoint k ε l (Circle.exp s)) t)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hF.comp_hasDerivAt_of_eq t hc.hasDerivAt rfl)
  rw [hd.deriv]
  refine h.im_fderiv_planePush_ne_zero (hmem t) ((im_ovalPoint_eq_iff hε).2 ⟨rfl, ?_⟩)
    (im_deriv_ovalPoint_circleExp_ne_zero hε l ht)
  simpa [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] using ht

/-- The pole lies off the circles. -/
theorem northPole_notMem :
    SphereThree.northPole ∉ (roundFramedLink h.circles).toLink.sphereImage := by
  intro hm
  obtain ⟨i, hi⟩ := (mem_sphereImage_roundFramedLink_iff h.circles _).1 hm
  rw [h.pole, Kirby.Straightening.secondCoord_join, unitCentre] at hi
  obtain ⟨a, l, ha, e'⟩ := pairCentre_eq i
  have := congrArg Complex.re hi
  rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num [e'] at this

/-- The coordinates do not reach the pole. -/
theorem planePoint_ne_pole {p : ℝ × ℂ} (hp : p.2 ∈ planeDomain k) :
    ψ (planePoint A p) ≠ ψ SphereThree.northPole := by
  intro e'
  obtain ⟨a, -, ha⟩ := h.exists_pos_smul_firstCoord h.northPole_notMem
  refine h.firstCoord_planePoint_ne_zero hp ?_
  rw [e', ha, h.pole, Kirby.Straightening.firstCoord_join, smul_zero]

end IsColumnLevel

variable {Y₂ : ClosedOrientedManifold 3} {j₂ : Y₂.carrier → E4} {ψ₂ : SphereThree → Y₂.carrier}
  {σ₂ : Fin (k + k) → ℝ × ℂ → Y₂.carrier}

/-- Each oval crosses each of the two walls of its row once and no other wall. -/
theorem crossesInStages_sideSegment (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)
    {b : Fin k → ℝ × ℂ → Y₂.carrier} (hb : IsOvalSystem k A ψ₂ b) (he : e = 1 ∨ e = -1) :
    CrossesInStages (planeHeight j₂) (fun l => {y | secondCoord (j₂ y) ∈ sideSegment k e l})
      (Equiv.refl _) univ b := by
  obtain ⟨ε, hε, hcore⟩ := hb.exists_core
  have hmem : ∀ l l' t, secondCoord (j₂ (b l' (t, 0))) ∈ sideSegment k e l ↔
      l' = l ∧ ∃ z : ℤ, t = e * (π / 2) + z * (2 * π) := fun l l' t => by
    rw [hcore]
    exact h₂.secondCoord_oval_mem_sideSegment_iff hε he l l' 0 t
  refine ⟨fun l => ⟨e * (π / 2), (hmem l l _).2 ⟨rfl, 0, by simp⟩,
    fun t ht => ((hmem l l t).1 ht).2, ?_⟩, fun l l' hne _ t ht => hne ((hmem l l' t).1 ht).1.symm⟩
  rw [show (planeHeight j₂ ∘ fun t => b l (t, 0)) = fun t =>
      planeHeight j₂ (ψ₂ (planePoint A (0, ovalPoint k ε l (Circle.exp t)))) from
    funext fun t => congrArg (planeHeight j₂) (hcore l t)]
  exact h₂.deriv_planeHeight_oval_ne_zero hε l 0 (by rcases he with rfl | rfl <;> simp)

/-- **The ovals cross both walls of their rows**, and avoid the circles and the pole. -/
theorem crosses_ovals (h₂ : IsColumnLevel k (pairCentre k) Y₂ j₂ A ψ₂ σ₂ α β m)
    {b : Fin k → ℝ × ℂ → Y₂.carrier} (hb : IsOvalSystem k A ψ₂ b) :
    CrossesInStages (planeHeight j₂) (leftWall k j₂) (Equiv.refl _) univ b ∧
      CrossesInStages (planeHeight j₂) (rightWall k j₂) (Equiv.refl _) univ b ∧
      ∀ l t, b l (t, 0) ∈ ψ₂ '' (roundFramedLink h₂.circles).toLink.sphereImageᶜ ∧
        b l (t, 0) ≠ ψ₂ SphereThree.northPole := by
  obtain ⟨ε, hε, hcore⟩ := hb.exists_core
  have hl : leftWall k j₂ = fun l => {y | secondCoord (j₂ y) ∈ sideSegment k (-1) l} :=
    funext fun l => Set.ext mem_leftWall_iff
  have hr : rightWall k j₂ = fun l => {y | secondCoord (j₂ y) ∈ sideSegment k 1 l} :=
    funext fun l => Set.ext mem_rightWall_iff
  refine ⟨hl ▸ crossesInStages_sideSegment h₂ hb (Or.inr rfl),
    hr ▸ crossesInStages_sideSegment h₂ hb (Or.inl rfl), fun l t => ?_⟩
  have hp := ovalPoint_circleExp_mem_planeDomain hε l t
  rw [hcore]
  exact ⟨⟨_, h₂.planePoint_notMem (p := (0, _)) hp, rfl⟩,
    h₂.planePoint_ne_pole (p := (0, _)) hp⟩

end HandleCalculus.Calculus

end
