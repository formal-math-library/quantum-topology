/-
The parallel discs that cables of the great circle bound.
-/
import Canon.Lemmas.FurtherNotions.Models.CabledUnknot.NestedCables
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.InBall

/-!
# Discs of the cables

A cable of the great circle bounds parallel discs in the unit ball.  They are a part of a family of
nested round spheres, cut along a ball.

## Main definitions and results

* `FurtherNotions.discSet`, `FurtherNotions.discNormal`: the discs and their framing.
* `FurtherNotions.exists_discCut`: the discs and the rest of the spheres.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Metric Set Filter
open Lasagna Lasagna.TubeNeck
open Knot.SphereTube (tube tubeFun)

noncomputable section

namespace FurtherNotions

variable {c : (Fin 1 → ℕ) × (Fin 1 → ℕ)}

/-- The vector across the discs at the point with the coordinates `q`. -/
def discField (q : ℂ × ℂ) : TangentBundle (𝓡 4) Space :=
  ⟨discMap q, fderiv ℝ discMap q (0, Complex.I)⟩

/-- The parallel discs of the strands of a cable. -/
def discSet (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : Set Space :=
  {x | ∃ a : Strand c, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ x = discMap (z, a.point)}

/-- The framing of the discs. -/
def discNormal (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : Set (TangentBundle (𝓡 4) Space) :=
  {v | ∃ a : Strand c, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ v = discField (z, a.point)}

theorem discMap_mem_closedBall_iff {q : ℂ × ℂ} (hq : ‖q.2‖ ≤ 1) :
    discMap q ∈ closedBall (0 : Space) 1 ↔ ‖q.1‖ ≤ 1 := by
  rw [mem_closedBall_zero_iff]
  rcases lt_or_ge ‖q.1‖ 1 with h | h
  · exact iff_of_true (norm_discMap_lt hq h).le h.le
  · rw [norm_discMap hq (by linarith)]

/-- Radii of spheres whose quotients are at least three. -/
theorem exists_separation (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) : ∃ δ : ℝ, 0 < δ ∧
    ∀ r > 0, ∀ a a' : Strand c, nestRadius r δ a.point.re ≤ nestRadius r δ a'.point.re →
      a = a' ∨ 3 * nestRadius r δ a.point.re ≤ nestRadius r δ a'.point.re := by
  have h : ∀ᶠ δ : ℝ in atTop, ∀ a a' : Strand c, a.point.re < a'.point.re →
      Real.log 3 ≤ δ * (a'.point.re - a.point.re) := by
    refine eventually_all.2 fun a => eventually_all.2 fun a' => ?_
    by_cases h : a.point.re < a'.point.re
    · filter_upwards [eventually_ge_atTop (Real.log 3 / (a'.point.re - a.point.re))] with δ hδ _
      exact (div_le_iff₀ (sub_pos.2 h)).1 hδ
    · exact Eventually.of_forall fun δ h' => absurd h' h
  obtain ⟨δ, hδ, h0⟩ := (h.and (eventually_gt_atTop (0 : ℝ))).exists
  refine ⟨δ, h0, fun r hr a a' haa => ?_⟩
  have hle : a.point.re ≤ a'.point.re :=
    le_of_mul_le_mul_left (Real.exp_le_exp.1 (le_of_mul_le_mul_left haa hr)) h0
  rcases hle.eq_or_lt with e | hlt
  · exact .inl (Strand.point_injective (Subsingleton.elim _ _)
      (Complex.ext e (by rw [Shape.point_im, Shape.point_im])))
  · refine .inr ?_
    have h3 : 3 * Real.exp (δ * a.point.re) ≤ Real.exp (δ * a'.point.re) := by
      rw [← Real.exp_log (show (0 : ℝ) < 3 by norm_num), ← Real.exp_add, Real.exp_le_exp]
      linarith [hδ a a' hlt]
    rw [nestRadius, nestRadius, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h3 hr.le

/-- **The discs and the rest of the spheres.** -/
theorem exists_discCut (c : (Fin 1 → ℕ) × (Fin 1 → ℕ)) :
    ∃ (R : Strand c → ℝ) (W : Diagram (fun e : Empty => e.elim) (cable (tube 0) c))
      (O : Diagram (fun i : Option Empty => i.elim (cable (tube 0) c) fun e => e.elim)
        emptySphereLink)
      (N : Diagram (Sum.elim (fun e : Empty => e.elim) fun e : Empty => e.elim) emptySphereLink),
      IsInsertion W O.ball O.surface N.ball N.surface ∧
      (∀ a, R a ∈ Ioo (0 : ℝ) (1 / 2)) ∧ (∀ a a', R a ≤ R a' → a = a' ∨ 3 * R a ≤ R a') ∧
      N.surface.carrier = (⋃ a, roundSphere (R a)) ∧
      (∀ a z, (O.ball none).toFun (discMap (z, Strand.point a)) ∈ roundSphere (R a)) ∧
      W.surface.carrier = discSet c ∧ W.surface.normal = discNormal c := by
  obtain ⟨δ, hδ, hsep⟩ := exists_separation c
  have hcont := contDiff_discCoord.continuous
  -- the size of the ball
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space) 1).exists_bound_of_continuousOn
    (f := fun x => ((Real.exp (δ * (discCoord x).2.re), (discCoord x).2.im) : ℝ × ℝ))
    ((Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
      (continuous_snd.comp hcont)))).prodMk (Complex.continuous_im.comp
        (continuous_snd.comp hcont))).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self zero_le_one))
  obtain ⟨ρ, hρ, hρM⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * M < 1 / 2 := by
    refine ⟨1 / (2 * (M + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  have hexp : ∀ x ∈ closedBall (0 : Space) 1, nestRadius ρ δ (discCoord x).2.re < 1 / 2 :=
    fun x hx => (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((norm_fst_le (_ : ℝ × ℝ)).trans (hM x hx))) hρ.le).trans_lt hρM
  obtain ⟨b, κ, hκ, hb⟩ := exists_cuttingBall hρ hδ.ne' hρ.ne'
  have hκ0 : κ ≠ 0 := by rcases hκ with rfl | rfl; exacts [hρ.ne', neg_ne_zero.2 hρ.ne']
  have hκa : |κ| = ρ := by rcases hκ with rfl | rfl <;> simp [abs_of_pos hρ]
  have hbi : b.image ⊆ Metric.ball 0 1 := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := hexp x hx
    have h2 : |κ * (discCoord x).2.im| < 1 / 2 := by
      rw [abs_mul, hκa]
      exact (mul_le_mul_of_nonneg_left ((norm_snd_le (_ : ℝ × ℝ)).trans (hM x hx)) hρ.le).trans_lt
        hρM
    have h3 := nestPoint_sq ρ δ κ (discCoord x)
    rw [← discMap_discCoord x, hb, mem_ball_zero_iff,
      ← pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
    rw [h3]
    have h4 : nestPoint ρ δ κ (discCoord x) 3 = κ * (discCoord x).2.im := rfl
    rw [h4]
    nlinarith [nestRadius_pos hρ δ (discCoord x).2.re, abs_lt.1 h2]
  have hp1 : ∀ a : Strand c, ‖a.point‖ < 1 := norm_point_lt_one
  have hp : ∀ a : Strand c, ((a.point.re : ℝ) : ℂ) = a.point := fun a =>
    Complex.ext rfl (Shape.point_im c a).symm
  have hR : ∀ a : Strand c, nestRadius ρ δ a.point.re ∈ Ioo (0 : ℝ) (1 / 2) := fun a => by
    refine ⟨nestRadius_pos hρ _ _, ?_⟩
    have h := hexp (discMap (0, a.point))
      ((discMap_mem_closedBall_iff (hp1 a).le).2 (by simp))
    rwa [discCoord_discMap] at h
  obtain ⟨N₀, hc₀, hn₀, hf₀⟩ := exists_nest (r := fun a : Strand c => nestRadius ρ δ a.point.re)
    (fun a => ⟨(hR a).1, (hR a).2.trans (by norm_num)⟩) (fun a a' h => by
      rcases hsep ρ hρ a a' h.le with e | h3
      · exact e
      · have := (hR a).1
        linarith [show nestRadius ρ δ a.point.re = nestRadius ρ δ a'.point.re from h]) hκ0
    (ε := Strand.direction) (fun a => by
      rcases a.direction_eq with h | h <;> rw [h] <;> norm_num) Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at hc₀ hf₀
  obtain ⟨N, -, hNS⟩ := N₀.exists_rename (L' := Sum.elim (fun e : Empty => (e.elim : SphereLink))
    fun e : Empty => e.elim) (Equiv.sumEmpty Empty Empty) (by rintro (e | e) <;> exact e.elim)
  obtain ⟨W, O, hins, hO, -, -, -, -, hWc, -, hWn⟩ := N.exists_insertion_of_crosses b
    (cable (tube 0) c) hbi (fun e => e.elim) (fun e => e.elim)
    (crosses_cable c hρ hδ.ne' hκ0 hb (by rw [hNS, hc₀]) (by rw [hNS, hn₀]) (by rw [hNS, hf₀]))
  have hsph : ∀ (a : Strand c) z, b.toFun (discMap (z, a.point)) ∈
      roundSphere (nestRadius ρ δ a.point.re) := fun a z => by
    rw [hb, ← hp a, Complex.ofReal_re]
    exact (nestPoint_mem_roundSphere_iff hρ hδ.ne' hκ0).2 rfl
  have hmem : ∀ (a : Strand c) {z : ℂ}, ‖z‖ ≤ 1 → discMap (z, a.point) ∈ closedBall (0 : Space) 1 :=
    fun a z hz => (discMap_mem_closedBall_iff (hp1 a).le).2 hz
  have hWs : W.surface.carrier = discSet c := by
    refine b.injOn_closedBall_euclidean.image_eq_image_iff W.carrier_subset' ?_ |>.1 ?_
    · rintro _ ⟨a, z, hz, rfl⟩
      exact hmem a hz
    · rw [hWc, hNS, hc₀]
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        obtain ⟨a, ha⟩ := mem_iUnion.1 hy
        rw [← discMap_discCoord x, hb, nestPoint_mem_roundSphere_iff hρ hδ.ne' hκ0, hp] at ha
        refine mem_image_of_mem _ ⟨a, (discCoord x).1, ?_, ?_⟩
        · rwa [← discMap_mem_closedBall_iff (ha ▸ (hp1 a).le), discMap_discCoord]
        · rw [← ha]
          exact (discMap_discCoord x).symm
      · rintro ⟨_, ⟨a, z, hz, rfl⟩, rfl⟩
        exact ⟨mem_iUnion.2 ⟨a, hsph a z⟩, mem_image_of_mem _ (hmem a hz)⟩
  -- the framing
  have hfield : ∀ (a : Strand c) {z : ℂ}, ‖z‖ ≤ 1 →
      tangentMap (𝓡 4) (𝓡 4) b.toFun (discField (z, a.point)) =
        ⟨b.toFun (discMap (z, a.point)), κ • EuclideanSpace.single 3 1⟩ := fun a z hz => by
    rw [tangentMap_euclidean_apply]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    have h1 : HasDerivAt (fun s : ℝ => ((z, a.point + s * Complex.I) : ℂ × ℂ)) (0, Complex.I) 0 :=
      (hasDerivAt_const _ _).prodMk (by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).const_add a.point)
    have h2 := (contDiff_discMap.differentiable (by simp)
      (z, a.point)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp)
    have h3 := (b.mdifferentiableAt_toFun (hmem a hz)).differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp)
    refine h3.unique ?_
    refine (hasDerivAt_nestPoint_across ρ δ κ z a.point.re).congr_of_eventuallyEq
      (Eventually.of_forall fun s => ?_)
    rw [hp]
    exact hb _
  refine ⟨_, W, O, N, hins, hR, hsep ρ hρ, by rw [hNS, hc₀], fun a z => hO ▸ hsph a z, hWs, ?_⟩
  refine b.injOn_tangentMap_euclidean.image_eq_image_iff
    (fun v hv => W.carrier_subset' (W.surface.proj_mem_carrier_of_mem_normal hv)) ?_ |>.1 ?_
  · rintro _ ⟨a, z, hz, rfl⟩
    exact hmem a hz
  · rw [hWn, hNS, hn₀, hc₀]
    ext v
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hyb⟩
      obtain ⟨_, ⟨a, z, hz, rfl⟩, rfl⟩ : y ∈ b.toFun '' discSet c := by
        rw [← hWs, hWc, hNS, hc₀]
        exact ⟨hy, hyb⟩
      exact ⟨_, ⟨a, z, hz, rfl⟩, hfield a hz⟩
    · rintro ⟨_, ⟨a, z, hz, rfl⟩, rfl⟩
      rw [hfield a hz]
      exact ⟨⟨_, mem_iUnion.2 ⟨a, hsph a z⟩, rfl⟩, mem_image_of_mem _ (hmem a hz)⟩

end FurtherNotions

end
