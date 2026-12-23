/-
Turns of discs over a thin knot round the axis.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Rotation
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Strands
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Covectors
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Boundary
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Trails
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word

/-!
# Turns of discs over a thin knot

The turn of a disc round the axis is the change of the angle along its boundary arcs, in the
coordinates of the conormal torus.  It says over which half of the circle a disc goes.

## Main results

* `KnotContact.LinkCoordinates.HasClasses.rotatesBy`,
  `KnotContact.LinkCoordinates.HasClasses.tiltsBy`:
  the turns from the coordinates.
* `KnotContact.Thin.rotatesBy_of_isOver`: discs over half of the circle.
-/

open Filter Set Topology Braid

noncomputable section

namespace KnotContact

open Thin

variable {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {ε : ℝ} {K : SpaceKnot}
  {J : Phase → Phase →L[ℝ] Phase} {D : ConeDisc K J}

/-- The angle of a point of a strand. -/
theorem Thin.hasArg_point (h : IsConfLoop ρ r z) (hε : 0 ≤ ε) (i : Fin n) (θ : ℝ) :
    HasArg (planar (point r z ε i θ)) θ := by
  refine ⟨1 + ε * r i θ, add_pos_of_pos_of_nonneg one_pos (mul_nonneg hε (h.pos i θ).le), ?_⟩
  rw [planar, point, ClosedBraid.cyl, Complex.exp_mul_I]
  simp
  ring

/-- The angle of a covector at a point of a strand. -/
theorem Thin.hasArg_across (h : IsConfLoop ρ r z) (hε : 0 ≤ ε) (i : Fin n) {θ φ : ℝ} {q : Space}
    (hφ : HasAngle θ φ q) : HasArg (across (point r z ε i θ, q)) φ := by
  obtain ⟨s, hs, h1, h2⟩ := hφ
  refine ⟨s, hs, ?_⟩
  have h3 : 0 < 1 + ε * r i θ := add_pos_of_pos_of_nonneg one_pos (mul_nonneg hε (h.pos i θ).le)
  have h4 : planar (point r z ε i θ) = (1 + ε * r i θ : ℝ) * Complex.exp (θ * Complex.I) := by
    rw [planar, point, ClosedBraid.cyl, Complex.exp_mul_I]
    simp
    ring
  have h5 : (point r z ε i θ 0 * q 0 + point r z ε i θ 1 * q 1) / (1 + ε * r i θ) =
      s * Real.cos φ := by
    rw [← h1, div_eq_iff h3.ne', point, ClosedBraid.cyl, ClosedBraid.cyl, PiLp.inner_apply]
    simp [Fin.sum_univ_three]
    ring
  rw [across]
  dsimp only
  rw [h4, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_of_nonneg h3.le,
    mul_one, h5, h2, Complex.exp_mul_I]
  push_cast
  ring

/-- **Changes along a disc from the coordinates of its boundary.** -/
theorem LinkCoordinates.HasClasses.hasArgChange {p : Space} {S : LinkCoordinates K p} {X : Type}
    {F : X → S.FramedChord} {x : X} {y : Fin D.arity → X} {A : Fin (D.arity + 1) → Fin 3 → ℤ}
    (hA : S.HasClasses D.toFun D.puncture (fun i => F (y i)) (F x) A) {g : Phase → ℂ}
    {f : (Fin 3 → ℝ) → ℝ} (hf : Continuous f)
    (hgf : ∀ v, HasArg (g (torusPoint K S.normal (v 0) (v 1))) (f v))
    (hg : ∀ (x : Phase) (c : ℝ), 0 < c → ∀ a, HasArg (g x) a → HasArg (g (x.1, c • x.2)) a) :
    D.HasArgChange g (∑ j, arcChange f (fun x => (F x).left) (fun x => (F x).right) x y A j) := by
  obtain ⟨G, lift, -, -, -, -, hlift, hbot, htop, hlr⟩ := hA
  refine ⟨fun s => f (lift s), _, _, fun s hs => ⟨hf.continuousAt.comp (hlift s hs).1, ?_⟩,
    fun j => ⟨?_, ?_⟩, rfl⟩
  · obtain ⟨h1, -⟩ | ⟨h1, -⟩ := (hlift s hs).2
    · obtain ⟨-, t, ht, -⟩ := D.boundary s hs
      exact absurd (ht.trans h1) (S.ne t)
    · have h2 := norm_pos_iff.2 (D.boundary s hs).1
      have h3 := hg _ _ h2 _ (h1 ▸ hgf (lift s))
      rwa [unitCovector, smul_smul, mul_inv_cancel₀ h2.ne', one_smul] at h3
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact (hf.tendsto _).comp hbot
    · exact (hf.tendsto _).comp (hlr i).2
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [arcEnd, Function.comp_def] using (hf.tendsto _).comp htop
    · simpa [arcEnd, Function.comp_def] using (hf.tendsto _).comp (hlr i).1

section Classes

variable {p : Space} {S : LinkCoordinates K p} {X : Type} {F : X → S.FramedChord} {x : X}
  {y : Fin D.arity → X} {A : Fin (D.arity + 1) → Fin 3 → ℤ}

/-- **The turn of a disc round the axis** from the coordinates of its boundary. -/
theorem LinkCoordinates.HasClasses.rotatesBy
    (hA : S.HasClasses D.toFun D.puncture (fun i => F (y i)) (F x) A) (h : IsConfLoop ρ r z)
    (hε : 0 ≤ ε) {i₀ : Fin n} (hK : ∀ a, K 0 a = point r z ε i₀ (n * a)) :
    D.RotatesBy (∑ j, arcChange (fun v => n * v 0) (fun x => (F x).left) (fun x => (F x).right)
      x y A j) := by
  refine hA.hasArgChange (by fun_prop) (fun v => ?_) fun _ _ _ _ => id
  rw [torusPoint, hK]
  exact hasArg_point h hε i₀ _

/-- **The turn of the covectors of a disc** from the coordinates of its boundary. -/
theorem LinkCoordinates.HasClasses.tiltsBy
    (hA : S.HasClasses D.toFun D.puncture (fun i => F (y i)) (F x) A) (h : IsConfLoop ρ r z)
    (hε : 0 ≤ ε) {i₀ : Fin n} (hK : ∀ a, K 0 a = point r z ε i₀ (n * a)) {Θ : (Fin 3 → ℝ) → ℝ}
    (hΘ : Continuous Θ)
    (hΘK : ∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) :
    D.TiltsBy (∑ j, arcChange Θ (fun x => (F x).left) (fun x => (F x).right) x y A j) := by
  refine hA.hasArgChange hΘ (fun v => ?_) fun _ _ hc _ h => h.across_smul hc
  have h1 := hasArg_across h hε i₀ (hΘK v)
  rwa [← hK] at h1

end Classes

/-- Over an interval of angles around `m`, shorter than the circle, the angle is a continuous
function. -/
private theorem exists_branch (h : IsConfLoop ρ r z) (hε : 0 ≤ ε) (m : ℝ) : ∃ φ : Space → ℝ,
    ∀ i, ∀ θ ∈ Ioo (m - Real.pi) (m + Real.pi),
      φ (point r z ε i θ) = θ ∧ ContinuousAt φ (point r z ε i θ) := by
  refine ⟨fun q => m + (planar q * Complex.exp ((-m : ℝ) * Complex.I)).arg, fun i θ hθ => ?_⟩
  have h1 : HasArg (planar (point r z ε i θ) * Complex.exp ((-m : ℝ) * Complex.I)) (θ - m) :=
    (hasArg_point h hε i θ).mul ⟨1, one_pos, by simp⟩
  obtain ⟨R, hR, h2⟩ := h1
  have h3 : (planar (point r z ε i θ) * Complex.exp ((-m : ℝ) * Complex.I)).arg = θ - m := by
    rw [h2, Complex.arg_real_mul _ hR, Complex.arg_exp_mul_I, toIocMod_eq_self]
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  refine ⟨by simp only [h3]; ring, continuousAt_const.add ?_⟩
  have h4 : Continuous fun q : Space => planar q * Complex.exp ((-m : ℝ) * Complex.I) := by
    unfold planar
    fun_prop
  refine (Complex.continuousAt_arg ?_).comp (f := fun q : Space =>
    planar q * Complex.exp ((-m : ℝ) * Complex.I)) h4.continuousAt
  refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
  · rw [h3]
    linarith [hθ.2]
  · rw [h2]
    exact mul_ne_zero (by exact_mod_cast hR.ne') (Complex.exp_ne_zero _)

/-- **A disc that goes over half of the circle makes half a turn**, if its negative chords join
points at one angle. -/
theorem Thin.rotatesBy_of_isOver (h : IsConfLoop ρ r z) (hε : 0 ≤ ε) {θ w : ℝ}
    (hw : w < Real.pi / 2) {σ : ℤˣ}
    (hD : D.IsOver (strandsOver r z ε ((fun a => θ + σ * a) '' Icc (-w) (Real.pi + w))))
    (hfinish : ∃ i, point r z ε i θ = D.positive.finish.1)
    (hstart : ∃ i, point r z ε i (θ + Real.pi) = D.positive.start.1)
    (hneg : ∀ j, ∃ i i' φ, point r z ε i φ = (D.negative j).start.1 ∧
      point r z ε i' φ = (D.negative j).finish.1) : D.RotatesBy (σ * Real.pi) := by
  set U := strandsOver r z ε ((fun a => θ + σ * a) '' Icc (-w) (Real.pi + w))
  set m := θ + σ * (Real.pi / 2) with hm
  obtain ⟨φ, hφ⟩ := exists_branch h hε m
  have hpi := Real.pi_pos
  have hσ : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hU {q : Space} (hq : q ∈ U) : ContinuousAt φ q ∧ HasArg (planar q) (φ q) ∧
      φ q ∈ Ioo (m - Real.pi) (m + Real.pi) := by
    obtain ⟨i, _, ⟨a, ha, rfl⟩, rfl⟩ := mem_strandsOver.1 hq
    have h1 : θ + σ * a ∈ Ioo (m - Real.pi) (m + Real.pi) := by
      rcases hσ with hσ | hσ <;> rw [hm, hσ] <;> constructor <;> linarith [ha.1, ha.2]
    obtain ⟨h2, h3⟩ := hφ i _ h1
    exact ⟨h3, by rw [h2]; exact hasArg_point h hε i _, by rwa [h2]⟩
  have heq {w : ℂ} {a b : ℝ} (ha : HasArg w a) (hb : HasArg w b)
      (ha' : a ∈ Ioo (m - Real.pi) (m + Real.pi)) (hb' : b ∈ Ioo (m - Real.pi) (m + Real.pi)) :
      a = b := by
    obtain ⟨k, rfl⟩ := ha.exists_eq_add hb
    have h1 : |(k : ℝ)| < 1 := by
      rw [abs_lt]
      constructor <;> nlinarith [ha'.1, ha'.2, hb'.1, hb'.2]
    rw [Int.abs_lt_one_iff.1 (by exact_mod_cast h1 : |k| < 1)]
    simp
  have hadd {w : ℂ} {a : ℝ} (ha : HasArg w a) (k : ℤ) : HasArg w (a + 2 * Real.pi * k) := by
    obtain ⟨R, hR, rfl⟩ := ha
    refine ⟨R, hR, congrArg _ ((Complex.exp_periodic.int_mul k _).symm.trans (congrArg _ ?_))⟩
    push_cast
    ring
  have key {F : Filter ℝ} {x : Phase} (hx : Tendsto D.boundaryPoint F (𝓝 x)) (hxU : x.1 ∈ U) :
      Tendsto (fun s : ℝ => φ (D.toFun s).1) F (𝓝 (φ x.1)) :=
    (hU hxU).1.tendsto.comp hx.fst_nhds
  refine ⟨fun s => φ (D.toFun s).1, Fin.cons (φ D.positive.finish.1) fun j =>
    φ (D.negative j).start.1, Fin.snoc (fun j => φ (D.negative j).finish.1) (φ D.positive.start.1),
    fun s hs => ⟨?_, (hU (hD.boundary s hs)).2.1⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · exact key (x := D.boundaryPoint s) (D.continuousAt_boundaryPoint hs) (hD.boundary s hs)
  · refine Fin.cases ?_ (fun i => ?_) j
    · exact key D.tendsto_boundaryPoint_atBot hD.positive.2
    · exact key (D.tendsto_boundaryPoint_right i) (hD.negative i).1
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [arcEnd] using key D.tendsto_boundaryPoint_atTop hD.positive.1
    · simpa [arcEnd] using key (D.tendsto_boundaryPoint_left i) (hD.negative i).2
  · have h1 : φ D.positive.finish.1 = θ := by
      obtain ⟨-, h1, h2⟩ := hU hD.positive.2
      obtain ⟨i, hi⟩ := hfinish
      refine heq h1 (hi ▸ hasArg_point h hε i θ) h2 ?_
      rcases hσ with hσ | hσ <;> rw [hm, hσ] <;> constructor <;> linarith
    have h2 : φ D.positive.start.1 = θ + σ * Real.pi := by
      obtain ⟨-, h1, h2⟩ := hU hD.positive.1
      obtain ⟨i, hi⟩ := hstart
      have h3 : HasArg (planar D.positive.start.1) (θ + σ * Real.pi) := by
        have h3 := hi ▸ hasArg_point h hε i (θ + Real.pi)
        rcases hσ with hσ | hσ
        · simpa [hσ] using h3
        · rw [hσ]
          convert hadd h3 (-1) using 1
          push_cast
          ring
      refine heq h1 h3 h2 ?_
      rcases hσ with hσ | hσ <;> rw [hm, hσ] <;> constructor <;> linarith
    have h3 (j) : φ (D.negative j).finish.1 = φ (D.negative j).start.1 := by
      obtain ⟨i, i', a, hi, hi'⟩ := hneg j
      obtain ⟨-, h3, h4⟩ := hU (hD.negative j).1
      obtain ⟨-, h5, h6⟩ := hU (hD.negative j).2
      obtain ⟨k, hk⟩ := h5.exists_eq_add (hi' ▸ hasArg_point h hε i' a)
      exact heq (hk ▸ hadd (hi ▸ hasArg_point h hε i a) k) h3 h6 h4
    rw [Finset.sum_sub_distrib, Fin.sum_univ_castSucc, Fin.sum_univ_succ fun j =>
      (Fin.cons _ _ : Fin (D.arity + 1) → ℝ) j]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_zero, Fin.cons_succ, h1, h2, h3]
    ring

end KnotContact

end
