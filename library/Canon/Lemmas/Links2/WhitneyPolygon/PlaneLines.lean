/-
Lines in the plane, the turning of functions along the sides of a polygon, and polygons in the first
symmetric product of the plane.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym
import Canon.Published2.WhitneyPolygon.Basic

/-!
# Polygons and lines in the plane

## Main results

* `Published2.WhitneyPolygon.sum_sub_eq_zero`: an argument of a function without zeros on the disk
  has no increase along the sides together.
* `Published2.WhitneyPolygon.isTangentVector_line_iff`, `isCornerAngle_line_iff`: the tangent
  vectors of a line and the angle of two lines.
* `Published2.WhitneyPolygon.isWhitneyPolygon_symDisk_iff`, `homotopicWith_of_symDisk`: polygons in
  the first symmetric product of the plane and their homotopies are those in the plane.
-/

noncomputable section

open Complex Metric Set

open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

open FloerAnalysis.TriangleModel (single planeSym pt symDisk)

open scoped Real

namespace Published2.WhitneyPolygon

variable {m : ℕ}

/-- A continuous function on a short interval with values in the multiples of `2π` is constant. -/
theorem eq_of_exp_eq_one {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hb : b ≤ a + 2 * π)
    (hf : ContinuousOn f (Icc a b)) (h : ∀ t ∈ Icc a b, Complex.exp (f t * I) = 1) : f b = f a := by
  have key := sub_add_sub_eq_zero_of_exp_eq (ψ := fun _ => 1) continuousOn_const
    (fun _ _ => one_ne_zero) 1 hab hb (ϑ₂ := fun _ => 0) hf continuousOn_const
    (fun t ht => by simpa using h t ht) (fun t _ => by simp)
  linarith

/-- Each side is shorter than a full turn. -/
theorem side_le (P : PolygonVertices m) (j : Fin (m + 1)) :
    P.angle (Fin.last (m + 1)) ≤ P.angle j.succ ∧ P.angle j.succ ≤ P.angle j.castSucc ∧
      P.angle j.castSucc ≤ P.angle 0 :=
  ⟨P.strictAnti_angle.antitone (Fin.le_last _),
    (P.strictAnti_angle (Fin.castSucc_lt_succ (i := j))).le,
      P.strictAnti_angle.antitone (Fin.zero_le _)⟩

/-- The increases of a function between consecutive elements add up to the whole. -/
theorem sum_castSucc_sub_succ {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (f j.castSucc - f j.succ) = f 0 - f (Fin.last n) := by
  have h1 := Fin.sum_univ_succ f
  have h2 := Fin.sum_univ_castSucc f
  rw [Finset.sum_sub_distrib]
  linarith

/-- Let `ψ` be continuous and without zeros on the closed disk, and let the functions `ϑ j` be twice
an argument of it along the sides of a polygon.  Their increases add up to zero. -/
theorem sum_sub_eq_zero {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ (closedBall 0 1))
    (h0 : ∀ z ∈ closedBall (0 : ℂ) 1, ψ z ≠ 0) (P : PolygonVertices m) {ϑ : Fin (m + 1) → ℝ → ℝ}
    (hϑ : ∀ j, ContinuousOn (ϑ j) (Icc (P.angle j.succ) (P.angle j.castSucc)))
    (h : ∀ j, ∀ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc), Complex.exp (ϑ j t * I) =
      (ψ (Complex.exp (t * I)) / ‖ψ (Complex.exp (t * I))‖) ^ 2) :
    ∑ j, (ϑ j (P.angle j.castSucc) - ϑ j (P.angle j.succ)) = 0 := by
  have hmem : ∀ t : ℝ, Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t => (circlePt t).2
  have hc : Continuous fun t : ℝ => ψ (Complex.exp (t * I)) :=
    hψ.comp_continuous (by fun_prop) hmem
  have hne : ∀ t : ℝ, (‖ψ (Complex.exp (t * I))‖ : ℂ) ≠ 0 := fun t => by
    exact_mod_cast norm_ne_zero_iff.2 (h0 _ (hmem t))
  obtain ⟨θ, hθ, hθe⟩ := exists_continuousOn_exp_eq (t₀ := P.angle (Fin.last (m + 1)))
    (t₁ := P.angle 0)
    (f := fun t => (ψ (Complex.exp (t * I)) / ‖ψ (Complex.exp (t * I))‖) ^ 2)
    ((hc.div (continuous_ofReal.comp hc.norm) hne).pow 2).continuousOn fun t _ => by
      rw [norm_pow, norm_div, norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (h0 _ (hmem t))),
        one_pow]
  have e0 : P.angle (Fin.last (m + 1)) + 2 * π = P.angle 0 := by rw [P.angle_last]; ring
  have hlast := sub_add_sub_eq_zero_of_exp_eq hψ h0 2 (t₀ := P.angle (Fin.last (m + 1)))
    (t₁ := P.angle 0) (P.strictAnti_angle.antitone (Fin.zero_le _)) e0.ge (ϑ₁ := θ) (ϑ₂ := θ) hθ
    (hθ.mono (Icc_subset_Icc (P.strictAnti_angle.antitone (Fin.zero_le _)) e0.le))
    (fun t ht => (hθe t ht).symm)
    (fun t ht => (hθe t ⟨(P.strictAnti_angle.antitone (Fin.zero_le _)).trans ht.1,
      ht.2.trans e0.le⟩).symm)
  rw [e0, sub_self, add_zero] at hlast
  have key : ∀ j, ϑ j (P.angle j.castSucc) - ϑ j (P.angle j.succ) =
      θ (P.angle j.castSucc) - θ (P.angle j.succ) := by
    intro j
    obtain ⟨h1, h2, h3⟩ := side_le P j
    have hsub : Icc (P.angle j.succ) (P.angle j.castSucc) ⊆
        Icc (P.angle (Fin.last (m + 1))) (P.angle 0) := Icc_subset_Icc h1 h3
    have := eq_of_exp_eq_one (f := fun t => ϑ j t - θ t) h2 (by linarith)
      ((hϑ j).sub (hθ.mono hsub)) fun t ht => by
        rw [ofReal_sub, sub_mul, Complex.exp_sub, h j t ht, ← hθe t (hsub ht), hθe t (hsub ht),
          div_self (Complex.exp_ne_zero _)]
    linarith
  rw [Finset.sum_congr rfl fun j _ => key j, sum_castSucc_sub_succ fun k => θ (P.angle k)]
  exact hlast

/-! ### Lines -/

/-- The line through `p` with the direction `exp (i φ)`. -/
def line (p : ℂ) (φ : ℝ) : Set ℂ := range fun r : ℝ => p + r * Complex.exp (φ * I)

/-- The tangent vectors of a line are the real multiples of its direction. -/
theorem isTangentVector_line_iff {p w τ : ℂ} {φ : ℝ} (hw : w ∈ line p φ) :
    IsTangentVector (line p φ) w τ ↔ ∃ r : ℝ, τ = r * Complex.exp (φ * I) := by
  obtain ⟨s, rfl⟩ := hw
  have hE : Complex.exp (φ * I) ≠ 0 := Complex.exp_ne_zero _
  rw [isTangentVector_plane_iff]
  constructor
  · rintro ⟨γ, -, hγ, -, hd⟩
    have h1 : HasDerivAt (fun t => (γ t - p) / Complex.exp (φ * I)) (τ / Complex.exp (φ * I)) 0 :=
      (hd.sub_const p).div_const _
    have h2 := imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
    have h3 : (imCLM ∘ fun t => (γ t - p) / Complex.exp (φ * I)) = fun _ => (0 : ℝ) := by
      funext t
      obtain ⟨r, hr⟩ := hγ t
      simp only [Function.comp_apply, ← hr, add_sub_cancel_left]
      rw [mul_div_assoc, div_self hE, mul_one]
      exact ofReal_im r
    rw [h3] at h2
    have h4 : (τ / Complex.exp (φ * I)).im = 0 := h2.unique (hasDerivAt_const _ _)
    refine ⟨(τ / Complex.exp (φ * I)).re, ?_⟩
    rw [← div_eq_iff hE]
    exact Complex.ext (by simp) (by simpa using h4)
  · rintro ⟨r, rfl⟩
    refine ⟨fun t => p + ((s + t * r : ℝ) : ℂ) * Complex.exp (φ * I), by simp,
      fun t => ⟨s + t * r, rfl⟩, by fun_prop, ?_⟩
    have h1 : HasDerivAt (fun t : ℝ => ((s + t * r : ℝ) : ℂ)) (r : ℂ) 0 := by
      have : HasDerivAt (fun t : ℝ => s + t * r) r 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const r).const_add s
      exact this.ofReal_comp
    exact (h1.mul_const _).const_add p

/-- The angle from a line to one that is turned counterclockwise by `θ`. -/
theorem isCornerAngle_line_iff {p q w : ℂ} {φ φ' θ : ℝ} (hw : w ∈ line p φ) (hw' : w ∈ line q φ')
    (h0 : 0 < θ) (hπ : θ < π) (n : ℤ) (h : φ' - φ = θ + n * π) {Θ : ℝ} :
    IsCornerAngle (fun p : Fin 1 → ℂ => p) (single (line p φ)) (single (line q φ')) (fun _ => w) Θ ↔
      Θ = θ := by
  have hE : Complex.exp (φ * I) ≠ 0 := Complex.exp_ne_zero _
  have hn : Complex.exp (((n * π : ℝ) : ℂ) * I) = ((-1 : ℝ) ^ n : ℝ) := by
    rw [show ((n * π : ℝ) : ℂ) * I = n * (π * I) by push_cast; ring, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
    push_cast
    rfl
  have e : Complex.exp (φ' * I) =
    ((-1 : ℝ) ^ n : ℝ) * (Complex.exp (θ * I) * Complex.exp (φ * I)) := by
    rw [← hn, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [show φ' = φ + θ + n * π by linarith]
    push_cast
    ring
  have hs : ((-1 : ℝ) ^ n) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have him : (Complex.exp (θ * I) * Complex.exp (φ * I) / Complex.exp (φ * I)).im ≠ 0 := by
    rw [mul_div_assoc, div_self hE, mul_one, Complex.exp_ofReal_mul_I_im]
    exact (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have him' : (Complex.exp (φ' * I) / Complex.exp (φ * I)).im ≠ 0 := by
    rw [e, mul_div_assoc, im_ofReal_mul]
    exact mul_ne_zero hs him
  unfold single
  rw [isCornerAngle_iff_of (va := Complex.exp (φ * I)) (vb := Complex.exp (φ' * I)) hw
    (fun τ => isTangentVector_line_iff hw) (fun τ => isTangentVector_line_iff hw') him', e]
  have := lineAngle_real_mul him one_ne_zero hs
  rw [ofReal_one, one_mul] at this
  rw [this, lineAngle_exp_mul hE h0 hπ]

/-- A disk of the plane is a polygon in the first symmetric product, between the tori of single
sets, exactly when it is one in the plane, between the sets. -/
theorem isWhitneyPolygon_symDisk_iff {P : PolygonVertices m} {A : Fin (m + 1) → Set ℂ}
    {x : Fin m → ℂ} {y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} :
    IsWhitneyPolygon P (fun j => torus (single (A j))) (fun i => pt (x i)) (pt y) (symDisk u) ↔
      IsWhitneyPolygon P A x y u := by
  have hpt : ∀ {w w' : ℂ}, pt w = pt w' ↔ w = w' := fun {w w'} =>
    ⟨fun h => congrFun (TorusModel.mk_injective h) 0, fun h => h ▸ rfl⟩
  have hmem : ∀ {w : ℂ} {B : Set ℂ}, pt w ∈ torus (single B) ↔ w ∈ B := fun {w B} =>
    FloerAnalysis.TriangleModel.mk_mem_torus_single_iff _
  unfold IsWhitneyPolygon
  simp only [FloerAnalysis.TriangleModel.symDisk_apply, hpt, hmem]

/-- A homotopy through polygons in the first symmetric product gives one in the plane. -/
theorem homotopicWith_of_symDisk {P : PolygonVertices m} {A : Fin (m + 1) → Set ℂ} {x : Fin m → ℂ}
    {y : ℂ} {u v : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : ContinuousMap.HomotopicWith (symDisk u) (symDisk v)
      (IsWhitneyPolygon P (fun j => torus (single (A j))) (fun i => pt (x i)) (pt y))) :
    ContinuousMap.HomotopicWith u v (IsWhitneyPolygon P A x y) := by
  obtain ⟨H⟩ := h
  have e (w : C(closedBall (0 : ℂ) 1, ℂ)) (z : closedBall (0 : ℂ) 1) :
      planeSym.symm (symDisk w z) 0 = w z :=
    congrFun (planeSym.symm_apply_apply (planeDisk w z)) 0
  refine ⟨{ toFun := fun p => planeSym.symm (H p) 0
            continuous_toFun :=
              (continuous_apply 0).comp (planeSym.symm.continuous.comp H.continuous)
            map_zero_left := fun z => (congrArg (planeSym.symm · 0) (H.apply_zero z)).trans (e u z)
            map_one_left := fun z => (congrArg (planeSym.symm · 0) (H.apply_one z)).trans (e v z)
            prop' := fun t => ?_ }⟩
  obtain ⟨w, hw⟩ := FloerAnalysis.TriangleModel.exists_eq_symDisk
    (H.toHomotopy.curry t : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1))
  have hw' : w = ⟨fun z => planeSym.symm (H (t, z)) 0, (continuous_apply 0).comp
      (planeSym.symm.continuous.comp (H.continuous.comp (by fun_prop)))⟩ :=
    ContinuousMap.ext fun z => by
      rw [← e w z, hw]
      rfl
  have hp : IsWhitneyPolygon P (fun j => torus (single (A j))) (fun i => pt (x i)) (pt y)
      (symDisk w) := hw ▸ H.prop t
  exact hw' ▸ isWhitneyPolygon_symDisk_iff.1 hp

end Published2.WhitneyPolygon
