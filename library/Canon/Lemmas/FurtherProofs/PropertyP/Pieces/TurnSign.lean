/-
Closed curves of matrices of positive determinant and their number of turns modulo two.
-/
import Canon.Lemmas.Knot.FlatEdgeBasic
import Canon.Lemmas.Manifold.FramesSpinClass
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PeriodicTurn

/-!
# The number of turns of a closed curve of matrices

A closed curve of `4 × 4` matrices of positive determinant is homotopic to no turn or to one turn of
a plane, and not to both.

## Main definitions

* `FurtherProofs.PropertyP.HasTurn M ε`: the closed curve `M` is homotopic to `ε` turns.

## Main results

* `FurtherProofs.PropertyP.HasTurn.unique`
-/

open Function FundamentalGroup Manifold.ClosedBall

noncomputable section

namespace FurtherProofs.PropertyP

/-- The closed curve of matrices is homotopic to `ε` turns of a plane. -/
def HasTurn (M : ℝ → Matrix (Fin 4) (Fin 4) ℝ) (ε : ZMod 2) : Prop :=
  ∃ γ : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ, Continuous (uncurry γ) ∧ (∀ s t, 0 < (γ s t).det) ∧
    (∀ t, γ 0 t = planeTurn (2 * Real.pi * (ε.val * t))) ∧ (∀ t, γ 1 t = M t) ∧
    ∀ s, Periodic (γ s) 1

/-- The rows of a matrix of positive determinant. -/
def positiveRows (M : Matrix (Fin 4) (Fin 4) ℝ) (h : 0 < M.det) : PositiveFrames 4 :=
  ⟨fun i => WithLp.toLp 2 (M i), mem_positiveFrames_iff.2 h⟩

theorem continuous_positiveRows {X : Type*} [TopologicalSpace X] {M : X → Matrix (Fin 4) (Fin 4) ℝ}
    (hM : Continuous M) (h : ∀ x, 0 < (M x).det) : Continuous fun x => positiveRows (M x) (h x) :=
  Continuous.subtype_mk (continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun j => hM.matrix_elem i j)) _

/-- A homotopy of closed curves of matrices gives a homotopy of closed curves of frames. -/
theorem homotopic_of_periodic_matrix {γ : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ}
    (hγ : Continuous (uncurry γ)) (hdet : ∀ s t, 0 < (γ s t).det) (hper : ∀ s, Periodic (γ s) 1)
    {c c' : C(Circle, PositiveFrames 4)}
    (hc : ∀ t, c (Circle.exp (2 * Real.pi * t)) = positiveRows (γ 0 t) (hdet 0 t))
    (hc' : ∀ t, c' (Circle.exp (2 * Real.pi * t)) = positiveRows (γ 1 t) (hdet 1 t)) :
    c.Homotopic c' := by
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  refine homotopic_of_periodic (f := fun s θ => positiveRows (γ s (θ / (2 * Real.pi))) (hdet _ _))
    ?_ (fun s θ => ?_) (fun θ => ?_) fun θ => ?_
  · exact continuous_positiveRows
      (hγ.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 / (2 * Real.pi))))
      fun p => hdet _ _
  · refine Subtype.ext ?_
    simp only [positiveRows, add_div, div_self hπ, hper s _]
  · rw [← hc, mul_div_cancel₀ _ hπ]
  · rw [← hc', mul_div_cancel₀ _ hπ]

theorem positiveRows_congr {M N : Matrix (Fin 4) (Fin 4) ℝ} (h : M = N) (hM : 0 < M.det)
    (hN : 0 < N.det) : positiveRows M hM = positiveRows N hN := by
  subst h
  rfl

/-- One turn of a plane is a rotation loop. -/
theorem rotationLoop_exp (θ : ℝ) (h : 0 < (planeTurn θ).det) :
    PositiveFrames.rotationLoop (positiveRows 1 (by simp)) 3 2 (by decide) (Circle.exp θ) =
      positiveRows (planeTurn θ) h := by
  refine Subtype.ext (funext fun i => ?_)
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [PositiveFrames.rotate, positiveRows, planeTurn, Circle.coe_exp, Complex.exp_re,
      Complex.exp_im]

/-- **The number of turns as a sign.** -/
theorem HasTurn.sign_eq {M : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {ε : ZMod 2} (h : HasTurn M ε)
    (hM : ∀ t, 0 < (M t).det) {w : PositiveFrames 4}
    {ξ : FundamentalGroup (PositiveFrames 4) w →* ℤˣ}
    (hξ : ∀ (w' : PositiveFrames 4) (i j : Fin 4) (h : i ≠ j) (g),
      RepresentsLoop g (PositiveFrames.rotationLoop w' i j h) → ξ g = -1)
    {g : FundamentalGroup (PositiveFrames 4) w} {c : C(Circle, PositiveFrames 4)}
    (hg : RepresentsLoop g c)
    (hc : ∀ t, c (Circle.exp (2 * Real.pi * t)) = positiveRows (M t) (hM t)) :
    ξ g = (-1) ^ ε.val := by
  obtain ⟨γ, hγ, hdet, h0, h1, hper⟩ := h
  have h2 (t) : c (Circle.exp (2 * Real.pi * t)) = positiveRows (γ 1 t) (hdet 1 t) :=
    (hc t).trans (positiveRows_congr (h1 t).symm _ _)
  obtain rfl | rfl := (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) ε
  · have h3 := homotopic_of_periodic_matrix (c := .const Circle (positiveRows 1 (by simp))) hγ hdet
      hper (fun t => positiveRows_congr (by simp [h0, planeTurn_zero]) (by simp) _) h2
    rw [((representsLoop_const_iff _).1 (hg.of_homotopic h3.symm)).2, map_one, ZMod.val_zero,
      pow_zero]
  · have h3 := homotopic_of_periodic_matrix
      (c := PositiveFrames.rotationLoop (positiveRows 1 (by simp)) 3 2 (by decide)) hγ hdet
      hper (fun t => ?_) h2
    · rw [hξ _ _ _ _ _ (hg.of_homotopic h3.symm), ZMod.val_one, pow_one]
    · have h4 : γ 0 t = planeTurn (2 * Real.pi * t) := by simp [h0, ZMod.val_one]
      exact (rotationLoop_exp _ (h4 ▸ hdet 0 t)).trans (positiveRows_congr h4.symm _ _)

/-- A closed curve as a map of the circle. -/
theorem exists_circleMap_eq {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hp : Periodic f 1) : ∃ c : C(Circle, X), ∀ t, c (Circle.exp (2 * Real.pi * t)) = f t := by
  have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  obtain ⟨c, hc⟩ := Knot.exists_circleMap_of_periodic (f := fun θ => f (θ / (2 * Real.pi)))
    (by fun_prop) fun θ => by simp only [add_div, div_self hπ, hp _]
  exact ⟨c, fun t => by rw [hc, mul_div_cancel_left₀ _ hπ]⟩

theorem eq_of_neg_one_pow_val {ε δ : ZMod 2} (h : (-1 : ℤˣ) ^ ε.val = (-1) ^ δ.val) : ε = δ := by
  revert ε δ
  decide

/-- The number of turns is unique, also up to homotopy. -/
theorem HasTurn.unique {M N : ℝ → Matrix (Fin 4) (Fin 4) ℝ} {ε δ : ZMod 2} (hM : HasTurn M ε)
    (hN : HasTurn N δ) {γ : ℝ → ℝ → Matrix (Fin 4) (Fin 4) ℝ} (hγ : Continuous (uncurry γ))
    (hdet : ∀ s t, 0 < (γ s t).det) (hper : ∀ s, Periodic (γ s) 1) (h0 : γ 0 = M) (h1 : γ 1 = N) :
    ε = δ := by
  have hrows (s) : ∃ c : C(Circle, PositiveFrames 4),
      ∀ t, c (Circle.exp (2 * Real.pi * t)) = positiveRows (γ s t) (hdet s t) :=
    exists_circleMap_eq (continuous_positiveRows
      (hγ.comp (by fun_prop : Continuous fun t => (s, t))) fun t => hdet s t)
      fun t => positiveRows_congr (hper s t) _ _
  obtain ⟨c, hc⟩ := hrows 0
  obtain ⟨c', hc'⟩ := hrows 1
  obtain ⟨ξ, hξ⟩ := PositiveFrames.exists_monoidHom_four (c 1)
  have h2 := representsLoop_circleClass c
  have h3 := hM.sign_eq (h0 ▸ hdet 0) hξ h2 fun t => (hc t).trans
    (positiveRows_congr (congrFun h0 t) _ _)
  have h4 := hN.sign_eq (h1 ▸ hdet 1) hξ
    (h2.of_homotopic (homotopic_of_periodic_matrix hγ hdet hper hc hc')) fun t => (hc' t).trans
    (positiveRows_congr (congrFun h1 t) _ _)
  exact eq_of_neg_one_pow_val (h3.symm.trans h4)

/-- The turns along the circles of a torus. -/
theorem hasTurn_of_path {B : Type*} [NormedAddCommGroup B]
    {M : (Fin 2 → ℝ) × B → Matrix (Fin 4) (Fin 4) ℝ} {ε : Fin 2 → ZMod 2}
    {γ : ℝ × (Fin 2 → ℝ) × B → Matrix (Fin 4) (Fin 4) ℝ} (hγ : ∀ i j, Continuous fun p => γ p i j)
    (hdet : ∀ p, 0 < (γ p).det) (h0 : ∀ x, γ (0, x) = planeTurn (torusAngle ε x.1))
    (h1 : ∀ x, γ (1, x) = M x)
    (hper : ∀ t i, Periodic (fun x => γ (t, x)) (Pi.single i 1, 0)) (i : Fin 2) (b : B) :
    HasTurn (fun t => M (Pi.single i t, b)) (ε i) := by
  refine ⟨fun s t => γ (s, Pi.single i t, b), ?_, fun s t => hdet _, fun t => ?_, fun t => h1 _,
    fun s t => ?_⟩
  · have h2 : Continuous fun p : ℝ × ℝ => (p.1, (Pi.single i p.2 : Fin 2 → ℝ), b) :=
      continuous_fst.prodMk (((continuous_single (A := fun _ : Fin 2 => ℝ) i).comp
        continuous_snd).prodMk continuous_const)
    exact continuous_matrix fun j k => (hγ j k).comp h2
  · refine (h0 _).trans ?_
    rw [torusAngle, Fintype.sum_eq_single i fun j hj => by simp [hj]]
    simp
  · have h2 := hper s i (Pi.single i t, b)
    simp only [Prod.mk_add_mk, add_zero, ← Pi.single_add] at h2
    exact h2

end FurtherProofs.PropertyP
