/-
Loops of swung arcs seen after the cyclic exchange of the axes.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.TurnedGraphs
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion

/-!
# Loops after the cyclic exchange of the axes

The rotation that sends `(x, y, z)` to `(z, x, y)` makes the vertical axis the first one, so that
swung arcs are drawn over it.  A loop of links has the value one exactly when the rotated loop has.

## Main definitions and results

* `FloerLinks.SphereLoops.cycleMap`: the rotation.
* `FloerLinks.SphereLoops.segTo_eq_id_iff_moved`: loops moved by a motion of space.
* `FloerLinks.SphereLoops.segTo_eq_id_iff_cycled`: loops rotated so.
* `FloerLinks.SphereLoops.IsTurnedArc.map_eq_id_of_cycled`: the full turn.
-/

open scoped Manifold ContDiff
open Knot Set CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The rotation `(x, y, z) ↦ (z, x, y)`. -/
def cycleMap : E₃ →L[ℝ] E₃ :=
  (EuclideanSpace.proj (2 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

theorem cycleMap_apply (p : E₃) : cycleMap p = !₂[p 2, p 0, p 1] := by
  ext k
  fin_cases k <;> simp [cycleMap]

/-- The rotations about the diagonal, from the identity to `cycleMap`. -/
def diagonalTurn (s : ℝ) : E₃ →L[ℝ] E₃ :=
  ((1 + 2 * Real.cos (2 * Real.pi / 3 * s)) / 3) • ContinuousLinearMap.id ℝ E₃ +
    ((1 - Real.cos (2 * Real.pi / 3 * s) + √3 * Real.sin (2 * Real.pi / 3 * s)) / 3) • cycleMap +
    ((1 - Real.cos (2 * Real.pi / 3 * s) - √3 * Real.sin (2 * Real.pi / 3 * s)) / 3) •
      cycleMap.comp cycleMap

theorem contDiff_diagonalTurn : ContDiff ℝ ∞ diagonalTurn := by
  unfold diagonalTurn
  fun_prop

theorem diagonalTurn_zero (p : E₃) : diagonalTurn 0 p = p := by
  simp [diagonalTurn]
  norm_num

theorem diagonalTurn_one (p : E₃) : diagonalTurn 1 p = cycleMap p := by
  have hc : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
  have hs : Real.sin (2 * Real.pi / 3) = √3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have h3 : √3 * (√3 / 2) = 3 / 2 := by
    rw [← mul_div_assoc, Real.mul_self_sqrt (by norm_num)]
  simp [diagonalTurn, hc, hs, h3]
  norm_num

theorem norm_diagonalTurn (s : ℝ) (p : E₃) : ‖diagonalTurn s p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_sum_three, norm_sq_eq_sum_three]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  simp [diagonalTurn, cycleMap_apply]
  linear_combination
    (2 * (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 - p 1 * p 2 - p 2 * p 0) / 3) *
      Real.sin_sq_add_cos_sq (2 * Real.pi / 3 * s) +
    (2 * Real.sin (2 * Real.pi / 3 * s) ^ 2 *
      (p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 - p 0 * p 1 - p 1 * p 2 - p 2 * p 0) / 9) * h3

theorem injective_diagonalTurn (s : ℝ) : Function.Injective (diagonalTurn s) :=
  (injective_iff_map_eq_zero _).2 fun p hp => by simpa [hp] using (norm_diagonalTurn s p).symm

/-- The motion by the rotations about the diagonal. -/
def diagonalMotion : Lasagna.SpaceMotion ℝ :=
  Lasagna.SpaceMotion.linear diagonalTurn contDiff_diagonalTurn injective_diagonalTurn

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)
  {L L' : Link (𝓡 3) E₃ n}

/-- **A loop moved by a motion of space has the value one exactly when the loop has.** -/
theorem segTo_eq_id_iff_moved (G : Lasagna.SpaceMotion ℝ) (hG : ∀ x, G.toFun 0 x = x)
    {P P' : ℝ → Link (𝓡 3) E₃ n} (hP : Link.IsLinkFamily P) (hP' : Link.IsLinkFamily P')
    (h0 : P 0 = L) (h1 : P 1 = L) (h0' : P' 0 = L') (h1' : P' 1 = L')
    (h : ∀ t j θ, P' t j θ = G.toFun 1 (P t j θ)) :
    Ψ.segTo hP' 0 1 h0' h1' = 𝟙 _ ↔ Ψ.segTo hP 0 1 h0 h1 = 𝟙 _ := by
  let Q : ℝ × ℝ → Link (𝓡 3) E₃ n := fun z => G.move (P z.2) z.1
  have hQ : Link.IsLinkFamily Q :=
    (G.reparam (Prod.fst (α := ℝ) (β := ℝ)) contDiff_fst).isLinkFamily_move_family
      (Link.IsLinkFamily.comp hP contDiff_snd)
  have hmove : ∀ t, G.move (P t) 1 = P' t := fun t => Link.ext fun j θ => (h t j θ).symm
  have q00 : Q (0, 0) = L := by simp [Q, h0, G.move_eq_self L hG]
  have q01 : Q (0, 1) = L := by simp [Q, h1, G.move_eq_self L hG]
  have q10 : Q (1, 0) = L' := by simp [Q, hmove, h0']
  have q11 : Q (1, 1) = L' := by simp [Q, hmove, h1']
  have left : Ψ.segTo hQ (0, 0) (0, 1) q00 q01 = Ψ.segTo hP 0 1 h0 h1 :=
    Ψ.segTo_congr _ _ (fun s => by simp [Q, G.move_eq_self _ hG]) _ _ _ _
  have right : Ψ.segTo hQ (1, 0) (1, 1) q10 q11 = Ψ.segTo hP' 0 1 h0' h1' :=
    Ψ.segTo_congr _ _ (fun s => by simp [Q, hmove]) _ _ _ _
  have ends : Ψ.segTo hQ (0, 1) (1, 1) q01 q11 = Ψ.segTo hQ (0, 0) (1, 0) q00 q10 :=
    Ψ.segTo_congr _ _ (fun s => by simp [Q, h0, h1]) _ _ _ _
  have e := (Ψ.segTo_comp hQ q00 q01 q11).trans (Ψ.segTo_comp hQ q00 q10 q11).symm
  rw [left, right, ends] at e
  constructor
  · intro k
    rw [k, Category.comp_id] at e
    have e' := congrArg (· ≫ Ψ.segTo hQ (1, 0) (0, 0) q10 q00) e
    simpa [Category.assoc, Ψ.segTo_comp hQ q00 q10 q00, Ψ.segTo_self] using e'
  · intro k
    rw [k, Category.id_comp] at e
    have e' := congrArg (Ψ.segTo hQ (1, 0) (0, 0) q10 q00 ≫ ·) e
    simpa [← Category.assoc, Ψ.segTo_comp hQ q10 q00 q10, Ψ.segTo_self] using e'.symm

/-- **A loop has the value one exactly when the rotated loop has.** -/
theorem segTo_eq_id_iff_cycled {P P' : ℝ → Link (𝓡 3) E₃ n} (hP : Link.IsLinkFamily P)
    (hP' : Link.IsLinkFamily P') (h0 : P 0 = L) (h1 : P 1 = L) (h0' : P' 0 = L') (h1' : P' 1 = L')
    (h : ∀ t j θ, P' t j θ = cycleMap (P t j θ)) :
    Ψ.segTo hP' 0 1 h0' h1' = 𝟙 _ ↔ Ψ.segTo hP 0 1 h0 h1 = 𝟙 _ :=
  segTo_eq_id_iff_moved Ψ diagonalMotion diagonalTurn_zero hP hP' h0 h1 h0' h1' fun t j θ =>
    (h t j θ).trans (diagonalTurn_one _).symm

variable {i : Fin n} {a b : ℝ}

/-- **The full turn is forgotten when some rotated loop of swung arcs is.** -/
theorem IsTurnedArc.map_eq_id_of_cycled (hL : IsTurnedArc L i a b) {f : Link.Isotopy L L}
    (hfix : FixesOffArc f i a b)
    (hturn : ∀ t, ∀ θ ∈ Icc a b,
      f.toFun t i θ = Lasagna.axisTurn (2 * Real.pi * Link.Isotopy.profile t) (L i θ))
    {g : ℝ → ℝ → ℂ} (hg : ContDiff ℝ ∞ fun q : ℝ × ℝ => g q.1 q.2) (hg1 : ∀ t z, 1 ≤ ‖g t z‖)
    (hstart : ∀ z, g 0 z = 1) (hend : ∀ z, g 1 z = 1)
    (hopp : ∀ t z, ∀ c : ℝ, 0 ≤ c → g t z ≠ -(c • turnDirection t))
    {P' : ℝ → Link (𝓡 3) E₃ n} (hP' : Link.IsLinkFamily P') (h0' : P' 0 = L') (h1' : P' 1 = L')
    (hoff : ∀ t j θ, OffArc i a b j θ → P' t j θ = cycleMap (L j θ))
    (hon : ∀ t, ∀ θ ∈ Icc a b, P' t i θ = cycleMap (swungPoint (g t (L i θ 2)) (L i θ)))
    (hid : Ψ.segTo hP' 0 1 h0' h1' = 𝟙 _) : Ψ.map f = 𝟙 _ := by
  obtain ⟨P, hP, h0, h1, poff, pon⟩ := hL.exists_swungLoop hfix hturn hg hg1 hstart hend
  rw [hL.map_eq_segTo_swung hfix hturn Ψ hg hg1 hstart hend hopp hP h0 h1 poff pon,
    ← segTo_eq_id_iff_cycled Ψ hP hP' h0 h1 h0' h1' fun t j θ => ?_]
  · exact hid
  obtain ⟨k, hk⟩ := exists_reduced i a b j θ
  rw [← (P' t).periodic j |>.int_mul k θ, ← (P t).periodic j |>.int_mul k θ]
  rcases hk with ⟨rfl, hu⟩ | hu
  · rw [hon _ _ (Ioo_subset_Icc_self hu), pon _ _ (Ioo_subset_Icc_self hu)]
  · rw [hoff _ _ _ hu, poff _ _ _ hu]

end FloerLinks.SphereLoops

end
