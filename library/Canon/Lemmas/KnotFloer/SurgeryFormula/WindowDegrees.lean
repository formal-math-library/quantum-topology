/-
Degrees at the corners of the windows, by the turns of a map to the circle.
-/
import Canon.Lemmas.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.KnotFloer.SurgeryFormula.CornerDegrees

/-!
# Degrees at the corners of windows

Let a map to the circle be one on the first family and have a degree only at the meridian index
`k₀` on another one.  At a tuple of both tori the lifts along the second sum to whole turns, and
with the window of a corner they give an index that the choices of the angles and of the window
do not change.  So the degree of the corner is a function of the tuple and the index.  Classes of
discs keep the index, as the map makes no turns along their arcs.

## Main definitions

* `KnotFloer.SurgeryFormula.IsMeridianLift`: lifts with a degree at one index.
* `KnotFloer.SurgeryFormula.DegreeAt`: the degree at a tuple and an index.

## Main results

* `KnotFloer.SurgeryFormula.HasArcs.lift_sum`, `HasDiscArcs.lift_sum`: no turns along the arcs.
* `KnotFloer.SurgeryFormula.DegreeAt.unique`, `of_disc`, `of_hasArcs`: one number, and its rules.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold Real

namespace KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {p : S} {k₀ : Fin d}
  {u : C(S, Circle)} {H Hb Hc : Fin d → ℝ → ℝ} {D : ℤ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- *Lifts with the degree* `D` at `k₀` and none elsewhere. -/
structure IsMeridianLift (u : C(S, Circle)) (c : Fin d → Circle → S) (k₀ : Fin d) (D : ℤ)
    (H : Fin d → ℝ → ℝ) : Prop where
  isLift : ∀ k, IsCircleLift u (c k) (H k)
  degree : ∀ k s, H k (s + 2 * π) = H k s + (if k = k₀ then D else 0 : ℤ) * (2 * π)

omit [Nonempty S] in
/-- Two systems of angles of one tuple differ by the turns at `k₀` as the sums of the lifts. -/
theorem IsMeridianLift.exists_sum_eq (h : IsMeridianLift u c k₀ D H) (hc : IsCurveFamily c)
    {x : SymmetricProductSpace S d} {t t' : Fin d → ℝ}
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = x)
    (ht' : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t' k))) = x) :
    ∃ i : ℤ, t' k₀ = t k₀ + i * (2 * π) ∧
      ∑ k, H k (t' k) = ∑ k, H k (t k) + (i * D : ℤ) * (2 * π) := by
  choose i hi using fun k => Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hc ht' ht k)
  refine ⟨i k₀, hi k₀, ?_⟩
  simp only [hi, IsCircleLift.add_int_mul (h.degree _), Finset.sum_add_distrib]
  congr 1
  refine (Finset.sum_eq_single k₀ (fun k _ hk => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · simp [hk]
  · simp

omit [RiemannSurface S] [Nonempty S] [ChartedSpace ℂ S] in
/-- At a common point with curves where the map is one the lifts sum to whole turns. -/
theorem IsMeridianLift.exists_turns (h : IsMeridianLift u c k₀ D H) (hu : ∀ k z, u (a k z) = 1)
    {t : Fin d → ℝ}
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) ∈ torus (range ∘ a)) :
    ∃ ℓ : ℤ, ∑ k, H k (t k) = ℓ * (2 * π) := by
  obtain ⟨π₁, hπ₁⟩ := mk_mem_torus_iff.1 ht
  choose i hi using fun k => Circle.exp_eq_one.1 (show Circle.exp (H k (t k)) = 1 by
    obtain ⟨z, hz⟩ := hπ₁ k
    rw [(h.isLift k).2, ← hz]
    exact hu _ z)
  exact ⟨∑ k, i k, by simp only [hi, Int.cast_sum, Finset.sum_mul]⟩

/-- **No turns along the arcs** of a triangle, the map being one on the first family. -/
theorem HasArcs.lift_sum {x θ v : SymmetricProductSpace S d} {Δa Δb Δc : Fin d → ℝ} {m : ℤ}
    (h : HasArcs a b c p x θ v Δa Δb Δc m) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hu : ∀ k z, u (a k z) = 1) (hB : ∀ k, IsCircleLift u (b k) (Hb k))
    (hC : ∀ k, IsCircleLift u (c k) (Hc k)) {sb sc : Fin d → ℝ}
    (hsb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = θ)
    (hsc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = v) :
    ∑ k, Hb k (sb k + Δb k) - ∑ k, Hb k (sb k) +
      (∑ k, Hc k (sc k + Δc k) - ∑ k, Hc k (sc k)) = 0 := by
  obtain ⟨_, _, _, sa, _, _, _, _, _, -, -, -, A, -⟩ := id h
  have := h.sum_eq_zero ha hb hc A.start hsb hsc u (Ha := fun _ _ => 0)
    (fun k => ⟨continuous_const, fun θ => by rw [hu, Circle.exp_zero]⟩) hB hC
  simpa [Finset.sum_sub_distrib] using this

/-- **No turns along the arcs** of a disc, the map being one on the first family. -/
theorem HasDiscArcs.lift_sum {x y : SymmetricProductSpace S d} {A C : Fin d → ℝ} {m : ℤ}
    (h : HasDiscArcs a c p x y A C m) (hc : IsCurveFamily c) (hu : ∀ k z, u (a k z) = 1)
    (hC : ∀ k, IsCircleLift u (c k) (Hc k)) {sc : Fin d → ℝ}
    (hsc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = y) :
    ∑ k, Hc k (sc k + C k) = ∑ k, Hc k (sc k) := by
  obtain ⟨φ, μ, f, sa, ea, s', e', -, -, -, C', hsum, -, rfl, -⟩ := h
  have h0 := hsum u (fun _ _ => 0) Hc
    (fun k => ⟨continuous_const, fun θ => by rw [hu, Circle.exp_zero]⟩) hC
  have key : ∀ k, Hc k (sc k + (e' k - s' k)) = Hc k (sc k) + (Hc k (e' k) - Hc k (s' k)) := by
    intro k
    obtain ⟨N, hN⟩ := (hC k).exists_degree
    obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 (exp_eq_of_mk_eq hc hsc C'.start k)
    rw [hl, show s' k + (l : ℝ) * (2 * π) + (e' k - s' k) = e' k + (l : ℝ) * (2 * π) by ring,
      IsCircleLift.add_int_mul hN, IsCircleLift.add_int_mul hN]
    ring
  simp only [Pi.sub_apply, key, Finset.sum_add_distrib]
  simpa using h0

/-- *The degree at a tuple and an index*: for some angles of the tuple with `ℓ` turns and some
window `w` with `F w - q ℓ = j`, the degree at the corner of `w` and the length up to it. -/
def DegreeAt (a b c : Fin d → Circle → S) (p : S) (k₀ : Fin d)
    (θ : ℤ → SymmetricProductSpace S d) (τ : ℤ → ℝ) (H : Fin d → ℝ → ℝ) (q : ℕ) (F : ℤ → ℤ)
    (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ) (y : SymmetricProductSpace S d)
    (j g : ℤ) : Prop :=
  ∃ (w : ℤ) (t : Fin d → ℝ) (ℓ : ℤ),
    SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = y ∧
    ∑ k, H k (t k) = ℓ * (2 * π) ∧ F w - q * ℓ = j ∧
    CornerDegree a b c p k₀ (θ w) M y (τ w - t k₀) g

variable {θ : ℤ → SymmetricProductSpace S d} {τ : ℤ → ℝ} {q : ℕ} {F : ℤ → ℤ}
  {M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ}
  {M' : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤ} {y : SymmetricProductSpace S d} {j g : ℤ}
  (hH : IsMeridianLift u c k₀ D H)

include hH in
/-- **The choices do not matter**, when windows of one index have one corner. -/
theorem DegreeAt.cornerDegree (hc : IsCurveFamily c)
    (hshift : ∀ w w' i, F w' - F w = q * D * i → θ w' = θ w ∧ τ w' = τ w + i * (2 * π))
    (h : DegreeAt a b c p k₀ θ τ H q F M y j g) {w ℓ : ℤ} {t : Fin d → ℝ}
    (ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp (t k))) = y)
    (hℓ : ∑ k, H k (t k) = ℓ * (2 * π)) (hj : F w - q * ℓ = j) :
    CornerDegree a b c p k₀ (θ w) M y (τ w - t k₀) g := by
  obtain ⟨w', t', ℓ', ht', hℓ', hj', h⟩ := h
  obtain ⟨i, hi, he⟩ := hH.exists_sum_eq hc ht ht'
  have hll : ℓ' = ℓ + i * D := by
    rw [hℓ, hℓ', ← add_mul] at he
    exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' he
  obtain ⟨h₁, h₂⟩ := hshift w w' i (by subst hll; linear_combination hj' - hj)
  rw [h₁, h₂, hi] at h
  simpa using h

include hH in
/-- **One number.** -/
theorem DegreeAt.unique (hM : ∀ w, MeridianTriple a b c p k₀ (θ w) M M')
    (hshift : ∀ w w' i, F w' - F w = q * D * i → θ w' = θ w ∧ τ w' = τ w + i * (2 * π))
    (h : DegreeAt a b c p k₀ θ τ H q F M y j g) {g' : ℤ}
    (h' : DegreeAt a b c p k₀ θ τ H q F M y j g') : g = g' := by
  obtain ⟨w, t, ℓ, ht, hℓ, hj, h₂⟩ := h'
  exact CornerDegree.unique (hM w) (h.cornerDegree hH (hM w).family₃ hshift ht hℓ hj) h₂

include hH in
/-- **A class of discs** keeps the index and changes the degree as the grading. -/
theorem DegreeAt.of_disc (hM : ∀ w, MeridianTriple a b c p k₀ (θ w) M M')
    (hu : ∀ k z, u (a k z) = 1) {v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    (h : DegreeAt a b c p k₀ θ τ H q F M v.1 j g) {A C : Fin d → ℝ} {m : ℤ}
    (hφ : HasDiscArcs a c p v.1 v'.1 A C m) :
    DegreeAt a b c p k₀ θ τ H q F M v'.1 j (g - (M' v - M' v')) := by
  obtain ⟨w, t, ℓ, ht, hℓ, hj, h⟩ := h
  obtain ⟨_, _, _, _, _, sc, ec, -, -, -, C', -, -, rfl, -⟩ := id hφ
  have ht' : SymmetricProductSpace.mk (fun k => c k (Circle.exp ((t - (ec - sc)) k))) = v'.1 := by
    refine (congrArg _ (funext fun k => congrArg (c k) ?_)).trans C'.start
    rw [Pi.sub_apply, Pi.sub_apply, Circle.exp_sub, Circle.exp_sub,
      exp_eq_of_mk_eq (hM w).family₃ ht C'.finish k, div_div_cancel]
  refine ⟨w, t - (ec - sc), ℓ, ht', ?_, hj, ?_⟩
  · have := hφ.lift_sum (hM w).family₃ hu hH.isLift ht'
    simpa [hℓ] using this.symm
  · have := CornerDegree.exists_of_disc (hM w) h hφ
    convert this using 1
    simp
    ring

/-- **A class of triangles** gives the degree at its last corner, with the turns at the corner of
its window. -/
theorem DegreeAt.of_hasArcs (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (hu : ∀ k z, u (a k z) = 1) (hB : ∀ k, IsCircleLift u (b k) (Hb k))
    (hC : ∀ k, IsCircleLift u (c k) (H k)) {w : ℤ} {sb tc : Fin d → ℝ}
    (hsb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = θ w)
    (htc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (tc k))) = θ w) (hτ : tc k₀ = τ w)
    {K : ℤ} (hK : ∑ k, H k (tc k) - ∑ k, Hb k (sb k) = K * (2 * π))
    {x : ↥(torus (range ∘ a) ∩ torus (range ∘ b))} {Δa Δb Δc : Fin d → ℝ} {m : ℤ}
    (h : HasArcs a b c p x.1 (θ w) y Δa Δb Δc m) {ℓ : ℤ}
    (hℓ : ∑ k, Hb k (sb k + Δb k) = ℓ * (2 * π)) :
    DegreeAt a b c p k₀ θ τ H q F M y (F w - q * (ℓ + K)) (M x - m) := by
  obtain ⟨_, _, _, _, _, _, _, sc, ec, -, -, -, -, -, C₁, -, -, -, rfl, -⟩ := id h
  have ht : SymmetricProductSpace.mk (fun k => c k (Circle.exp ((tc - (ec - sc)) k))) = y := by
    refine (congrArg _ (funext fun k => congrArg (c k) ?_)).trans C₁.start
    rw [Pi.sub_apply, Pi.sub_apply, Circle.exp_sub, Circle.exp_sub,
      exp_eq_of_mk_eq hc htc C₁.finish k, div_div_cancel]
  refine ⟨w, tc - (ec - sc), ℓ + K, ht, ?_, rfl, ?_⟩
  · have := h.lift_sum ha hb hc hu hB hC hsb ht
    simp only [Pi.sub_apply, sub_add_cancel, hℓ] at this
    simp only [Pi.sub_apply]
    push_cast
    linarith
  · rw [Pi.sub_apply, ← hτ, sub_sub_cancel]
    exact CornerDegree.of_hasArcs h

end KnotFloer.SurgeryFormula

end
