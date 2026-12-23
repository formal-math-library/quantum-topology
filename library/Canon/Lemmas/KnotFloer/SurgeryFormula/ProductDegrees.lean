/-
Degrees along the second map between the corners of the windows.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.WindowDegrees

/-!
# Degrees along the second map

In a quadruple of lower circles, two curves of slopes `n` and `N = n + q m` at the meridian index
and a family of degree one there, the two latter pairs have corners at the windows, and beside
each corner of the first two a product of degree zero leads to the window itself and to the one
before.  A class of triangles of the second map from a corner of the window `V` and `ℓ` turns has
the index `E = N V - q ℓ`.  At a tuple of the index `j` those with `E = j` and `E = j + N` carry
the degree to the third corners at the indices `j` and `j + n`, and back.  So the degree of the
tuples with labels is consistent along both parts of the second map, and each part between two
indices has one degree.

## Main definitions

* `KnotFloer.SurgeryFormula.IsWindowProduct`: the corners, their turns and the products.

## Main results

* `KnotFloer.SurgeryFormula.DegreeAt.exists_of_entry`, `of_entry`: both ways along a class.
* `KnotFloer.SurgeryFormula.DegreeAt.of_parts`: between two tuples with a class to one index.
* `KnotFloer.SurgeryFormula.IsWindowProduct.part_degree_eq`: one degree for one index.
-/

noncomputable section

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Surgery
open scoped Manifold Real

namespace KnotFloer.SurgeryFormula

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- *The corners of the windows and their products*: at the window `w` the pairs of the second
and third, the third and fourth and the second and fourth families have corners, with angles
whose turns agree, at the first up to `m (w - 1)`; `q` windows on the angles have moved by one
turn of the third family, and the products from a window to itself and the one before have degree
zero and no turns on the third family. -/
structure IsWindowProduct (a b c e : Fin d → Circle → S) (p : S) (k₀ : Fin d) (u : C(S, Circle))
    (Hc He : Fin d → ℝ → ℝ) (n : ℤ) (q m : ℕ) (θ θ' θ'' : ℤ → SymmetricProductSpace S d)
    (τ₁ : ℤ → ℝ) (t₂ r₂ : ℤ → Fin d → ℝ) (τ₃ : ℤ → ℝ) : Prop where
  map_first : ∀ k z, u (a k z) = 1
  lifts₃ : IsMeridianLift u c k₀ (n + q * m) Hc
  lifts₄ : IsMeridianLift u e k₀ 1 He
  pos : 0 < q
  coprime : IsCoprime (q : ℤ) n
  slope_ne : n + q * m ≠ 0
  crosses₃₄ : Crosses c e
  shift₁ : ∀ w i, θ (w + q * i) = θ w ∧ τ₁ (w + q * i) = τ₁ w + i * (2 * π)
  shift₂ : ∀ V i, θ' (V + q * i) = θ' V ∧
    r₂ (V + q * i) k₀ = r₂ V k₀ + ((n + q * m) * i : ℤ) * (2 * π) ∧
      t₂ (V + q * i) k₀ = t₂ V k₀ + i * (2 * π)
  shift₃ : ∀ V i, θ'' (V + q * i) = θ'' V ∧ τ₃ (V + q * i) = τ₃ V + (n * i : ℤ) * (2 * π)
  start₃ : ∀ V, SymmetricProductSpace.mk (fun k => c k (Circle.exp (t₂ V k))) = θ' V
  start₄ : ∀ V, SymmetricProductSpace.mk (fun k => e k (Circle.exp (r₂ V k))) = θ' V
  turns₂ : ∀ V, ∑ k, He k (r₂ V k) = ∑ k, Hc k (t₂ V k)
  product : ∀ w v, v = w ∨ v = w - 1 → ∃ Δa Δb Δc,
    HasArcs b c e p (θ w) (θ' v) (θ'' v) Δa Δb Δc 0 ∧ Δb k₀ = τ₁ w - t₂ v k₀ ∧
      Δc k₀ = r₂ v k₀ - τ₃ v - (m * (w - 1) : ℤ) * (2 * π)

variable {a b c e : Fin d → Circle → S} {p : S} {k₀ : Fin d} {u : C(S, Circle)}
  {Hc He : Fin d → ℝ → ℝ} {n : ℤ} {q m : ℕ} {θ θ' θ'' : ℤ → SymmetricProductSpace S d}
  {τ₁ : ℤ → ℝ} {t₂ r₂ : ℤ → Fin d → ℝ} {τ₃ : ℤ → ℝ}
  {M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ}
  {M₂ : ↥(torus (range ∘ a) ∩ torus (range ∘ c)) → ℤ}
  {Me : ↥(torus (range ∘ a) ∩ torus (range ∘ e)) → ℤ}
  (W : IsWindowProduct a b c e p k₀ u Hc He n q m θ θ' θ'' τ₁ t₂ r₂ τ₃)
  (h₁ : ∀ w, MeridianTriple a b c p k₀ (θ w) M M₂)
  (h₃ : ∀ V, MeridianTriple a b e p k₀ (θ'' V) M Me)

include W in
/-- The windows of one index of the third family have one corner. -/
theorem IsWindowProduct.shift_first (w w' i : ℤ)
    (h : (n + q * m) * (w' - 1) - (n + q * m) * (w - 1) = q * (n + q * m) * i) :
    θ w' = θ w ∧ τ₁ w' = τ₁ w + i * (2 * π) := by
  obtain rfl : w' = w + q * i := by
    have := mul_left_cancel₀ W.slope_ne
      (show (n + q * m) * (w' - w) = (n + q * m) * (q * i) by linarith)
    linarith
  exact W.shift₁ w i

include W in
/-- The windows of one index of the fourth family have one corner. -/
theorem IsWindowProduct.shift_third (V V' i : ℤ) (h : n * V' - n * V = q * 1 * i) :
    θ'' V' = θ'' V ∧ τ₃ V' = τ₃ V + i * (2 * π) := by
  obtain ⟨l, hl⟩ := W.coprime.dvd_of_dvd_mul_left
    (show (q : ℤ) ∣ n * (V' - V) from ⟨i, by linarith⟩)
  obtain rfl : V' = V + q * l := by linarith
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast W.pos.ne'
  obtain rfl : i = n * l := mul_left_cancel₀ hq (by linarith)
  exact W.shift₃ V l

include W in
/-- At the start of the arc on the fourth family the turns are those at the end on the third. -/
theorem IsWindowProduct.turns_start (ha : IsCurveFamily a) (hc : IsCurveFamily c)
    (he : IsCurveFamily e) {y v : SymmetricProductSpace S d} {V ℓ : ℤ}
    {Δa Δb Δc : Fin d → ℝ} {g : ℤ} (h : HasArcs a c e p y (θ' V) v Δa Δb Δc g)
    (hℓ : ∑ k, Hc k (t₂ V k + Δb k) = ℓ * (2 * π)) :
    SymmetricProductSpace.mk (fun k => c k (Circle.exp (t₂ V k + Δb k))) = y ∧
      SymmetricProductSpace.mk (fun k => e k (Circle.exp (r₂ V k - Δc k))) = v ∧
      ∑ k, He k (r₂ V k - Δc k) = ℓ * (2 * π) := by
  obtain ⟨_, _, _, _, _, sb, eb, sc, ec, -, -, -, -, B, C, -, -, rfl, rfl, -⟩ := id h
  have hv : SymmetricProductSpace.mk
      (fun k => e k (Circle.exp (r₂ V k - (ec - sc) k))) = v := by
    refine (congrArg _ (funext fun k => congrArg (e k) ?_)).trans C.start
    rw [Pi.sub_apply, Circle.exp_sub, Circle.exp_sub,
      exp_eq_of_mk_eq he (W.start₄ V) C.finish k, div_div_cancel]
  refine ⟨(congrArg _ (funext fun k => congrArg (c k) ?_)).trans B.finish, hv, ?_⟩
  · rw [Pi.sub_apply, Circle.exp_add, Circle.exp_sub, exp_eq_of_mk_eq hc (W.start₃ V) B.start k,
      mul_div_cancel]
  · have := h.lift_sum ha hc he W.map_first W.lifts₃.isLift W.lifts₄.isLift (W.start₃ V) hv
    simp only [sub_add_cancel] at this
    linarith [W.turns₂ V]

variable {y : SymmetricProductSpace S d} {v : SymmetricProductSpace S d} {j g g₂ V ℓ : ℤ}
  {Δa Δb Δc : Fin d → ℝ}

include W h₁ h₃ in
/-- **Along a class of the second map**: to the index `j` for `E = j`, to `j + n` for
`E = j + N`, with the degree less that of the class. -/
theorem DegreeAt.exists_of_entry
    (hP : DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y j g)
    (h : HasArcs a c e p y (θ' V) v Δa Δb Δc g₂)
    (hℓ : ∑ k, Hc k (t₂ V k + Δb k) = ℓ * (2 * π)) {δ : ℤ} (hδ : δ = 0 ∨ δ = 1)
    (hE : (n + q * m) * V - q * ℓ = j + δ * (n + q * m)) :
    DegreeAt a b e p k₀ θ'' τ₃ He q (fun V => n * V) M v (j + δ * n) (g - g₂) := by
  obtain ⟨hy, hv, hℓ'⟩ := W.turns_start (h₁ 0).family₁ (h₁ 0).family₃ (h₃ 0).family₃ h hℓ
  set w := V + 1 - δ with hw
  obtain ⟨A₃, B₃, C₃, hτ, hB, hC⟩ := W.product w V (by omega)
  have hk := hP.cornerDegree W.lifts₃ (h₁ 0).family₃ W.shift_first (w := w) hy hℓ
    (by rw [hw]; linarith)
  have h₄ := hk.exists_of_corner (h₁ w) (h₃ V) W.crosses₃₄ h hτ (by rw [hB]; ring)
  set K : ℤ := m * (w - 1) with hK
  have hC' : Δc k₀ - C₃ k₀ = τ₃ V - (r₂ V k₀ - Δc k₀ - K * (2 * π)) := by rw [hC]; ring
  refine ⟨V, fun k => r₂ V k - Δc k + (if k = k₀ then -K else 0 : ℤ) * (2 * π), ℓ - K, ?_, ?_, ?_,
    ?_⟩
  · refine (congrArg _ (funext fun k => congrArg (e k) ?_)).trans hv
    exact Circle.exp_eq_exp.2 ⟨_, rfl⟩
  · simp only [IsCircleLift.add_int_mul (W.lifts₄.degree _), Finset.sum_add_distrib, hℓ']
    rw [← Finset.sum_mul, ← Int.cast_sum]
    simp [sub_eq_add_neg, add_mul]
  · simp only [hK, hw]
    linear_combination hE
  · simp only [if_pos, Int.cast_neg]
    convert h₄ using 1
    · rw [hC']; ring
    · ring

include W h₁ h₃ in
/-- **Back along a class** of the second map. -/
theorem DegreeAt.of_entry {δ : ℤ}
    (hR : DegreeAt a b e p k₀ θ'' τ₃ He q (fun V => n * V) M v (j + δ * n) g)
    (h : HasArcs a c e p y (θ' V) v Δa Δb Δc g₂)
    (hℓ : ∑ k, Hc k (t₂ V k + Δb k) = ℓ * (2 * π)) (hδ : δ = 0 ∨ δ = 1)
    (hE : (n + q * m) * V - q * ℓ = j + δ * (n + q * m)) :
    DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y j (g + g₂) := by
  obtain ⟨hy, hv, hℓ'⟩ := W.turns_start (h₁ 0).family₁ (h₁ 0).family₃ (h₃ 0).family₃ h hℓ
  set w := V + 1 - δ with hw
  obtain ⟨A₃, B₃, C₃, hτ, hB, hC⟩ := W.product w V (by omega)
  set K : ℤ := m * (w - 1) with hK
  have hk := hR.cornerDegree W.lifts₄ (h₃ 0).family₃ W.shift_third (w := V)
    (t := fun k => r₂ V k - Δc k + (if k = k₀ then -K else 0 : ℤ) * (2 * π)) (ℓ := ℓ - K)
    ((congrArg _ (funext fun k => congrArg (e k) (Circle.exp_eq_exp.2 ⟨_, rfl⟩))).trans hv)
    (by
      simp only [IsCircleLift.add_int_mul (W.lifts₄.degree _), Finset.sum_add_distrib, hℓ']
      rw [← Finset.sum_mul, ← Int.cast_sum]
      simp [sub_eq_add_neg, add_mul])
    (by simp only [hK, hw]; linear_combination hE)
  have h₁' := hk.exists_of_product (h₁ w) (h₃ V) W.crosses₃₄ h hτ
    (by rw [hC]; simp only [if_pos, Int.cast_neg]; ring)
  refine ⟨w, fun k => t₂ V k + Δb k, ℓ, hy, hℓ, by rw [hw]; linarith, ?_⟩
  convert h₁' using 1
  · rw [hB]; ring
  · ring

include W h₁ h₃ in
/-- **Between two tuples** with classes to tuples of one index that a class of discs joins. -/
theorem DegreeAt.of_parts
    (hP : DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y j g)
    (h : HasArcs a c e p y (θ' V) v Δa Δb Δc g₂)
    (hℓ : ∑ k, Hc k (t₂ V k + Δb k) = ℓ * (2 * π)) {δ δ' : ℤ} (hδ : δ = 0 ∨ δ = 1)
    (hE : (n + q * m) * V - q * ℓ = j + δ * (n + q * m)) (hδ' : δ' = 0 ∨ δ' = 1)
    {y' v' : SymmetricProductSpace S d} {j' g₂' V' ℓ' : ℤ} {Δa' Δb' Δc' A C : Fin d → ℝ}
    (h' : HasArcs a c e p y' (θ' V') v' Δa' Δb' Δc' g₂')
    (hℓ' : ∑ k, Hc k (t₂ V' k + Δb' k) = ℓ' * (2 * π))
    (hE' : (n + q * m) * V' - q * ℓ' = j' + δ' * (n + q * m)) (hj : j + δ * n = j' + δ' * n)
    {μ : ℤ} (hχ : HasDiscArcs a e p v v' A C μ) :
    DegreeAt a b c p k₀ θ τ₁ Hc q (fun w => (n + q * m) * (w - 1)) M y' j'
      (g - g₂ - (Me ⟨v, h.third_mem⟩ - Me ⟨v', h'.third_mem⟩) + g₂') := by
  have hR := hP.exists_of_entry W h₁ h₃ h hℓ hδ hE
  have hR' := DegreeAt.of_disc (v := ⟨v, h.third_mem⟩) (v' := ⟨v', h'.third_mem⟩) W.lifts₄ h₃
    W.map_first hR hχ
  exact (hj ▸ hR').of_entry W h₁ h₃ h' hℓ' hδ' hE'

include W in
/-- **One degree for one index**: classes with one `E` to tuples that a class of discs joins
differ in degree as the gradings. -/
theorem IsWindowProduct.part_degree_eq (h₂ : ∀ V, MeridianTriple a c e p k₀ (θ' V) M₂ Me)
    {y y' : ↥(torus (range ∘ a) ∩ torus (range ∘ c))}
    {v v' : ↥(torus (range ∘ a) ∩ torus (range ∘ e))} (h : HasArcs a c e p y.1 (θ' V) v.1 Δa Δb Δc g)
    (hℓ : ∑ k, Hc k (t₂ V k + Δb k) = ℓ * (2 * π)) {V' ℓ' g' μ : ℤ}
    {Δa' Δb' Δc' A C : Fin d → ℝ} (h' : HasArcs a c e p y'.1 (θ' V') v'.1 Δa' Δb' Δc' g')
    (hℓ' : ∑ k, Hc k (t₂ V' k + Δb' k) = ℓ' * (2 * π))
    (hE : (n + q * m) * V - q * ℓ = (n + q * m) * V' - q * ℓ')
    (hχ : HasDiscArcs a e p v.1 v'.1 A C μ) :
    M₂ y - g - Me v = M₂ y' - g' - Me v' := by
  -- the windows of one `E` have one corner
  obtain ⟨i, hi⟩ := (W.coprime.add_mul_left_right (m : ℤ)).dvd_of_dvd_mul_left
    (show (q : ℤ) ∣ (n + q * m) * (V' - V) from ⟨ℓ' - ℓ, by linarith⟩)
  obtain rfl : V' = V + q * i := by linarith
  have hq : (q : ℤ) ≠ 0 := by exact_mod_cast W.pos.ne'
  obtain rfl : ℓ' = ℓ + (n + q * m) * i := mul_left_cancel₀ hq (by linarith)
  obtain ⟨-, hv', hℓv'⟩ := W.turns_start (h₂ 0).family₁ (h₂ 0).family₂ (h₂ 0).family₃ h' hℓ'
  obtain ⟨-, hv, hℓv⟩ := W.turns_start (h₂ 0).family₁ (h₂ 0).family₂ (h₂ 0).family₃ h hℓ
  obtain ⟨_, _, _, _, _, sc, ec, -, -, -, C', -, -, rfl, -⟩ := id hχ
  set r : Fin d → ℝ := fun k => r₂ V k - Δc k - (ec k - sc k) with hr
  have hr' : SymmetricProductSpace.mk (fun k => e k (Circle.exp (r k))) = v'.1 := by
    refine (congrArg _ (funext fun k => congrArg (e k) ?_)).trans C'.start
    rw [hr, Circle.exp_sub (r₂ V k - Δc k), exp_eq_of_mk_eq (h₂ 0).family₃ hv C'.finish k,
      Circle.exp_sub, div_div_cancel]
  have hsum : ∑ k, He k (r k) = ℓ * (2 * π) := by
    have := hχ.lift_sum (h₂ 0).family₃ W.map_first W.lifts₄.isLift hr'
    simpa [hr, hℓv] using this.symm
  obtain ⟨i', hi', hs⟩ := W.lifts₄.exists_sum_eq (h₂ 0).family₃ hr' hv'
  have hii : i' = (n + q * m) * i := by
    rw [hℓv', hsum, ← add_mul] at hs
    have h' : ℓ + (n + q * m) * i = ℓ + i' * 1 := by
      exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hs
    linarith
  subst hii
  have hθ := W.shift₂ V i
  rw [hθ.1] at h'
  have k₁ := CornerDegree.exists_of_disc (h₂ V) (CornerDegree.of_hasArcs (M := M₂) (k₀ := k₀) h)
    hχ
  have k₂ := CornerDegree.of_hasArcs (M := M₂) (k₀ := k₀) h'
  have e : (ec - sc) k₀ + Δc k₀ = Δc' k₀ := by
    simp only [hr, hθ.2.1] at hi'
    simp only [Pi.sub_apply]
    linarith
  rw [e] at k₁
  linarith [CornerDegree.unique (h₂ V) k₁ k₂]

end KnotFloer.SurgeryFormula

end
