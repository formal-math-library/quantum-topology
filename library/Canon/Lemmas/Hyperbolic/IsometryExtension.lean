/-
Distance-preserving maps between open subsets of hyperbolic 3-space.
-/
import Canon.Hyperbolic.UpperHalfSpace
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology

/-!
# Local isometries of hyperbolic 3-space are restrictions of isometries

A distance-preserving map from a nonempty open subset of hyperbolic 3-space into hyperbolic 3-space
is the restriction of an isometry of the whole space, and that isometry is unique.  The proof
passes to the hyperboloid model: a point `(z, t)` of the upper half-space goes to the vector
`((1 + |z|² + t²) / (2t), Re z / t, Im z / t, (|z|² + t² - 1) / (2t))` of `ℝ⁴`, the Lorentz
product of two such vectors is `- cosh` of the distance, and a map of an open set that preserves
these products extends to a linear map preserving the Lorentz form.

## Main definitions

* `Hyperbolic.UpperHalfSpace.lorentz`: the Lorentz product of `ℝ⁴`, as a bilinear map.
* `Hyperbolic.UpperHalfSpace.toHyperboloid`: the point of the hyperboloid model that corresponds
  to a point of the upper half-space.

## Main results

* `Hyperbolic.UpperHalfSpace.exists_isometryEquiv_eqOn`: extension to an isometry.
* `Hyperbolic.UpperHalfSpace.isometryEquiv_eq_of_eqOn`: two isometries that agree on a nonempty
  open set are equal.
-/

open Real

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The Lorentz product `-x₀ y₀ + x₁ y₁ + x₂ y₂ + x₃ y₃` of two vectors of `ℝ⁴`, as a bilinear
map. -/
def lorentz : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3)
    (fun x x' y => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun x y y' => by simp only [Pi.add_apply]; ring)
    (fun c x y => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

/-- The formula of the Lorentz product. -/
theorem lorentz_apply (x y : Fin 4 → ℝ) :
    lorentz x y = -(x 0 * y 0) + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 :=
  rfl

/-- The point of the hyperboloid model of hyperbolic 3-space that corresponds to a point `(z, t)`
of the upper half-space: the vector
`((1 + |z|² + t²) / (2t), Re z / t, Im z / t, (|z|² + t² - 1) / (2t))` of `ℝ⁴`. -/
def toHyperboloid (p : UpperHalfSpace) : Fin 4 → ℝ :=
  ![(1 + (Complex.normSq p.z + p.t ^ 2)) / (2 * p.t), p.z.re / p.t, p.z.im / p.t,
    (Complex.normSq p.z + p.t ^ 2 - 1) / (2 * p.t)]

/-- The Lorentz product of the points of the hyperboloid model that correspond to two points of
the upper half-space is minus the hyperbolic cosine of their distance. -/
theorem lorentz_toHyperboloid (p q : UpperHalfSpace) :
    lorentz (toHyperboloid p) (toHyperboloid q) = -cosh (dist p q) := by
  have hp := p.t_pos
  have hq := q.t_pos
  rw [cosh_dist, lorentz_apply]
  simp only [toHyperboloid, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  field_simp
  ring

/-- A point of the hyperboloid model has Lorentz square `-1`. -/
theorem lorentz_toHyperboloid_self (p : UpperHalfSpace) :
    lorentz (toHyperboloid p) (toHyperboloid p) = -1 := by
  rw [lorentz_toHyperboloid, dist_self, cosh_zero]

/-- The first coordinate of a point of the hyperboloid model is positive. -/
theorem toHyperboloid_zero_pos (p : UpperHalfSpace) : 0 < toHyperboloid p 0 := by
  have hp := p.t_pos
  have h := Complex.normSq_nonneg p.z
  simp only [toHyperboloid, Matrix.cons_val_zero]
  positivity

/-- The correspondence with the hyperboloid model is injective. -/
theorem toHyperboloid_injective : Function.Injective toHyperboloid := by
  intro p q h
  have h1 := lorentz_toHyperboloid p q
  rw [h, lorentz_toHyperboloid_self, neg_inj] at h1
  have h2 : cosh (dist p q) = cosh 0 := by rw [cosh_zero, ← h1]
  exact dist_eq_zero.mp (cosh_strictMonoOn.injOn dist_nonneg (le_refl (0 : ℝ)) h2)

/-- Every vector of `ℝ⁴` with Lorentz square `-1` and positive first coordinate is a point of the
hyperboloid model. -/
theorem exists_toHyperboloid_eq {X : Fin 4 → ℝ} (h1 : lorentz X X = -1) (h0 : 0 < X 0) :
    ∃ p : UpperHalfSpace, toHyperboloid p = X := by
  rw [lorentz_apply] at h1
  have hd : 0 < X 0 - X 3 := by
    by_contra h
    have h' : X 0 ≤ X 3 := by linarith
    nlinarith [mul_self_le_mul_self h0.le h', sq_nonneg (X 1), sq_nonneg (X 2)]
  refine ⟨mk ⟨X 1 / (X 0 - X 3), X 2 / (X 0 - X 3)⟩ (1 / (X 0 - X 3)) (by positivity), ?_⟩
  have e0 : toHyperboloid
      (mk ⟨X 1 / (X 0 - X 3), X 2 / (X 0 - X 3)⟩ (1 / (X 0 - X 3)) (by positivity)) 0 = X 0 := by
    simp only [toHyperboloid, mk_z, mk_t, Complex.normSq_apply, Matrix.cons_val_zero]
    field_simp
    nlinarith
  have e1 : toHyperboloid
      (mk ⟨X 1 / (X 0 - X 3), X 2 / (X 0 - X 3)⟩ (1 / (X 0 - X 3)) (by positivity)) 1 = X 1 := by
    simp only [toHyperboloid, mk_z, mk_t, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp
  have e2 : toHyperboloid
      (mk ⟨X 1 / (X 0 - X 3), X 2 / (X 0 - X 3)⟩ (1 / (X 0 - X 3)) (by positivity)) 2 = X 2 := by
    simp only [toHyperboloid, mk_z, mk_t, Matrix.cons_val]
    field_simp
  have e3 : toHyperboloid
      (mk ⟨X 1 / (X 0 - X 3), X 2 / (X 0 - X 3)⟩ (1 / (X 0 - X 3)) (by positivity)) 3 = X 3 := by
    simp only [toHyperboloid, mk_z, mk_t, Complex.normSq_apply, Matrix.cons_val]
    field_simp
    nlinarith
  funext i
  fin_cases i
  exacts [e0, e1, e2, e3]

/-- A vector of Lorentz square `-1` whose Lorentz product with a vector of Lorentz square `-1` and
positive first coordinate is negative has positive first coordinate. -/
theorem pos_of_lorentz_neg {X Y : Fin 4 → ℝ} (hX : lorentz X X = -1) (hY : lorentz Y Y = -1)
    (hX0 : 0 < X 0) (hXY : lorentz X Y < 0) : 0 < Y 0 := by
  rw [lorentz_apply] at hX hY hXY
  by_contra h
  have h' : Y 0 ≤ 0 := not_lt.mp h
  have hc : (X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3) ^ 2 ≤
      (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) * (Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2) := by
    nlinarith [sq_nonneg (X 1 * Y 2 - X 2 * Y 1), sq_nonneg (X 1 * Y 3 - X 3 * Y 1),
      sq_nonneg (X 2 * Y 3 - X 3 * Y 2)]
  have h1 : X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3 < X 0 * Y 0 := by linarith
  have h2 : X 0 * Y 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hX0.le h'
  have h3 : (X 0 * Y 0) ^ 2 < (X 1 * Y 1 + X 2 * Y 2 + X 3 * Y 3) ^ 2 := by nlinarith
  have hX' : X 0 ^ 2 = 1 + (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2) := by linarith
  have hY' : Y 0 ^ 2 = 1 + (Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2) := by linarith
  have h4 : (X 0 * Y 0) ^ 2 =
      (1 + (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2)) * (1 + (Y 1 ^ 2 + Y 2 ^ 2 + Y 3 ^ 2)) := by
    rw [mul_pow, hX', hY']
  nlinarith [sq_nonneg (X 1), sq_nonneg (X 2), sq_nonneg (X 3), sq_nonneg (Y 1), sq_nonneg (Y 2),
    sq_nonneg (Y 3)]

/-- A linear map of `ℝ⁴` that preserves the Lorentz product and sends one point of the
hyperboloid model to a point of the hyperboloid model sends every point of the hyperboloid model
to a point of the hyperboloid model. -/
theorem exists_toHyperboloid_eq_apply (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hT : ∀ x y, lorentz (T x) (T y) = lorentz x y) {a b : UpperHalfSpace}
    (hab : T (toHyperboloid a) = toHyperboloid b) (p : UpperHalfSpace) :
    ∃ q : UpperHalfSpace, toHyperboloid q = T (toHyperboloid p) := by
  refine exists_toHyperboloid_eq ?_ (pos_of_lorentz_neg (lorentz_toHyperboloid_self b) ?_
    (toHyperboloid_zero_pos b) ?_)
  · rw [hT, lorentz_toHyperboloid_self]
  · rw [hT, lorentz_toHyperboloid_self]
  · rw [← hab, hT, lorentz_toHyperboloid]
    exact neg_neg_of_pos (cosh_pos _)

/-- A linear automorphism of `ℝ⁴` that preserves the Lorentz product and sends one point of the
hyperboloid model to a point of the hyperboloid model is induced by an isometry of the upper
half-space. -/
theorem exists_isometryEquiv_toHyperboloid (T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ))
    (hT : ∀ x y, lorentz (T x) (T y) = lorentz x y) {a b : UpperHalfSpace}
    (hab : T (toHyperboloid a) = toHyperboloid b) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ p, toHyperboloid (g p) = T (toHyperboloid p) := by
  have hT' : ∀ x y, lorentz (T.symm x) (T.symm y) = lorentz x y := fun x y => by
    rw [← hT, T.apply_symm_apply, T.apply_symm_apply]
  have hba : T.symm (toHyperboloid b) = toHyperboloid a := by
    rw [← hab, T.symm_apply_apply]
  choose f hf using exists_toHyperboloid_eq_apply (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) hT hab
  choose f' hf' using
    exists_toHyperboloid_eq_apply (T.symm : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) hT' hba
  have hff' : ∀ p, f (f' p) = p := fun p => toHyperboloid_injective <| by
    rw [hf, hf']
    exact T.apply_symm_apply _
  have hiso : Isometry f := Isometry.of_dist_eq fun p q => by
    have h := lorentz_toHyperboloid (f p) (f q)
    rw [hf, hf] at h
    have h' : cosh (dist (f p) (f q)) = cosh (dist p q) := by
      have h2 := hT (toHyperboloid p) (toHyperboloid q)
      rw [lorentz_toHyperboloid] at h2
      have h3 : lorentz (T (toHyperboloid p)) (T (toHyperboloid q)) =
          -cosh (dist (f p) (f q)) := h
      linarith
    exact cosh_strictMonoOn.injOn dist_nonneg dist_nonneg h'
  exact ⟨IsometryEquiv.mk' f f' hff' hiso, hf⟩

/-- A vector of `ℝ⁴` whose Lorentz products with four linearly independent vectors vanish is
zero. -/
theorem eq_zero_of_lorentz_eq_zero {w : Fin 4 → Fin 4 → ℝ} (hw : LinearIndependent ℝ w)
    {x : Fin 4 → ℝ} (h : ∀ j, lorentz x (w j) = 0) : x = 0 := by
  let b := basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  have hb : ∀ j, b j = w j := fun j => by
    simp [b]
  have h0 : lorentz x = 0 := b.ext fun j => by
    rw [hb, h, LinearMap.zero_apply]
  have hx : ∀ y, lorentz x y = 0 := fun y => by rw [h0, LinearMap.zero_apply]
  have e0 := hx (Pi.single 0 1)
  have e1 := hx (Pi.single 1 1)
  have e2 := hx (Pi.single 2 1)
  have e3 := hx (Pi.single 3 1)
  simp [lorentz_apply] at e0 e1 e2 e3
  funext i
  fin_cases i
  exacts [e0, e1, e2, e3]

/-- Four vectors of `ℝ⁴` with the same Lorentz products as four linearly independent vectors are
linearly independent. -/
theorem linearIndependent_of_lorentz_eq {v w : Fin 4 → Fin 4 → ℝ} (hv : LinearIndependent ℝ v)
    (h : ∀ i j, lorentz (w i) (w j) = lorentz (v i) (v j)) : LinearIndependent ℝ w := by
  rw [Fintype.linearIndependent_iff] at hv ⊢
  intro c hc
  refine hv c (eq_zero_of_lorentz_eq_zero (Fintype.linearIndependent_iff.mpr hv) fun j => ?_)
  have h1 : lorentz (∑ i, c i • w i) (w j) = 0 := by rw [hc, map_zero, LinearMap.zero_apply]
  rw [map_sum, LinearMap.sum_apply] at h1 ⊢
  rw [← h1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, h]

/-- The algebra behind `exists_linearIndependent_toHyperboloid`: the points of the hyperboloid
model over `(x, y, t)`, `(x + δ, y, t)`, `(x, y + δ, t)` and `(x, y, t + δ)` are linearly
independent. -/
private theorem coeff_eq_zero_aux {x y t δ c₀ c₁ c₂ c₃ x₁ y₁ t₁ x₂ y₂ t₂ x₃ y₃ t₃ : ℝ}
    (ht : 0 < t) (hδ : 0 < δ) (hx₁ : x₁ = x + δ) (hy₁ : y₁ = y) (ht₁ : t₁ = t) (hx₂ : x₂ = x)
    (hy₂ : y₂ = y + δ) (ht₂ : t₂ = t) (hx₃ : x₃ = x) (hy₃ : y₃ = y) (ht₃ : t₃ = t + δ)
    (e0 : c₀ * ((1 + (x * x + y * y + t ^ 2)) / (2 * t)) +
        c₁ * ((1 + (x₁ * x₁ + y₁ * y₁ + t₁ ^ 2)) / (2 * t₁)) +
        c₂ * ((1 + (x₂ * x₂ + y₂ * y₂ + t₂ ^ 2)) / (2 * t₂)) +
        c₃ * ((1 + (x₃ * x₃ + y₃ * y₃ + t₃ ^ 2)) / (2 * t₃)) = 0)
    (e1 : c₀ * (x / t) + c₁ * (x₁ / t₁) + c₂ * (x₂ / t₂) + c₃ * (x₃ / t₃) = 0)
    (e2 : c₀ * (y / t) + c₁ * (y₁ / t₁) + c₂ * (y₂ / t₂) + c₃ * (y₃ / t₃) = 0)
    (e3 : c₀ * ((x * x + y * y + t ^ 2 - 1) / (2 * t)) +
        c₁ * ((x₁ * x₁ + y₁ * y₁ + t₁ ^ 2 - 1) / (2 * t₁)) +
        c₂ * ((x₂ * x₂ + y₂ * y₂ + t₂ ^ 2 - 1) / (2 * t₂)) +
        c₃ * ((x₃ * x₃ + y₃ * y₃ + t₃ ^ 2 - 1) / (2 * t₃)) = 0) :
    c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 := by
  simp only [hx₁, hy₁, ht₁, hx₂, hy₂, ht₂, hx₃, hy₃] at e0 e1 e2 e3
  have htt : t < t₃ := by linarith
  have ht₃' : 0 < t₃ := by linarith
  have S : c₀ / t + c₁ / t + c₂ / t + c₃ / t₃ = 0 := by linear_combination e0 - e3
  have X : c₁ / t * δ = 0 := by linear_combination e1 - x * S
  have Y : c₂ / t * δ = 0 := by linear_combination e2 - y * S
  have h1 : c₁ = 0 := by
    rcases mul_eq_zero.mp X with h | h
    · rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h ht.ne'
    · exact absurd h hδ.ne'
  have h2 : c₂ = 0 := by
    rcases mul_eq_zero.mp Y with h | h
    · rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h ht.ne'
    · exact absurd h hδ.ne'
  subst h1 h2
  have Q : c₀ / t * (x * x + y * y + t ^ 2) + c₃ / t₃ * (x * x + y * y + t₃ ^ 2) = 0 := by
    linear_combination e0 + e3
  have Z : c₃ / t₃ * (t₃ ^ 2 - t ^ 2) = 0 := by
    linear_combination Q - (x * x + y * y + t ^ 2) * S
  have h3 : c₃ = 0 := by
    rcases mul_eq_zero.mp Z with h | h
    · rcases div_eq_zero_iff.mp h with h | h
      · exact h
      · exact absurd h ht₃'.ne'
    · exact absurd h (by nlinarith)
  subst h3
  have h0 : c₀ = 0 := by
    have h : c₀ / t = 0 := by linear_combination S
    rcases div_eq_zero_iff.mp h with h | h
    · exact h
    · exact absurd h ht.ne'
  exact ⟨h0, rfl, rfl, rfl⟩

/-- Every nonempty open subset of the upper half-space contains four points whose points of the
hyperboloid model are linearly independent. -/
theorem exists_linearIndependent_toHyperboloid {U : Set UpperHalfSpace} (hU : IsOpen U)
    (hne : U.Nonempty) :
    ∃ a : Fin 4 → UpperHalfSpace, (∀ i, a i ∈ U) ∧
      LinearIndependent ℝ fun i => toHyperboloid (a i) := by
  obtain ⟨a₀, h₀⟩ := hne
  have hopen : IsOpen (coords '' U) := isOpenEmbedding_coords.isOpenMap U hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (coords a₀) ⟨a₀, h₀, rfl⟩
  have key : ∀ (w : ℂ) (s : ℝ), dist w a₀.z < ε → dist s a₀.t < ε →
      ∃ p ∈ U, p.z = w ∧ p.t = s := by
    intro w s hw hs
    have hmem : ((w, s) : ℂ × ℝ) ∈ Metric.ball (coords a₀) ε := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hw hs
    obtain ⟨p, hp, hpe⟩ := hball hmem
    exact ⟨p, hp, congrArg Prod.fst hpe, congrArg Prod.snd hpe⟩
  have hδ : 0 < ε / 2 := by positivity
  obtain ⟨a₁, h₁, hz₁, ht₁⟩ := key (a₀.z + ((ε / 2 : ℝ) : ℂ)) a₀.t
    (by
      rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hδ.le]
      linarith)
    (by rw [dist_self]; exact hε)
  obtain ⟨a₂, h₂, hz₂, ht₂⟩ := key (a₀.z + ((ε / 2 : ℝ) : ℂ) * Complex.I) a₀.t
    (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hδ.le]
      linarith)
    (by rw [dist_self]; exact hε)
  obtain ⟨a₃, h₃, hz₃, ht₃⟩ := key a₀.z (a₀.t + ε / 2)
    (by rw [dist_self]; exact hε)
    (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ]
      linarith)
  refine ⟨![a₀, a₁, a₂, a₃], ?_, ?_⟩
  · intro i
    fin_cases i
    exacts [h₀, h₁, h₂, h₃]
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have e0 := congrFun hc 0
    have e1 := congrFun hc 1
    have e2 := congrFun hc 2
    have e3 := congrFun hc 3
    simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, toHyperboloid,
      Complex.normSq_apply] at e0 e1 e2 e3
    obtain ⟨c0, c1, c2, c3⟩ := coeff_eq_zero_aux a₀.t_pos hδ
      (by rw [hz₁]; simp) (by rw [hz₁]; simp) ht₁ (by rw [hz₂]; simp) (by rw [hz₂]; simp) ht₂
      (by rw [hz₃]) (by rw [hz₃]) ht₃ e0 e1 e2 e3
    intro i
    fin_cases i
    exacts [c0, c1, c2, c3]

/-- A distance-preserving map from a nonempty open subset of hyperbolic 3-space into hyperbolic
3-space is the restriction of an isometry of hyperbolic 3-space. -/
theorem exists_isometryEquiv_eqOn {U : Set UpperHalfSpace} (hU : IsOpen U) (hne : U.Nonempty)
    {φ : UpperHalfSpace → UpperHalfSpace}
    (hφ : ∀ a ∈ U, ∀ b ∈ U, dist (φ a) (φ b) = dist a b) :
    ∃ g : UpperHalfSpace ≃ᵢ UpperHalfSpace, ∀ a ∈ U, φ a = g a := by
  obtain ⟨a, haU, hv⟩ := exists_linearIndependent_toHyperboloid hU hne
  have hgram : ∀ i j, lorentz (toHyperboloid (φ (a i))) (toHyperboloid (φ (a j))) =
      lorentz (toHyperboloid (a i)) (toHyperboloid (a j)) := fun i j => by
    rw [lorentz_toHyperboloid, lorentz_toHyperboloid, hφ _ (haU i) _ (haU j)]
  have hw : LinearIndependent ℝ fun i => toHyperboloid (φ (a i)) :=
    linearIndependent_of_lorentz_eq hv hgram
  let bv := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  let bw := basisOfLinearIndependentOfCardEqFinrank hw (by simp)
  have hbv : ∀ i, bv i = toHyperboloid (a i) := fun i => by simp [bv]
  have hbw : ∀ i, bw i = toHyperboloid (φ (a i)) := fun i => by simp [bw]
  let T : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) := bv.equiv bw (Equiv.refl _)
  have hTv : ∀ i, T (toHyperboloid (a i)) = toHyperboloid (φ (a i)) := fun i => by
    rw [← hbv, ← hbw]
    exact bv.equiv_apply i bw (Equiv.refl _)
  have hT : ∀ x y, lorentz (T x) (T y) = lorentz x y := by
    have h : lorentz.compl₁₂ (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
        (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ)) = lorentz :=
      bv.ext fun i => bv.ext fun j => by
        rw [LinearMap.compl₁₂_apply, hbv, hbv, LinearEquiv.coe_coe, hTv, hTv, hgram]
    intro x y
    exact LinearMap.congr_fun₂ h x y
  obtain ⟨g, hg⟩ := exists_isometryEquiv_toHyperboloid T hT (hTv 0)
  refine ⟨g, fun p hp => toHyperboloid_injective ?_⟩
  rw [hg]
  have h0 : T (toHyperboloid p) - toHyperboloid (φ p) = 0 :=
    eq_zero_of_lorentz_eq_zero hw fun j => by
      rw [map_sub, LinearMap.sub_apply, ← hTv j, hT, hTv j, lorentz_toHyperboloid,
        lorentz_toHyperboloid, hφ p hp _ (haU j), sub_self]
  exact (sub_eq_zero.mp h0).symm

/-- Two isometries of hyperbolic 3-space that agree on a nonempty open set are equal. -/
theorem isometryEquiv_eq_of_eqOn {U : Set UpperHalfSpace} (hU : IsOpen U) (hne : U.Nonempty)
    {g h : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hgh : ∀ a ∈ U, g a = h a) : g = h := by
  obtain ⟨a, haU, hv⟩ := exists_linearIndependent_toHyperboloid hU hne
  have hw : LinearIndependent ℝ fun i => toHyperboloid (g (a i)) :=
    linearIndependent_of_lorentz_eq hv fun i j => by
      rw [lorentz_toHyperboloid, lorentz_toHyperboloid, g.dist_eq]
  ext p
  refine toHyperboloid_injective (sub_eq_zero.mp (eq_zero_of_lorentz_eq_zero hw fun j => ?_))
  rw [map_sub, LinearMap.sub_apply, lorentz_toHyperboloid, g.dist_eq, hgh _ (haU j),
    lorentz_toHyperboloid, h.dist_eq, sub_self]

end UpperHalfSpace

end Hyperbolic
