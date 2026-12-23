/-
Diffeomorphisms that keep the cylinder over the Hopf link and its ends do not turn frames.
-/
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Cobordism.FullTurn.Turning

/-!
# Frames along the cylinder over the Hopf link

A diffeomorphism of the product of three-space and the line that fixes all points of height at most
`0` or at least `1` and keeps the cylinder over the Hopf link moves the line over a point of the
first circle to an arc of the cylinder over this circle.  This arc does not wind around the
cylinder, since the line can be pushed to infinity in the complement of the second circle.  The
normal vectors of the cylinder do not wind around it either, since the line can be pushed to
infinity in the complement of the first circle, and the velocities of the embedded arc do not wind
in the cylinder.  So the differential does not turn the frames along the line.

## Main results

* `Knot.FullTurn.hasTurning_one`
-/

open scoped Manifold ContDiff Topology
open Set Matrix FieldTheoryResults.FramedCurves

noncomputable section

namespace Knot

namespace FullTurn

/-! ### Coordinates -/

/-- The coordinates `(z, x, y, t)` of the product of three-space and the line. -/
def coords : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) where
  toFun p := ![p.1 2, p.1 0, p.1 1, p.2]
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
  invFun v := (!₂[v 1, v 2, v 0], v 3)
  left_inv p := Prod.ext (by ext i; fin_cases i <;> rfl) rfl
  right_inv v := by ext i; fin_cases i <;> rfl

/-- The matrix of a linear map in these coordinates. -/
def matrixOf (A : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  LinearMap.toMatrix' (coords.conj A)

/-- The entries of the matrix of a linear map. -/
theorem matrixOf_apply (A : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ)
    (i j : Fin 4) : matrixOf A i j = coords (A (coords.symm (Pi.single j 1))) i :=
  LinearMap.toMatrix'_apply _ _ _

/-- The matrix of a composite is the product of the matrices. -/
theorem matrixOf_comp (A B : (EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ) :
    matrixOf (A.comp B) = matrixOf A * matrixOf B := by
  rw [matrixOf, ContinuousLinearMap.toLinearMap_comp, LinearEquiv.conj_comp,
    LinearMap.toMatrix'_comp]
  rfl

/-- The matrix of the identity. -/
theorem matrixOf_id : matrixOf (.id ℝ _) = 1 := by
  rw [matrixOf, ContinuousLinearMap.coe_id, LinearEquiv.conj_id, LinearMap.toMatrix'_id]

/-- The matrix depends continuously on the linear map. -/
theorem continuous_matrixOf : Continuous matrixOf := by
  refine continuous_matrix fun i j => ?_
  simp only [matrixOf_apply]
  exact (continuous_apply i).comp
    (coords.toLinearMap.continuous_of_finiteDimensional.comp (continuous_eval_const _))

/-- The matrix of the differential of a diffeomorphism is invertible. -/
theorem det_matrixOf_fderiv_ne_zero (φ : (EuclideanSpace ℝ (Fin 3) × ℝ)
      ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ), 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯
        (EuclideanSpace ℝ (Fin 3) × ℝ)) (p : EuclideanSpace ℝ (Fin 3) × ℝ) :
    (matrixOf (fderiv ℝ φ p)).det ≠ 0 := by
  have h1 := (φ.symm.contDiff.differentiable (by simp) (φ p)).hasFDerivAt.comp p
    (φ.contDiff.differentiable (by simp) p).hasFDerivAt
  have h2 : φ.symm ∘ φ = id := funext φ.symm_apply_apply
  have h3 := congrArg (fun A => (matrixOf A).det) (h1.unique (h2 ▸ hasFDerivAt_id p))
  simp only [matrixOf_comp, det_mul] at h3
  intro h
  rw [h, mul_zero, matrixOf_id, det_one] at h3
  exact zero_ne_one h3

/-- A smooth map that fixes the points of height at most `0` or at least `1` has there the
identity as differential. -/
theorem fderiv_eq_id {φ : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hfix : ∀ p, p.2 ≤ 0 ∨ 1 ≤ p.2 → φ p = p)
    {p : EuclideanSpace ℝ (Fin 3) × ℝ} (hp : p.2 ≤ 0 ∨ 1 ≤ p.2) :
    fderiv ℝ φ p = .id ℝ _ := by
  have h1 : ∀ q : EuclideanSpace ℝ (Fin 3) × ℝ, q.2 < 0 ∨ 1 < q.2 → fderiv ℝ φ q = .id ℝ _ := by
    intro q hq
    have ho : IsOpen {q : EuclideanSpace ℝ (Fin 3) × ℝ | q.2 < 0 ∨ 1 < q.2} :=
      (isOpen_lt continuous_snd continuous_const).union (isOpen_lt continuous_const continuous_snd)
    have h2 : φ =ᶠ[𝓝 q] id := Filter.eventually_of_mem (ho.mem_nhds hq) fun x hx =>
      hfix x (hx.imp le_of_lt le_of_lt)
    rw [h2.fderiv_eq, fderiv_id]
  have hc := hφ.continuous_fderiv (by simp)
  have key : ∀ e : ℝ, (∀ s ∈ Ioi (0 : ℝ), p.2 + s * e < 0 ∨ 1 < p.2 + s * e) →
      fderiv ℝ φ p = .id ℝ _ := fun e he => by
    have h3 : EqOn (fun s : ℝ => fderiv ℝ φ (p.1, p.2 + s * e)) (fun _ => .id ℝ _) (Ioi 0) :=
      fun s hs => h1 _ (he s hs)
    have h4 := h3.closure (hc.comp (by fun_prop)) continuous_const
      (show (0 : ℝ) ∈ closure (Ioi 0) by rw [closure_Ioi]; exact self_mem_Ici)
    simpa using h4
  rcases hp with hp | hp
  · exact key (-1) fun s hs => Or.inl (by linarith [mem_Ioi.1 hs])
  · exact key 1 fun s hs => Or.inr (by linarith [mem_Ioi.1 hs])

/-! ### The Hopf link -/

/-- A function whose zeros are the points of the first circle of the Hopf link. -/
def eqnOne (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 1, 2 * x 2⟩

/-- A function whose zeros are the points of the second circle of the Hopf link, and which winds
around the origin on the first circle. -/
def eqnTwo (x : EuclideanSpace ℝ (Fin 3)) : ℂ :=
  ⟨(x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 2 * x 0) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 2 * x 0 + 3) -
    4 * x 1 ^ 2, -2 * x 1 * (2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 2 * x 0) + 3)⟩

/-- The equation of the first circle is continuous. -/
theorem continuous_eqnOne : Continuous eqnOne :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (by fun_prop) (by fun_prop))

/-- The equation of the second circle is continuous. -/
theorem continuous_eqnTwo : Continuous eqnTwo :=
  Complex.equivRealProdCLM.symm.continuous.comp
    (Continuous.prodMk (by fun_prop) (by fun_prop))

/-- Two numbers whose squares add to `1` are a cosine and a sine. -/
theorem exists_cos_sin {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) :
    ∃ s, Real.cos s = a ∧ Real.sin s = b := by
  obtain ⟨s, hs⟩ := (Complex.norm_eq_one_iff (⟨a, b⟩ : ℂ)).1 (by
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, h, Real.sqrt_one])
  exact ⟨s, by rw [← Complex.exp_ofReal_mul_I_re, hs], by rw [← Complex.exp_ofReal_mul_I_im, hs]⟩

/-- The equations of the points of the first circle. -/
theorem eqnOne_eq_zero_iff {x : EuclideanSpace ℝ (Fin 3)} :
    eqnOne x = 0 ↔ x 2 = 0 ∧ x 0 ^ 2 + x 1 ^ 2 = 1 := by
  rw [Complex.ext_iff]
  simp only [eqnOne, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x 2 = 0 := by linarith
    rw [h3] at h1
    exact ⟨h3, by linarith⟩
  · rintro ⟨h1, h2⟩
    rw [h1]
    exact ⟨by linarith, by ring⟩

/-- The equations of the points of the second circle. -/
theorem eqnTwo_eq_zero_iff {x : EuclideanSpace ℝ (Fin 3)} :
    eqnTwo x = 0 ↔ x 1 = 0 ∧ (x 0 - 1) ^ 2 + x 2 ^ 2 = 1 := by
  rw [Complex.ext_iff]
  simp only [eqnTwo, Complex.zero_re, Complex.zero_im]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : x 1 = 0 := by
      refine (mul_eq_zero.1 h2).resolve_right ?_ |> fun h => by linarith
      nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [h3] at h1
    have h4 : (x 0 ^ 2 + x 2 ^ 2 - 2 * x 0) * (x 0 ^ 2 + x 2 ^ 2 - 2 * x 0 + 3) = 0 := by
      linear_combination h1
    have h5 := (mul_eq_zero.1 h4).resolve_right (by
      nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 2)])
    exact ⟨h3, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h3 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 - 2 * x 0 = 0 := by rw [h1]; linarith
    rw [h3, h1]
    exact ⟨by ring, by ring⟩

/-- The points of the Hopf link. -/
theorem mem_carrier_hopfLink {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hopfLink.carrier ↔ eqnOne x = 0 ∨ eqnTwo x = 0 := by
  rw [eqnOne_eq_zero_iff, eqnTwo_eq_zero_iff]
  constructor
  · intro hx
    obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hx
    fin_cases i
    · exact Or.inl ⟨by simp [hopfLink, hopfCurve], by simp [hopfLink, hopfCurve]⟩
    · exact Or.inr ⟨by simp [hopfLink, hopfCurve], by simp [hopfLink, hopfCurve]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨s, hc, hs⟩ := exists_cos_sin h2
      refine mem_iUnion.2 ⟨0, s, ?_⟩
      show hopfCurve 0 s = x
      ext i
      fin_cases i <;> simp [hopfCurve, hc, hs, h1]
    · obtain ⟨s, hc, hs⟩ := exists_cos_sin h2
      refine mem_iUnion.2 ⟨1, s, ?_⟩
      show hopfCurve 1 s = x
      ext i
      fin_cases i <;> simp [hopfCurve, hc, hs, h1]

/-- The two circles are disjoint. -/
theorem eqnTwo_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (h : eqnOne x = 0) : eqnTwo x ≠ 0 := by
  intro h'
  obtain ⟨h1, h2⟩ := eqnOne_eq_zero_iff.1 h
  obtain ⟨h3, h4⟩ := eqnTwo_eq_zero_iff.1 h'
  rw [h1] at h4
  rw [h3] at h2
  nlinarith

/-- The equation of the first circle is smooth. -/
theorem contDiff_eqnOne : ContDiff ℝ ∞ eqnOne :=
  Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk (by fun_prop) (by fun_prop))

/-- The differential of the equation of the first circle. -/
theorem fderiv_eqnOne (x v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ eqnOne x v =
    ⟨2 * (x 0 * v 0 + x 1 * v 1 + x 2 * v 2), 2 * v 2⟩ := by
  have h (i : Fin 3) : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => x i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h1 := Complex.equivRealProdCLM.symm.hasFDerivAt.comp x
    ((((((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)).sub_const 1).prodMk
      ((h 2).const_mul 2))
  have h2 : fderiv ℝ eqnOne x = _ := h1.fderiv
  rw [h2]
  apply Complex.ext <;> simp
  ring

/-- The points of a half line that begins on the first circle of the Hopf link and misses the
second one. -/
def ray (s : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[-1 - s, 0, 0]

/-- The coordinates of the points of the half line. -/
theorem ray_apply (s : ℝ) : ray s 0 = -1 - s ∧ ray s 1 = 0 ∧ ray s 2 = 0 := by simp [ray]

/-- The half line is parametrized continuously. -/
theorem continuous_ray : Continuous ray :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

/-- The points of the two circles lie on the Hopf link. -/
theorem hopfCurve_mem (i : Fin 2) (s : ℝ) : hopfCurve i s ∈ hopfLink.carrier :=
  mem_iUnion.2 ⟨i, s, rfl⟩

/-- The half line begins on the first circle. -/
theorem hopfCurve_pi : hopfCurve 0 Real.pi = ray 0 := by
  ext i
  fin_cases i <;> simp [hopfCurve, ray]

/-- The two equations on the half line. -/
theorem eqn_ray (s : ℝ) : eqnOne (ray s) = ((s * (2 + s) : ℝ) : ℂ) ∧
    eqnTwo (ray s) = (((1 + s) * (3 + s) * ((1 + s) * (3 + s) + 3) : ℝ) : ℂ) := by
  obtain ⟨h0, h1, h2⟩ := ray_apply s
  constructor <;> apply Complex.ext <;>
    simp only [eqnOne, eqnTwo, h0, h1, h2, Complex.ofReal_re, Complex.ofReal_im] <;> ring

/-- The velocity of the half line. -/
theorem hasDerivAt_ray (s : ℝ) : HasDerivAt ray !₂[-1, 0, 0] s := by
  refine hasDerivAt_euclidean_iff.2 fun i => ?_
  fin_cases i
  · simpa [ray] using (hasDerivAt_id s).const_sub (-1)
  · simpa [ray] using hasDerivAt_const s (0 : ℝ)
  · simpa [ray] using hasDerivAt_const s (0 : ℝ)

section Core

variable {φ : (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ)}
  (hfix : ∀ p, p.2 ≤ 0 ∨ 1 ≤ p.2 → φ p = p)
  (him : ∀ p, (φ p).1 ∈ hopfLink.carrier ↔ p.1 ∈ hopfLink.carrier)

include hfix

/-- The open slab is mapped to itself. -/
theorem height_mem {p : EuclideanSpace ℝ (Fin 3) × ℝ} (h0 : 0 < p.2) (h1 : p.2 < 1) :
    0 < (φ p).2 ∧ (φ p).2 < 1 := by
  by_contra h
  have h2 : (φ p).2 ≤ 0 ∨ 1 ≤ (φ p).2 := by
    rw [not_and_or, not_lt, not_lt] at h
    exact h
  have h3 := hfix _ h2
  rw [φ.injective h3] at h2
  exact h2.elim (fun h => by linarith) fun h => by linarith

/-- A point of the half line that the map moves far away at all heights. -/
theorem exists_far : ∃ b > 0, ∀ t ∈ Icc (0 : ℝ) 1,
    0 < (eqnOne (φ (ray b, t)).1).re ∧ 0 < (eqnTwo (φ (ray b, t)).1).re := by
  obtain ⟨R, hR⟩ := (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 4).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))).image φ.symm.continuous).isBounded.exists_norm_le
  have hb : 0 < |R| + 1 := by positivity
  refine ⟨|R| + 1, hb, fun t ht => ?_⟩
  set q := φ (ray (|R| + 1), t) with hq
  have hh : q.2 ∈ Icc (0 : ℝ) 1 := by
    rcases ht.1.eq_or_lt with h | h
    · rw [hq, hfix _ (Or.inl h.ge)]
      exact ht
    rcases ht.2.eq_or_lt with h' | h'
    · rw [hq, hfix _ (Or.inr h'.ge)]
      exact ht
    have h2 := height_mem hfix (p := (ray (|R| + 1), t)) h h'
    exact ⟨h2.1.le, h2.2.le⟩
  have hn : 16 < q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 := by
    by_contra h
    have h1 : ‖q.1‖ ≤ 4 := by
      rw [← abs_of_nonneg (norm_nonneg q.1), ← abs_of_nonneg (show (0 : ℝ) ≤ 4 by norm_num),
        ← sq_le_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      linarith
    have h2 := hR _ ⟨q, ⟨mem_closedBall_zero_iff.2 h1, hh⟩, rfl⟩
    rw [hq, φ.symm_apply_apply] at h2
    have h3 := (PiLp.norm_apply_le (ray (|R| + 1)) 0).trans
      ((norm_fst_le (ray (|R| + 1), t)).trans h2)
    rw [(ray_apply _).1, Real.norm_eq_abs, abs_le] at h3
    linarith [le_abs_self R]
  constructor
  · show 0 < _ - (1 : ℝ)
    linarith
  · show 0 < (_ : ℝ) * _ - _
    have h1 : q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 ≤
        2 * (q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 - 2 * q.1 0) := by
      nlinarith [sq_nonneg (q.1 0 / 2 - 2), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
    nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]

include him

/-- The cylinder over the first circle is mapped to itself. -/
theorem eqnOne_image (s t : ℝ) : eqnOne (φ (hopfCurve 0 s, t)).1 = 0 := by
  have hc : Continuous fun q : ℝ × ℝ => (φ (hopfCurve 0 q.1, q.2)).1 :=
    continuous_fst.comp (φ.continuous.comp
      (((contDiff_hopfCurve 0).continuous.comp continuous_fst).prodMk continuous_snd))
  set S : Set (ℝ × ℝ) := {q | eqnOne (φ (hopfCurve 0 q.1, q.2)).1 = 0}
  have h1 : Sᶜ = {q | eqnTwo (φ (hopfCurve 0 q.1, q.2)).1 = 0} := by
    ext q
    have h : q ∈ S ∨ eqnTwo (φ (hopfCurve 0 q.1, q.2)).1 = 0 :=
      mem_carrier_hopfLink.1 ((him _).2 (hopfCurve_mem 0 q.1))
    exact ⟨h.resolve_left, fun h2 h1 => eqnTwo_ne_zero h1 h2⟩
  have h2 : IsClopen S := by
    refine ⟨isClosed_eq (continuous_eqnOne.comp hc) continuous_const, ?_⟩
    rw [← isClosed_compl_iff, h1]
    exact isClosed_eq (continuous_eqnTwo.comp hc) continuous_const
  have h3 : (Real.pi, (0 : ℝ)) ∈ S := by
    show eqnOne (φ (hopfCurve 0 Real.pi, 0)).1 = 0
    rw [hfix _ (Or.inl le_rfl), hopfCurve_pi, (eqn_ray 0).1]
    simp
  have h4 : (s, t) ∈ S := by
    rw [h2.eq_univ ⟨_, h3⟩]
    exact mem_univ _
  exact h4

/-- The images of the lines over the points of the half line miss the cylinder over the second
circle, and, except the first one, the cylinder over the first circle. -/
theorem eqn_image_ray {s : ℝ} (hs : 0 ≤ s) (t : ℝ) :
    (s ≠ 0 → eqnOne (φ (ray s, t)).1 ≠ 0) ∧ eqnTwo (φ (ray s, t)).1 ≠ 0 := by
  rcases hs.eq_or_lt with rfl | hs
  · refine ⟨fun h => (h rfl).elim, eqnTwo_ne_zero ?_⟩
    rw [← hopfCurve_pi]
    exact eqnOne_image hfix him _ _
  · have h1 : (φ (ray s, t)).1 ∉ hopfLink.carrier := by
      rw [him, mem_carrier_hopfLink, (eqn_ray s).1, (eqn_ray s).2, Complex.ofReal_eq_zero,
        Complex.ofReal_eq_zero]
      push Not
      constructor <;> positivity
    rw [mem_carrier_hopfLink, not_or] at h1
    exact ⟨fun _ => h1.1, h1.2⟩

/-- The position on the first circle of the image of the line over its point `(-1, 0, 0)`. -/
theorem exists_position : ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = 0 ∧ θ 1 = 0 ∧ ∀ t,
    (φ (ray 0, t)).1 0 = -Real.cos (θ t) ∧ (φ (ray 0, t)).1 1 = -Real.sin (θ t) := by
  obtain ⟨b, hb, hfar⟩ := exists_far hfix
  have hre : ∀ s t : ℝ, t ≤ 0 ∨ 1 ≤ t → eqnTwo (φ (ray |s|, t)).1 =
      (((1 + |s|) * (3 + |s|) * ((1 + |s|) * (3 + |s|) + 3) : ℝ) : ℂ) := fun s t ht => by
    rw [hfix _ ht, (eqn_ray _).2]
  obtain ⟨θ, hθ, h0, h1, he⟩ := exists_angle (h := fun x => eqnTwo (φ (ray |x.1|, x.2)).1)
    (continuous_eqnTwo.comp (continuous_fst.comp (φ.continuous.comp
      ((continuous_ray.comp (by fun_prop)).prodMk continuous_snd))))
    (fun x => (eqn_image_ray hfix him (abs_nonneg _) _).2) hb.le
    (fun s _ => by rw [hre s 0 (Or.inl le_rfl), Complex.ofReal_re]; positivity)
    (fun s _ => by rw [hre s 1 (Or.inr le_rfl), Complex.ofReal_re]; positivity)
    (fun t ht => by simpa [abs_of_pos hb] using (hfar t ht).2)
    (by rw [hre 0 0 (Or.inl le_rfl), Complex.ofReal_im])
    (by rw [hre 0 1 (Or.inr le_rfl), Complex.ofReal_im])
  refine ⟨θ, hθ, h0, h1, fun t => ?_⟩
  have h2 := he t
  simp only [abs_zero] at h2
  have h3 := eqnOne_image hfix him Real.pi t
  rw [hopfCurve_pi] at h3
  obtain ⟨h4, h5⟩ := eqnOne_eq_zero_iff.1 h3
  set x := (φ (ray 0, t)).1
  have hr : 0 < 10 - 8 * x 0 := by nlinarith [sq_nonneg (x 1)]
  have e : eqnTwo x = ((10 - 8 * x 0 : ℝ) : ℂ) * ⟨-x 0, -x 1⟩ := by
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      simp only [eqnTwo, h4]
      linear_combination (x 0 ^ 2 + x 1 ^ 2 + 4 - 4 * x 0) * h5 - 4 * h5
    · rw [Complex.im_ofReal_mul]
      simp only [eqnTwo, h4]
      linear_combination (-4 * x 1) * h5
  have hn : ‖eqnTwo x‖ = 10 - 8 * x 0 := by
    rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, Complex.norm_def,
      Complex.normSq_mk, show -x 0 * -x 0 + -x 1 * -x 1 = 1 by linarith, Real.sqrt_one, mul_one]
  rw [hn, e] at h2
  have h6 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h2
  have h7 := congrArg Complex.re h6
  have h8 := congrArg Complex.im h6
  rw [Complex.exp_ofReal_mul_I_re] at h7
  rw [Complex.exp_ofReal_mul_I_im] at h8
  exact ⟨neg_eq_iff_eq_neg.1 h7, neg_eq_iff_eq_neg.1 h8⟩

/-- **A diffeomorphism that keeps the cylinder over the Hopf link and fixes both ends does not
turn the frames along the line over a point of the first circle.** -/
theorem hasTurning_one : HasTurning (fun t => matrixOf (fderiv ℝ φ (ray 0, t))) 1 := by
  obtain ⟨θ, hθ, hθ0, hθ1, hx⟩ := exists_position hfix him
  set M : ℝ → Matrix (Fin 4) (Fin 4) ℝ := fun t => matrixOf (fderiv ℝ φ (ray 0, t)) with hM
  have hφ : ContDiff ℝ ∞ φ := φ.contDiff
  have hMc : Continuous M := continuous_matrixOf.comp
    ((hφ.continuous_fderiv (by simp)).comp (by fun_prop))
  have hM1 : ∀ t, t ≤ 0 ∨ 1 ≤ t → M t = 1 := fun t ht => by
    simp only [hM]
    rw [fderiv_eq_id hφ hfix ht, matrixOf_id]
  have hMp : ∀ t, M t ∈ DetPos (Fin 4) := pos_of_ne_zero (X := ℝ) (f := fun t => (M t).det)
    hMc.matrix_det (fun t => det_matrixOf_fderiv_ne_zero φ _) (x₀ := 0)
    (by rw [hM1 0 (Or.inl le_rfl), det_one]; exact one_pos)
  -- the point on the first circle, and its equation near by
  have h0 : ∀ t, eqnOne (φ (ray 0, t)).1 = 0 := fun t => by
    rw [← hopfCurve_pi]
    exact eqnOne_image hfix him _ _
  have hx2 : ∀ t, (φ (ray 0, t)).1 2 = 0 := fun t => (eqnOne_eq_zero_iff.1 (h0 t)).1
  set F : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ := fun p => eqnOne (φ p).1 with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_eqnOne.comp (contDiff_fst.comp hφ)
  have hFd : ∀ p, HasFDerivAt F (fderiv ℝ F p) p := fun p =>
    (hFs.differentiable (by simp) p).hasFDerivAt
  have hFj : ∀ t j, fderiv ℝ F (ray 0, t) (coords.symm (Pi.single j 1)) =
      ⟨-2 * (Real.cos (θ t) * M t 1 j + Real.sin (θ t) * M t 2 j), 2 * M t 0 j⟩ := fun t j => by
    have h1 := ((contDiff_eqnOne.differentiable (by simp) _).hasFDerivAt.comp (ray 0, t)
      (hasFDerivAt_fst.comp (ray 0, t) (hφ.differentiable (by simp) (ray 0, t)).hasFDerivAt))
    have h2 : fderiv ℝ F (ray 0, t) = _ := h1.fderiv
    rw [h2]
    show fderiv ℝ eqnOne (φ (ray 0, t)).1
      (fderiv ℝ φ (ray 0, t) (coords.symm (Pi.single j 1))).1 = _
    rw [fderiv_eqnOne, hx2, (hx t).1, (hx t).2]
    have h3 : ∀ i, M t i j = coords (fderiv ℝ φ (ray 0, t) (coords.symm (Pi.single j 1))) i :=
      fun i => matrixOf_apply _ i j
    rw [h3, h3, h3]
    apply Complex.ext
    · show _ = -2 * (Real.cos (θ t) * (fderiv ℝ φ (ray 0, t) (coords.symm (Pi.single j 1))).1 0 +
        Real.sin (θ t) * (fderiv ℝ φ (ray 0, t) (coords.symm (Pi.single j 1))).1 1)
      ring
    · rfl
  -- the vectors along the cylinder stay in it
  have ht : ∀ t, (M t 0 2 = 0 ∧ M t 0 3 = 0) ∧
      Real.cos (θ t) * M t 1 2 + Real.sin (θ t) * M t 2 2 = 0 ∧
        Real.cos (θ t) * M t 1 3 + Real.sin (θ t) * M t 2 3 = 0 := fun t => by
    have h1 : HasDerivAt (fun s => F (hopfCurve 0 s, t))
        (fderiv ℝ F (ray 0, t) (!₂[0, -1, 0], 0)) Real.pi := by
      have h := hasDerivAt_unknotCurve Real.pi
      rw [← hopfCurve_zero, Real.sin_pi, Real.cos_pi, neg_zero] at h
      rw [← hopfCurve_pi]
      exact (hFd _).comp_hasDerivAt Real.pi (h.prodMk (hasDerivAt_const _ t))
    have h2 : HasDerivAt (fun s => F (ray 0, s)) (fderiv ℝ F (ray 0, t) (0, 1)) t :=
      (hFd _).comp_hasDerivAt t ((hasDerivAt_const t _).prodMk (hasDerivAt_id t))
    have e1 : ((!₂[0, -1, 0], 0) : EuclideanSpace ℝ (Fin 3) × ℝ) =
        -coords.symm (Pi.single 2 1) := coords.injective (by
      rw [map_neg, coords.apply_symm_apply]
      ext i
      fin_cases i <;> simp [coords])
    have e2 : ((0, 1) : EuclideanSpace ℝ (Fin 3) × ℝ) = coords.symm (Pi.single 3 1) :=
      coords.injective (by
        rw [coords.apply_symm_apply]
        ext i
        fin_cases i <;> simp [coords])
    rw [e1, map_neg, hFj, show (fun s => F (hopfCurve 0 s, t)) = fun _ => 0 from
      funext fun s => eqnOne_image hfix him s t] at h1
    rw [e2, hFj, show (fun s => F (ray 0, s)) = fun _ => 0 from funext h0] at h2
    have h3 := neg_eq_zero.1 (h1.unique (hasDerivAt_const _ _))
    have h4 := h2.unique (hasDerivAt_const _ _)
    have h5 := congrArg Complex.re h3
    have h6 := congrArg Complex.im h3
    have h7 := congrArg Complex.re h4
    have h8 := congrArg Complex.im h4
    simp only [Complex.zero_re, Complex.zero_im] at h5 h6 h7 h8
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  -- the normal vector
  refine hasTurning_of_planeRotation hMc hMp (i := 1) (j := 2) (by decide) hθ.neg
    (by simp [hθ0]) (by simp [hθ1]) ?_
  set B : ℝ → Matrix (Fin 4) (Fin 4) ℝ :=
    fun t => planeRotation 1 2 (Circle.exp (-θ t)) * M t with hB
  have hBe : ∀ t j, (B t 0 j = M t 0 j ∧ B t 3 j = M t 3 j) ∧
      B t 1 j = Real.cos (θ t) * M t 1 j + Real.sin (θ t) * M t 2 j ∧
        B t 2 j = Real.cos (θ t) * M t 2 j - Real.sin (θ t) * M t 1 j := fun t j => by
    simp only [hB, planeRotation_mul_apply, Real.cos_neg, Real.sin_neg]
    simp
    ring
  have hBc : Continuous B := ((continuous_planeRotation 1 2).comp (by fun_prop)).matrix_mul hMc
  have hBp : ∀ t, B t ∈ DetPos (Fin 4) := fun t => by
    show (0 : ℝ) < det _
    rw [det_mul]
    exact mul_pos (det_planeRotation_pos (by decide) _) (hMp t)
  have hB0 : B 0 = 1 := by simp [hB, hθ0, hM1 0 (Or.inl le_rfl), planeRotation_one]
  have hB1 : B 1 = 1 := by simp [hB, hθ1, hM1 1 (Or.inr le_rfl), planeRotation_one]
  have hBz : ∀ t, (B t 0 2 = 0 ∧ B t 0 3 = 0) ∧ B t 1 2 = 0 ∧ B t 1 3 = 0 := fun t => by
    rw [(hBe t 2).1.1, (hBe t 3).1.1, (hBe t 2).2.1, (hBe t 3).2.1]
    exact ht t
  have hBd : ∀ t, (B t 0 0 * B t 1 1 - B t 0 1 * B t 1 0) *
      (B t 2 2 * B t 3 3 - B t 2 3 * B t 3 2) ≠ 0 := fun t => by
    rw [← det_of_blocks (hBz t)]
    exact (hBp t).ne'
  obtain ⟨b, hb, hfar⟩ := exists_far hfix
  have hn : ∀ t, fderiv ℝ F (ray 0, t) (!₂[-1, 0, 0], 0) = ⟨2 * B t 1 1, -2 * B t 0 1⟩ :=
    fun t => by
      have e : ((!₂[-1, 0, 0], 0) : EuclideanSpace ℝ (Fin 3) × ℝ) =
          -coords.symm (Pi.single 1 1) := coords.injective (by
        rw [map_neg, coords.apply_symm_apply]
        ext i
        fin_cases i <;> simp [coords])
      rw [e, map_neg, hFj, (hBe t 1).2.1, (hBe t 1).1.1]
      apply Complex.ext <;> simp
  obtain ⟨g, hg, hgs, hg0⟩ := exists_slope (f := fun x => F (ray x.1, x.2))
    (f' := fun x => fderiv ℝ F (ray x.1, x.2) (!₂[-1, 0, 0], 0))
    (((hFs.continuous_fderiv (by simp)).comp
      ((continuous_ray.comp continuous_fst).prodMk continuous_snd)).clm_apply continuous_const)
    (fun s t => (hFd _).comp_hasDerivAt s ((hasDerivAt_ray s).prodMk (hasDerivAt_const s t)))
  have hgF : ∀ s t, s * g (s, t) = F (ray s, t) := fun s t => by
    rw [hgs]
    simp [hF, h0]
  have hge : ∀ s t, 0 ≤ s → t = 0 ∨ t = 1 → g (s, t) = ((2 + s : ℝ) : ℂ) := fun s t hs ht => by
    rcases hs.eq_or_lt with rfl | hs
    · have h1 : B t = 1 := by rcases ht with rfl | rfl <;> assumption
      rw [hg0, hn, h1]
      apply Complex.ext <;> simp
    · have h1 : F (ray s, t) = ((s * (2 + s) : ℝ) : ℂ) := by
        simp only [hF]
        rw [hfix _ (ht.imp le_of_eq ge_of_eq), (eqn_ray s).1]
      rw [← hgF, Complex.ofReal_mul] at h1
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs.ne') h1
  obtain ⟨θ₁, hθ₁, hθ₁0, hθ₁1, e₁⟩ := exists_angle (h := fun x => g (|x.1|, x.2)) (by fun_prop)
    (fun x h => by
      rcases eq_or_ne x.1 0 with h1 | h1
      · simp only [h1, abs_zero] at h
        rw [hg0, hn] at h
        have h2 : B x.2 1 1 = 0 := by simpa using congrArg Complex.re h
        have h3 : B x.2 0 1 = 0 := by simpa using congrArg Complex.im h
        exact hBd x.2 (by rw [h2, h3]; ring)
      · refine (eqn_image_ray hfix him (abs_nonneg x.1) x.2).1 (abs_ne_zero.2 h1) ?_
        have h2 := hgF |x.1| x.2
        rw [h, mul_zero] at h2
        exact h2.symm)
    hb.le (fun s _ => by
      rw [hge _ 0 (abs_nonneg s) (Or.inl rfl), Complex.ofReal_re]
      positivity)
    (fun s _ => by
      rw [hge _ 1 (abs_nonneg s) (Or.inr rfl), Complex.ofReal_re]
      positivity)
    (fun t ht => by
      have h1 := (hfar t ht).1
      have h2 := congrArg Complex.re (hgF b t)
      rw [Complex.re_ofReal_mul] at h2
      rw [abs_of_pos hb]
      exact pos_of_mul_pos_right (h2 ▸ h1) hb.le)
    (by rw [hge _ 0 (abs_nonneg _) (Or.inl rfl), Complex.ofReal_im])
    (by rw [hge _ 1 (abs_nonneg _) (Or.inr rfl), Complex.ofReal_im])
  -- the velocity of the image of the line
  have hvel : ∀ t i, HasDerivAt (fun t => coords (φ (ray 0, t)) i) (M t i 3) t := fun t i => by
    have h1 := (hφ.differentiable (by simp) (ray 0, t)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_const t (ray 0)).prodMk (hasDerivAt_id t))
    have h2 := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).comp
      coords.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt t h1
    have e2 : ((0, 1) : EuclideanSpace ℝ (Fin 3) × ℝ) = coords.symm (Pi.single 3 1) :=
      coords.injective (by
        rw [coords.apply_symm_apply]
        ext i
        fin_cases i <;> simp [coords])
    have e3 : M t i 3 = coords (fderiv ℝ φ (ray 0, t) (0, 1)) i := by
      rw [e2]
      exact matrixOf_apply _ i 3
    rw [e3]
    exact h2
  have hθd : ∀ t, HasDerivAt θ (-B t 2 3) t := fun t => by
    have h1 : HasDerivAt (fun t => (⟨-(φ (ray 0, t)).1 0, -(φ (ray 0, t)).1 1⟩ : ℂ))
        ⟨-M t 1 3, -M t 2 3⟩ t :=
      Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t
        ((hvel t 1).neg.prodMk (hvel t 2).neg)
    have h2 := hasDerivAt_angle hθ h1 fun t => by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re, (hx t).1, neg_neg]
      · rw [Complex.exp_ofReal_mul_I_im, (hx t).2, neg_neg]
    convert h2 using 1
    rw [Complex.div_im, Complex.normSq_mk, (hx t).1, (hx t).2, (hBe t 3).2.2]
    simp only [neg_neg]
    rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
    ring
  have hcd : ∀ t, HasDerivAt (fun t => (⟨(φ (ray 0, t)).2, θ t⟩ : ℂ)) ⟨B t 3 3, -B t 2 3⟩ t :=
    fun t => by
      rw [(hBe t 3).1.2]
      exact Complex.equivRealProdCLM.symm.hasFDerivAt.comp_hasDerivAt t ((hvel t 3).prodMk (hθd t))
  have hcc : Continuous fun t => (⟨B t 3 3, -B t 2 3⟩ : ℂ) :=
    Complex.equivRealProdCLM.symm.continuous.comp
      ((hBc.matrix_elem 3 3).prodMk (hBc.matrix_elem 2 3).neg)
  obtain ⟨k, hk, hks, hk0⟩ := exists_slope
    (f := fun x => (⟨(φ (ray 0, x.2 + x.1)).2, θ (x.2 + x.1)⟩ : ℂ))
    (f' := fun x => ⟨B (x.2 + x.1) 3 3, -B (x.2 + x.1) 2 3⟩) (hcc.comp (by fun_prop))
    (fun s t => (hcd (t + s)).comp_const_add t s)
  simp only [add_zero] at hks hk0
  have hτ : ∀ t, (0 < t → 0 < (φ (ray 0, t)).2) ∧ (t ≤ 1 → (φ (ray 0, t)).2 ≤ 1) := fun t => by
    rcases le_or_gt t 0 with h | h
    · rw [hfix _ (Or.inl h)]
      exact ⟨id, id⟩
    rcases le_or_gt 1 t with h' | h'
    · rw [hfix _ (Or.inr h')]
      exact ⟨id, id⟩
    have h1 := height_mem hfix (p := (ray 0, t)) h h'
    exact ⟨fun _ => h1.1, fun _ => h1.2.le⟩
  have hkr : ∀ s t, s * (k (s, t)).re = (φ (ray 0, t + s)).2 - (φ (ray 0, t)).2 := fun s t => by
    have h1 := congrArg Complex.re (hks s t)
    rwa [Complex.re_ofReal_mul] at h1
  obtain ⟨θ₂, hθ₂, hθ₂0, hθ₂1, e₂⟩ := exists_angle hk
    (fun x h => by
      have h1 := hks x.1 x.2
      rcases eq_or_ne x.1 0 with h2 | h2
      · rw [show x = (0, x.2) from Prod.ext h2 rfl, hk0] at h
        have h3 : B x.2 3 3 = 0 := congrArg Complex.re h
        have h4 : -B x.2 2 3 = 0 := congrArg Complex.im h
        exact hBd x.2 (by rw [h3, neg_eq_zero.1 h4]; ring)
      · rw [h, mul_zero, eq_comm, sub_eq_zero] at h1
        have h3 : (φ (ray 0, x.2 + x.1)).2 = (φ (ray 0, x.2)).2 := congrArg Complex.re h1
        have h4 : θ (x.2 + x.1) = θ x.2 := congrArg Complex.im h1
        have h5 : φ (ray 0, x.2 + x.1) = φ (ray 0, x.2) := by
          refine Prod.ext ?_ h3
          ext i
          fin_cases i
          · exact (hx _).1.trans (h4 ▸ (hx _).1.symm)
          · exact (hx _).2.trans (h4 ▸ (hx _).2.symm)
          · exact (hx2 _).trans (hx2 _).symm
        have h6 := congrArg Prod.snd (φ.injective h5)
        exact h2 (by simpa using h6))
    zero_le_two
    (fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h
      · rw [hk0, hB0]
        simp
      · have h1 := hkr s 0
        rw [zero_add, hfix (ray 0, 0) (Or.inl le_rfl), sub_zero] at h1
        exact pos_of_mul_pos_right (h1 ▸ (hτ s).1 h) h.le)
    (fun s hs => by
      rcases hs.1.eq_or_lt with rfl | h
      · rw [hk0, hB1]
        simp
      · have h1 := hkr s 1
        rw [hfix (ray 0, 1) (Or.inr le_rfl), hfix (ray 0, 1 + s) (Or.inr (by simpa using hs.1)),
          add_sub_cancel_left] at h1
        exact pos_of_mul_pos_right (h.trans_eq h1.symm) h.le)
    (fun t ht => by
      have h1 := hkr 2 t
      rw [hfix (ray 0, t + 2) (Or.inr (by show 1 ≤ t + 2; linarith [ht.1]))] at h1
      have h2 := (hτ t).2 ht.2
      have h3 : 0 < 2 * (k (2, t)).re := by
        rw [h1]
        show 0 < t + 2 - _
        linarith [ht.1]
      linarith)
    (by rw [hk0, hB0]; simp) (by rw [hk0, hB1]; simp)
  refine hasTurning_one_of_blocks hBc hBp hB0 hB1 hBz hθ₁ hθ₂ ⟨hθ₁0, hθ₁1⟩ ⟨hθ₂0, hθ₂1⟩
    (fun t => ?_) fun t => ?_
  · have h1 := e₁ t
    simp only [abs_zero] at h1
    rw [hg0, hn] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h3
    simp only at h2 h3
    linear_combination Real.sin (θ₁ t) / 2 * h2 - Real.cos (θ₁ t) / 2 * h3
  · have h1 := e₂ t
    rw [hk0] at h1
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h2
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h3
    simp only at h2 h3
    linear_combination Real.sin (θ₂ t) * h2 - Real.cos (θ₂ t) * h3

end Core

end FullTurn

end Knot
