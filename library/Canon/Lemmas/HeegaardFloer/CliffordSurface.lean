/-
The Clifford torus of the three-sphere as the image of the torus of two angles, and the crossing
of the standard diagram of genus one on it.
-/
import Canon.Lemmas.HeegaardFloer.AngleTorus
import Canon.Lemmas.Manifold3.CrossingSign
import Canon.Lemmas.Manifold3.HeegaardCode

/-!
# The torus of two angles on the Clifford torus

The point of the Clifford torus of the unit sphere of `ℝ⁴` with the two angles `u`, `v` is
`(u, v) / √2`. A continuous bijection of the torus of two angles onto the product of two circles
followed by this parametrisation is an embedding onto the Heegaard surface of the splitting of
the sphere into the two solid tori `x₀² + x₁² ≤ x₂² + x₃²` and `x₂² + x₃² ≤ x₀² + x₁²`.

## Main results

* `HeegaardFloer.isEmbedding_and_range_of_coe_eq`:
  such a map is an embedding onto the Clifford torus.
* `HeegaardFloer.eq_of_isHeegaardCrossing_clifford`: the two circles of the standard diagram of
  genus one cross only at the angle `π` of both, and only with sign `1`, for the standard
  orientation of the sphere.
-/

open scoped Manifold ContDiff Real
open Set Metric

namespace HeegaardFloer

/-- The parametrisation of the Clifford torus by two angles is continuous. -/
theorem continuous_cliffordLower :
    Continuous fun p : Circle × Circle => Manifold3.cliffordLower p.2 p.1 := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hre : ∀ f : Circle × Circle → Circle, Continuous f →
      Continuous fun p => ((f p : ℂ)).re / √2 := fun f hf =>
    (Complex.continuous_re.comp (continuous_subtype_val.comp hf)).div_const _
  have him : ∀ f : Circle × Circle → Circle, Continuous f →
      Continuous fun p => ((f p : ℂ)).im / √2 := fun f hf =>
    (Complex.continuous_im.comp (continuous_subtype_val.comp hf)).div_const _
  fin_cases i
  · exact hre _ continuous_fst
  · exact him _ continuous_fst
  · exact hre _ continuous_snd
  · exact him _ continuous_snd

/-- The parametrisation of the Clifford torus by two angles is injective. -/
theorem cliffordLower_injective :
    Function.Injective fun p : Circle × Circle => Manifold3.cliffordLower p.2 p.1 := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ h
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  have h' := congrArg (Subtype.val) h
  simp only [Manifold3.coe_cliffordLower] at h'
  have e0 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 0) h'
  have e1 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 1) h'
  have e2 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 2) h'
  have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 4) => w 3) h'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three] at e0 e1 e2 e3
  exact Prod.ext
    (Circle.ext (Complex.ext ((div_left_inj' h2).1 e0) ((div_left_inj' h2).1 e1)))
    (Circle.ext (Complex.ext ((div_left_inj' h2).1 e2) ((div_left_inj' h2).1 e3)))

/-- The parametrisation by two angles covers the Clifford torus: the common boundary of the two
solid tori of the three-sphere. -/
theorem range_cliffordLower :
    range (fun p : Circle × Circle => Manifold3.cliffordLower p.2 p.1) =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h0 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  ext x
  constructor
  · rintro ⟨⟨u, v⟩, rfl⟩
    have hu := Circle.normSq_coe u
    have hv := Circle.normSq_coe v
    rw [Complex.normSq_apply] at hu hv
    have key : (Manifold3.cliffordLower v u : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (Manifold3.cliffordLower v u : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
        (Manifold3.cliffordLower v u : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (Manifold3.cliffordLower v u : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 := by
      rw [Manifold3.coe_cliffordLower]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, h2]
      linarith
    exact ⟨key.le, key.ge⟩
  · rintro ⟨h1, h1'⟩
    have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_four] at hx
    simp only [Real.norm_eq_abs, sq_abs] at hx
    have he : (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 =
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 :=
      le_antisymm h1 h1'
    have hu : ‖(⟨√2 * (x : EuclideanSpace ℝ (Fin 4)) 0,
        √2 * (x : EuclideanSpace ℝ (Fin 4)) 1⟩ : ℂ)‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    have hv : ‖(⟨√2 * (x : EuclideanSpace ℝ (Fin 4)) 2,
        √2 * (x : EuclideanSpace ℝ (Fin 4)) 3⟩ : ℂ)‖ = 1 := by
      refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
      rw [Complex.sq_norm, Complex.normSq_mk]
      nlinarith
    refine ⟨(⟨_, mem_sphere_zero_iff_norm.2 hu⟩, ⟨_, mem_sphere_zero_iff_norm.2 hv⟩), ?_⟩
    refine Subtype.ext ?_
    rw [Manifold3.coe_cliffordLower]
    ext i
    fin_cases i <;> simp [h0]

/-- A map of the torus of two angles into the three-sphere which is a continuous bijection onto
the product of two circles followed by the parametrisation of the Clifford torus is an embedding
onto the Clifford torus, the Heegaard surface of the splitting into two solid tori. -/
theorem isEmbedding_and_range_of_eq_cliffordLower {F : AngleTorus → Circle × Circle}
    (hF : Continuous F) (hFb : Function.Bijective F)
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ p, ι p = Manifold3.cliffordLower (F p).2 (F p).1) :
    Topology.IsEmbedding ι ∧ range ι =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} := by
  have he : ι = (fun p : Circle × Circle => Manifold3.cliffordLower p.2 p.1) ∘ F :=
    funext hι
  refine ⟨?_, ?_⟩
  · rw [he]
    exact ((continuous_cliffordLower.comp hF).isClosedEmbedding
      (cliffordLower_injective.comp hFb.injective)).isEmbedding
  · rw [he, hFb.surjective.range_comp, range_cliffordLower]

/-- The map `(u, v) ↦ (u, v) / √2` of the torus of two angles into the three-sphere is an
embedding onto the Clifford torus. -/
theorem isEmbedding_and_range_of_coe_eq
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) :
    Topology.IsEmbedding ι ∧ range ι =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} :=
  isEmbedding_and_range_of_eq_cliffordLower (F := fun p => (p.1, p.2))
    (AngleTorus.continuous_fst.prodMk AngleTorus.continuous_snd)
    ⟨fun _ _ h => h, fun q => ⟨q, rfl⟩⟩
    fun p => Subtype.ext ((hι p.1 p.2).trans (Manifold3.coe_cliffordLower _ _).symm)

/-- The map `(u, v) ↦ (v, u⁻¹) / √2` of the torus of two angles into the three-sphere, a
quarter turn of the torus followed by the standard map, is an embedding onto the Clifford
torus. -/
theorem isEmbedding_and_range_of_coe_eq_turn
    {ι : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hι : ∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
      !₂[(v : ℂ).re / √2, (v : ℂ).im / √2, (u : ℂ).re / √2, -(u : ℂ).im / √2]) :
    Topology.IsEmbedding ι ∧ range ι =
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2} ∩
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2} :=
  isEmbedding_and_range_of_eq_cliffordLower (F := fun p => (p.2, p.1⁻¹))
    (AngleTorus.continuous_snd.prodMk AngleTorus.continuous_fst.inv)
    ⟨fun p q h => Prod.ext (inv_injective (congrArg Prod.snd h)) (congrArg Prod.fst h),
      fun q => ⟨AngleTorus.mk q.2⁻¹ q.1, Prod.ext rfl (inv_inv q.2)⟩⟩
    fun p => Subtype.ext ((hι p.1 p.2).trans (by
      rw [Manifold3.coe_cliffordLower, Circle.coe_inv_eq_conj, Complex.conj_re,
        Complex.conj_im]))

/-! ### The crossing of the standard diagram of genus one -/

/-- The two circles of the standard diagram of genus one of the three-sphere cross at the angle
`π` of both with sign `1`, for the standard orientation of the sphere. -/
theorem isHeegaardCrossing_clifford_exp_pi
    {α β : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ u, (α u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ u, (β u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) :
    Manifold3.IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β (Circle.exp π) (Circle.exp π) 1 :=
  Manifold3.isHeegaardCrossing_clifford_of_im_eq_zero (Circle.exp π) (Circle.exp π)
    Manifold3.circle_exp_pi_im Manifold3.circle_exp_pi_im
    (fun u => by rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div])
    (fun u => by rw [hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div])

/-- The two circles of the standard diagram of genus one of the three-sphere meet only at the
angle `π` of both. -/
theorem eq_exp_pi_of_clifford_eq {α β : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ u, (α u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ u, (β u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) {s t : Circle} (h : α s = β t) :
    s = Circle.exp π ∧ t = Circle.exp π :=
  (Manifold3.clifford_sphere_lower_eq_upper_iff (Circle.exp π) (Circle.exp π)
    (fun u => by rw [hα, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div])
    (fun u => by rw [hβ, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im, zero_div])
    s t).1 h

/-- The two circles of the standard diagram of genus one of the three-sphere cross only at the
angle `π` of both, and only with sign `1`, for the standard orientation of the sphere. -/
theorem eq_of_isHeegaardCrossing_clifford
    {α β : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hα : ∀ u, (α u : EuclideanSpace ℝ (Fin 4)) =
      !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0])
    (hβ : ∀ u, (β u : EuclideanSpace ℝ (Fin 4)) =
      !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2]) {s t : Circle} {ε : ℤˣ}
    (h : Manifold3.IsHeegaardCrossing (Manifold.sphereOrientation 3)
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2}
      {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
        (x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2 ≤
          (x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2}
      α β s t ε) :
    s = Circle.exp π ∧ t = Circle.exp π ∧ ε = 1 := by
  obtain ⟨rfl, rfl⟩ := eq_exp_pi_of_clifford_eq hα hβ h.eq
  exact ⟨rfl, rfl, h.sign_eq (isHeegaardCrossing_clifford_exp_pi hα hβ)⟩

/-- The standard embedding of the torus of two angles into the three-sphere, the two circles of
the standard diagram of genus one, and the embedding after a quarter turn of the torus exist
with the coordinates used in the tests. -/
theorem exists_clifford_data :
    ∃ (ι ι' : AngleTorus → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (α β : Fin 1 → Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
      (∀ u v : Circle, (ι (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2]) ∧
      (∀ u v : Circle, (ι' (AngleTorus.mk u v) : EuclideanSpace ℝ (Fin 4)) =
        !₂[(v : ℂ).re / √2, (v : ℂ).im / √2, (u : ℂ).re / √2, -(u : ℂ).im / √2]) ∧
      (∀ i u, (α i u : EuclideanSpace ℝ (Fin 4)) =
        !₂[(u : ℂ).re / √2, (u : ℂ).im / √2, -1 / √2, 0]) ∧
      ∀ j u, (β j u : EuclideanSpace ℝ (Fin 4)) =
        !₂[-1 / √2, 0, (u : ℂ).re / √2, (u : ℂ).im / √2] :=
  ⟨fun p => Manifold3.cliffordLower p.2 p.1, fun p => Manifold3.cliffordLower p.1⁻¹ p.2,
    fun _ => Manifold3.cliffordLower (Circle.exp π),
    fun _ => Manifold3.cliffordUpper (Circle.exp π),
    fun u v => Manifold3.coe_cliffordLower v u,
    fun u v => by
      change ((Manifold3.cliffordLower u⁻¹ v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
        EuclideanSpace ℝ (Fin 4)) = _
      rw [Manifold3.coe_cliffordLower, Circle.coe_inv_eq_conj, Complex.conj_re, Complex.conj_im],
    fun _ u => by
      rw [Manifold3.coe_cliffordLower, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im,
        zero_div],
    fun _ u => by
      rw [Manifold3.coe_cliffordUpper, Manifold3.circle_exp_pi_re, Manifold3.circle_exp_pi_im,
        zero_div]⟩

end HeegaardFloer
