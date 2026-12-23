/-
Slope curves on the boundary tori of a tubular neighbourhood of a link, and parametrisations of the
boundary tori adapted to a slope.
-/
import Canon.Lemmas.Knot.TubeTopology

/-!
# Slopes on the boundary tori of a tube

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a 3-manifold `M`, and let `p`, `q`
be integers. The slope curve `u ↦ T i (q * arg u, u ^ p)` on the `i`-th boundary torus runs `p`
times along the meridian and `q` times along the parallel of the tube.

* `Knot.Tube.slope_exp`: at `e^{iθ}` the slope curve is `T i (q θ, e^{i p θ})`, for every real
  `θ`; `Knot.Tube.continuous_slope`: it is continuous.
* `Knot.Tube.injective_slope_iff`: it is a simple closed curve exactly if `p` and `q` are
  coprime.
* `Knot.Tube.slope_neg`: the exponents `-p`, `-q` give the same curve run backwards.
* `Knot.Tube.slopeTorus`: for `p s - q r = 1`, a parametrisation of the boundary torus by
  `S¹ × S¹` whose first circle is the slope curve; it is continuous, injective and onto the
  boundary torus (`exists_isClosedEmbedding_torus`).
-/

open scoped Manifold
open Set Metric

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The slope curve `u ↦ T i (q * arg u, u ^ p)` at `e^{iθ}` is the point
`T i (q θ, e^{i p θ})`, whatever the real number `θ`: the choice of the angle does not matter. -/
theorem slope_exp (T : Tube L) (i : Fin n) (p q : ℤ) (θ : ℝ) :
    T i (q * Complex.arg (Circle.exp θ : ℂ), ((Circle.exp θ ^ p : Circle) : ℂ)) =
      T i (q * θ, Complex.exp ((p * θ : ℝ) * Complex.I)) := by
  rw [T.apply_int_mul_arg_exp, ← Circle.exp_intCast_mul, Circle.coe_exp]

/-- The slope curve `u ↦ T i (q * arg u, u ^ p)` is continuous. -/
theorem continuous_slope (T : Tube L) (i : Fin n) (p q : ℤ) :
    Continuous fun u : Circle => T i (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)) := by
  have h := T.continuous_apply_int_mul_arg i q
  have h' : Continuous fun u : Circle => (u, ((u ^ p : Circle) : ℂ)) :=
    continuous_id.prodMk (continuous_subtype_val.comp (continuous_zpow p))
  exact h.comp h'

/-- Reversing the direction of the slope curve amounts to changing the signs of both
exponents. -/
theorem slope_neg (T : Tube L) (i : Fin n) (p q : ℤ) (u : Circle) :
    T i ((-q : ℤ) * Complex.arg (u : ℂ), ((u ^ (-p) : Circle) : ℂ)) =
      T i (q * Complex.arg (u⁻¹ : Circle), ((u⁻¹ ^ p : Circle) : ℂ)) := by
  obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
  rw [← Circle.exp_neg, slope_exp, slope_exp]
  push_cast
  ring_nf

/-- The slope curve `u ↦ T i (q * arg u, u ^ p)` is a simple closed curve exactly if `p` and `q`
are coprime: for `p = q = 0` it is constant, and otherwise it runs `gcd p q` times through the
same closed curve. -/
theorem injective_slope_iff (T : Tube L) (i : Fin n) (p q : ℤ) :
    Function.Injective (fun u : Circle =>
      T i (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ))) ↔ IsCoprime p q := by
  constructor
  · intro h
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hd
    rcases Nat.eq_zero_or_pos (Int.gcd p q) with h0 | hpos
    · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.1 h0
      have h1 : T i (((0 : ℤ) : ℝ) * Complex.arg (Circle.exp Real.pi : ℂ),
          ((Circle.exp Real.pi ^ (0 : ℤ) : Circle) : ℂ)) =
          T i (((0 : ℤ) : ℝ) * Complex.arg ((1 : Circle) : ℂ),
            (((1 : Circle) ^ (0 : ℤ) : Circle) : ℂ)) := by
        simp
      exact Circle.exp_pi_ne_one (h h1)
    · set d := Int.gcd p q with hd'
      have hd2 : 2 ≤ d := by omega
      obtain ⟨p', hp'⟩ := Int.gcd_dvd_left p q
      obtain ⟨q', hq'⟩ := Int.gcd_dvd_right p q
      rw [← hd'] at hp' hq'
      have hdpos : (0 : ℝ) < d := by exact_mod_cast hpos
      have h1 : T i (q * Complex.arg (Circle.exp (2 * Real.pi / d) : ℂ),
          ((Circle.exp (2 * Real.pi / d) ^ p : Circle) : ℂ)) =
          T i (q * Complex.arg ((1 : Circle) : ℂ), (((1 : Circle) ^ p : Circle) : ℂ)) := by
        rw [slope_exp]
        have e1 : (q : ℝ) * (2 * Real.pi / d) = 0 + (q' : ℤ) * (2 * Real.pi) := by
          rw [hq']; push_cast; field_simp; ring
        have e2 : Complex.exp (((p : ℝ) * (2 * Real.pi / d) : ℝ) * Complex.I) = 1 := by
          rw [Complex.exp_eq_one_iff]
          refine ⟨p', ?_⟩
          have : (p : ℝ) * (2 * Real.pi / d) = p' * (2 * Real.pi) := by
            rw [hp']; push_cast; field_simp
          rw [this]; push_cast; ring
        rw [e1, e2, T.apply_add_int_mul]
        simp
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (h h1)
      have hm' : (1 : ℝ) = m * d := by
        have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
        field_simp at hm
        linarith
      have hm'' : (1 : ℤ) = m * d := by exact_mod_cast hm'
      have : (d : ℤ) ∣ 1 := ⟨m, by rw [hm'']; ring⟩
      have := Int.le_of_dvd one_pos this
      omega
  · rintro ⟨a, b, hab⟩ u v huv
    obtain ⟨θ, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
    obtain ⟨θ', rfl⟩ : ∃ θ, Circle.exp θ = v := ⟨_, Circle.exp_arg v⟩
    simp only [slope_exp] at huv
    obtain ⟨-, h2, k, hk⟩ := T.injective huv
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
    have hm' : (p : ℝ) * θ = p * θ' + m * (2 * Real.pi) := by
      have h3 : (((p : ℝ) * θ : ℝ) : ℂ) * Complex.I =
          (((p : ℝ) * θ' + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
        rw [hm]; push_cast; ring
      exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
    refine Circle.exp_eq_exp.2 ⟨a * m + b * k, ?_⟩
    have hab' : (a : ℝ) * p + b * q = 1 := by exact_mod_cast hab
    have : θ - θ' = (a * p + b * q) * (θ - θ') := by rw [hab', one_mul]
    push_cast
    linear_combination this + (a : ℝ) * hm' + (b : ℝ) * hk

/-- A parametrisation of the `i`-th boundary torus of a tube by `S¹ × S¹`, adapted to the slope
`p/q`: the point `(e^{ia}, e^{ib})` goes to `T i (q a + s b, e^{i (p a + r b)})`. For
`p s - q r = 1` it is a bijection onto the boundary torus, and its first circle `S¹ × {1}` is the
slope curve `u ↦ T i (q * arg u, u ^ p)`. -/
noncomputable def slopeTorus (T : Tube L) (i : Fin n) (p q r s : ℤ) (x : Circle × Circle) : M :=
  T i (q * Complex.arg (x.1 : ℂ) + s * Complex.arg (x.2 : ℂ), ((x.1 ^ p * x.2 ^ r : Circle) : ℂ))

/-- The torus parametrisation at `(e^{ia}, e^{ib})`, for arbitrary real `a`, `b`. -/
theorem slopeTorus_exp (T : Tube L) (i : Fin n) (p q r s : ℤ) (a b : ℝ) :
    T.slopeTorus i p q r s (Circle.exp a, Circle.exp b) =
      T i (q * a + s * b, Complex.exp ((p * a + r * b : ℝ) * Complex.I)) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp a))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp b))
  have h1 : (q : ℝ) * Complex.arg (Circle.exp a : ℂ) + s * Complex.arg (Circle.exp b : ℂ) =
      q * a + s * b + ((q * k + s * m : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [hk, hm]; push_cast; ring
  have h2 : (((Circle.exp a) ^ p * (Circle.exp b) ^ r : Circle) : ℂ) =
      Complex.exp ((p * a + r * b : ℝ) * Complex.I) := by
    rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add, Circle.coe_exp]
  unfold slopeTorus
  rw [h1, h2, T.apply_add_int_mul]

/-- The first circle of the torus parametrisation is the slope curve. -/
theorem slopeTorus_one_right (T : Tube L) (i : Fin n) (p q r s : ℤ) (u : Circle) :
    T.slopeTorus i p q r s (u, 1) = T i (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)) := by
  simp [slopeTorus]

/-- The torus parametrisation takes its values on the boundary torus. -/
theorem slopeTorus_mem_boundaryTorus (T : Tube L) (i : Fin n) (p q r s : ℤ)
    (x : Circle × Circle) : T.slopeTorus i p q r s x ∈ T.boundaryTorus i :=
  T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe _⟩

/-- The torus parametrisation is continuous. -/
theorem continuous_slopeTorus (T : Tube L) (i : Fin n) (p q r s : ℤ) :
    Continuous (T.slopeTorus i p q r s) := by
  have hq : Topology.IsQuotientMap (Prod.map Circle.exp Circle.exp) :=
    (isLocalHomeomorph_circleExp.isOpenMap.prodMap
      isLocalHomeomorph_circleExp.isOpenMap).isQuotientMap
      (Circle.exp.continuous.prodMap Circle.exp.continuous)
      (Function.Surjective.prodMap (fun z => ⟨_, Circle.exp_arg z⟩)
        (fun z => ⟨_, Circle.exp_arg z⟩))
  rw [hq.continuous_iff]
  have h : T.slopeTorus i p q r s ∘ Prod.map Circle.exp Circle.exp = fun x : ℝ × ℝ =>
      T i (q * x.1 + s * x.2, Complex.exp ((p * x.1 + r * x.2 : ℝ) * Complex.I)) := by
    funext x
    exact T.slopeTorus_exp i p q r s x.1 x.2
  rw [h]
  exact (T.continuous i).comp (by fun_prop)

/-- For `p s - q r = 1` the torus parametrisation is injective. -/
theorem injective_slopeTorus (T : Tube L) (i : Fin n) {p q r s : ℤ} (h : p * s - q * r = 1) :
    Function.Injective (T.slopeTorus i p q r s) := by
  rintro ⟨u, v⟩ ⟨u', v'⟩ huv
  obtain ⟨a, rfl⟩ : ∃ θ, Circle.exp θ = u := ⟨_, Circle.exp_arg u⟩
  obtain ⟨b, rfl⟩ : ∃ θ, Circle.exp θ = v := ⟨_, Circle.exp_arg v⟩
  obtain ⟨a', rfl⟩ : ∃ θ, Circle.exp θ = u' := ⟨_, Circle.exp_arg u'⟩
  obtain ⟨b', rfl⟩ : ∃ θ, Circle.exp θ = v' := ⟨_, Circle.exp_arg v'⟩
  rw [slopeTorus_exp, slopeTorus_exp] at huv
  obtain ⟨-, h2, k, hk⟩ := T.injective huv
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have hm' : (p : ℝ) * a + r * b = p * a' + r * b' + m * (2 * Real.pi) := by
    have h3 : (((p : ℝ) * a + r * b : ℝ) : ℂ) * Complex.I =
        (((p : ℝ) * a' + r * b' + m * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hm]; push_cast; ring
    exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero h3
  have h' : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨s * m - r * k, ?_⟩)
    (Circle.exp_eq_exp.2 ⟨p * k - q * m, ?_⟩)
  · have : a - a' = (p * s - q * r) * (a - a') := by rw [h', one_mul]
    push_cast
    linear_combination this + (s : ℝ) * hm' - (r : ℝ) * hk
  · have : b - b' = (p * s - q * r) * (b - b') := by rw [h', one_mul]
    push_cast
    linear_combination this + (p : ℝ) * hk - (q : ℝ) * hm'

/-- For `p s - q r = 1` the torus parametrisation is onto the boundary torus. -/
theorem range_slopeTorus (T : Tube L) (i : Fin n) {p q r s : ℤ} (h : p * s - q * r = 1) :
    range (T.slopeTorus i p q r s) = T.boundaryTorus i := by
  refine Subset.antisymm (range_subset_iff.2 (T.slopeTorus_mem_boundaryTorus i p q r s)) ?_
  rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
  have hw' : ‖w‖ = 1 := by simpa using hw
  obtain ⟨θ, rfl⟩ : ∃ θ : ℝ, Complex.exp (θ * Complex.I) = w :=
    ⟨Complex.arg w, by
      have := Complex.norm_mul_exp_arg_mul_I w
      rw [hw'] at this
      simpa using this⟩
  have h' : (p : ℝ) * s - q * r = 1 := by exact_mod_cast h
  refine ⟨(Circle.exp (s * θ - r * t), Circle.exp (p * t - q * θ)), ?_⟩
  rw [slopeTorus_exp]
  have e1 : (q : ℝ) * (s * θ - r * t) + s * (p * t - q * θ) = t := by
    linear_combination t * h'
  have e2 : (p : ℝ) * (s * θ - r * t) + r * (p * t - q * θ) = θ := by
    linear_combination θ * h'
  rw [e1, e2]

/-- In a Hausdorff manifold, for coprime `p` and `q`, the `i`-th boundary torus of a tube has a
parametrisation by `S¹ × S¹`, a closed embedding into the exterior, whose first circle
`S¹ × {1}` is the slope curve `u ↦ T i (q * arg u, u ^ p)`. -/
theorem exists_isClosedEmbedding_torus [T2Space M] (T : Tube L) (i : Fin n) {p q : ℤ}
    (h : IsCoprime p q) :
    ∃ φ : Circle × Circle → T.exterior, Topology.IsClosedEmbedding φ ∧
      range φ = Subtype.val ⁻¹' T.boundaryTorus i ∧
      ∀ u : Circle, (φ (u, 1) : M) = T i (q * Complex.arg (u : ℂ), ((u ^ p : Circle) : ℂ)) := by
  obtain ⟨a, b, hab⟩ := h
  have hdet : p * a - q * (-b) = 1 := by linear_combination hab
  have hmem : ∀ x, T.slopeTorus i p q (-b) a x ∈ T.exterior := fun x =>
    T.boundaryTorus_subset_exterior i (T.slopeTorus_mem_boundaryTorus i p q (-b) a x)
  refine ⟨fun x => ⟨T.slopeTorus i p q (-b) a x, hmem x⟩, ?_, ?_, fun u => ?_⟩
  · exact ((T.continuous_slopeTorus i p q (-b) a).subtype_mk hmem).isClosedEmbedding
      fun x y hxy => T.injective_slopeTorus i hdet (congrArg Subtype.val hxy)
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact T.slopeTorus_mem_boundaryTorus i p q (-b) a x
    · intro hy
      rw [mem_preimage, ← T.range_slopeTorus i hdet] at hy
      obtain ⟨x, hx⟩ := hy
      exact ⟨x, Subtype.ext hx⟩
  · exact T.slopeTorus_one_right i p q (-b) a u

end Knot.Tube
