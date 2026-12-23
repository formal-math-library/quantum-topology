/-
Singular knots as maps of the circle and as periodic curves.
-/
import Canon.Knot.SingularKnot
import Canon.Lemmas.Knot.SingularKnotOfDoublePoints
import Canon.Lemmas.Manifold.DoublePointCurve

/-!
# Singular knots as maps of the circle and as periodic curves

`Knot.IsSingularKnot` and `Knot.HasOnlyDoublePoints` are conditions on a map `f` of the unit
circle, while `Knot.Link` and `Knot.MarkedSingularLink` describe knots by periodic curves.  This
file passes from one description to the other along `t ↦ exp (i t)`.

## Main results

* `Knot.Link.exists_eq_comp_circleExp_iff`: for a smooth map `f` of the circle, the curve
  `t ↦ f (exp (i t))` is a parametrized knot exactly when `f` is injective with nowhere
  vanishing differential.
* `Knot.hasOnlyDoublePoints_iff_periodic`: `Knot.HasOnlyDoublePoints f` in terms of the curve
  `t ↦ f (exp (i t))`.
* `Knot.hasOnlyDoublePoints_iff_exists_singularLink`: a smooth map `f` of the circle has only
  double points exactly when `t ↦ f (exp (i t))` is a singular link with one component.
* `Knot.isSingularKnot_and_hasOnlyDoublePoints_iff`: it is moreover a singular knot exactly
  when that singular link has at least one double point.
* `Knot.HasOnlyDoublePoints.finite_doublePoints`: such a map has finitely many double points.
* `Knot.isSingularKnot_iff_not_exists_link`, `Knot.isSingularKnot_iff_not_isSmoothEmbedding`: the
  singular knots are the smooth maps of the circle that are not parametrized knots, and that
  are not smooth embeddings in the sense of Mathlib.
* `Knot.isSingularKnot_circleDescent_iff`, `Knot.hasOnlyDoublePoints_circleDescent_iff`: the two
  notions for the map of the circle given by a smooth periodic curve.
-/

open scoped Manifold ContDiff

namespace Knot

section Link

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential of a curve in a normed space is not zero exactly when its derivative is
not zero. -/
theorem mfderiv_ne_zero_iff_deriv_ne_zero (γ : ℝ → F) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, F) γ t ≠ 0 ↔ deriv γ t ≠ 0 := by
  rw [← velocity_eq_deriv, not_iff_not, velocity_eq_zero_iff]

/-- **Knots as maps of the circle.**  For a smooth map `f` of the unit circle to a real normed
space, the periodic curve `t ↦ f (exp (i t))` is a parametrized knot exactly when `f` is
injective and its differential vanishes nowhere. -/
theorem Link.exists_eq_comp_circleExp_iff {f : Circle → F}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, F) ∞ f) :
    (∃ K : Link 𝓘(ℝ, F) F 1, ∀ t, K 0 t = f (Circle.exp t)) ↔
      Function.Injective f ∧ ∀ z, mfderiv (𝓡 1) 𝓘(ℝ, F) f z ≠ 0 := by
  have hmd : MDifferentiable (𝓡 1) 𝓘(ℝ, F) f := hf.mdifferentiable (by simp)
  constructor
  · rintro ⟨K, hK⟩
    have hfun : K 0 = f ∘ Circle.exp := funext hK
    refine ⟨fun z w h => ?_, fun z => ?_⟩
    · have h1 : K 0 (Complex.arg z) = K 0 (Complex.arg w) := by
        rw [hK, hK, Circle.exp_arg, Circle.exp_arg]; exact h
      obtain ⟨-, m, hm⟩ := K.injective h1
      rw [← Circle.exp_arg z, ← Circle.exp_arg w]
      exact (Manifold.circleExp_eq_iff_sub _ _).2 ⟨m, hm⟩
    · have h1 := K.mfderiv_ne_zero 0 (Complex.arg z)
      rw [hfun, mfderiv_ne_zero_iff_deriv_ne_zero,
        ← Manifold.mfderiv_circle_ne_zero_iff (hmd _), Circle.exp_arg] at h1
      exact h1
  · rintro ⟨hinj, hd⟩
    refine ⟨⟨fun _ => f ∘ Circle.exp, fun _ => hf.comp contMDiff_circleExp,
      fun _ => Circle.periodic_exp.comp f, fun _ t => ?_, fun i j s t h => ?_⟩, fun t => rfl⟩
    · rw [mfderiv_ne_zero_iff_deriv_ne_zero, ← Manifold.mfderiv_circle_ne_zero_iff (hmd _)]
      exact hd _
    · exact ⟨Subsingleton.elim _ _, (Manifold.circleExp_eq_iff_sub s t).1 (hinj h)⟩

end Link

/-- **Maps of the circle with only double points, as periodic curves.**  A differentiable map
`f` of the circle to `ℝ³` has only double points exactly when the curve `γ t = f (exp (i t))`
has nowhere vanishing derivative and, whenever `γ s = γ t` for parameters that do not differ
by a multiple of `2π`, the derivatives of `γ` at `s` and `t` are linearly independent and every
parameter with the same image differs from `s` or from `t` by a multiple of `2π`. -/
theorem hasOnlyDoublePoints_iff_periodic {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : MDifferentiable (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f) :
    HasOnlyDoublePoints f ↔
      (∀ t, deriv (f ∘ Circle.exp) t ≠ 0) ∧
        ∀ s t : ℝ, (f ∘ Circle.exp) s = (f ∘ Circle.exp) t →
          (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) →
          LinearIndependent ℝ ![deriv (f ∘ Circle.exp) s, deriv (f ∘ Circle.exp) t] ∧
            ∀ r : ℝ, (f ∘ Circle.exp) r = (f ∘ Circle.exp) s →
              (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi) := by
  rw [HasOnlyDoublePoints, Manifold.forall_mfderiv_circle_ne_zero_iff hf,
    Manifold.forall_isDoublePoint_circle_iff hf]

/-- **Maps of the circle with only double points are the singular links with one component.**
A smooth map `f` of the circle to `ℝ³` has only double points exactly when the periodic curve
`t ↦ f (exp (i t))` is the component of a singular link with one component and some number of
double points. -/
theorem hasOnlyDoublePoints_iff_exists_singularLink {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) :
    HasOnlyDoublePoints f ↔
      ∃ (k : ℕ) (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) 1 k),
        ∀ t, K 0 t = f (Circle.exp t) := by
  have hmd : MDifferentiable (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f := hf.mdifferentiable (by simp)
  have hsm : ContDiff ℝ ∞ (f ∘ Circle.exp) :=
    contMDiff_iff_contDiff.1 (hf.comp contMDiff_circleExp)
  have hper : Function.Periodic (f ∘ Circle.exp) (2 * Real.pi) := Circle.periodic_exp.comp f
  rw [hasOnlyDoublePoints_iff_periodic hmd]
  have key := MarkedSingularLink.exists_iff_forall_doublePoint_knot (f ∘ Circle.exp)
  constructor
  · rintro ⟨h1, h2⟩
    exact key.2 ⟨hsm, hper, h1, h2⟩
  · intro h
    obtain ⟨-, -, h1, h2⟩ := key.1 h
    exact ⟨h1, h2⟩

/-- A map of the circle is not injective exactly when two parameters that do not differ by a
multiple of `2π` have the same image. -/
theorem not_injective_iff_exists_circleExp {X : Type*} (f : Circle → X) :
    ¬ Function.Injective f ↔
      ∃ s t : ℝ, (f ∘ Circle.exp) s = (f ∘ Circle.exp) t ∧
        ¬ ∃ m : ℤ, s - t = m * (2 * Real.pi) := by
  rw [Manifold.injective_circle_iff]
  push Not
  rfl

/-- **Singular knots with only double points.**  A smooth map `f` of the circle to `ℝ³` is a
singular knot with only double points exactly when the periodic curve `t ↦ f (exp (i t))` is
the component of a singular link with one component and at least one double point. -/
theorem isSingularKnot_and_hasOnlyDoublePoints_iff {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) :
    IsSingularKnot f ∧ HasOnlyDoublePoints f ↔
      ∃ (k : ℕ)
        (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1
          (k + 1)),
        ∀ t, K 0 t = f (Circle.exp t) := by
  have hmd : MDifferentiable (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f := hf.mdifferentiable (by simp)
  have hsm : ContDiff ℝ ∞ (f ∘ Circle.exp) :=
    contMDiff_iff_contDiff.1 (hf.comp contMDiff_circleExp)
  have hper : Function.Periodic (f ∘ Circle.exp) (2 * Real.pi) := Circle.periodic_exp.comp f
  have key := MarkedSingularLink.exists_succ_iff_forall_doublePoint_knot (f ∘ Circle.exp)
  constructor
  · rintro ⟨⟨-, hsing⟩, hdp⟩
    have hninj : ¬ Function.Injective f := fun hinj => hsing ⟨hinj, hdp.1⟩
    obtain ⟨h1, h2⟩ := (hasOnlyDoublePoints_iff_periodic hmd).1 hdp
    exact key.2 ⟨hsm, hper, h1, (not_injective_iff_exists_circleExp f).1 hninj, h2⟩
  · intro h
    obtain ⟨-, -, h1, h3, h2⟩ := key.1 h
    exact ⟨⟨hf, fun hemb => (not_injective_iff_exists_circleExp f).2 h3 hemb.1⟩,
      (hasOnlyDoublePoints_iff_periodic hmd).2 ⟨h1, h2⟩⟩

/-- A smooth map of the circle to `ℝ³` with only double points has finitely many double
points. -/
theorem HasOnlyDoublePoints.finite_doublePoints {f : Circle → EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f) (h : HasOnlyDoublePoints f) :
    {p | Manifold.IsDoublePoint (𝓡 1) f p}.Finite := by
  have hmd : MDifferentiable (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f := hf.mdifferentiable (by simp)
  have hsm : ContDiff ℝ ∞ (f ∘ Circle.exp) :=
    contMDiff_iff_contDiff.1 (hf.comp contMDiff_circleExp)
  have hper : Function.Periodic (f ∘ Circle.exp) (2 * Real.pi) := Circle.periodic_exp.comp f
  obtain ⟨h1, h2⟩ := (hasOnlyDoublePoints_iff_periodic hmd).1 h
  have hfin := Diagram.finite_doublePoints (ι := Fin 1) (f := fun _ => f ∘ Circle.exp)
    Real.two_pi_pos (fun _ => hsm.of_le (by simp)) (fun _ => hper) (fun _ => h1)
    (fun _ _ s t hst hne => (h2 s t hst fun hm => hne ⟨Subsingleton.elim _ _, hm⟩).1)
  refine hfin.subset ?_
  rintro p hp
  obtain ⟨s, t, hst, hpre, -⟩ := (Manifold.isDoublePoint_circle_iff hmd p).1 hp
  have hs : f (Circle.exp s) = p := by
    have : Circle.exp s ∈ f ⁻¹' {p} := by rw [hpre]; exact Or.inl rfl
    exact this
  have ht : f (Circle.exp t) = p := by
    have : Circle.exp t ∈ f ⁻¹' {p} := by rw [hpre]; exact Or.inr rfl
    exact this
  exact ⟨0, 0, s, t, hs, ht, fun hm => hst ((Manifold.circleExp_eq_iff_sub s t).2 hm.2)⟩

/-! ### Singular knots, parametrized knots and smooth embeddings -/

/-- **Singular knots are the smooth closed curves that are not knots.**  A map `f` of the
circle to `ℝ³` is a singular knot exactly when it is smooth and the periodic curve
`t ↦ f (exp (i t))` is not a parametrized knot. -/
theorem isSingularKnot_iff_not_exists_link (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    IsSingularKnot f ↔ ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ¬ ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
        ∀ t, K 0 t = f (Circle.exp t) := by
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun hK => h ((Link.exists_eq_comp_circleExp_iff hf).1 hK)⟩
  · rintro ⟨hf, h⟩
    exact ⟨hf, fun hemb => h ((Link.exists_eq_comp_circleExp_iff hf).2 hemb)⟩

/-- **Singular knots are the smooth maps of the circle that are not smooth embeddings.**  A map
`f` of the circle to `ℝ³` is a singular knot exactly when it is smooth and is not a smooth
embedding in the sense of Mathlib. -/
theorem isSingularKnot_iff_not_isSmoothEmbedding (f : Circle → EuclideanSpace ℝ (Fin 3)) :
    IsSingularKnot f ↔ ContMDiff (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f ∧
      ¬ Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ f := by
  have hman : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun hemb => h ⟨hemb.isEmbedding.injective, fun z h0 => ?_⟩⟩
    have hinj := hemb.isImmersion.injective_mfderiv (by simp) z
    have h1 : mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f z (Manifold.circleExpVelocity 0) =
        mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f z 0 := by
      rw [h0]; rfl
    exact Manifold.circleExpVelocity_ne_zero 0 (hinj h1)
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun hemb => h ?_⟩
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hf hemb.1 fun z => ?_
    have hA : (mfderiv (𝓡 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) f z :
        EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 3)) ≠ 0 := hemb.2 z
    exact Manifold.injective_of_ne_zero_of_finrank_eq_one (V := EuclideanSpace ℝ (Fin 1))
      (W := EuclideanSpace ℝ (Fin 3)) (by simp) hA

/-! ### Maps of the circle given by periodic curves -/

/-- The map of the circle given by a smooth periodic curve `γ` in `ℝ³` is a singular knot
exactly when `γ` is not both injective modulo `2π` and with nowhere vanishing derivative. -/
theorem isSingularKnot_circleDescent_iff {γ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    IsSingularKnot (Manifold.circleDescent γ) ↔
      ¬ ((∀ s t : ℝ, γ s = γ t → ∃ m : ℤ, s - t = m * (2 * Real.pi)) ∧ ∀ t, deriv γ t ≠ 0) := by
  rw [IsSingularKnot, Manifold.injective_circleDescent_iff hper,
    Manifold.forall_mfderiv_circleDescent_ne_zero_iff hγ hper]
  exact and_iff_right (Manifold.contMDiff_circleDescent_of_contDiff hγ hper)

/-- The map of the circle given by a smooth periodic curve `γ` in `ℝ³` has only double points
exactly when the derivative of `γ` vanishes nowhere and, whenever `γ s = γ t` for parameters
that do not differ by a multiple of `2π`, the derivatives of `γ` at `s` and `t` are linearly
independent and every parameter with the same image differs from `s` or from `t` by a multiple
of `2π`. -/
theorem hasOnlyDoublePoints_circleDescent_iff {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) :
    HasOnlyDoublePoints (Manifold.circleDescent γ) ↔
      (∀ t, deriv γ t ≠ 0) ∧
        ∀ s t : ℝ, γ s = γ t → (¬ ∃ m : ℤ, s - t = m * (2 * Real.pi)) →
          LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
            ∀ r : ℝ, γ r = γ s →
              (∃ m : ℤ, r - s = m * (2 * Real.pi)) ∨ ∃ m : ℤ, r - t = m * (2 * Real.pi) := by
  rw [hasOnlyDoublePoints_iff_periodic (Manifold.mdifferentiable_circleDescent hγ hper),
    Manifold.circleDescent_comp_circleExp hper]

/-- The map of the circle given by a singular link with one component in `ℝ³` has only double
points. -/
theorem MarkedSingularLink.hasOnlyDoublePoints_circleDescent {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    HasOnlyDoublePoints (Manifold.circleDescent (K 0)) := by
  have hsm := Manifold.contMDiff_circleDescent_of_contDiff (K.contDiff 0) (K.periodic 0)
  exact (hasOnlyDoublePoints_iff_exists_singularLink hsm).2
    ⟨k, K, fun t => (Manifold.circleDescent_exp (K.periodic 0) t).symm⟩

/-- The map of the circle given by a singular link with one component and at least one double
point in `ℝ³` is a singular knot. -/
theorem MarkedSingularLink.isSingularKnot_circleDescent {k : ℕ}
    (K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 (k + 1)) :
    IsSingularKnot (Manifold.circleDescent (K 0)) := by
  have hsm := Manifold.contMDiff_circleDescent_of_contDiff (K.contDiff 0) (K.periodic 0)
  exact ((isSingularKnot_and_hasOnlyDoublePoints_iff hsm).2
    ⟨k, K, fun t => (Manifold.circleDescent_exp (K.periodic 0) t).symm⟩).1

end Knot
