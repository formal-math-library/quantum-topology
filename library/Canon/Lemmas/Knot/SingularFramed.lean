/-
Singular framed knots: constructors, framed knots as singular framed knots without
singularities, and first properties.
-/
import Canon.Knot.SingularFramedKnot
import Canon.Lemmas.Knot.SingularFramedCurves
import Canon.Lemmas.Knot.SingularKnotCircle
import Canon.Lemmas.Knot.Framed

/-!
# Singular framed knots

## Main definitions

* `Knot.SingularFramedKnot.ofTransversal`: a singular framed knot from a curve with transversal
  coincidences and a field; the finiteness of the double points is automatic.
* `Knot.SingularFramedKnot.ofVertical`: a plane curve with a vertical field.
* `Knot.SingularFramedKnot.ofFramedLink`: a framed knot with a perpendicular field as a singular
  framed knot.

## Main statements

* `Knot.SingularFramedKnot.exists_framedLink_iff`: a singular framed knot is a framed knot
  exactly when its curve has no double point and its field has no zero.
* `Knot.SingularFramedKnot.exists_singularLink`, `Knot.SingularFramedKnot.hasOnlyDoublePoints`:
  the curve of a singular framed knot is a singular link with one component, and its map of the
  circle has only double points.
* `Knot.SingularFramedKnot.eventually_framing_ne_zero`: the zeros of the field are isolated.
* `Knot.SingularFramedKnot.inner_deriv_framing_deriv`: at a zero of the field, the derivative of
  the field is perpendicular to the curve.
-/

open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Knot

namespace SingularFramedKnot

/-- A singular framed knot from a smooth closed immersed curve `γ` whose coincidences are
transversal double points and a smooth perpendicular field `v` with finitely many zeros, all of
them simple and none at a double point. -/
def ofTransversal (γ v : ℝ → EuclideanSpace ℝ (Fin 3)) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0)
    (htr : ∀ s t, γ s = γ t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
        ∀ r, γ r = γ s →
          (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ ∃ k : ℤ, r - t = k * (2 * Real.pi))
    (hv : ContDiff ℝ ∞ v) (hvper : Function.Periodic v (2 * Real.pi))
    (hn : ∀ t, ⟪v t, deriv γ t⟫_ℝ = 0)
    (hz : {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ v t = 0}.Finite)
    (hs : ∀ t, v t = 0 → deriv v t ≠ 0)
    (he : ∀ s t, v s = 0 → γ t = γ s → ∃ k : ℤ, t - s = k * (2 * Real.pi)) :
    SingularFramedKnot where
  toFun := γ
  framing := v
  contDiff_toFun := hγ
  periodic_toFun := hper
  deriv_ne_zero := hd
  transversal := htr
  finite_doublePoints :=
    finite_doublePoints_of_transversal hγ hper hd fun s t h hst => (htr s t h hst).1
  contDiff_framing := hv
  periodic_framing := hvper
  inner_framing_deriv := hn
  finite_zeros := hz
  deriv_framing_ne_zero := hs
  eq_of_framing_eq_zero := he

/-- A singular framed knot from a smooth closed immersed plane curve `γ` whose coincidences are
transversal double points and the vertical field with coefficient `f`, a smooth function of
period `2π` with finitely many zeros in a period, all of them simple and none at a parameter of
a double point. -/
def ofVertical (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0)
    (htr : ∀ s t, γ s = γ t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
        ∀ r, γ r = γ s →
          (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ ∃ k : ℤ, r - t = k * (2 * Real.pi))
    (hpl : ∀ t, γ t 2 = 0) (hf : ContDiff ℝ ∞ f) (hfper : Function.Periodic f (2 * Real.pi))
    (hz : {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ f t = 0}.Finite)
    (hs : ∀ t, f t = 0 → deriv f t ≠ 0)
    (he : ∀ s t, f s = 0 → γ t = γ s → ∃ k : ℤ, t - s = k * (2 * Real.pi)) :
    SingularFramedKnot :=
  ofTransversal γ (verticalField f) hγ hper hd htr (contDiff_verticalField hf)
    (periodic_verticalField hfper)
    (inner_vertical_deriv (hγ.differentiable (by simp)) hpl f)
    (hz.subset fun t ht => ⟨ht.1, (verticalField_eq_zero_iff f t).1 ht.2⟩)
    (fun t ht => by
      rw [deriv_verticalField ((hf.differentiable (by simp)) t)]
      exact smul_ne_zero (hs t ((verticalField_eq_zero_iff f t).1 ht)) single_two_ne_zero)
    (fun s t hs' => he s t ((verticalField_eq_zero_iff f s).1 hs'))

/-- The curve of the singular framed knot `ofVertical γ f` is `γ`. -/
@[simp]
theorem ofVertical_toFun (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0)
    (htr : ∀ s t, γ s = γ t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
        ∀ r, γ r = γ s →
          (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ ∃ k : ℤ, r - t = k * (2 * Real.pi))
    (hpl : ∀ t, γ t 2 = 0) (hf : ContDiff ℝ ∞ f) (hfper : Function.Periodic f (2 * Real.pi))
    (hz : {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ f t = 0}.Finite)
    (hs : ∀ t, f t = 0 → deriv f t ≠ 0)
    (he : ∀ s t, f s = 0 → γ t = γ s → ∃ k : ℤ, t - s = k * (2 * Real.pi)) :
    (ofVertical γ f hγ hper hd htr hpl hf hfper hz hs he).toFun = γ := rfl

/-- The field of the singular framed knot `ofVertical γ f` is the vertical field with the
coefficient `f`. -/
@[simp]
theorem ofVertical_framing (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (f : ℝ → ℝ) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ (2 * Real.pi)) (hd : ∀ t, deriv γ t ≠ 0)
    (htr : ∀ s t, γ s = γ t → (¬ ∃ k : ℤ, s - t = k * (2 * Real.pi)) →
      LinearIndependent ℝ ![deriv γ s, deriv γ t] ∧
        ∀ r, γ r = γ s →
          (∃ k : ℤ, r - s = k * (2 * Real.pi)) ∨ ∃ k : ℤ, r - t = k * (2 * Real.pi))
    (hpl : ∀ t, γ t 2 = 0) (hf : ContDiff ℝ ∞ f) (hfper : Function.Periodic f (2 * Real.pi))
    (hz : {t | t ∈ Set.Ico 0 (2 * Real.pi) ∧ f t = 0}.Finite)
    (hs : ∀ t, f t = 0 → deriv f t ≠ 0)
    (he : ∀ s t, f s = 0 → γ t = γ s → ∃ k : ℤ, t - s = k * (2 * Real.pi)) :
    (ofVertical γ f hγ hper hd htr hpl hf hfper hz hs he).framing = verticalField f := rfl

/-! ### Framed knots -/

/-- A framed knot in `ℝ³` whose field is perpendicular to the knot, as a singular framed knot:
it has no double point and its field has no zero. -/
def ofFramedLink (L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (h : ∀ t, ⟪L.framing 0 t, deriv (L.toFun 0) t⟫_ℝ = 0) : SingularFramedKnot :=
  ofTransversal (L.toFun 0) (L.framing 0) (L.toLink.contDiff 0) (L.toLink.periodic 0)
    (L.toLink.deriv_ne_zero 0)
    (fun _ _ hst hne => absurd (L.toLink.injective hst).2 hne)
    (L.contDiff_framing 0) (L.periodic_framing 0) h
    (Set.finite_empty.subset fun t ht => absurd ht.2 (L.framing_ne_zero 0 t))
    (fun t ht => absurd ht (L.framing_ne_zero 0 t))
    (fun s _ hs => absurd hs (L.framing_ne_zero 0 s))

variable (K : SingularFramedKnot)

/-- The field of a singular framed knot is not a multiple of the velocity of the curve where it
does not vanish. -/
theorem framing_ne_smul_deriv {t : ℝ} (ht : K.framing t ≠ 0) (c : ℝ) :
    K.framing t ≠ c • deriv K.toFun t := by
  intro h
  have h1 : ⟪K.framing t, K.framing t⟫_ℝ = 0 := by
    nth_rewrite 2 [h]
    rw [inner_smul_right, K.inner_framing_deriv t, mul_zero]
  exact ht (inner_self_eq_zero.1 h1)

/-- **Framed knots are the singular framed knots without singularities.**  A singular framed knot
has the curve and the field of a framed knot exactly when its curve has no double point and its
field has no zero. -/
theorem exists_framedLink_iff :
    (∃ L : FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
        L.toFun 0 = K.toFun ∧ L.framing 0 = K.framing) ↔
      (∀ s t, K.toFun s = K.toFun t → ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
        ∀ t, K.framing t ≠ 0 := by
  constructor
  · rintro ⟨L, hL, hv⟩
    refine ⟨fun s t hst => ?_, fun t => ?_⟩
    · rw [← hL] at hst
      exact (L.toLink.injective hst).2
    · rw [← hv]
      exact L.framing_ne_zero 0 t
  · rintro ⟨hinj, hne⟩
    refine ⟨FramedLink.ofContDiff (fun _ => K.toFun) (fun _ => K.framing)
      (fun _ => K.contDiff_toFun) (fun _ => K.periodic_toFun) (fun _ => K.deriv_ne_zero)
      (fun i j s t hst => ⟨Subsingleton.elim i j, hinj s t hst⟩) (fun _ => K.contDiff_framing)
      (fun _ => K.periodic_framing) (fun _ t c => K.framing_ne_smul_deriv (hne t) c), rfl, rfl⟩

/-! ### Singular links and maps of the circle -/

/-- The curve of a singular framed knot is the component of a singular link with one component
and some number of double points. -/
theorem exists_singularLink :
    ∃ (k : ℕ) (S : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) 1 k),
      ∀ t, S 0 t = K.toFun t :=
  (MarkedSingularLink.exists_iff_forall_doublePoint_knot K.toFun).2
    ⟨K.contDiff_toFun, K.periodic_toFun, K.deriv_ne_zero, K.transversal⟩

/-- The map of the circle given by the curve of a singular framed knot has only double points. -/
theorem hasOnlyDoublePoints : HasOnlyDoublePoints (Manifold.circleDescent K.toFun) :=
  (hasOnlyDoublePoints_circleDescent_iff K.contDiff_toFun K.periodic_toFun).2
    ⟨K.deriv_ne_zero, K.transversal⟩

/-- The map of the circle given by the curve of a singular framed knot is a singular knot, that
is, not an embedding, exactly when the curve has a double point. -/
theorem isSingularKnot_iff :
    IsSingularKnot (Manifold.circleDescent K.toFun) ↔
      ∃ s t, K.toFun s = K.toFun t ∧ ¬ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  rw [isSingularKnot_circleDescent_iff K.contDiff_toFun K.periodic_toFun]
  constructor
  · intro h
    by_contra hno
    refine h ⟨fun s t hst => ?_, K.deriv_ne_zero⟩
    by_contra hk
    exact hno ⟨s, t, hst, hk⟩
  · rintro ⟨s, t, hst, hk⟩ h
    exact hk (h.1 s t hst)

/-! ### The zeros of the field -/

/-- **The zeros of the field of a singular framed knot are isolated**: near a zero, the field
does not vanish at any other parameter. -/
theorem eventually_framing_ne_zero {t₀ : ℝ} (h : K.framing t₀ = 0) :
    ∀ᶠ t in 𝓝[≠] t₀, K.framing t ≠ 0 :=
  ((K.contDiff_framing.differentiable (by simp)) t₀).hasDerivAt.eventually_ne
    (K.deriv_framing_ne_zero t₀ h)

/-- At a zero of the field of a singular framed knot, the derivative of the field is
perpendicular to the curve: the zero is a simple zero of a field of normal vectors. -/
theorem inner_deriv_framing_deriv {t₀ : ℝ} (h : K.framing t₀ = 0) :
    ⟪deriv K.framing t₀, deriv K.toFun t₀⟫_ℝ = 0 := by
  have hv : HasDerivAt K.framing (deriv K.framing t₀) t₀ :=
    ((K.contDiff_framing.differentiable (by simp)) t₀).hasDerivAt
  have hT : ContDiff ℝ ∞ (deriv K.toFun) := (contDiff_infty_iff_deriv.1 K.contDiff_toFun).2
  have hT' : HasDerivAt (deriv K.toFun) (deriv (deriv K.toFun) t₀) t₀ :=
    ((hT.differentiable (by simp)) t₀).hasDerivAt
  have h1 := hv.inner ℝ hT'
  have h2 : HasDerivAt (fun t => ⟪K.framing t, deriv K.toFun t⟫_ℝ) 0 t₀ := by
    have : (fun t => ⟪K.framing t, deriv K.toFun t⟫_ℝ) = fun _ => (0 : ℝ) :=
      funext K.inner_framing_deriv
    rw [this]
    exact hasDerivAt_const t₀ 0
  have h3 := h1.unique h2
  rw [h, inner_zero_left, zero_add] at h3
  exact h3

/-- A nonzero multiple of the field of a singular framed knot is again the field of a singular
framed knot on the same curve. -/
def smulFraming (c : ℝ) (hc : c ≠ 0) : SingularFramedKnot :=
  ofTransversal K.toFun (fun t => c • K.framing t) K.contDiff_toFun K.periodic_toFun
    K.deriv_ne_zero K.transversal (K.contDiff_framing.const_smul c)
    (fun t => by
      show c • K.framing (t + 2 * Real.pi) = c • K.framing t
      rw [K.periodic_framing t])
    (fun t => by rw [inner_smul_left, K.inner_framing_deriv t, mul_zero])
    (K.finite_zeros.subset fun t ht => ⟨ht.1, (smul_eq_zero.1 ht.2).resolve_left hc⟩)
    (fun t ht => by
      have hd : deriv (fun s => c • K.framing s) t = c • deriv K.framing t :=
        (((K.contDiff_framing.differentiable (by simp)) t).hasDerivAt.const_smul c).deriv
      rw [hd]
      exact smul_ne_zero hc (K.deriv_framing_ne_zero t ((smul_eq_zero.1 ht).resolve_left hc)))
    (fun s t hs => K.eq_of_framing_eq_zero s t ((smul_eq_zero.1 hs).resolve_left hc))

end SingularFramedKnot

end Knot

end
