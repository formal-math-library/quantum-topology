/-
Admissible curves of closed 3-manifolds and the curves that cross a regular fibre transversely.
-/
import Canon.InstantonFloer.Admissible.Orientation.AdmissibleCurve
import Canon.InstantonFloer.Admissible.Sutured
import Canon.Lemmas.Manifold.SphereCurve

/-!
# Admissible curves

On a connected manifold a curve is admissible if and only if it crosses a regular fibre of a map to
the circle transversely in an odd number of points.

## Main results

* `InstantonFloer.Admissible.angularForm_coe_circle_eq_zero_iff`: the kernel of an angular form.
* `InstantonFloer.Admissible.isAdmissibleCurve_iff`: the curves that cross a fibre oddly.
-/

open scoped Manifold ContDiff
open Set Topology

namespace InstantonFloer.Admissible

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The angular form of a map to the circle vanishes on the vectors on which the differential of the
map vanishes, and on no other. -/
theorem angularForm_coe_circle_eq_zero_iff {Θ : M → Circle} {x : M}
    (hΘ : MDifferentiableAt I (𝓡 1) Θ x) (v : TangentSpace I x) :
    Manifold.angularForm I (fun y => (Θ y : ℂ)) x (fun _ => v) = 0 ↔ mfderiv I (𝓡 1) Θ x v = 0 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  let L : TangentSpace (𝓡 1) (Θ x) →L[ℝ] ℂ :=
    mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) (Θ x)
  have hL : Function.Injective L := Manifold.injective_mfderiv_coe_sphere (m := 1) (Θ x)
  have hperp (u) : inner ℝ (Θ x : ℂ) (L u) = 0 := by
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
    have h : L.range = (ℝ ∙ (Θ x : ℂ))ᗮ := by convert! range_mvfderiv_subtypeVal (n := 1) (Θ x)
    exact h ▸ ⟨u, rfl⟩
  have hc : mfderiv I 𝓘(ℝ, ℂ) (fun y => (Θ y : ℂ)) x = L.comp (mfderiv I (𝓡 1) Θ x) :=
    mfderiv_comp x (hcoe.mdifferentiableAt (by simp)) hΘ
  have h1 : Manifold.angularForm I (fun y => (Θ y : ℂ)) x (fun _ => v) =
      (2 * Real.pi)⁻¹ * (starRingEnd ℂ (Θ x) * L (mfderiv I (𝓡 1) Θ x v)).im := by
    rw [← ContinuousLinearMap.comp_apply, ← hc]
    rfl
  rw [h1]
  refine ⟨fun h => hL ?_, fun h => by rw [h, map_zero, mul_zero, Complex.zero_im, mul_zero]⟩
  have h2 := (mul_eq_zero.1 h).resolve_left (by positivity)
  have h3 : starRingEnd ℂ (Θ x) * L (mfderiv I (𝓡 1) Θ x v) = 0 :=
    Complex.ext ((congrArg Complex.re (mul_comm _ _)).trans (hperp _)) h2
  rw [map_zero]
  exact (mul_eq_zero.1 h3).resolve_left (by simp)

/-- The angular form of a map to the circle vanishes where the differential of the map does. -/
theorem angularForm_coe_circle_eq_zero {Θ : M → Circle} {x : M}
    (hΘ : MDifferentiableAt I (𝓡 1) Θ x) :
    Manifold.angularForm I (fun y => (Θ y : ℂ)) x = 0 ↔ mfderiv I (𝓡 1) Θ x = 0 := by
  refine ⟨fun h => ContinuousLinearMap.ext fun v => ?_,
    fun h => ContinuousAlternatingMap.ext fun v => ?_⟩
  · exact (angularForm_coe_circle_eq_zero_iff hΘ v).1 (by rw [h]; rfl)
  · rw [show v = fun _ => v 0 from funext fun i => congrArg v (Subsingleton.elim i 0)]
    exact (angularForm_coe_circle_eq_zero_iff hΘ _).2 (by rw [h]; rfl)

/-- The velocity of a curve that runs through the circle at unit speed is zero where the
differential of the curve is. -/
theorem mfderiv_comp_circleExp_eq_zero_iff {N : Type*} {H' : Type*} [TopologicalSpace H']
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : ModelWithCorners ℝ E H'}
    [TopologicalSpace N] [ChartedSpace H' N] {c : Circle → N} {t : ℝ}
    (hc : MDifferentiableAt (𝓡 1) J c (Circle.exp t)) :
    mfderiv 𝓘(ℝ, ℝ) J (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ) = 0 ↔
      mfderiv (𝓡 1) J c (Circle.exp t) = 0 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hexp : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t :=
    (contMDiff_circleExp (m := 1)).mdifferentiableAt (by simp)
  let e : EuclideanSpace ℝ (Fin 1) := mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)
  have he : e ≠ 0 := fun h => by
    have h0 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) = 0 :=
      ContinuousLinearMap.ext_ring h
    refine Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero (m := 1) (f := Circle.exp) hexp ?_ h0
    have h1 : HasDerivAt (fun s : ℝ => (Circle.exp s : ℂ)) (Complex.exp (t * Complex.I) *
        (1 * Complex.I)) t := by
      simp only [Circle.coe_exp]
      exact ((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp
    rw [h1.deriv]
    simp
  have hv : mfderiv 𝓘(ℝ, ℝ) J (fun s : ℝ => c (Circle.exp s)) t (1 : ℝ) =
      mfderiv (𝓡 1) J c (Circle.exp t) e :=
    congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t hc hexp)
  rw [hv]
  refine ⟨fun h => ContinuousLinearMap.ext fun u => ?_, fun h => by rw [h]; rfl⟩
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (K := ℝ) (by simp) he u
  exact (map_smul _ r e).trans ((congrArg (r • ·) h).trans (smul_zero r))

variable [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
  {o : Manifold.Orientation I M}

/-- **Admissible curves of a connected manifold** are the closed curves that cross some regular
fibre of a map to the circle transversely in an odd number of points. -/
theorem isAdmissibleCurve_iff [ConnectedSpace M] {w : Set M} :
    IsAdmissibleCurve o w ↔ ∃ θ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ θ ∧ (∀ x, ‖θ x‖ = 1) ∧
      (∀ x, θ x = 1 → Manifold.angularForm I θ x ≠ 0) ∧ IsTransverseCurve I θ w ∧
        Odd (w ∩ {x | θ x = 1}).ncard := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hcd {n : ℕ} (c : Fin n → C^∞⟮𝓡 1, Circle; I, M⟯) (k z) :
      MDifferentiableAt (𝓡 1) I (c k) z := (c k).contMDiff.mdifferentiableAt (by simp)
  have hΘd (Θ : C^∞⟮I, M; 𝓡 1, Circle⟯) (x) : MDifferentiableAt I (𝓡 1) Θ x :=
    Θ.contMDiff.mdifferentiableAt (by simp)
  -- the velocity of a curve and its value under the angular form
  have hform {n : ℕ} (c : Fin n → C^∞⟮𝓡 1, Circle; I, M⟯) (Θ : C^∞⟮I, M; 𝓡 1, Circle⟯) (k) (t : ℝ) :
      Manifold.angularForm I (fun y => (Θ y : ℂ)) (c k (Circle.exp t))
        (fun _ => mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => c k (Circle.exp s)) t (1 : ℝ)) = 0 ↔
          mfderiv (𝓡 1) (𝓡 1) (Θ ∘ c k) (Circle.exp t) = 0 := by
    have hcomp : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c k (Circle.exp s)) t :=
      (hcd c k _).comp t ((contMDiff_circleExp (m := 1)).mdifferentiableAt (by simp))
    rw [angularForm_coe_circle_eq_zero_iff (hΘd Θ _), ← mfderiv_comp_circleExp_eq_zero_iff
      ((hΘd Θ _).comp _ (hcd c k _))]
    exact Eq.congr_left (congrArg (fun L => L (1 : ℝ)) (mfderiv_comp t (hΘd Θ _) hcomp)).symm
  constructor
  · rintro ⟨n, c, hc, hd, rfl, h⟩
    obtain ⟨Θ, hr, ht, ho⟩ := h (Classical.arbitrary M)
    refine ⟨fun x => Θ x, contMDiff_coe_sphere.comp Θ.contMDiff, fun x => Circle.norm_coe _,
      fun x hx h0 =>
        hr x (Circle.coe_eq_one.1 hx) ((angularForm_coe_circle_eq_zero (hΘd Θ x)).1 h0),
      ⟨n, c, fun k => (hc k).1, hd, rfl, fun k t => ⟨fun h0 => ?_, fun hx h0 => ?_⟩⟩, ?_⟩
    · exact (hc k).2 _ ((mfderiv_comp_circleExp_eq_zero_iff (hcd c k _)).1 h0)
    · exact ht k _ (Circle.coe_eq_one.1 hx) ((hform c Θ k t).1 h0)
    · convert! ho using 2
      ext x
      simp [PreconnectedSpace.connectedComponent_eq_univ, Circle.coe_eq_one]
  · rintro ⟨θ, hθ, h1, hr, ⟨n, c, hc, hd, rfl, ht⟩, ho⟩
    have hmem : ∀ x, θ x ∈ Metric.sphere (0 : ℂ) 1 := fun x => mem_sphere_zero_iff_norm.2 (h1 x)
    let Θ : C^∞⟮I, M; 𝓡 1, Circle⟯ := ⟨fun x => ⟨θ x, hmem x⟩, hθ.codRestrict_sphere hmem⟩
    have hΘ : ∀ x, Θ x = 1 ↔ θ x = 1 := fun x => Subtype.ext_iff
    refine ⟨n, c, fun k => ⟨hc k, fun z h => ?_⟩, hd, rfl, fun y => ⟨Θ, fun x hx h => ?_,
      fun k z hz h => ?_, ?_⟩⟩
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact (ht k t).1 ((mfderiv_comp_circleExp_eq_zero_iff (hcd c k _)).2 h)
    · exact hr x ((hΘ x).1 hx) ((angularForm_coe_circle_eq_zero (hΘd Θ x)).2 h)
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      exact (ht k t).2 ((hΘ _).1 hz) ((hform c Θ k t).2 h)
    · convert! ho using 2
      ext x
      simp [hΘ, PreconnectedSpace.connectedComponent_eq_univ]

/-- A closed curve that crosses a regular fibre of a map from a connected manifold to the circle
transversely in an odd number of points is admissible. -/
theorem IsTransverseCurve.isAdmissibleCurve [ConnectedSpace M] {θ : M → ℂ} {w : Set M}
    (hw : IsTransverseCurve I θ w) (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ x, ‖θ x‖ = 1)
    (hr : ∀ x, θ x = 1 → Manifold.angularForm I θ x ≠ 0) (ho : Odd (w ∩ {x | θ x = 1}).ncard) :
    IsAdmissibleCurve o w :=
  isAdmissibleCurve_iff.2 ⟨θ, hθ, h1, hr, hw, ho⟩

end InstantonFloer.Admissible
