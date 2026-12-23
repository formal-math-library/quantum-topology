/-
The torus on the differentials on an assembled map.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyForms
import Canon.Lemmas.GromovWitten.FixedMaps.TorusField

/-!
# The torus on the differentials on an assembled map

A torus that acts on a fixed stable map acts on the regular differentials of its curve with values
in a pulled back line bundle.  It multiplies their coordinates by weights.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.formPolynomial_formAction`: the torus on a cover.
* `GromovWitten.FixedMaps.IsAssembly.vertexForm_formAction`: the torus on the curve of a vertex.
* `GromovWitten.FixedMaps.IsAssembly.formCoordinates_formAction`: all the weights.
-/

open Filter Function Set Topology Canon.Models.RiemannSphereOnePoint GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli RiemannSurface
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps.IsAssembly

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {N : Fin a ⊕ Fin b → ℕ} {C : ∀ v, StableNodalCurve (Γ.genus v) (N v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier} {l : ℤ}
  {t : ℂ} {ξ : atlas ℂ f.curve.carrier → ℂ → ℂ}

/-- **The torus on a cover** of degree `d`: it acts on `p(z) dz / z` with the weight `w` of the
frame and by the field `(t / d) z ∂/∂z`. -/
theorem formPolynomial_formAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (θ : lineForms f.curve.node f.toFun l)
    (k : Fin e) :
    hA.formPolynomial l k (formAction f.mdifferentiable f.toFun_node hξ w l θ) =
      Polynomial.C w * hA.formPolynomial l k θ - Polynomial.C (t / (Γ.degree k : ℕ)) *
        (Polynomial.X * (hA.formPolynomial l k θ).derivative) := by
  obtain ⟨h1, h2, h3⟩ := hA.cover k
  have hc := f.mdifferentiable.continuous
  set p := hA.formPolynomial l k θ
  set J : ℂ → f.curve.carrier := j k ∘ chartZero.symm
  have hp : ∀ z ≠ 0, tensorAlong 1 J ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false) z =
      p.eval z / z := fun z hz => by
    rw [← (hA.formPolynomial_eq_iff θ k).1 rfl z hz, pullForm_apply]
    exact (indicator_of_mem (by rw [chartZero_target]; trivial) _).symm
  have hξJ : tensorAlong (-1) J ξ = fun z => t / (Γ.degree k : ℕ) * z := funext fun z => by
    have h := congrFun (congrFun (hξ.tensorMap_cover h1 h2 f.mdifferentiable
      (Γ.degree_pos k).ne' h3) ⟨chartZero, chartZero_mem_atlas⟩) z
    rw [sphereField_zero, zero_add, zero_mul, add_zero] at h
    refine Eq.trans ?_ h
    refine (indicator_of_mem (s := _ ∩ _) ⟨by rw [chartZero_target]; trivial, ?_⟩ _).symm
    simp
  have hJ : ∀ w ∈ univ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) J w := fun w _ => (h1 _).comp w
    (mdifferentiableAt_atlas_symm chartZero_mem_atlas (by rw [chartZero_target]; trivial))
  refine (hA.formPolynomial_eq_iff _ k).2 fun z hz => ?_
  have hJz : J z ∉ formPoles f.curve.node f.toFun false := by
    rintro (h | h)
    · obtain ⟨s, hs⟩ := hA.exists_eq_endPoint h
      cases s
      exacts [hz (OnePoint.coe_injective hs), OnePoint.coe_ne_infty z hs]
    · exact OnePoint.coe_ne_infty _ ((h3 z).symm.trans h)
  set E : atlas ℂ f.curve.carrier := ⟨chartAt ℂ (J z), chart_mem_atlas ℂ (J z)⟩
  have hE : J z ∈ E.1.source := mem_chart_source ℂ (J z)
  have hEz : E.1 (J z) ∈ E.1.target ∩ E.1.symm ⁻¹' (formPoles f.curve.node f.toFun false)ᶜ :=
    ⟨E.1.map_source hE, by rwa [mem_preimage, E.1.left_inv hE]⟩
  have h4 := tensorAlong_lieDerivative (k := 1) (z := z) hξ.mem_vectorFields
    (.of_forall (isTensorAt_of_mem_formsOn (θ.2.1 false))) (.of_forall fun w => hJ w trivial)
    (deriv_chart_comp_ne_zero (e := E) isOpen_univ trivial hJ (fun w _ w' _ hw =>
      OnePoint.coe_injective (h2.injective hw)) hE)
    (analyticAt_of_mem_lineForms hc θ.2 hEz).differentiableAt
  have h5 : tensorAlong 1 J ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false) =ᶠ[𝓝 z]
      fun z => p.eval z / z := (eventually_ne_nhds hz).mono hp
  rw [hξJ, h5.deriv_eq, h5.self_of_nhds,
    ((p.hasDerivAt z).fun_div (hasDerivAt_id' z) hz).deriv] at h4
  have h6 : tensorAlong 1 J ((formAction f.mdifferentiable f.toFun_node hξ w l θ :
      Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false) z =
      w * tensorAlong 1 J ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false) z - tensorAlong 1 J
        (lieDerivative 1 ξ ((θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) false)) z :=
    (congrArg (· * _) (formAction_apply _ _ hξ w l θ hEz)).trans (by
      rw [sub_mul, mul_assoc]
      rfl)
  rw [pullForm_apply, indicator_of_mem (by rw [chartZero_target]; trivial), h6, h4, hp z hz]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    deriv_const_mul_id']
  field_simp
  ring

/-- **The weights of the torus on the coefficients on a cover.** -/
theorem coeff_formPolynomial_formAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (θ : lineForms f.curve.node f.toFun l)
    (k : Fin e) (r : ℕ) :
    (hA.formPolynomial l k (formAction f.mdifferentiable f.toFun_node hξ w l θ)).coeff r =
      (w - r * (t / (Γ.degree k : ℕ))) * (hA.formPolynomial l k θ).coeff r := by
  rw [hA.formPolynomial_formAction, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    Polynomial.coeff_C_mul]
  cases r with
  | zero => simp
  | succ r =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast
    ring

/-- **The weight of the torus on the residue at the end of a cover.** -/
theorem endResidue_formAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (θ : lineForms f.curve.node f.toFun l)
    (s : Fin e × Bool) :
    hA.endResidue l s (formAction f.mdifferentiable f.toFun_node hξ w l θ) =
      frameWeight t w l s.2 * hA.endResidue l s θ := by
  obtain ⟨k, _ | _⟩ := s
  · rw [← hA.coeff_zero_formPolynomial, hA.coeff_formPolynomial_formAction,
      hA.coeff_zero_formPolynomial, Nat.cast_zero, zero_mul, sub_zero]
    rfl
  · obtain hl | hl := lt_or_ge l 0
    · rw [hA.endResidue_eq_zero_of_neg _ hl, hA.endResidue_eq_zero_of_neg _ hl, mul_zero]
    · have hr : ((l * (Γ.degree k : ℕ)).toNat : ℤ) = l * (Γ.degree k : ℕ) :=
        Int.toNat_of_nonneg (mul_nonneg hl (Int.natCast_nonneg _))
      have h := hA.coeff_formPolynomial_formAction hξ w θ k (l * (Γ.degree k : ℕ)).toNat
      rw [hA.coeff_last_formPolynomial _ k hr, hA.coeff_last_formPolynomial _ k hr, mul_neg,
        neg_inj, ← Int.cast_natCast (R := ℂ) (l * (Γ.degree k : ℕ)).toNat, hr] at h
      have hd : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
      refine h.trans (congrArg (· * _) ?_)
      push_cast
      rw [frameWeight, if_pos rfl]
      field_simp

/-- **The weight of the torus on the restriction to the curve of a vertex**, if the torus leaves
this curve alone. -/
theorem vertexForm_formAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ) (w : ℂ) (θ : lineForms f.curve.node f.toFun l)
    {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v)
    (h0 : ∀ (e : atlas ℂ f.curve.carrier) z, e.1.symm z ∈ range (i v) → ξ e z = 0) :
    hA.vertexForm l hv (formAction f.mdifferentiable f.toFun_node hξ w l θ) =
      frameWeight t w l v.isRight • hA.vertexForm l hv θ := by
  obtain ⟨h1, h2, h3⟩ := hA.curve v hv
  refine Subtype.ext (funext₂ fun E z => ?_)
  by_cases hz : z ∈ E.1.target ∩
      E.1.symm ⁻¹' (branches (C v).node ∪ (C v).mark '' endMarks Γ m v (N v))ᶜ
  · have hy : i v (E.1.symm z) ∉ formPoles f.curve.node f.toFun v.isRight := not_or.2
      ⟨fun h => hz.2 ((hA.mem_branches_curve hv).1 h),
        (h3 _).trans_ne (endPoint_ne_framePole _)⟩
    refine (pullForm_congr (θ' := frameWeight t w l v.isRight •
      (θ : Bool → atlas ℂ f.curve.carrier → ℂ → ℂ) v.isRight) fun E' hE' => ?_).trans
        (congrFun (congrFun (map_smul (pullForm (i v)) _ _) E) z)
    have h4 : ξ E' =ᶠ[𝓝 (E'.1 (i v (E.1.symm z)))] fun _ => 0 := by
      filter_upwards [(E'.1.continuousAt_symm (E'.1.map_source hE')).preimage_mem_nhds
        (h2.isOpen_range.mem_nhds (by rw [E'.1.left_inv hE']; exact ⟨_, rfl⟩))] with w hw
      exact h0 E' w hw
    refine (formAction_apply f.mdifferentiable f.toFun_node hξ w l θ ⟨E'.1.map_source hE', by
      rwa [mem_preimage, E'.1.left_inv hE']⟩).trans ?_
    rw [lieDerivative, h4.deriv_eq, h4.self_of_nhds, deriv_const, zero_mul, mul_zero, zero_mul,
      add_zero, sub_zero]
    rfl
  · exact (((hA.vertexForm l hv _).2.1 E E).2.1 hz).trans
      (((frameWeight t w l v.isRight • hA.vertexForm l hv θ).2.1 E E).2.1 hz).symm

/-- **The torus multiplies the coordinates of a differential by weights**, if it leaves the curves
of the vertices alone: the restriction to such a curve and the residue at a point where two covers
meet by that of the frame, and the coefficient of `z ^ r dz / z` on a cover of degree `d` by
`w - r t / d`. -/
theorem formCoordinates_formAction (hA : IsAssembly Γ m C f i j)
    (hξ : IsTorusField f.curve.node f.toFun t ξ)
    (h0 : ∀ (e : atlas ℂ f.curve.carrier) z, (∀ k, e.1.symm z ∉ range (j k)) → ξ e z = 0) (w : ℂ)
    (θ : lineForms f.curve.node f.toFun l) :
    (∀ v, (hA.formCoordinates l (formAction f.mdifferentiable f.toFun_node hξ w l θ)).1 v =
      frameWeight t w l v.1.isRight • (hA.formCoordinates l θ).1 v) ∧
    (∀ p, (hA.formCoordinates l (formAction f.mdifferentiable f.toFun_node hξ w l θ)).2.1 p =
      frameWeight t w l p.1.1.2 * (hA.formCoordinates l θ).2.1 p) ∧
    ∀ k r, (hA.formCoordinates l (formAction f.mdifferentiable f.toFun_node hξ w l θ)).2.2 k r =
      (w - (r : ℤ) * (t / (Γ.degree k : ℕ))) * (hA.formCoordinates l θ).2.2 k r := by
  refine ⟨fun v => hA.vertexForm_formAction hξ w θ v.2 fun E z ⟨x, hx⟩ => h0 E z fun k ⟨y, hy⟩ =>
    hA.curve_ne_cover v.2 x k y (hx.trans hy.symm), fun p => hA.endResidue_formAction hξ w θ _,
    fun k r => ?_⟩
  refine (hA.coeff_formPolynomial_formAction hξ w θ k _).trans ?_
  rw [← Int.cast_natCast (R := ℂ) (r : ℤ).toNat, Int.toNat_of_nonneg (Finset.mem_Ioo.1 r.2).1.le]
  rfl

end GromovWitten.FixedMaps.IsAssembly
