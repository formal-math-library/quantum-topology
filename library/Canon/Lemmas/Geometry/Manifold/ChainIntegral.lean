/-
Integration of differential forms over smooth singular chains.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Lemmas.Analysis.AffineSimplex
import Canon.Lemmas.Geometry.Manifold.SmoothSingularCycles
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrals of forms over smooth singular chains

The integral `Manifold.SmoothSimplex.integral` of a differential form over a smooth singular
simplex is the integral over the affine simplex of the pull-back of the form along any smooth
extension of the simplex.  For a smooth form the integrand is continuous, so the integral is
additive in the form.  The integral of a form of positive degree over a constant simplex
vanishes, and the integral of the differential of a function over a simplex of dimension one is
the difference of the values of the function at its end points.
-/

open CategoryTheory MeasureTheory Set
open scoped Manifold ContDiff Topology

universe u

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]

/-- At a point `x` of the affine simplex the map `σ.affine I` takes the value of `σ` at the point
`affineSimplex.toStdSimplex x` of the standard simplex. -/
theorem SmoothSimplex.affine_of_mem {k : ℕ} (σ : SmoothSimplex I M k) {x : Fin k → ℝ}
    (hx : x ∈ affineSimplex k) :
    σ.affine I x = σ.1 (affineSimplex.toStdSimplex ⟨x, hx⟩) := by
  simp only [SmoothSimplex.affine, dif_pos hx]

/-- A smooth singular simplex read in affine coordinates is the restriction of a map that is
smooth on an open set containing the affine simplex. -/
theorem SmoothSimplex.exists_contMDiffOn_affine {k : ℕ} (σ : SmoothSimplex I M k) :
    ∃ (V : Set (Fin k → ℝ)) (f : (Fin k → ℝ) → M), IsOpen V ∧ affineSimplex k ⊆ V ∧
      ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ f V ∧ ∀ x ∈ affineSimplex k, σ.affine I x = f x := by
  obtain ⟨U, g, hU, hsub, hg, hσ⟩ := σ.2
  refine ⟨(fun x : Fin k → ℝ => (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ)) ⁻¹' U,
    g ∘ fun x : Fin k → ℝ => (Fin.cons (1 - ∑ j, x j) x : Fin (k + 1) → ℝ),
    hU.preimage (AffineSimplex.contDiff_cons k).continuous,
    fun x hx => hsub (affineSimplex.toStdSimplex ⟨x, hx⟩).2,
    hg.comp (AffineSimplex.contDiff_cons k).contMDiff.contMDiffOn fun x hx => hx,
    fun x hx => ?_⟩
  rw [σ.affine_of_mem hx]
  exact (hσ (affineSimplex.toStdSimplex ⟨x, hx⟩)).symm

/-- A form takes at two equal points `p` and `q` the same value on vectors of the model space. -/
theorem form_apply_congr_point {k : ℕ} (Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) {p q : M}
    (h : p = q) (v : Fin k → E) :
    (show E [⋀^Fin k]→L[ℝ] ℝ from Ω p) v = (show E [⋀^Fin k]→L[ℝ] ℝ from Ω q) v := by
  subst h
  rfl

/-- On the affine simplex, the integrand of `∫_σ Ω` is the pull-back of `Ω` along a smooth
extension of `σ`, evaluated on the coordinate vectors. -/
theorem SmoothSimplex.integrand_eq {k : ℕ} (σ : SmoothSimplex I M k)
    (Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) {V : Set (Fin k → ℝ)}
    {f : (Fin k → ℝ) → M} (hV : IsOpen V) (hsub : affineSimplex k ⊆ V)
    (hf : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ f V) (hσ : ∀ x ∈ affineSimplex k, σ.affine I x = f x)
    {x : Fin k → ℝ} (hx : x ∈ affineSimplex k) :
    (Ω (σ.affine I x) fun j =>
      mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (σ.affine I) (affineSimplex k) x (Pi.single j (1 : ℝ))) =
      pullback 𝓘(ℝ, Fin k → ℝ) I f Ω x fun j => Pi.single j (1 : ℝ) := by
  have hfx : MDifferentiableAt 𝓘(ℝ, Fin k → ℝ) I f x :=
    ((hf x (hsub hx)).contMDiffAt (hV.mem_nhds (hsub hx))).mdifferentiableAt (by simp)
  have h1 : mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (σ.affine I) (affineSimplex k) x =
      mfderiv 𝓘(ℝ, Fin k → ℝ) I f x :=
    (mfderivWithin_congr hσ (hσ x hx)).trans
      (mfderivWithin_eq_mfderiv (AffineSimplex.uniqueMDiffWithinAt hx) hfx)
  have h2 : (fun j => mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (σ.affine I) (affineSimplex k) x
      (Pi.single j (1 : ℝ)) : Fin k → E) =
      fun j => mfderiv 𝓘(ℝ, Fin k → ℝ) I f x (Pi.single j (1 : ℝ)) :=
    funext fun j => congrArg (fun L : (Fin k → ℝ) →L[ℝ] E => L (Pi.single j (1 : ℝ))) h1
  exact (congrArg (show E [⋀^Fin k]→L[ℝ] ℝ from Ω (σ.affine I x)) h2).trans
    (form_apply_congr_point Ω (hσ x hx) _)

/-- The pull-back of a smooth form along a map that is smooth on an open subset `V` of `ℝ ^ k`
is continuous on `V`. -/
theorem continuousOn_pullback [IsManifold I ∞ M] {k m : ℕ}
    {Ω : (x : M) → TangentSpace I x [⋀^Fin m]→L[ℝ] ℝ} (hΩ : IsSmoothForm I Ω)
    {V : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → M} (hV : IsOpen V)
    (hf : ContMDiffOn 𝓘(ℝ, Fin k → ℝ) I ∞ f V) :
    ContinuousOn (fun x => (show (Fin k → ℝ) [⋀^Fin m]→L[ℝ] ℝ from
      pullback 𝓘(ℝ, Fin k → ℝ) I f Ω x)) V := by
  intro x hx
  have hfx : ∀ᶠ x' in 𝓝 x, ContMDiffAt 𝓘(ℝ, Fin k → ℝ) I ∞ f x' := by
    filter_upwards [hV.mem_nhds hx] with x' hx'
    exact (hf x' hx').contMDiffAt (hV.mem_nhds hx')
  have h := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, Fin k → ℝ)) hfx
    (hΩ.contDiffWithinAt (f x))
  rw [formInChart_modelSpace] at h
  simp only [modelWithCornersSelf_coe_symm, id_eq, modelWithCornersSelf_coe, range_id,
    extChartAt_model_space_eq_id, PartialEquiv.refl_coe] at h
  exact (h.continuousWithinAt.continuousAt (by simp)).continuousWithinAt

/-- The integrand of `∫_σ Ω` is integrable on the affine simplex when `Ω` is smooth. -/
theorem SmoothSimplex.integrableOn_integrand [IsManifold I ∞ M] {k : ℕ}
    (σ : SmoothSimplex I M k) {Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hΩ : IsSmoothForm I Ω) :
    IntegrableOn (fun x => Ω (σ.affine I x) fun j =>
      mfderivWithin 𝓘(ℝ, Fin k → ℝ) I (σ.affine I) (affineSimplex k) x (Pi.single j (1 : ℝ)))
      (affineSimplex k) := by
  obtain ⟨V, f, hV, hsub, hf, hσ⟩ := σ.exists_contMDiffOn_affine
  have hc : ContinuousOn (fun x => (show (Fin k → ℝ) [⋀^Fin k]→L[ℝ] ℝ from
      pullback 𝓘(ℝ, Fin k → ℝ) I f Ω x) fun j => Pi.single j (1 : ℝ)) (affineSimplex k) :=
    ((ContinuousAlternatingMap.apply ℝ (Fin k → ℝ) ℝ
      fun j => Pi.single j (1 : ℝ)).continuous.comp_continuousOn
        (continuousOn_pullback hΩ hV hf)).mono hsub
  refine (hc.integrableOn_compact (AffineSimplex.isCompact k)).congr_fun (fun x hx => ?_)
    (AffineSimplex.isClosed k).measurableSet
  exact (σ.integrand_eq Ω hV hsub hf hσ hx).symm

/-- The integral over a simplex is additive in the form. -/
theorem SmoothSimplex.integral_add [IsManifold I ∞ M] {k : ℕ} (σ : SmoothSimplex I M k)
    {Ω₁ Ω₂ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h₁ : IsSmoothForm I Ω₁)
    (h₂ : IsSmoothForm I Ω₂) :
    σ.integral I (Ω₁ + Ω₂) = σ.integral I Ω₁ + σ.integral I Ω₂ :=
  MeasureTheory.integral_add (σ.integrableOn_integrand h₁) (σ.integrableOn_integrand h₂)

/-- The integral of the form `-Ω` over a simplex is the negative of the integral of `Ω`. -/
theorem SmoothSimplex.integral_neg {k : ℕ} (σ : SmoothSimplex I M k)
    (Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    σ.integral I (-Ω) = -σ.integral I Ω :=
  MeasureTheory.integral_neg _

/-- The integral of the zero form over a simplex is `0`. -/
theorem SmoothSimplex.integral_zero {k : ℕ} (σ : SmoothSimplex I M k) :
    σ.integral I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) = 0 :=
  MeasureTheory.integral_zero _ _

/-- The integral of a form over the chain `n σ` is `n` times its integral over the simplex `σ`. -/
theorem chainIntegral_single {k : ℕ} (Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (σ : SmoothSimplex I M k) (n : ℤ) :
    chainIntegral I Ω (Finsupp.single σ n) = n * σ.integral I Ω := by
  simp [chainIntegral, Finsupp.linearCombination_single]

/-- The integral over a chain is additive in the form. -/
theorem chainIntegral_add [IsManifold I ∞ M] {k : ℕ}
    {Ω₁ Ω₂ : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ} (h₁ : IsSmoothForm I Ω₁)
    (h₂ : IsSmoothForm I Ω₂) (c : SmoothSimplex I M k →₀ ℤ) :
    chainIntegral I (Ω₁ + Ω₂) c = chainIntegral I Ω₁ c + chainIntegral I Ω₂ c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, map_add, hc, hd]; ring
  | single σ n => rw [chainIntegral_single, chainIntegral_single, chainIntegral_single,
      σ.integral_add h₁ h₂]; ring

/-- The integral of the form `-Ω` over a chain is the negative of the integral of `Ω`. -/
theorem chainIntegral_neg {k : ℕ} (Ω : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ)
    (c : SmoothSimplex I M k →₀ ℤ) : chainIntegral I (-Ω) c = -chainIntegral I Ω c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, map_add, hc, hd]; ring
  | single σ n => rw [chainIntegral_single, chainIntegral_single, σ.integral_neg]; ring

/-- The integral of the zero form over a chain is `0`. -/
theorem chainIntegral_zero {k : ℕ} (c : SmoothSimplex I M k →₀ ℤ) :
    chainIntegral I (0 : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) c = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => rw [map_add, hc, hd, add_zero]
  | single σ n => rw [chainIntegral_single, σ.integral_zero, mul_zero]

/-- The integral of a form of positive degree over a constant simplex vanishes. -/
theorem SmoothSimplex.integral_const (k : ℕ) (p : M)
    (Ω : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    (SmoothSimplex.const I M (k + 1) p).integral I Ω = 0 := by
  have ha : (SmoothSimplex.const I M (k + 1) p).affine I = fun _ => p := by
    funext x
    simp [SmoothSimplex.affine, SmoothSimplex.const_apply]
  unfold SmoothSimplex.integral
  refine (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans
    (MeasureTheory.integral_zero _ _)
  have h1 : mfderivWithin 𝓘(ℝ, Fin (k + 1) → ℝ) I ((SmoothSimplex.const I M (k + 1) p).affine I)
      (affineSimplex (k + 1)) x = 0 := by
    rw [ha]
    exact mfderivWithin_const
  exact ContinuousAlternatingMap.map_coord_zero _ 0 (by rw [h1]; rfl)

/-- The map `affineSimplex.toStdSimplex` sends the point `1` of the affine simplex of dimension one
to the vertex `1` of the standard simplex. -/
theorem affineSimplex.toStdSimplex_one (h : (fun _ => 1 : Fin 1 → ℝ) ∈ affineSimplex 1) :
    affineSimplex.toStdSimplex ⟨fun _ => 1, h⟩ = stdSimplex.vertex (1 : Fin 2) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [affineSimplex.toStdSimplex]

/-- The map `affineSimplex.toStdSimplex` sends the point `0` of the affine simplex of dimension one
to the vertex `0` of the standard simplex. -/
theorem affineSimplex.toStdSimplex_zero (h : (fun _ => 0 : Fin 1 → ℝ) ∈ affineSimplex 1) :
    affineSimplex.toStdSimplex ⟨fun _ => 0, h⟩ = stdSimplex.vertex (0 : Fin 2) := by
  refine Subtype.ext (funext fun i => ?_)
  fin_cases i <;> simp [affineSimplex.toStdSimplex]

/-- The fundamental theorem of calculus for smooth singular simplices of dimension one: the
integral of the differential of a smooth function `f` over `σ` is the value of `f` at the end
point of `σ` minus its value at the starting point. -/
theorem SmoothSimplex.integral_extDeriv_one [IsManifold I ∞ M] {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (σ : SmoothSimplex I M 1) :
    σ.integral I (extDeriv I fun y =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) =
      f (σ.1 (stdSimplex.vertex 1)) - f (σ.1 (stdSimplex.vertex 0)) := by
  obtain ⟨V, g, hV, hsub, hg, hσ⟩ := σ.exists_contMDiffOn_affine
  have hG : ContDiffOn ℝ ∞ (f ∘ g) V := contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hg)
  have h1 : (fun _ => 1 : Fin 1 → ℝ) ∈ affineSimplex 1 :=
    AffineSimplex.const_mem_of_mem_uIcc (by simp)
  have h0 : (fun _ => 0 : Fin 1 → ℝ) ∈ affineSimplex 1 :=
    AffineSimplex.const_mem_of_mem_uIcc (by simp)
  have e1 : g (fun _ => 1) = σ.1 (stdSimplex.vertex 1) := by
    rw [← hσ _ h1, σ.affine_of_mem h1, affineSimplex.toStdSimplex_one]
  have e0 : g (fun _ => 0) = σ.1 (stdSimplex.vertex 0) := by
    rw [← hσ _ h0, σ.affine_of_mem h0, affineSimplex.toStdSimplex_zero]
  rw [← e1, ← e0]
  refine Eq.trans ?_ (AffineSimplex.setIntegral_fderiv_fin_one hV hsub hG)
  refine MeasureTheory.setIntegral_congr_fun (AffineSimplex.isClosed 1).measurableSet
    fun x hx => ?_
  have hgx : MDifferentiableAt 𝓘(ℝ, Fin 1 → ℝ) I g x :=
    ((hg x (hsub hx)).contMDiffAt (hV.mem_nhds (hsub hx))).mdifferentiableAt (by simp)
  have hfx : MDifferentiableAt I 𝓘(ℝ, ℝ) f (g x) := (hf (g x)).mdifferentiableAt (by simp)
  refine (σ.integrand_eq _ hV hsub hg hσ hx).trans ?_
  have hv : (fun i : Fin 1 => mfderiv 𝓘(ℝ, Fin 1 → ℝ) I g x (Pi.single i (1 : ℝ)) : Fin 1 → E) =
      ![mfderiv 𝓘(ℝ, Fin 1 → ℝ) I g x (Pi.single 0 (1 : ℝ))] := by
    funext i
    rw [Subsingleton.elim i 0]
    rfl
  have key := extDeriv_constOfIsEmpty_apply f (g x) hfx
    (mfderiv 𝓘(ℝ, Fin 1 → ℝ) I g x (Pi.single 0 (1 : ℝ)))
  have hcomp : fderiv ℝ (f ∘ g) x (Pi.single 0 (1 : ℝ)) =
      mfderiv I 𝓘(ℝ, ℝ) f (g x) (mfderiv 𝓘(ℝ, Fin 1 → ℝ) I g x (Pi.single 0 (1 : ℝ))) := by
    rw [← mfderiv_eq_fderiv, mfderiv_comp x hfx hgx]
    rfl
  rw [hcomp]
  refine Eq.trans ?_ key
  exact congrArg (show E [⋀^Fin 1]→L[ℝ] ℝ from extDeriv I (fun y =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I y) (Fin 0) (f y)) (g x)) hv

end Manifold
