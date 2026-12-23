/-
Rotationally symmetric fields on the product of a sphere, a circle and an interval.
-/
import Canon.Lemmas.Checks.KapustinWittenForms
import Canon.Lemmas.Gauge.NahmPole.SphereCircle.Coordinates
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear

/-!
# Solutions on the product of a sphere, a circle and an interval

Let `n` be the point of the sphere, `θ` the angle on the circle and `t₁, t₂, t₃` a triple with
`[t₁, t₂] = t₃` and cyclically, and write `T v = ∑ vₐ tₐ`.  For two functions `f` and `h` of the
parameter `y` of the interval consider the connection `-T (n × dn)` and the one-form
`K^(-1/2) (f T(dn) + h T(n) dθ)`.  They are a solution of the Kapustin–Witten equations when
`f' = -f h` and `h' = -(K + f²)`, with `f` even and `h` odd about `1/2`.

## Main definitions

* `KapustinWitten.SphereCircle.fields`: these fields.

## Main results

* `KapustinWitten.SphereCircle.connectionIn_fields`, `KapustinWitten.SphereCircle.higgsIn_fields`:
  their components in standard charts.
* `KapustinWitten.SphereCircle.isSolution_fields`: the equations hold.
-/

open Set Filter Matrix
open FurtherTheory.IntervalProduct (height contMDiff_height)
open scoped Manifold ContDiff Topology ComplexConjugate

set_option maxSynthPendingDepth 3

noncomputable section

namespace KapustinWitten

/-- A linear function of the derivative of a map on the interior, when it extends to the whole
manifold. -/
theorem mfderiv_interiorOpens {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] {V V' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V']
    {F : interiorOpens W → V} {g : W → V'} (ℓ : V →L[ℝ] V') (h : ∀ x, ℓ (F x) = g x)
    {x : interiorOpens W} (hF : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, V) F x)
    (hg : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, V') g x) (v : EuclideanSpace ℝ (Fin 4)) :
    ℓ (mfderiv (𝓡∂ 4) 𝓘(ℝ, V) F x v) = mfderiv (𝓡∂ 4) 𝓘(ℝ, V') g x v := by
  have h1 := mfderiv_comp x (ℓ.differentiableAt (x := F x)).mdifferentiableAt hF
  have h2 := mfderiv_comp x hg ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  rw [Manifold.mfderiv_opens_subtype_val] at h2
  rw [show ℓ ∘ F = g ∘ Subtype.val from funext h] at h1
  rw [h1, mfderiv_eq_fderiv, ℓ.fderiv] at h2
  exact DFunLike.congr_fun h2 v

/-- The jet of a coordinate one-form from its expression near the point. -/
theorem jet_eq {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {η k : Coord → Fin 4 → 𝔸} {z : Coord}
    (hd : ∀ ν, DifferentiableAt ℝ (fun w => η w ν) z) (he : ∀ᶠ w in 𝓝 z, η w = k w)
    {k' : Fin 4 → Fin 4 → 𝔸}
    (hl : ∀ μ ν, HasLineDerivAt ℝ (fun w => k w ν) (k' μ ν) z (Pi.single μ 1)) :
    jet η z = (k z, k') := by
  refine Prod.ext he.self_of_nhds (funext fun μ => funext fun ν => ?_)
  exact (hd ν).lineDeriv_eq_fderiv.symm.trans ((hl μ ν).congr_of_eventuallyEq
    (he.mono fun w hw => congrFun hw ν)).lineDeriv

namespace SphereCircle

section Ambient

/-- The values of the projections to the sphere and the circle and of two functions. -/
abbrev Ambient : Type := EuclideanSpace ℝ (Fin 3) × ℂ × ℝ × ℝ

/-- The coordinates of the point of the sphere. -/
def vector : Ambient →L[ℝ] Fin 3 → ℝ :=
  (EuclideanSpace.equiv (Fin 3) ℝ : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ).comp (.fst ℝ _ _)

/-- The point of the circle. -/
def number : Ambient →L[ℝ] ℂ := (ContinuousLinearMap.fst ℝ _ _).comp (.snd ℝ _ _)

/-- The form `dθ` of the angle. -/
def angleForm (p : Ambient) : Ambient →L[ℝ] ℝ :=
  Complex.reCLM (number p) • Complex.imCLM.comp number -
    Complex.imCLM (number p) • Complex.reCLM.comp number

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (t : Fin 3 → 𝔸)

/-- The combination of the triple with given coefficients. -/
abbrev combination : (Fin 3 → ℝ) →L[ℝ] 𝔸 :=
  LinearMap.toContinuousLinearMap (Fintype.linearCombination ℝ t)

/-- The form `-T (n × dn)`. -/
def connectionForm (p : Ambient) : Ambient →L[ℝ] 𝔸 :=
  -(combination t).comp ((crossProduct.toContinuousBilinearMap (vector p)).comp vector)

/-- The form `K^(-1/2) (f T(dn) + h T(n) dθ)`. -/
def higgsForm (K : ℝ) (p : Ambient) : Ambient →L[ℝ] 𝔸 :=
  (√K)⁻¹ • (p.2.2.1 • (combination t).comp vector +
    p.2.2.2 • (angleForm p).smulRight (combination t (vector p)))

/-- The values of the first form are combinations of the triple. -/
theorem connectionForm_apply (p w : Ambient) :
    connectionForm t p w = combination t (-(vector p ⨯₃ vector w)) := by
  rw [map_neg]
  rfl

/-- The values of the second form are combinations of the triple. -/
theorem higgsForm_apply (K : ℝ) (p w : Ambient) :
    higgsForm t K p w = combination t ((√K)⁻¹ • (p.2.2.1 • vector w +
      (p.2.2.2 * angleForm p w) • vector p)) := by
  rw [map_smul, map_add, map_smul, map_smul, mul_smul]
  rfl

theorem contDiff_connectionForm : ContDiff ℝ ∞ (connectionForm t) := by
  unfold connectionForm
  fun_prop

theorem contDiff_higgsForm (K : ℝ) : ContDiff ℝ ∞ (higgsForm t K) := by
  unfold higgsForm angleForm
  fun_prop

/-- A function with values in linear maps as a one-form. -/
def ambientForm (L : Ambient → Ambient →L[ℝ] 𝔸) (p : Ambient) :
    TangentSpace 𝓘(ℝ, Ambient) p [⋀^Fin 1]→L[ℝ] 𝔸 :=
  ContinuousAlternatingMap.ofSubsingleton ℝ Ambient 𝔸 (0 : Fin 1) (L p)

theorem isSmoothForm_ambientForm {L : Ambient → Ambient →L[ℝ] 𝔸} (hL : ContDiff ℝ ∞ L) :
    Manifold.IsSmoothForm 𝓘(ℝ, Ambient) (ambientForm L) :=
  (Manifold.isSmoothForm_self_iff (E := Ambient) (k := 1) (V := 𝔸) (ambientForm L)).2
    ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Ambient) (F := 𝔸)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp hL)

end Ambient

/-- At interior points the parameter of the interval lies strictly between `0` and `1`. -/
theorem height_mem_Ioo (x : interiorOpens Space) : height (x : Space) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨s, φ, hx, hφ⟩ := exists_isStandardChart (x : Space)
  have hz := coords_mem_domain hx
  have hpos : 0 < coords φ x 3 := (param_mem_interior_iff hφ.mem hz).1 (by
    rw [param_coords hx]; exact x.2)
  have h1 := hφ.lt_one _ hz
  have h2 := hφ.height_param _ hz
  rw [param_coords hx] at h2
  rw [h2]
  split_ifs
  · exact ⟨hpos, h1⟩
  · exact ⟨sub_pos.2 h1, sub_lt_self _ hpos⟩

variable {f h : ℝ → ℝ}

/-- The values at an interior point, for the functions `f` and `h` of the parameter. -/
def ambient (f h : ℝ → ℝ) (x : interiorOpens Space) : Ambient :=
  (point x, phase x, f (height (x : Space)), h (height (x : Space)))

theorem contMDiff_ambient (hf : ContDiffOn ℝ ∞ f (Ioo 0 1)) (hh : ContDiffOn ℝ ∞ h (Ioo 0 1)) :
    ContMDiff (𝓡∂ 4) 𝓘(ℝ, Ambient) ∞ (ambient f h) := by
  have hv : ContMDiff (𝓡∂ 4) (𝓡∂ 4) ∞ (Subtype.val : interiorOpens Space → Space) :=
    contMDiff_subtype_val
  have hc : ∀ {g : ℝ → ℝ}, ContDiffOn ℝ ∞ g (Ioo 0 1) →
      ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ fun x : interiorOpens Space => g (height (x : Space)) :=
    fun hg x => ((hg.contDiffAt (isOpen_Ioo.mem_nhds (height_mem_Ioo x))).contMDiffAt).comp x
      ((contMDiff_height.comp hv) x)
  exact (contMDiff_point.comp hv).prodMk_space
    ((contMDiff_phase.comp hv).prodMk_space ((hc hf).prodMk_space (hc hh)))

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}

variable (G) in
/-- The product bundle. -/
def bundle : Gauge.MatrixBundle.{0} (𝓡∂ 4) Space G where
  ι := PUnit
  baseSet _ := univ
  isOpen_baseSet _ := isOpen_univ
  exists_mem _ := ⟨PUnit.unit, trivial⟩
  transition _ _ _ := 1
  contMDiffOn_transition _ _ := contMDiffOn_const
  transition_mem _ _ _ _ := G.one_mem
  transition_self _ _ _ := rfl
  transition_mul _ _ _ _ _ := one_mul 1

/-- **The fields**: the connection `-T (n × dn)` and the one-form `K^(-1/2) (f T(dn) + h T(n) dθ)`,
for functions `f` and `h` of the parameter of the interval. -/
def fields (K : ℝ) (ht : ∀ c, Fintype.linearCombination ℝ t c ∈ Gauge.lieAlgebra G)
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 1)) (hh : ContDiffOn ℝ ∞ h (Ioo 0 1)) : Fields (bundle G) where
  connection :=
    { form := fun _ => Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h)
        (ambientForm (connectionForm t))
      smoothOn := fun _ x₀ => ((isSmoothForm_ambientForm (contDiff_connectionForm t)).pullback
        (contMDiff_ambient hf hh) x₀).mono inter_subset_left
      mem_lieAlgebra := fun _ x _ v => (congrArg (· ∈ Gauge.lieAlgebra G)
        (connectionForm_apply t (ambient f h x)
          (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h) x (v 0)))).mpr (ht _)
      form_eq_zero := fun _ _ h => (h trivial).elim
      compatible := fun _ _ x _ v => by
        simp only [interiorBundle, bundle, mfderiv_const, one_mul, mul_one]
        exact (add_zero _).symm }
  higgs := ⟨fun _ => Manifold.pullback (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h)
      (ambientForm (higgsForm t K)),
    fun _ x₀ => ((isSmoothForm_ambientForm (contDiff_higgsForm t K)).pullback
      (contMDiff_ambient hf hh) x₀).mono inter_subset_left,
    fun _ x v => Submodule.subset_span ((congrArg (· ∈ Gauge.lieAlgebra G)
      (higgsForm_apply t K (ambient f h x)
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h) x (v 0)))).mpr (ht _)),
    fun _ _ h => (h trivial).elim, fun _ _ _ _ _ => by simp [interiorBundle, bundle]⟩

section Components

variable {K : ℝ} {ht : ∀ c, Fintype.linearCombination ℝ t c ∈ Gauge.lieAlgebra G}
  {hf : ContDiffOn ℝ ∞ f (Ioo 0 1)} {hh : ContDiffOn ℝ ∞ h (Ioo 0 1)}
  {φ : OpenPartialHomeomorph Space (EuclideanHalfSpace 4)} {s : ℝ} {z : Coord}

/-- The point of the sphere in a standard chart. -/
theorem IsStandardChart.vector_ambient (hφ : IsStandardChart s φ) (hz : z ∈ domain φ)
    (hi : param φ z ∈ interiorOpens Space) : vector (ambient f h ⟨param φ z, hi⟩) =
      (√(Fin.init z ⬝ᵥ Fin.init z))⁻¹ • (Fin.init z : Fin 3 → ℝ) := by
  rw [← norm_tangential]
  exact congrArg (EuclideanSpace.equiv (Fin 3) ℝ) (hφ.point_param z hz)

/-- The derivatives of the point of the sphere in a standard chart. -/
theorem IsStandardChart.vector_mfderiv (hf : ContDiffOn ℝ ∞ f (Ioo 0 1))
    (hh : ContDiffOn ℝ ∞ h (Ioo 0 1)) (hφ : IsStandardChart s φ) (hz : z ∈ domain φ)
    (hi : param φ z ∈ interiorOpens Space) (μ : Fin 4) :
    vector (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h) ⟨param φ z, hi⟩ (frame φ z μ)) =
      (√(Fin.init z ⬝ᵥ Fin.init z))⁻¹ • (tangent μ -
        ((Fin.init z ⬝ᵥ tangent μ) * (Fin.init z ⬝ᵥ Fin.init z)⁻¹) • (Fin.init z : Fin 3 → ℝ)) := by
  refine (congrArg (EuclideanSpace.equiv (Fin 3) ℝ) ((mfderiv_interiorOpens (F := ambient f h)
    (g := point) (ContinuousLinearMap.fst ℝ _ _) (fun _ => rfl) (x := ⟨param φ z, hi⟩)
    ((contMDiff_ambient hf hh).mdifferentiableAt (by simp))
    (contMDiff_point.mdifferentiableAt (by simp)) (frame φ z μ)).trans
      (hφ.dPoint_dParam hz (Pi.single μ 1)))).trans ?_
  rw [smul_smul, mul_comm (inner ℝ _ _), inner_direction, norm_tangential]
  rfl

/-- **The components of the connection** in a standard chart. -/
theorem connectionIn_fields (hφ : IsStandardChart s φ) (hz : z ∈ domain φ) (hpos : 0 < z 3)
    (i : (bundle G).ι) (μ : Fin 4) : (fields K ht hf hh).connectionIn φ i z μ =
      combination t (connectionVector (Fin.init z) (tangent μ)) := by
  have hi : param φ z ∈ interiorOpens Space := (param_mem_interior_iff hφ.mem hz).2 hpos
  refine (dif_pos hi).trans ((connectionForm_apply t (ambient f h ⟨param φ z, hi⟩)
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h) ⟨param φ z, hi⟩ (frame φ z μ))).trans ?_)
  rw [hφ.vector_mfderiv hf hh hz hi, hφ.vector_ambient hz hi, connectionVector, LinearMap.map_smul₂,
    map_smul, map_sub, map_smul, cross_self, smul_zero, sub_zero, smul_smul,
    ← mul_inv, Real.mul_self_sqrt (hφ.dotProduct_pos hz).le]

/-- **The components of the one-form** in a standard chart. -/
theorem higgsIn_fields (hK : 0 < K) (hsf : ∀ y, f (1 - y) = f y) (hsh : ∀ y, h (1 - y) = -h y)
    (hφ : IsStandardChart s φ) (hz : z ∈ domain φ) (hpos : 0 < z 3) (i : (bundle G).ι) (μ : Fin 4) :
    (fields K ht hf hh).higgsIn φ i z μ =
      combination t (higgsVector K (f (z 3)) (h (z 3)) (Fin.init z) (tangent μ)) := by
  have hi : param φ z ∈ interiorOpens Space := (param_mem_interior_iff hφ.mem hz).2 hpos
  refine (dif_pos hi).trans ((higgsForm_apply t K (ambient f h ⟨param φ z, hi⟩)
    (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h) ⟨param φ z, hi⟩ (frame φ z μ))).trans ?_)
  have h1 : angleForm (ambient f h ⟨param φ z, hi⟩)
      (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h) ⟨param φ z, hi⟩ (frame φ z μ)) =
        s * ((Fin.init z ⬝ᵥ tangent μ) * (Fin.init z ⬝ᵥ Fin.init z)⁻¹) := by
    have hn : number (mfderiv (𝓡∂ 4) 𝓘(ℝ, Ambient) (ambient f h) ⟨param φ z, hi⟩ (frame φ z μ)) =
        (s * ((Fin.init z ⬝ᵥ tangent μ) * (Fin.init z ⬝ᵥ Fin.init z)⁻¹) : ℝ) * Complex.I *
          phase (param φ z) := by
      rw [← inner_direction, ← mul_assoc]
      exact (mfderiv_interiorOpens (F := ambient f h) (g := phase) number (fun _ => rfl)
        ((contMDiff_ambient hf hh).mdifferentiableAt (by simp))
        (contMDiff_phase.mdifferentiableAt (by simp)) (frame φ z μ)).trans
          (hφ.dPhase_dParam hz (Pi.single μ 1))
    have ha : ∀ p w, angleForm p w = (conj (number p) * number w).im := fun p w => by
      simp [angleForm, sub_eq_add_neg]
    refine (ha _ _).trans ((congrArg (fun u => (conj (phase (param φ z)) * u).im) hn).trans ?_)
    rw [mul_left_comm, conj_phase_mul_phase, mul_one, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h2 : f (height (param φ z)) = f (z 3) := by
    rw [hφ.height_param z hz]
    split_ifs
    · rfl
    · exact hsf _
  have h3 : h (height (param φ z)) * s = h (z 3) := by
    rw [hφ.height_param z hz]
    rcases hφ.sign with rfl | rfl
    · rw [if_pos rfl, mul_one]
    · rw [if_neg (by norm_num), hsh, mul_neg_one, neg_neg]
  rw [hφ.vector_mfderiv hf hh hz hi, hφ.vector_ambient hz hi, h1, ← mul_assoc]
  show combination t ((√K)⁻¹ • (f (height (param φ z)) • (√(Fin.init z ⬝ᵥ Fin.init z))⁻¹ • _ +
    (h (height (param φ z)) * s * (Fin.init z ⬝ᵥ tangent μ * (Fin.init z ⬝ᵥ Fin.init z)⁻¹)) •
      (√(Fin.init z ⬝ᵥ Fin.init z))⁻¹ • (Fin.init z : Fin 3 → ℝ))) = _
  rw [h2, h3, higgsVector, Real.sqrt_mul hK.le, mul_inv]
  congr 1
  module

end Components

/-- **The fields are a solution** of the Kapustin–Witten equations when `f' = -f h` and
`h' = -(K + f²)`, with `f` even and `h` odd about `1/2`. -/
theorem isSolution_fields {K : ℝ} (hK : 0 < K)
    (ht : ∀ c, Fintype.linearCombination ℝ t c ∈ Gauge.lieAlgebra G)
    (h01 : t 0 * t 1 - t 1 * t 0 = t 2) (h12 : t 1 * t 2 - t 2 * t 1 = t 0)
    (h20 : t 2 * t 0 - t 0 * t 2 = t 1)
    (hf : ContDiffOn ℝ ∞ f (Ioo 0 1)) (hh : ContDiffOn ℝ ∞ h (Ioo 0 1))
    (hsf : ∀ y, f (1 - y) = f y) (hsh : ∀ y, h (1 - y) = -h y)
    (hf' : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (-(f y * h y)) y)
    (hh' : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt h (-(K + f y ^ 2)) y) :
    IsSolution (metric K hK) orientation (fields K ht hf hh) := by
  refine Checks.KapustinWittenForms.isSolution_of_exists_chart fun i x _ => ?_
  obtain ⟨s, φ, hx, hφ⟩ := exists_isStandardChart (x : Space)
  have hz := coords_mem_domain hx
  have hpos : 0 < coords φ x 3 := (param_mem_interior_iff hφ.mem hz).1 (by
    rw [param_coords hx]; exact x.2)
  refine ⟨φ, coords φ x, hφ.isOrientedChart, ⟨hz, hpos⟩, (param_coords hx).symm, trivial, ?_⟩
  generalize coords φ x = z at hz hpos
  have hD := (isOpen_domain_inter_pos φ).mem_nhds ⟨hz, hpos⟩
  have hA : jet ((fields K ht hf hh).connectionIn φ i) z =
      (fun μ => combination t (connectionVector (Fin.init z) (tangent μ)),
        fun μ ν => combination t (connectionDeriv (Fin.init z) (tangent ν) (tangent μ))) := by
    refine jet_eq (k := fun w μ => combination t (connectionVector (Fin.init w) (tangent μ)))
      (fun ν => ?_) (eventually_of_mem hD fun w hw => funext fun μ =>
        connectionIn_fields hφ hw.1 hw.2 i μ) fun μ ν => ?_
    · exact (contDiffAt_component hφ.mem hz hpos (fun y _ => contDiffWithinAt_formInChartB
        ((fields K ht hf hh).connection.smoothOn i) trivial) ν).differentiableAt (by simp)
    · exact (combination t).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hasDerivAt_connectionVector (hφ.dotProduct_pos hz) (tangent ν) (tangent μ))
  have hH : jet ((fields K ht hf hh).higgsIn φ i) z =
      (fun μ => combination t (higgsVector K (f (z 3)) (h (z 3)) (Fin.init z) (tangent μ)),
        fun μ ν => combination t (higgsCoordDeriv K (f (z 3)) (h (z 3)) (Fin.init z) μ ν)) := by
    refine jet_eq (k := fun w μ => combination t (higgsVector K (f (w 3)) (h (w 3)) (Fin.init w)
        (tangent μ))) (fun ν => ?_) (eventually_of_mem hD fun w hw => funext fun μ =>
      higgsIn_fields hK hsf hsh hφ hw.1 hw.2 i μ) fun μ ν => ?_
    · exact (contDiffAt_component hφ.mem hz hpos (fun y _ => contDiffWithinAt_formInChartB
        ((fields K ht hf hh).higgs.2.1 i) trivial) ν).differentiableAt (by simp)
    · have h0 : z 3 + 0 * (Pi.single μ 1 : Coord) 3 = z 3 := by rw [zero_mul, add_zero]
      have h3 : HasDerivAt (fun r : ℝ => z 3 + r * (Pi.single μ 1 : Coord) 3)
          ((Pi.single μ 1 : Coord) 3) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (one_mul _)
      have hc : ∀ {g : ℝ → ℝ} {g' : ℝ}, HasDerivAt g g' (z 3) →
          HasDerivAt (fun r : ℝ => g (z 3 + r * (Pi.single μ 1 : Coord) 3))
            ((Pi.single μ 1 : Coord) 3 * g') 0 :=
        fun hg => (HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hg) h3).congr_deriv (mul_comm _ _)
      have hy : z 3 ∈ Ioo (0 : ℝ) 1 := ⟨hpos, hφ.lt_one z hz⟩
      have h4 := hasDerivAt_higgsVector hK (hφ.dotProduct_pos hz) (tangent ν) (tangent μ)
        (hc (hf' _ hy)) (hc (hh' _ hy))
      rw [h0] at h4
      exact (combination t).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h4
  show jetEquations (gram (metric K hK) φ z) (divCoeff (gram (metric K hK) φ) (domain φ) z)
    (jet ((fields K ht hf hh).connectionIn φ i) z) (jet ((fields K ht hf hh).higgsIn φ i) z) = 0
  rw [hφ.gram_metric hK hz, hφ.divCoeff_metric hK hz, hA, hH]
  exact jetEquations_eq_zero h01 h12 h20 hK (f (z 3)) (h (z 3)) (hφ.dotProduct_pos hz) rfl

end SphereCircle

end KapustinWitten

end
