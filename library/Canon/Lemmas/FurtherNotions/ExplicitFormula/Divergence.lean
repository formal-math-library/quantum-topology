/-
The divergence of a vector field: a derivation over the functions, zero on Hamiltonian fields.
-/
import Canon.Lemmas.Manifold.FrameCommutator
import Canon.Lemmas.FurtherNotions.ExplicitFormula.KahlerMetric

/-!
# The divergence of a vector field on a Kähler manifold

The divergence is the trace of the Levi-Civita derivative.  It is a derivation over the functions,
and it vanishes where the field is Hamiltonian for the form of a Kähler structure.

## Main results

* `FurtherNotions.ExplicitFormula.divergence_sum_smul`: the derivation rule.
* `FurtherNotions.ExplicitFormula.divergence_eq_zero`: Hamiltonian fields.
-/

open Bundle Filter Module VectorField
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.ExplicitFormula

/-- An operator which is skew for a nondegenerate alternating form has trace zero. -/
theorem trace_eq_zero_of_symm {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hB : ∀ v, (∀ w, B v w = 0) → v = 0) (hs : ∀ v w, B v w = -B w v)
    {A : V →ₗ[ℝ] V} (hA : ∀ v w, B (A v) w = B (A w) v) : LinearMap.trace ℝ V A = 0 := by
  let e : V ≃ₗ[ℝ] Dual ℝ V := B.linearEquivOfInjective
    ((injective_iff_map_eq_zero B).2 fun v hv => hB v fun w => congrArg (fun f => f w) hv)
    Subspace.dual_finrank_eq.symm
  have he : ∀ v, e v = B v := fun _ => rfl
  have h1 : e.conj A = -Dual.transpose (R := ℝ) A := by
    refine LinearMap.ext fun f => ?_
    obtain ⟨v, rfl⟩ := e.surjective f
    refine LinearMap.ext fun w => ?_
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply, he, hA, hs]
    rfl
  have h2 := LinearMap.trace_conj' A e
  have h3 : LinearMap.trace ℝ (Dual ℝ V) (e.conj A) = -LinearMap.trace ℝ V A :=
    (congrArg _ h1).trans ((map_neg _ _).trans (congrArg Neg.neg (LinearMap.trace_transpose' A)))
  linarith

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M]
  [IsManifold (𝓡 m) ∞ M] {γ : ContMDiffRiemannianMetric (𝓡 m) ∞ (EuclideanSpace ℝ (Fin m))
    (fun x : M => TangentSpace (𝓡 m) x)} {x : M}

/-- The Levi-Civita derivative of a combination of vector fields. -/
theorem leviCivita_sum_smul {ι : Type*} [Fintype ι] {b : ι → M → ℝ}
    {X : ι → Π x : M, TangentSpace (𝓡 m) x} {Y : Π x : M, TangentSpace (𝓡 m) x}
    (hb : ∀ i, MDifferentiableAt (𝓡 m) 𝓘(ℝ) (b i) x)
    (hX : ∀ i, MDifferentiableAt (𝓡 m) (𝓡 m).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 m) M)) x)
    (hY : ∀ᶠ y in 𝓝 x, Y y = ∑ i, b i y • X i y) (v : TangentSpace (𝓡 m) x) :
    Manifold.leviCivita γ Y x v = ∑ i, ((id (mfderiv (𝓡 m) 𝓘(ℝ) (b i) x v) : ℝ) • X i x +
      b i x • Manifold.leviCivita γ (X i) x v) := by
  set z₀ := extChartAt (𝓡 m) x x with hz₀
  have hx : (extChartAt (𝓡 m) x).symm z₀ = x := extChartAt_to_inv x
  have hXd : ∀ i, DifferentiableAt ℝ (Manifold.leviCivita.chartField (X i) x) z₀ := fun i =>
    Manifold.leviCivita.differentiableAt_chartField (hX i)
  have hbd : ∀ i, DifferentiableAt ℝ (fun z => b i ((extChartAt (𝓡 m) x).symm z)) z₀ ∧
      ∀ v, (id (mfderiv (𝓡 m) 𝓘(ℝ) (b i) x v) : ℝ) =
        fderiv ℝ (fun z => b i ((extChartAt (𝓡 m) x).symm z)) z₀ v := fun i => by
    have h := (mdifferentiableAt_iff _ _).1 (hb i)
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, ModelWithCorners.range_eq_univ, differentiableWithinAt_univ] at h
    refine ⟨h.2, fun v => ?_⟩
    rw [(hb i).mfderiv]
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp, ModelWithCorners.range_eq_univ, fderivWithin_univ]
    rfl
  have h1 : Manifold.leviCivita.chartField Y x =ᶠ[𝓝 z₀] fun z =>
      ∑ i, b i ((extChartAt (𝓡 m) x).symm z) • Manifold.leviCivita.chartField (X i) x z := by
    have h2 : Tendsto (extChartAt (𝓡 m) x).symm (𝓝 z₀) (𝓝 x) := by
      have h3 := continuousAt_extChartAt_symm (I := 𝓡 m) x
      rwa [ContinuousAt, ← hz₀, hx] at h3
    filter_upwards [h2.eventually hY] with z hz
    refine (congrArg (tangentCoordChange (𝓡 m) ((extChartAt (𝓡 m) x).symm z) x
      ((extChartAt (𝓡 m) x).symm z)) hz).trans ?_
    refine (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _)
  have h2 : fderiv ℝ (Manifold.leviCivita.chartField Y x) z₀ v = ∑ i,
      ((id (mfderiv (𝓡 m) 𝓘(ℝ) (b i) x v) : ℝ) • (show EuclideanSpace ℝ (Fin m) from X i x) +
        b i x • fderiv ℝ (Manifold.leviCivita.chartField (X i) x) z₀ v) := by
    have h3 : HasFDerivAt (fun z => ∑ i, b i ((extChartAt (𝓡 m) x).symm z) •
        Manifold.leviCivita.chartField (X i) x z) _ z₀ := HasFDerivAt.fun_sum fun i _ =>
      (hbd i).1.hasFDerivAt.smul (hXd i).hasFDerivAt
    refine (congrArg (fun L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) => L v)
      (h1.fderiv_eq.trans h3.fderiv)).trans ?_
    refine (sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hbd i).2]
    exact (add_comm _ _).trans (congrArg₂ (fun u w : EuclideanSpace ℝ (Fin m) => u + w)
      (congrArg (fderiv ℝ (fun z => b i ((extChartAt (𝓡 m) x).symm z)) z₀ v • ·)
        (Manifold.leviCivita.chartField_self (X i) x))
      (congrArg (fun q => b i q • fderiv ℝ (Manifold.leviCivita.chartField (X i) x) z₀ v) hx))
  have h3 : Riemannian.christoffel (Manifold.leviCivita.chartMetric γ x) z₀ v (Y x) =
      ∑ i, b i x • Riemannian.christoffel (Manifold.leviCivita.chartMetric γ x) z₀ v (X i x) :=
    (congrArg (Riemannian.christoffelCLM (Manifold.leviCivita.chartMetric γ x) z₀ v)
      hY.self_of_nhds).trans
        ((map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ => map_smul _ _ _))
  refine (congrArg₂ (fun u w : EuclideanSpace ℝ (Fin m) => u + w) h2 h3).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [add_assoc, ← smul_add]
  rfl

/-- **The divergence is a derivation** over the functions. -/
theorem divergence_sum_smul {ι : Type*} [Fintype ι] {b : ι → M → ℝ}
    {X : ι → Π x : M, TangentSpace (𝓡 m) x} {Y : Π x : M, TangentSpace (𝓡 m) x}
    (hb : ∀ i, MDifferentiableAt (𝓡 m) 𝓘(ℝ) (b i) x)
    (hX : ∀ i, MDifferentiableAt (𝓡 m) (𝓡 m).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 m) M)) x)
    (hY : ∀ᶠ y in 𝓝 x, Y y = ∑ i, b i y • X i y) :
    ∑ k : Fin m, EuclideanSpace.proj (𝕜 := ℝ) k
        (Manifold.leviCivita γ Y x (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin m))) =
      ∑ i, ((id (mfderiv (𝓡 m) 𝓘(ℝ) (b i) x (X i x)) : ℝ) +
        b i x * ∑ k : Fin m, EuclideanSpace.proj (𝕜 := ℝ) k (Manifold.leviCivita γ (X i) x
          (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin m)))) := by
  have h1 : ∀ k : Fin m, EuclideanSpace.proj (𝕜 := ℝ) k
        (Manifold.leviCivita γ Y x (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin m))) =
      ∑ i, ((id (mfderiv (𝓡 m) 𝓘(ℝ) (b i) x
          (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin m))) : ℝ) *
            EuclideanSpace.proj (𝕜 := ℝ) k (X i x) +
        b i x * EuclideanSpace.proj (𝕜 := ℝ) k (Manifold.leviCivita γ (X i) x
          (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin m)))) := fun k =>
    (congrArg (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
      (leviCivita_sum_smul hb hX hY _)).trans (map_sum _ _ _)
  rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_add_distrib, Finset.mul_sum]
  have h2 : (X i x : EuclideanSpace ℝ (Fin m)) = ∑ k : Fin m,
      (EuclideanSpace.proj (𝕜 := ℝ) k (X i x) : ℝ) •
        (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin m)) :=
    ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (X i x)).symm.trans
      (Finset.sum_congr rfl fun k _ => by rw [EuclideanSpace.basisFun_apply]; rfl)
  refine congrArg (· + _) (((congrArg (show EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ from
    mfderiv (𝓡 m) 𝓘(ℝ) (b i) x) h2).trans (map_sum _ _ _)).trans
      (Finset.sum_congr rfl fun k _ => (map_smul _ _ _).trans (mul_comm _ _))).symm

section Kahler

variable [T2Space M] {Ω : Π x : M, TangentSpace (𝓡 m) x →L[ℝ] TangentSpace (𝓡 m) x →L[ℝ] ℝ}
  {K : Manifold.KahlerStructure (𝓡 m) Ω} (D : Manifold.KahlerConnection K)

include D

/-- The form of a Kähler structure is parallel. -/
theorem mfderiv_form {Y Z : Π x : M, TangentSpace (𝓡 m) x}
    (hY : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 m) M))
    (hZ : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Z x⟩ : TangentBundle (𝓡 m) M))
    (v : TangentSpace (𝓡 m) x) :
    (id (mfderiv (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Y y) (Z y)) x v) : ℝ) =
      Ω x (D.cov Y x v) (Z x) + Ω x (Y x) (D.cov Z x v) := by
  have h1 := D.cov_metric Y (fun y => K.J y (Z y)) hY (K.contMDiff_J Z hZ) x v
  have e : (fun y => Ω y (Y y) (K.J y (K.J y (Z y)))) = -fun y => Ω y (Y y) (Z y) :=
    funext fun y => by
      rw [K.J_J, map_neg]
      rfl
  have h2 : (id (mfderiv (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Y y) (K.J y (K.J y (Z y)))) x v) : ℝ) =
      -(id (mfderiv (𝓡 m) 𝓘(ℝ) (fun y => Ω y (Y y) (Z y)) x v) : ℝ) := by
    rw [e, mfderiv_neg]
    rfl
  have h3 := h2.symm.trans h1
  rw [K.J_J, D.cov_J Z hZ, K.J_J, map_neg, map_neg] at h3
  linarith

/-- The derivative of a Hamiltonian field is skew for the form. -/
theorem form_cov_symm {H : M → ℝ} (hH : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ H)
    {X : Π x : M, TangentSpace (𝓡 m) x}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
    (hXH : ∀ᶠ y in 𝓝 x, ∀ v, Ω y (X y) v = mfderiv (𝓡 m) 𝓘(ℝ) H y v) (v w : TangentSpace (𝓡 m) x) :
    Ω x (D.cov X x v) w = Ω x (D.cov X x w) v := by
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 m) v
  obtain ⟨W, hW, rfl⟩ := exists_contMDiff_vectorField_eq (𝓡 m) w
  let Z : Bool → Π x : M, TangentSpace (𝓡 m) x := fun b => bif b then W else V
  have hZ : ∀ b, ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, Z b x⟩ : TangentBundle (𝓡 m) M) :=
    fun b => by
      cases b
      exacts [hV, hW]
  have h1 := Manifold.mfderiv_mlieBracket_apply hZ false true hH x
  have h2 : ∀ {V W : Π x : M, TangentSpace (𝓡 m) x},
      ContMDiff (𝓡 m) (𝓡 m).tangent ∞ (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 m) M)) →
      (id (mfderiv (𝓡 m) 𝓘(ℝ) (fun y => (id (mfderiv (𝓡 m) 𝓘(ℝ) H y (V y)) : ℝ)) x (W x)) : ℝ) =
        Ω x (D.cov X x (W x)) (V x) + Ω x (X x) (D.cov V x (W x)) := fun {V W} hV => by
    rw [← mfderiv_form D hX hV]
    have h3 : (fun y => (id (mfderiv (𝓡 m) 𝓘(ℝ) H y (V y)) : ℝ)) =ᶠ[𝓝 x] fun y =>
        Ω y (X y) (V y) := by
      filter_upwards [hXH] with y hy
      exact (hy (V y)).symm
    rw [h3.mfderiv_eq]
    rfl
  have h3 := (D.cov.torsion_eq_zero_iff.1 D.torsion_eq_zero)
    (hV.mdifferentiableAt (x := x) (by simp)) (hW.mdifferentiableAt (by simp))
  have h4 := hXH.self_of_nhds (mlieBracket (𝓡 m) V W x)
  have h5 : (id (mfderiv (𝓡 m) 𝓘(ℝ) H x (mlieBracket (𝓡 m) V W x)) : ℝ) =
    Ω x (D.cov X x (V x)) (W x) + Ω x (X x) (D.cov W x (V x)) -
      (Ω x (D.cov X x (W x)) (V x) + Ω x (X x) (D.cov V x (W x))) :=
    h1.trans (congrArg₂ (fun a b : ℝ => a - b) (h2 hW) (h2 hV))
  have h6 : Ω x (X x) (D.cov W x (V x)) - Ω x (X x) (D.cov V x (W x)) =
      (id (mfderiv (𝓡 m) 𝓘(ℝ) H x (mlieBracket (𝓡 m) V W x)) : ℝ) :=
    (map_sub (Ω x (X x)) _ _).symm.trans ((congrArg (Ω x (X x)) h3).trans h4)
  linarith

/-- **A Hamiltonian field has no divergence.** -/
theorem divergence_eq_zero {c : ℝ} (hγ : ∀ x X Y, γ.inner x X Y = c * Ω x X (K.J x Y)) {H : M → ℝ}
    (hH : ContMDiff (𝓡 m) 𝓘(ℝ) ∞ H) {X : Π x : M, TangentSpace (𝓡 m) x}
    (hX : ContMDiff (𝓡 m) (𝓡 m).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 m) M))
    (hXH : ∀ᶠ y in 𝓝 x, ∀ v, Ω y (X y) v = mfderiv (𝓡 m) 𝓘(ℝ) H y v) :
    ∑ k : Fin m, EuclideanSpace.proj (𝕜 := ℝ) k (Manifold.leviCivita γ X x
      (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin m))) = 0 := by
  let A : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := D.cov X x
  let B : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ := Ω x
  have h1 : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin m)) A = 0 :=
    trace_eq_zero_of_symm (B := B.toLinearMap₁₂) (fun v hv => by
      by_contra hne
      exact (K.Ω_pos x v hne).ne' (hv _)) (K.form_swap x) (form_cov_symm D hH hX hXH)
  rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin m) ℝ).toBasis] at h1
  refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) h1
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  refine (congrArg (EuclideanSpace.proj (𝕜 := ℝ) k : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ)
    (leviCivita_eq hγ D hX x _)).trans ?_
  rw [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  rfl

end Kahler

end FurtherNotions.ExplicitFormula
