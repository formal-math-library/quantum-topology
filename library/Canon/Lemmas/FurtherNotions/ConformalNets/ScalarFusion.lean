/-
Connes fusion over scalars as the tensor product of Hilbert spaces.
-/
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialOperations
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-!
# Connes fusion over scalars

Over an algebra of scalars the Connes fusion of two bimodules contains the tensor product of their
Hilbert spaces as a dense subspace, and the map of fusions that two operators induce is their
tensor product on it.

## Main definitions

* `VonNeumannAlgebra.IsScalar.tensorIsometry`: the tensor product in the fusion.

## Main results

* `VonNeumannAlgebra.IsScalar.denseRange_tensorIsometry`: it is dense.
* `FieldTheoryResults.ConformalNets.IsConnesFusionMap.tensor`: maps of fusions are tensor products.
-/

open scoped InnerProductSpace TensorProduct ComplexOrder

noncomputable section

namespace VonNeumannAlgebra.IsScalar

variable {H K L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
  {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {T : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

/-- The bounded vector through a vector is linear in that vector. -/
def vectorₗ (hN : IsScalar N) (T : StandardForm N) (X : Bimodule M N) (v : T.space) :
    X.space →ₗ[ℂ] T.boundedVectors X where
  toFun := hN.vector T X v
  map_add' x y := Subtype.ext (ContinuousLinearMap.ext fun _ => smul_add _ x y)
  map_smul' c x := Subtype.ext (ContinuousLinearMap.ext fun _ => smul_comm _ c x)

/-- The bounded vector through `x` has the value `x` at the unit vector used. -/
theorem vector_apply_self (hN : IsScalar N) {v : T.space} (hv : ‖v‖ = 1) (x : X.space) :
    (hN.vector T X v x).1 v = x := by
  rw [vector_apply, inner_self_eq_one_of_norm_eq_one hv, one_smul]

/-- Every bounded vector is the one through its value at a unit vector. -/
theorem eq_vector (hN : IsScalar N) {v : T.space} (hv : ‖v‖ = 1) (ξ : T.boundedVectors X) :
    ξ = hN.vector T X v (ξ.1 v) :=
  Subtype.ext (ContinuousLinearMap.ext fun w => by
    rw [vector_apply, ← map_smul, ← hN.eq_inner_smul T hv])

/-- **The tensor product of Hilbert spaces in a Connes fusion over scalars.** -/
def tensorIsometry (hN : IsScalar N) (R : RelativeTensorProduct T X Y) (v : T.space)
    (hv : ‖v‖ = 1) : X.space ⊗[ℂ] Y.space →ₗᵢ[ℂ] R.toBimodule.space :=
  LinearMap.isometryOfInner (TensorProduct.lift (R.tmulₗ.comp (hN.vectorₗ T X v))) fun s t => by
    induction s with
    | zero => simp
    | add a b ha hb => rw [map_add, inner_add_left, inner_add_left, ha, hb]
    | tmul x y =>
      induction t with
      | zero => simp
      | add a b ha hb => rw [map_add, inner_add_right, inner_add_right, ha, hb]
      | tmul x' y' =>
        rw [TensorProduct.inner_tmul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
        refine (hN.inner_tmul R hv _ _ y y').trans ?_
        rw [vectorₗ, LinearMap.coe_mk, AddHom.coe_mk, hN.vector_apply_self hv,
          hN.vector_apply_self hv]

/-- **It is dense.** -/
theorem denseRange_tensorIsometry (hN : IsScalar N) (R : RelativeTensorProduct T X Y)
    {v : T.space} (hv : ‖v‖ = 1) : DenseRange (hN.tensorIsometry R v hv) := by
  refine R.dense_span.mono
    ((Submodule.span_le (p := (hN.tensorIsometry R v hv).toLinearMap.range)).2 ?_)
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  exact ⟨ξ.1 v ⊗ₜ η, congrArg (R.tmul · η) (hN.eq_vector hv ξ).symm⟩

/-- The cone of a standard form of scalars has only one unit vector. -/
theorem eq_of_mem_cone (hN : IsScalar N) (T : StandardForm N) {e e' : T.space} (he : e ∈ T.cone)
    (he' : e' ∈ T.cone) (hn : ‖e‖ = 1) (hn' : ‖e'‖ = 1) : e' = e := by
  have hc : (0 : ℂ) ≤ ⟪e, e'⟫_ℂ := by
    rw [T.cone_eq] at he
    exact he _ he'
  have hz : ‖⟪e, e'⟫_ℂ‖ = 1 := by
    have h := congrArg norm (hN.eq_inner_smul T hn e')
    rw [norm_smul, hn, mul_one, hn'] at h
    exact h.symm
  rw [hN.eq_inner_smul T hn e', ← Complex.norm_of_nonneg' hc, hz, Complex.ofReal_one, one_smul]

end VonNeumannAlgebra.IsScalar

namespace FieldTheoryResults.ConformalNets

open VonNeumannAlgebra

variable {M M' N P P' : VonNeumannAlgCat.{0}}

/-- A canonical unitary of a standard form of scalars is the identity. -/
theorem IsCanonicalUnitary.eq_self (hN : IsScalar N.alg) {S : StandardForm N.alg}
    {σ : NormalStarAlgHom N.alg N.alg} {W : S.space ≃ₗᵢ[ℂ] S.space}
    (h : IsCanonicalUnitary S S σ W) {e : S.space} (he : e ∈ S.cone) (hn : ‖e‖ = 1)
    (v : S.space) : W v = v := by
  rw [hN.eq_inner_smul S hn v, map_smul,
    hN.eq_of_mem_cone S he ((h.2 e).1 he) hn ((W.norm_map e).trans hn)]

/-- **Over scalars the map of Connes fusions is the tensor product of the operators.** -/
theorem IsConnesFusionMap.tensor (hN : IsScalar N.alg) {S : StandardForm N.alg}
    {X : Bimodule M.alg N.alg} {Y : Bimodule N.alg P.alg} {X' : Bimodule M'.alg N.alg}
    {Y' : Bimodule N.alg P'.alg} {L L' : Type} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] {σ : NormalStarAlgHom N.alg N.alg}
    {R : RelativeTensorProduct S X Y} {U : R.toBimodule.space ≃ₗᵢ[ℂ] L}
    {R' : RelativeTensorProduct S X' Y'} {U' : R'.toBimodule.space ≃ₗᵢ[ℂ] L'}
    {f : X.space →L[ℂ] X'.space} {g : Y.space →L[ℂ] Y'.space} {T : L →L[ℂ] L'}
    (h : IsConnesFusionMap σ R U R' U' f g T) {e : S.space} (he : e ∈ S.cone) (hn : ‖e‖ = 1)
    (z : X.space ⊗[ℂ] Y.space) :
    T (U (hN.tensorIsometry R e hn z)) =
      U' (hN.tensorIsometry R' e hn (TensorProduct.map f.toLinearMap g.toLinearMap z)) := by
  obtain ⟨W, hT⟩ := h
  induction z with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul x y =>
    refine U'.symm.injective ((hT.map_tmul _ (hN.vector S X' e (f x)) y fun v => ?_).trans
      (U'.symm_apply_apply _).symm)
    rw [hT.isCanonicalUnitary.eq_self hN he hn]
    exact (map_smul f _ x).symm

end FieldTheoryResults.ConformalNets

end
