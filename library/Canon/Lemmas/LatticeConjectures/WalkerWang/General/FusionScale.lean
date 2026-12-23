import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.Modular.FusionVertexWeight
import Canon.Lemmas.LatticeConjectures.Modular.GroundTrace
import Mathlib.LinearAlgebra.Trace

/-!
# The scale between weighted and normalised vertex bases

At a fusion vertex with the legs `a` and `b` and the root `c` the loop operators are written in
the basis weighted by `√(d_a d_b / d_c)` and the nets in normalised splittings. The two differ by
the diagonal change of basis `fusionScale`, which fixes the projection onto admissible
configurations and keeps products and traces.

## Main definitions

* `LatticeConjectures.Modular.fusionWeight`: the product of the weights of the fusion vertices.

## Main results

* `LatticeConjectures.Modular.conjAlgEquiv_fusionScale_toEuclideanCLM`: the entries of a rescaled
  operator.
* `LatticeConjectures.Modular.conjAlgEquiv_fusionScale_apply_single`: the same, vertex by vertex.
* `LatticeConjectures.Modular.conjAlgEquiv_fusionScale_admissibleProjection`: the projection is
  unchanged.
-/

open FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M)
  (b : {dir : E → D // Γ.IsBranching dir})

/-- The weight of the root `r` in the state `y`: one at a splitting root. -/
noncomputable def rootWeight (r : D) (y : Σ a b c, T.V a b c) : ℝ :=
  if b.1 (Γ.edge r) = r then fusionVertexWeight T (y.1, y.2.1, y.2.2.1) else 1

open Classical in
/-- The product of the weights of the fusion vertices of a configuration. -/
noncomputable def fusionWeight (c : (x : E ⊕ V) → T.SiteBasis Γ x) : ℝ :=
  ∏ r ∈ Finset.univ.filter (fun r => Γ.IsRoot b.1 r ∧ b.1 (Γ.edge r) = r),
    fusionVertexWeight T (T.stateLabels Γ b.1 c r)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The weight of a configuration is positive. -/
theorem fusionWeight_pos (c : (x : E ⊕ V) → T.SiteBasis Γ x) : 0 < fusionWeight T b c :=
  Finset.prod_pos fun _ _ =>
    Real.sqrt_pos.2 (div_pos (mul_pos (T.qdim_pos _) (T.qdim_pos _)) (T.qdim_pos _))

open Classical in
/-- The weight of a vertex in the local configuration `l`: that of its fusion root, or one. -/
noncomputable def localFusionWeight (v : V) (l : T.LocalConfig Γ v) : ℝ :=
  ∏ r : {d : D // Γ.vert d = v}, if Γ.IsRoot b.1 r.1 ∧ b.1 (Γ.edge r.1) = r.1 then
    fusionVertexWeight T (l.1 ⟨Γ.rot r.1, (Γ.vert_rot_apply r.1).trans r.2⟩,
      l.1 ⟨Γ.rot (Γ.rot r.1), (Γ.vert_rot_apply _).trans ((Γ.vert_rot_apply r.1).trans r.2)⟩,
      l.1 r)
  else 1

omit [DecidableEq E] [Fintype E] in
/-- The weight of a configuration is the product of the weights of its vertices. -/
theorem fusionWeight_eq_prod (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    fusionWeight T b c = ∏ v, localFusionWeight T b v (localConfig Γ b.1 c v) := by
  classical
  have hd : ∀ d, T.qdim (T.dartLabel Γ c (b.1 (Γ.edge d))) = T.qdim (T.dartLabel Γ c d) := by
    intro d
    by_cases h : b.1 (Γ.edge d) = d
    · rw [h]
    · rw [b.2.dir_edge_eq_flip h, dartLabel_flip, T.qdim_dual]
  rw [fusionWeight, Finset.prod_filter, ← Fintype.prod_fiberwise Γ.vert]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun r _ => ?_
  split_ifs with h
  · simp [fusionVertexWeight, localConfig, stateLabels, h, hd, T.qdim_dual]
  · rfl

omit [Fintype E] [DecidableEq E] [Fintype V] in
/-- The weight of a vertex in a state. -/
theorem localFusionWeight_stateConfig (hΓ : Γ.IsTrivalent) {v : V} {r : D} (hv : Γ.vert r = v)
    (hr : Γ.IsRoot b.1 r) (y : Σ a b c, T.V a b c) :
    localFusionWeight T b v (stateConfig Γ b.1 v y) = rootWeight T b r y := by
  classical
  unfold rootWeight
  obtain ⟨e0, e1, e2⟩ := stateLabel_root b.2 hΓ hr y
  rw [localFusionWeight, Fintype.prod_eq_single ⟨r, hv⟩ fun r' h => if_neg fun hf =>
    h (Subtype.ext (b.2.isRoot_unique hΓ (r'.2.trans hv.symm) hf.1 hr))]
  simp only [hr, true_and]
  split_ifs with ho
  · simp only [firstLeg, secondLeg, ho, if_true] at e1 e2
    simp only [stateConfig, e0, e1, e2]
  · rfl

/-- The diagonal change from normalised to weighted bases. -/
noncomputable def fusionScale : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ≃ₗ[ℂ]
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  (WithLp.linearEquiv 2 ℂ _).trans ((LinearEquiv.piCongrRight fun c =>
    LinearEquiv.smulOfUnit (Units.mk0 ((fusionWeight T b c : ℂ)⁻¹)
      (inv_ne_zero (Complex.ofReal_ne_zero.2 (fusionWeight_pos T b c).ne')))).trans
    (WithLp.linearEquiv 2 ℂ _).symm)

/-- The entry from `c` to `c'` of a rescaled operator is the old one times the weight of `c` over
that of `c'`. -/
theorem conjAlgEquiv_fusionScale_toEuclideanCLM
    (A : Matrix ((x : E ⊕ V) → T.SiteBasis Γ x) ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ) :
    (fusionScale T b).conjAlgEquiv ℂ (Matrix.toEuclideanCLM (𝕜 := ℂ) A).toLinearMap =
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.of fun c' c =>
        ((fusionWeight T b c / fusionWeight T b c' : ℝ) : ℂ) * A c' c)).toLinearMap := by
  refine LinearMap.ext fun w => PiLp.ext fun c' => ?_
  simp only [fusionScale, LinearEquiv.conjAlgEquiv_apply, LinearEquiv.trans_symm,
    LinearEquiv.symm_symm, LinearEquiv.piCongrRight_symm, LinearMap.coe_comp, LinearEquiv.coe_coe,
    ContinuousLinearMap.coe_coe, Function.comp_apply, LinearEquiv.trans_apply,
    WithLp.linearEquiv_apply, AddEquiv.toEquiv_eq_coe, Equiv.toFun_as_coe, EquivLike.coe_coe,
    WithLp.addEquiv_apply, WithLp.linearEquiv_symm_apply, Equiv.invFun_as_coe,
    AddEquiv.coe_toEquiv_symm, WithLp.addEquiv_symm_apply, Matrix.toEuclideanCLM_toLp,
    LinearEquiv.piCongrRight_apply, Matrix.mulVec, dotProduct, map_sum, Complex.ofReal_div,
    Matrix.ofLp_toEuclideanCLM, Matrix.of_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (fusionWeight T b c' : ℂ)⁻¹ • (A c' c *
    (((Units.mk0 ((fusionWeight T b c : ℂ)⁻¹) _)⁻¹ : ℂˣ) • w c : ℂ)) = _
  simp [Units.smul_def]
  ring

/-- An entry of a rescaled operator, with the factor vertex by vertex. -/
theorem conjAlgEquiv_fusionScale_apply_single
    (A : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x))
    (c c' : (x : E ⊕ V) → T.SiteBasis Γ x) :
    ((fusionScale T b).conjAlgEquiv ℂ A.toLinearMap) (EuclideanSpace.single c 1) c' =
      A (EuclideanSpace.single c 1) c' * ∏ v, ((localFusionWeight T b v (localConfig Γ b.1 c v) /
        localFusionWeight T b v (localConfig Γ b.1 c' v) : ℝ) : ℂ) := by
  obtain ⟨A, rfl⟩ : ∃ A', Matrix.toEuclideanCLM (𝕜 := ℂ) A' = A :=
    ⟨(Matrix.toEuclideanCLM (𝕜 := ℂ)).symm A, StarAlgEquiv.apply_symm_apply _ _⟩
  rw [conjAlgEquiv_fusionScale_toEuclideanCLM, ← Complex.ofReal_prod, Finset.prod_div_distrib,
    ← fusionWeight_eq_prod, ← fusionWeight_eq_prod]
  simp [Matrix.mulVec_single, mul_comm]

/-- The change of basis fixes the projection onto admissible configurations. -/
theorem conjAlgEquiv_fusionScale_admissibleProjection :
    (fusionScale T b).conjAlgEquiv ℂ (admissibleProjection T b) = admissibleProjection T b := by
  rw [admissibleProjection, conjAlgEquiv_fusionScale_toEuclideanCLM]
  congr 2
  ext c' c
  rcases eq_or_ne c' c with rfl | h
  · simp [(fusionWeight_pos T b c').ne']
  · simp [Matrix.diagonal_apply_ne _ h]

end LatticeConjectures.Modular
