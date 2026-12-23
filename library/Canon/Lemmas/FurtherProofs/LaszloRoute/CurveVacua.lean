/-
The vacua of a marking are those of its pointed curve.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.ConnectionOperator
import Canon.Lemmas.FurtherProofs.LaszloLoops.Uniformisation
import Canon.Lemmas.FurtherProofs.LaszloRoute.PointedCurves

/-!
# The vacua of a marking as vacua of a pointed curve

On a surface without marked points a pointed curve with one further point has the state space of
one module, that of the weight zero.  If the upper half-plane uniformises the curve, its vacua are
those of the marking, and the operators of the motions are those of the vector fields.

## Main definitions

* `LaszloRoute.stateEquiv`: the state space of one point.

## Main results

* `LaszloRoute.IsUniformisedBy.mem_vacuaFibre_iff`: the vacua.
* `LaszloRoute.stateEquiv_connectionOperator`: the operators.
-/

noncomputable section

open BordismB CFT FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection Filter Function
  LowDimensionalTopology.TwistedHodge LieAlgebra QuantumRep.SUn Set UpperHalfPlane
open scoped Manifold MatrixGroups TensorProduct Topology

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloRoute

/-- On the tensor product of one module an operator on the factor is the operator. -/
theorem subsingletonEquiv_map_update {ι : Type*} [Subsingleton ι] [DecidableEq ι] {s : ι → Type*}
    [∀ i, AddCommGroup (s i)] [∀ i, Module ℂ (s i)] (i : ι) (a : Module.End ℂ (s i))
    (v : ⨂[ℂ] i, s i) :
    PiTensorProduct.subsingletonEquiv (R := ℂ) i
      (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i a) v) =
        a (PiTensorProduct.subsingletonEquiv (R := ℂ) i v) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    simp only [map_smul, PiTensorProduct.map_tprod,
      PiTensorProduct.subsingletonEquiv_apply_tprod, Function.update_self]
  | add x y hx hy => simp only [map_add, hx, hy]

variable {M : MarkedSurface} [IsEmpty M.points]

instance : Unique (PointIndex M 1) where
  default := Sum.inr 0
  uniq i := (Equiv.emptySum M.points (Fin 1)).subsingleton.elim i _

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (l : M.points → Weight N K)

/-- The state space of one further point is the integrable module of weight zero. -/
def stateEquiv : StateSpace hN l 1 ≃ₗ[ℂ] vacuumModule hN K :=
  PiTensorProduct.subsingletonEquiv (R := ℂ)
    (s := fun i : PointIndex M 1 => slModule hN (pointWeight hN l i)) default

/-- The operators of vector fields in the two settings. -/
theorem fieldOperator_zeroWeight (ℓ : LaurentSeries ℂ) :
    fieldOperator hN (K := K) (zeroWeight hN) ℓ = vectorFieldOperator hN K ℓ :=
  rfl

/-- **The connection on the state space of one point** is that of the vector fields. -/
theorem stateEquiv_connectionOperator (ℓ σ : PointIndex M 1 → LaurentSeries ℂ)
    (u : StateSpace hN l 1) :
    stateEquiv hN l (connectionOperator hN l ℓ σ u) =
      vectorFieldOperator hN K (ℓ default) (stateEquiv hN l u) +
        (centralCharge N K / 12 * (σ default * ℓ default).coeff (-1)) • stateEquiv hN l u := by
  have h1 := @subsingletonEquiv_map_update (PointIndex M 1) _ (Classical.decEq _)
    (fun i => slModule hN (pointWeight hN l i)) _ _ default
    (fieldOperator hN (pointWeight hN l default) (ℓ default)) u
  rw [← fieldOperator_zeroWeight, connectionOperator, LinearMap.add_apply, map_add, motionOperator,
    Fintype.sum_unique, Fintype.sum_unique]
  refine congrArg₂ (· + ·) h1 ?_
  rw [LinearMap.smul_apply, map_smul]
  rfl

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {P : ℂ → M.surface.carrier}
  {c : PointedCurve M 1}

omit [IsEmpty M.points] in
/-- A pointed curve with its covering is a uniformised Riemann surface. -/
theorem IsUniformisedBy.isUniformisation (hc : IsUniformisedBy c P)
    (hP : IsSmoothUniformisation M.surface h.range P) :
    LaszloLoops.IsUniformisation (X := c.complexStructure.Curve) h P where
  mdifferentiableAt z := hc.isStructureOf.mdifferentiableAt hP z.im_pos
  injOn z := hP.exists_injOn z.im_pos
  surjective := hP.isQuotientCoveringMap.surjective
  eq_iff z z' := by
    refine eq_comm.trans ((hP.isQuotientCoveringMap.apply_eq_iff_mem_orbit (e₁ := z')
      (e₂ := z)).trans ?_)
    exact ⟨fun ⟨⟨_, y, rfl⟩, e⟩ => ⟨y, e⟩, fun ⟨y, e⟩ => ⟨⟨h y, y, rfl⟩, e⟩⟩

/-- **The vacua of a marking are those of its pointed curve.** -/
theorem IsUniformisedBy.mem_vacuaFibre_iff (hc : IsUniformisedBy c P)
    (hP : IsSmoothUniformisation M.surface h.range P)
    (hcen : h (SurfaceGroupExtension.centre g) = 1) (φ : Module.Dual ℂ (vacuumModule hN K)) :
    φ ∈ vacuaFibre hN K h ↔
      φ ∘ₗ (stateEquiv hN l).toLinearMap ∈ FarTopology.ConformalBlocks.vacua hN c l := by
  have hu := hc.isUniformisation hP
  have hco : ∀ᶠ s in 𝓝 (0 : ℂ), c.coordInv default s = P (Complex.I + s) := by
    have h1 : Tendsto (fun s : ℂ => Complex.I + s) (𝓝 0) (𝓝 Complex.I) :=
      (continuous_const_add Complex.I).tendsto' _ _ (add_zero _)
    have h2 : c.coordDomain default ∈ 𝓝 (P Complex.I) := by
      rw [← hc.point_eq]
      exact (c.insertion.coord default).open_source.mem_nhds (c.insertion.2 default).2.1
    filter_upwards [h1.eventually hc.coord_eq,
      h1.eventually ((hP.continuousAt UpperHalfPlane.I.im_pos).preimage_mem_nhds h2)] with s hs hs'
    have h3 := (c.insertion.coord default).left_inv hs'
    rwa [show c.insertion.coord default (P (Complex.I + s)) = s from
      hs.trans (add_sub_cancel_left _ _)] at h3
  have hexp := hu.mem_expansions_iff (Q := c.insertion) hcen hc.point_eq hco
  have hmap := fun (x : SpecialLinear.sl (Fin N) ℂ) (ℓ : LaurentSeries ℂ) (v : StateSpace hN l 1) =>
    @subsingletonEquiv_map_update (PointIndex M 1) _ (Classical.decEq _)
      (fun i => slModule hN (pointWeight hN l i)) _ _ default
      ((slRep hN (pointWeight hN l default)).toLieHom (AffineLaurent.loop _ _ (ℓ ⊗ₜ x))) v
  rw [FarTopology.ConformalBlocks.vacua, Submodule.mem_dualAnnihilator, vacuaFibre,
    Submodule.mem_dualAnnihilator]
  refine (Submodule.span_le (p := LinearMap.ker φ)).trans (Iff.trans ?_
    (Submodule.span_le (p := LinearMap.ker (φ ∘ₗ (stateEquiv hN l).toLinearMap))).symm)
  constructor
  · rintro hφ _ ⟨x, F, ℓ, v, hF, hℓ, rfl⟩
    obtain ⟨f, hf, hfc⟩ := (hexp ℓ).1 ⟨F, hF, hℓ⟩
    change φ (stateEquiv hN l _) = 0
    rw [Fintype.sum_unique]
    refine (congrArg φ (hmap x (ℓ default) v)).trans ?_
    exact hφ ⟨x, f, ℓ default, _, hf, hfc, rfl⟩
  · rintro hφ _ ⟨x, f, ℓ, u, hf, hfc, rfl⟩
    obtain ⟨F, hF, hFc⟩ := (hexp fun _ => ℓ).2 ⟨f, hf, hfc⟩
    have h3 : φ (stateEquiv hN l _) = 0 :=
      hφ ⟨x, F, fun _ => ℓ, (stateEquiv hN l).symm u, hF, hFc, rfl⟩
    rw [Fintype.sum_unique] at h3
    have h4 := (congrArg φ (hmap x ℓ ((stateEquiv hN l).symm u))).symm.trans h3
    rwa [show PiTensorProduct.subsingletonEquiv default ((stateEquiv hN l).symm u) = u from
      (stateEquiv hN l).apply_symm_apply u] at h4

end LaszloRoute

end
