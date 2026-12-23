/-
The skein module of a manifold as the Walker-Wang quotient, from an invariant.
-/
import Canon.Lemmas.LatticeConjectures.Modular.LoopNetwork
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Assembly.Descent
import Canon.Lemmas.LatticeConjectures.Skein.GroundQuotient
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Realisation.PushGraph
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The skein module as the quotient of the configurations

Let a chart of a manifold contain the core of a thickened graph and the loops of the plaquettes,
let the graphs of the admissible states span the invariants of the core, let a loop beside a state
act as the loop operator and, in the whole manifold, as its dimension, and let every graph be
moved into the core. If an invariant of all graphs takes the classes of the configurations on the
states, the quotient of the configurations by the ground relations is the skein module.

## Main definitions

* `LatticeConjectures.Skein.stateValue`: a function of graphs at the graph of a configuration.

## Main results

* `LatticeConjectures.Skein.eq_sum_stateValue`: spanning for values in any vector space.
* `LatticeConjectures.Skein.nonempty_groundQuotient_equiv_skeinModule`: the isomorphism.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonSkein
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} (T : FusionTheory M)
  (b : {dir : E → D // Γ.IsBranching dir})
  {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  {θ : 𝟭 C ≅ 𝟭 C}
  {st : ((x : E ⊕ V) → T.SiteBasis Γ x) → InManifold C spaceManifoldOrientation}

open scoped Classical in
/-- The value of a function of graphs at the graph of a configuration, zero unless the
configuration is admissible at every vertex. -/
def stateValue {X : Type*} [Zero X]
    (st : ((x : E ⊕ V) → T.SiteBasis Γ x) → InManifold C spaceManifoldOrientation)
    (f : InManifold C spaceManifoldOrientation → X) (c : (x : E ⊕ V) → T.SiteBasis Γ x) : X :=
  if ∀ v, T.IsAdmissibleAt Γ b.1 c v then f (st c) else 0

/-- Spanning by the states, known for invariants with values in `ℂ`, holds for all values. -/
theorem eq_sum_stateValue {U : Set (ℝ × ℝ × ℝ)}
    {coef : InManifold C spaceManifoldOrientation → ((x : E ⊕ V) → T.SiteBasis Γ x) → ℂ}
    (hspan : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ U f →
      ∀ G, G.support ⊆ U → f G = ∑ c, coef G c • stateValue T b st f c)
    {X : Type*} [AddCommGroup X] [Module ℂ X] {f : InManifold C spaceManifoldOrientation → X}
    (hf : IsRegionInvariant ℂ θ U f) {G : InManifold C spaceManifoldOrientation}
    (hG : G.support ⊆ U) : f G = ∑ c, coef G c • stateValue T b st f c := by
  classical
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, map_sum, sub_eq_zero]
  refine (hspan (φ ∘ f) (hf.map_linear φ) G hG).trans (Finset.sum_congr rfl fun c _ => ?_)
  simp only [stateValue, map_smul, apply_ite φ, map_zero, Function.comp_apply]

variable {P : Type*} (L : PlaquetteCurves Γ P) (B : T.Braiding)
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E']
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E' H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]
  {o : Manifold.Orientation I Y} {G : ThickGraph Γ} {Ω : Set (ℝ × ℝ × ℝ)}
  {chart : ℝ × ℝ × ℝ → Y} {loop : P → M → InManifold C spaceManifoldOrientation}
  {coef : InManifold C spaceManifoldOrientation → ((x : E ⊕ V) → T.SiteBasis Γ x) → ℂ}

/-- The loop relation, known for invariants with values in `ℂ`, holds for all values. -/
theorem eq_sum_loop {U : Set (ℝ × ℝ × ℝ)} {X : Type*} [AddCommGroup X] [Module ℂ X]
    {f : InManifold C spaceManifoldOrientation → X} (hf : IsRegionInvariant ℂ θ U f)
    (hloop : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ U f →
      ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ p s, f (unionGraph (st c) (loop p s)) =
        ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c')
    {c : (x : E ⊕ V) → T.SiteBasis Γ x} (hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v) (p : P) (s : M) :
    f (unionGraph (st c) (loop p s)) =
      ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c' := by
  classical
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, map_sum, sub_eq_zero]
  refine (hloop (φ ∘ f) (hf.map_linear φ) c hc p s).trans (Finset.sum_congr rfl fun c' _ => ?_)
  simp only [stateValue, map_smul, apply_ite φ, map_zero, Function.comp_apply]

/-- A configuration that is not admissible is a ground relation. -/
theorem single_mem_groundRelations {c : (x : E ⊕ V) → T.SiteBasis Γ x}
    (hc : ¬ ∀ v, T.IsAdmissibleAt Γ b.1 c v) :
    EuclideanSpace.single c 1 ∈ groundRelations L T B b := by
  classical
  obtain ⟨v, hv⟩ := not_forall.1 hc
  refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem v ⟨EuclideanSpace.single c 1, ?_⟩)
  ext c'
  simp only [FusionTheory.vertexProj, LinearMap.sub_apply, Module.End.one_apply,
    ContinuousLinearMap.coe_coe, PiLp.sub_apply, PiLp.single_apply, Matrix.ofLp_toEuclideanCLM,
    PiLp.ofLp_single, Matrix.mulVec_diagonal, ite_mul, one_mul, zero_mul, sub_eq_self,
    ite_eq_right_iff]
  intro h
  exact Pi.single_eq_of_ne (fun e : c' = c => hv (e ▸ h)) 1

/-- **The skein module is the quotient of the configurations by the ground relations**, given an
invariant of all graphs with the classes of the configurations as values on the states, graphs
that move into the core, the spanning of the core by the states, and the two values of a loop
beside a state. -/
theorem nonempty_groundQuotient_equiv_skeinModule (hchart : IsSpaceChart o chart Ω)
    (hcore : G.core ⊆ Ω)
    (hspan : ∀ f : InManifold C spaceManifoldOrientation → ℂ,
      IsRegionInvariant ℂ θ G.core f → ∀ K, K.support ⊆ G.core →
        f K = ∑ c, coef K c • stateValue T b st f c)
    (hloop : ∀ f : InManifold C spaceManifoldOrientation → ℂ, IsRegionInvariant ℂ θ Ω f →
      ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ p s, f (unionGraph (st c) (loop p s)) =
        ∑ c', L.loopOp T B b p s (EuclideanSpace.single c 1) c' • stateValue T b st f c')
    (hdisc : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) → ∀ p s,
      skeinModule.mk ℂ θ (pushGraph (o' := o) chart (unionGraph (st c) (loop p s))) =
        (T.qdim s : ℂ) • skeinModule.mk ℂ θ (pushGraph (o' := o) chart (st c)))
    (hreach : ∀ K : InManifold C o, ∃ K₀ : InManifold C spaceManifoldOrientation,
      K₀.support ⊆ G.core ∧ IsLooseIsotopic univ K (pushGraph chart K₀))
    {f : InManifold C o →
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b}
    (hf : IsRegionInvariant ℂ θ univ f)
    (hfst : ∀ c, (∀ v, T.IsAdmissibleAt Γ b.1 c v) →
      f (pushGraph chart (st c)) = Submodule.Quotient.mk (EuclideanSpace.single c 1)) :
    Nonempty ((EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) ⧸ groundRelations L T B b)
      ≃ₗ[ℂ] skeinModule ℂ θ o) := by
  classical
  let bas := (EuclideanSpace.basisFun ((x : E ⊕ V) → T.SiteBasis Γ x) ℂ).toBasis
  have hbas : ∀ c, bas c = EuclideanSpace.single c (1 : ℂ) := fun c => by
    simp [bas]
  let h₀ : InManifold C spaceManifoldOrientation → skeinModule ℂ θ o :=
    fun K => skeinModule.mk ℂ θ (pushGraph chart K)
  have hh₀ : IsRegionInvariant ℂ θ Ω h₀ :=
    (isRegionInvariant_mk (U := univ)).comp_pushGraph hchart.isRegionEmbedding (mapsTo_univ _ _)
  let state := stateValue T b st h₀
  have hdiag : ∀ v (x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) c',
      T.vertexProj Γ b v x c' = if T.IsAdmissibleAt Γ b.1 c' v then x c' else 0 := fun v x c' => by
    simp [FusionTheory.vertexProj, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  have hnot : ∀ v c, ¬ T.IsAdmissibleAt Γ b.1 c v → T.vertexProj Γ b v
      (EuclideanSpace.single c 1) = 0 := fun v c hc => by
    ext c'
    rw [hdiag]
    rcases eq_or_ne c' c with rfl | hne <;> simp [*]
  have hfix : ∀ v c, T.IsAdmissibleAt Γ b.1 c v → T.vertexProj Γ b v
      (EuclideanSpace.single c 1) = EuclideanSpace.single c 1 := fun v c hc => by
    ext c'
    rw [hdiag]
    rcases eq_or_ne c' c with rfl | hne <;> simp [*]
  have hconstr : ∀ x, bas.constr ℂ state x = ∑ c, x c • state c := fun x => by
    rw [Module.Basis.constr_apply_fintype]
    simp [bas]
  refine nonempty_quotient_equiv_skeinModule bas (groundRelations L T B b) state (fun K => ?_) ?_
    hf fun c => ?_
  · obtain ⟨K₀, hK₀, hK⟩ := hreach K
    rw [skeinModule.mk_eq_of_isotopic hK.isotopic]
    change h₀ K₀ ∈ _
    rw [eq_sum_stateValue T b hspan (hh₀.mono hcore) hK₀]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  · refine sup_le (iSup_le fun v => ?_) (iSup_le fun p => iSup_le fun s => ?_) <;>
      rw [LinearMap.range_le_ker_iff] <;> refine bas.ext fun c => ?_
    · simp only [LinearMap.comp_apply, LinearMap.sub_apply, Module.End.one_apply,
        ContinuousLinearMap.coe_coe, hbas, LinearMap.zero_apply]
      by_cases hc : T.IsAdmissibleAt Γ b.1 c v
      · rw [hfix v c hc, sub_self, map_zero]
      · rw [hnot v c hc, sub_zero, ← hbas, Module.Basis.constr_basis]
        exact if_neg fun h => hc (h v)
    · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, ContinuousLinearMap.coe_coe, map_sub, map_smul, LinearMap.zero_apply]
      rw [sub_eq_zero, Module.Basis.constr_basis, hbas, hconstr]
      by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
      · have key := eq_sum_loop T b L B hh₀ hloop hc p s
        rw [← key]
        exact (hdisc c hc p s).trans (congrArg _ (if_pos hc).symm)
      · rw [show state c = 0 from if_neg hc, smul_zero]
        refine Finset.sum_eq_zero fun c' _ => ?_
        by_cases hc' : ∀ v, T.IsAdmissibleAt Γ b.1 c' v
        · obtain ⟨v, hv⟩ := not_forall.1 hc
          have h := DFunLike.congr_fun (PlaquetteCurves.commute_vertexProj_loopOp
            (L := L) (T := T) (B := B)
            (b := b) L.trivalent v p s).eq (EuclideanSpace.single c 1)
          simp only [mul_apply_eq_comp, hnot v c hv, map_zero] at h
          have h' := congrArg (fun x : EuclideanSpace ℂ _ => x c') h
          simp only [hdiag, if_pos (hc' v), PiLp.zero_apply] at h'
          rw [h', zero_smul]
        · rw [show state c' = 0 from if_neg hc', smul_zero]
  · rw [hbas]
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · rw [show state c = _ from if_pos hc]
      exact (hf.lift_mk _).trans (hfst c hc)
    · rw [show state c = 0 from if_neg hc, map_zero, eq_comm, Submodule.Quotient.mk_eq_zero]
      exact single_mem_groundRelations T b L B hc

end LatticeConjectures.Skein
