import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Lemmas.Links2.Proofs.FramedLink.Cores
import Canon.Lemmas.Links2.Proofs.Topology.LoopRepresents
import Canon.Lemmas.Skein.Homotopy.Dense
import Canon.Lemmas.Skein.TraceMap
import Canon.Other.Proofs.Lemmas.Skein.LoopClass
import Canon.Other.Proofs.Skein.TraceMap

/-!
# The trace map at `A = -1`

The proofs speak of a trace map of an oriented manifold `M` whose loops are read through a
continuous map `f` from `M` to a path-connected space `X`: it sends a framed link to the function on
the representations of the fundamental group of `X` that is the product, over the components, of
minus the traces of the loops.  The official trace map `Skein.SkeinModule.traceMap` has values in
the trace functions of the fundamental group of `M` itself.  For a connected oriented
three-manifold without boundary the trace maps of the proofs are the official trace map followed by
the restriction of representations along `f`; for `X = M` and the identity map the two agree.

## Main results

* `Published2.Links.SkeinMinusOne.traceFunctionAlgebra_eq`: the algebras of trace functions.
* `Published2.Links.SkeinMinusOne.isTraceMap_iff`: the trace maps read through a map `f`.
* `Published2.Links.SkeinMinusOne.isTraceMap_id_iff`: the case of the identity.
-/

open CategoryTheory
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published2.Links.SkeinMinusOne

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [BoundarylessManifold I M] [ConnectedSpace M]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
  {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] (f : C(M, X)) {x₀ : M} {x : X}
  (p : Path (f x₀) x) (G : Subgroup SL(2, ℂ))

/-- The inclusion of a group of matrices of determinant one into all matrices. -/
def inclusion : G →* Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.SpecialLinearGroup.coeMonoidHom.comp G.subtype

/-- The two algebras of trace functions are the same. -/
theorem traceFunctionAlgebra_eq (Γ : Type*) [Group Γ] :
    Canon.CharacterVariety.traceFunctionAlgebra Γ G =
      CharacterVariety.traceAlgebra (inclusion G) Γ :=
  rfl

/-- The homomorphism of fundamental groups given by a map and a path from the image of the base
point to a new base point. -/
def mapAlong : FundamentalGroup M x₀ →* FundamentalGroup X x :=
  (FundamentalGroup.fundamentalGroupMulEquivOfPath p).toMonoidHom.comp (FundamentalGroup.map f x₀)

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [PathConnectedSpace X] in
/-- The images of the elements that a closed curve represents are represented by its image. -/
theorem loopRepresents_mapAlong {γ : ℝ → M} {g : FundamentalGroup M x₀}
    (h : Canon.LoopRepresents γ g) : Canon.LoopRepresents (fun t => f (γ t)) (mapAlong f p g) := by
  have h' := (h.mapOfEq f rfl).mulEquivOfPath p
  rwa [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h'

/-- The value of a character is one at conjugate elements. -/
theorem character_eq_of_isConj {Γ : Type*} [Group Γ] (ρ : Γ →* SL(2, ℂ)) {g g' : Γ}
    (h : IsConj g g') :
    Canon.CharacterVariety.character ρ g = Canon.CharacterVariety.character ρ g' := by
  obtain ⟨c, rfl⟩ := isConj_iff.1 h
  simp only [Canon.CharacterVariety.character, map_mul]
  rw [Matrix.SpecialLinearGroup.coe_mul _ (ρ c⁻¹), Matrix.trace_mul_comm,
    ← Matrix.SpecialLinearGroup.coe_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]

variable (x₀) in
/-- The official trace map on the class of a link given by framed curves. -/
theorem exists_traceMap_mk (L : Canon.FramedLink I M) :
    ∃ γ : Fin L.numComponents → FundamentalGroup M x₀,
      (∀ i, Canon.LoopRepresents (L.curve i) (γ i)) ∧ ∀ ρ : FundamentalGroup M x₀ →* G,
        (SkeinModule.traceMap o x₀ (inclusion G) (skeinModuleEquiv o hE ℂ (-1)
          (Canon.SkeinModule.mk o.toOther ℂ (-1) L))).1 ρ =
          ∏ i, -Canon.CharacterVariety.character (G.subtype.comp ρ) (γ i) := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners I M
  obtain ⟨K, hK⟩ := FramedLink.exists_thickens L
  choose c hc using fun i => Skein.Homotopy.exists_loop_of_periodic
    (L.contMDiff_curve i).continuous (L.periodic_curve i)
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x₀ (c i)
  refine ⟨γ, fun i => (Topology.loopRepresents_iff_representsLoop (hc i)).2 (hγ i), fun ρ => ?_⟩
  rw [skeinModuleEquiv_mk o hE ℂ (-1) L K hK.linkClass_eq,
    SkeinModule.traceMap_mk_link o x₀ (inclusion G) (fun g => g.1.det_coe) (hK.hasCores hc) hγ]
  simp only [Finset.prod_apply]
  rfl

/-- **The trace map at `A = -1`.**  Let `M` be a connected oriented three-manifold without boundary
and `f` a continuous map to a path-connected space.  A linear map on the skein module of the proofs
is their trace map read through `f` exactly if its value on a representation `ρ` is the value of the
official trace map on the composition of `ρ` with the homomorphism given by `f`. -/
theorem isTraceMap_iff (ψ : Canon.SkeinModule o.toOther ℂ (-1) →ₗ[ℂ]
      Canon.CharacterVariety.traceFunctionAlgebra (FundamentalGroup X x) G) :
    Canon.IsTraceMap f x ψ ↔ ∀ u (ρ : FundamentalGroup X x →* G), (ψ u).1 ρ =
      (SkeinModule.traceMap o x₀ (inclusion G) (skeinModuleEquiv o hE ℂ (-1) u)).1
        (ρ.comp (mapAlong f p)) := by
  constructor
  · intro h u ρ
    induction u using Canon.SkeinModule.induction_on with
    | h0 => simp only [map_zero]; rfl
    | hadd u v hu hv =>
      simp only [map_add]
      exact congrArg₂ (· + ·) hu hv
    | hmk r L =>
      obtain ⟨γ, hγ, hL⟩ := exists_traceMap_mk o hE x₀ G L
      have h1 := (h L _ (fun i => loopRepresents_mapAlong f p (hγ i)) ρ).trans
        (hL (ρ.comp (mapAlong f p))).symm
      simp only [map_smul]
      exact congrArg (r • ·) h1
  · intro h L g hg ρ
    obtain ⟨γ, hγ, hL⟩ := exists_traceMap_mk o hE x₀ G L
    rw [h, hL]
    exact Finset.prod_congr rfl fun i _ => congrArg Neg.neg (character_eq_of_isConj
      (G.subtype.comp ρ) ((loopRepresents_mapAlong f p (hγ i)).isConj (hg i)))

omit [T2Space M] [SecondCountableTopology M] [ConnectedSpace M] [BoundarylessManifold I M] in
/-- The identity and the constant path give the identity of the fundamental group. -/
theorem mapAlong_id (x : M) : mapAlong (ContinuousMap.id M) (Path.refl x) =
    MonoidHom.id (FundamentalGroup M x) := by
  ext g
  have h1 : FundamentalGroup.map (ContinuousMap.id M) x g = g := by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    rfl
  have h2 : FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (Path.refl x)) = 𝟙 _ := rfl
  show FundamentalGroup.fundamentalGroupMulEquivOfPath (Path.refl x) _ = g
  rw [h1, FundamentalGroup.fundamentalGroupMulEquivOfPath_eq_comp, h2]
  simp

/-- **The trace map of `M` itself.**  For a connected oriented three-manifold without boundary, a
linear map on the skein module of the proofs is their trace map, read through the identity, exactly
if it is the official trace map under the isomorphism of the skein modules. -/
theorem isTraceMap_id_iff [PathConnectedSpace M] (x : M)
    (ψ : Canon.SkeinModule o.toOther ℂ (-1) →ₗ[ℂ]
      Canon.CharacterVariety.traceFunctionAlgebra (FundamentalGroup M x) G) :
    Canon.IsTraceMap (ContinuousMap.id M) x ψ ↔ ∀ u, (ψ u).1 =
      (SkeinModule.traceMap o x (inclusion G) (skeinModuleEquiv o hE ℂ (-1) u)).1 := by
  rw [isTraceMap_iff o hE (ContinuousMap.id M) (Path.refl x) G ψ, mapAlong_id]
  exact forall_congr' fun u => funext_iff.symm

end Published2.Links.SkeinMinusOne
