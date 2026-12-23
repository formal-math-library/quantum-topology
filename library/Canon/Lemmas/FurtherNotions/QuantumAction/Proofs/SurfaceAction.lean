/-
The skeins of a surface act as all the endomorphisms of its vector space.
-/
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.Export.TQFT.CyclicSurjective
import Canon.Bridge.Proofs.QuantumRep.NullRadical
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Dimension
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.RadicalKernel

/-!
# The skeins of a surface and the endomorphisms of its vector space

The skeins of the thickened surface of a connected extended surface `S` act on `V_p(S)` as all the
endomorphisms, and those acting by zero are the radical.  These are also the null skeins, which act
by zero on the state spaces of all the standard handlebodies into whose boundary `S` embeds.

## Main results

* `FurtherNotions.QuantumAction.surjective_surfaceMap`: every endomorphism is the operator of a skein.
* `FurtherNotions.QuantumAction.ker_surfaceMap`: the skeins with operator zero are the radical.
* `FurtherNotions.QuantumAction.mem_nullSkeinIdeal_iff`: the null skeins are the radical.
-/

open scoped Manifold ContDiff
open BordismB Function Module Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) (S : ExtendedSurface)
  [ConnectedSpace S.surface.carrier]

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩

local instance : SecondCountableTopology S.surface.carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _

include hp hA in
/-- The skeins of the thickened surface act on the state space of a standard handlebody as all the
endomorphisms, and the null skeins by zero.  This state space has the dimension of `V_p(S)`. -/
theorem exists_handlebodyAction : Module.Finite ℂ (StateSpace p A S) ∧ ∃ (g : ℕ)
    (ρ : SkeinModule (thickenedOrientation S.surface.orientation) ℂ A →ₗ[ℂ]
      Module.End ℂ (Canon.bhmvStateSpace ℂ A [g])),
    Module.Finite ℂ (Canon.bhmvStateSpace ℂ A [g]) ∧ Surjective ρ ∧
      (∀ x ∈ Canon.QuantumRep.nullSkeinIdeal S.surface.orientation.toOther ℂ A,
        ρ (OtherBridge.skeinAlgebraEquiv ℂ A S.surface.orientation finrank_euclideanSpace_fin x) =
          0) ∧
      finrank ℂ (StateSpace p A S) = finrank ℂ (Canon.bhmvStateSpace ℂ A [g]) := by
  have hA' : IsPrimitiveRoot A (2 * p) := hA ▸ IsPrimitiveRoot.orderOf A
  have hAc : IsPrimitiveRoot (A : ℂ) (2 * p) := IsPrimitiveRoot.coe_units_iff.2 hA'
  obtain ⟨huniq, htheory⟩ := Canon.exists_bhmv_tqft_proved p hp A hAc
  obtain ⟨θ, hθ⟩ := Classical.axiom_of_choice fun W => (huniq W).exists
  have := (htheory θ hθ).1 S.toOther
  have : ConnectedSpace S.toOther.surface.carrier := ‹ConnectedSpace S.surface.carrier›
  have : ConnectedSpace S.toOther.surface.reverse.carrier := ‹ConnectedSpace S.surface.carrier›
  -- the surface and its reverse bound standard handlebodies of the same genus
  obtain ⟨g, e, he⟩ := Canon.StandardSurface.exists_diffeomorph_standardSurface S.toOther.surface
  have : ConnectedSpace (Canon.StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (Canon.RegularFunction.ZeroSet _))
  have hχ := Canon.StandardSurface.hasEulerChar_surface g
  obtain ⟨e', he'⟩ := Canon.StandardSurface.exists_diffeomorph_of_hasEulerChar
    (S := S.toOther.surface.reverse) (S' := Canon.StandardCollar.surface g)
    (hχ.of_homeomorph e.toHomeomorph.symm) hχ
  have hc := (Canon.StandardCollar.isBoundaryCollar g).comp_diffeomorph e he
  have hfin : Module.Finite ℂ (Canon.bhmvStateSpace ℂ A [g]) :=
    Canon.BHMVPlanar.finite_bhmvStateSpace
      (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, hA'.pow_eq_one⟩)
      (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) [g]
  obtain ⟨Φ, hΦs, hΦ⟩ := Export.exists_surjective_algHom_collar hp hAc hc
  let α := OtherBridge.skeinAlgebraEquiv ℂ A S.surface.orientation finrank_euclideanSpace_fin
  refine ⟨Module.Finite.equiv (stateSpaceEquiv hp hAc hθ S).symm, g,
    Φ.toLinearMap ∘ₗ α.symm.toLinearMap, hfin, hΦs.comp α.symm.surjective, fun x hx => ?_,
    (stateSpaceEquiv hp hAc hθ S).finrank_eq.trans (Canon.bhmvSpace.finrank_eq_of_collar hp hAc hθ
      ((Canon.StandardCollar.isBoundaryCollar g).comp_diffeomorph e' he'))⟩
  have h := (Canon.QuantumRep.mem_nullSkeinIdeal _ ℂ A).1 hx S.toOther.surface [g] _ hc id
    contMDiff_id injective_id (Canon.isOrientationPreserving_id _)
  rw [Canon.SkeinAlgebra.map_id_apply] at h
  refine (congrArg Φ (α.symm_apply_apply x)).trans ?_
  rwa [(Canon.existsUnique_algHom_isTQFTOperator ℂ A hc).unique hΦ
    (Canon.isTQFTOperator_bhmvRepresentation ℂ A hc)]

/-- Every endomorphism of `V_p(S)` is the operator of a skein of the thickened surface.  A skein
with operator zero is the same as a skein of the radical, and the same as a null skein. -/
theorem surjective_and_ker_surfaceMap : Surjective (surfaceMap hp hA S) ∧
    LinearMap.ker (surfaceMap hp hA S) =
      QuantumRep.radical (thickenedOrientation S.surface.orientation) A ∧
    ∀ x ∈ Canon.QuantumRep.nullSkeinIdeal S.surface.orientation.toOther ℂ A,
      OtherBridge.skeinAlgebraEquiv ℂ A S.surface.orientation finrank_euclideanSpace_fin x ∈
        QuantumRep.radical (thickenedOrientation S.surface.orientation) A := by
  obtain ⟨_, g, ρ, _, hρ, hnull, hs⟩ := exists_handlebodyAction hp hA S
  have hle : LinearMap.ker (surfaceMap hp hA S) ≤
      QuantumRep.radical (thickenedOrientation S.surface.orientation) A := fun x hx =>
    mem_radical_of_surfaceMap_eq_zero hp hA (LinearMap.mem_ker.1 hx)
  have hle' : QuantumRep.radical (thickenedOrientation S.surface.orientation) A ≤
      LinearMap.ker ρ := fun x hx => by
    obtain ⟨y, rfl⟩ := (OtherBridge.skeinAlgebraEquiv ℂ A S.surface.orientation
      finrank_euclideanSpace_fin).surjective x
    exact hnull y (QuantumRep.mem_nullSkeinIdeal_of_mem_radical _ A hx)
  -- the operators on `V_p(S)` map onto those on the state space of the handlebody
  let φ := ((LinearMap.ker (surfaceMap hp hA S)).liftQ ρ (hle.trans hle')).comp
    (surfaceMap hp hA S).quotKerEquivRange.symm.toLinearMap
  have hφ : ∀ x, φ ((surfaceMap hp hA S).rangeRestrict x) = ρ x := fun x =>
    congrArg ((LinearMap.ker (surfaceMap hp hA S)).liftQ ρ (hle.trans hle'))
      ((surfaceMap hp hA S).quotKerEquivRange_symm_apply_image x _)
  have hφs : Surjective φ := fun T => (hρ T).imp' _ fun x hx => (hφ x).trans hx
  have hdim : finrank ℂ (Module.End ℂ (StateSpace p A S)) =
      finrank ℂ (Module.End ℂ (Canon.bhmvStateSpace ℂ A [g])) := by
    rw [finrank_linearMap, finrank_linearMap, hs]
  have hfin := le_antisymm (Submodule.finrank_le (LinearMap.range (surfaceMap hp hA S)))
    (hdim.trans_le (LinearMap.finrank_le_finrank_of_surjective hφs))
  have hφi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hfin.trans hdim)).2 hφs
  have hker : LinearMap.ker ρ ≤ LinearMap.ker (surfaceMap hp hA S) := fun x hx =>
    LinearMap.mem_ker.2 (congrArg Subtype.val
      (hφi ((hφ x).trans ((LinearMap.mem_ker.1 hx).trans (map_zero φ).symm))))
  exact ⟨LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq hfin),
    le_antisymm hle (hle'.trans hker), fun x hx => hle (hker (hnull x hx))⟩

/-- **All endomorphisms are operators.**  Every endomorphism of `V_p(S)` is the operator of a
skein of the thickened surface. -/
theorem surjective_surfaceMap : Surjective (surfaceMap hp hA S) :=
  (surjective_and_ker_surfaceMap hp hA S).1

/-- **The kernel of the action.**  A skein of the thickened surface has operator zero on `V_p(S)`
exactly when it lies in the radical. -/
theorem ker_surfaceMap : LinearMap.ker (surfaceMap hp hA S) =
    QuantumRep.radical (thickenedOrientation S.surface.orientation) A :=
  (surjective_and_ker_surfaceMap hp hA S).2.1

include hp hA in
/-- **The null skeins of a connected closed surface** are the skeins of the radical. -/
theorem mem_nullSkeinIdeal_iff {x : Canon.SkeinAlgebra S.surface.orientation.toOther ℂ A} :
    x ∈ Canon.QuantumRep.nullSkeinIdeal S.surface.orientation.toOther ℂ A ↔
      OtherBridge.skeinAlgebraEquiv ℂ A S.surface.orientation finrank_euclideanSpace_fin x ∈
        QuantumRep.radical (thickenedOrientation S.surface.orientation) A :=
  ⟨(surjective_and_ker_surfaceMap hp hA S).2.2 x,
    QuantumRep.mem_nullSkeinIdeal_of_mem_radical S.surface.orientation A⟩

end FurtherNotions.QuantumAction
