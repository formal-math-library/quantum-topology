/-
The dimension of the space of a Heegaard splitting and of the space of its surface.
-/
import Canon.Bridge.Proofs.BHMV.SplittingExistence
import Canon.Bridge.Proofs.BHMV.StateSpaceEquiv
import Canon.Bridge.Proofs.Export.TQFT.SplittingOperators
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Dimension
import Canon.Lemmas.WRT.EmptyVector

/-!
# The dimension of the space of a surface

The state space of the standard handlebody of genus `g` has the dimension of the space of a
Heegaard splitting of genus `g` and that of the vector space `V_p(S)` of a connected surface of
genus `g`.

## Main results

* `FurtherNotions.QuantumAction.finrank_bhmvSpace_eq`: the dimension of the space of a splitting.
* `FurtherNotions.QuantumAction.exists_splitting_finrank_eq`: a connected surface has a Heegaard
  splitting whose space has the dimension of `V_p(S)`.
-/

open scoped Manifold ContDiff
open BordismB Canon Function Module Set Skein.OtherBridge WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : IsPrimitiveRoot (A : ℂ) (2 * p))
include hp hA

/-- The space of a Heegaard splitting of genus `g` is isomorphic to the state space of the
standard handlebody of genus `g`: the latter maps onto it, compatibly with operators that are all
the endomorphisms of the state space. -/
theorem finrank_bhmvSpace_eq {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [IsManifold (𝓡 2) ∞ F] [T2Space F]
    [CompactSpace F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ} (s : HeegaardSplitting oF g) :
    finrank ℂ (BHMVSpace s ℂ A) = finrank ℂ (bhmvStateSpace ℂ A [g]) := by
  have : SecondCountableTopology F :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) F
  obtain ⟨π, -, hπ⟩ := exists_algHom_surjective_of_triple oF ℂ A
    fun L LA LB hL h => exists_isSkeinTriple_of_isKauffmanTriple _ hL
      (isInterior_of_boundarylessManifold LA) (isInterior_of_boundarylessManifold LB) h
  obtain ⟨c, hc, Θ, hΘs, hΘ⟩ := Export.exists_stateSpace_intertwiner s π hπ
  have hA' : IsPrimitiveRoot A (2 * p) := IsPrimitiveRoot.coe_units_iff.1 hA
  have : Module.Finite ℂ (bhmvStateSpace ℂ A [g]) := BHMVPlanar.finite_bhmvStateSpace
    (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * p, by omega, hA'.pow_eq_one⟩)
    (hA'.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)) [g]
  obtain ⟨Φ, hΦs, hΦ⟩ := Export.exists_surjective_algHom_collar hp hA hc
  refine (LinearEquiv.ofBijective Θ ⟨(injective_iff_map_eq_zero Θ).2 fun v hv => ?_,
    hΘs⟩).finrank_eq.symm
  by_contra hv0
  obtain ⟨u, hu⟩ := hΘs (BHMVSpace.mk s ℂ A (Skein.SkeinModule.mk s.lowerOrientation ℂ A ∅))
  obtain ⟨f, hf⟩ := Projective.exists_dual_ne_zero ℂ hv0
  obtain ⟨x, hx⟩ := hΦs ((f v)⁻¹ • f.smulRight u)
  refine s.mk_mk_empty_ne_zero ℂ A (hu.symm.trans ?_)
  have h := hΘ Φ hΦ x v
  rwa [hv, map_zero, hx, LinearMap.smul_apply, LinearMap.smulRight_apply, inv_smul_smul₀ hf,
    eq_comm] at h

/-- A connected surface has a Heegaard splitting whose space has the dimension of the vector space
of the surface. -/
theorem exists_splitting_finrank_eq (S : BordismB.ExtendedSurface)
    [ConnectedSpace S.surface.carrier] :
    ∃ (g : ℕ) (s : HeegaardSplitting S.surface.orientation g),
      finrank ℂ (StateSpace p A S) = finrank ℂ (BHMVSpace s ℂ A) := by
  obtain ⟨θ, hθ⟩ := Classical.axiom_of_choice fun W =>
    ((exists_bhmv_tqft_proved p hp A hA).1 W).exists
  have hS : ConnectedSpace S.toOther.surface.carrier := ‹ConnectedSpace S.surface.carrier›
  have hS' : ConnectedSpace S.toOther.surface.reverse.carrier := ‹ConnectedSpace S.surface.carrier›
  obtain ⟨g, e, he⟩ := StandardSurface.exists_diffeomorph_standardSurface S.toOther.surface
  have : ConnectedSpace (StandardCollar.surface g).carrier :=
    inferInstanceAs (ConnectedSpace (RegularFunction.ZeroSet _))
  obtain ⟨e', he'⟩ := StandardSurface.exists_diffeomorph_of_hasEulerChar
    (S := S.toOther.surface.reverse) (S' := StandardCollar.surface g)
    ((StandardSurface.hasEulerChar_surface g).of_homeomorph e.toHomeomorph.symm)
    (StandardSurface.hasEulerChar_surface g)
  obtain ⟨s⟩ := HeegaardSplitting.nonempty_of_diffeomorph_standardSurface S.surface.orientation e he
  obtain ⟨s'⟩ := HeegaardSplitting.nonempty_of_diffeomorph_standardSurface (-S.surface.orientation)
    e' he'
  obtain ⟨e₁, he₁⟩ := s'.exists_sideDiffeomorph
  obtain ⟨c, hc, -⟩ := s'.exists_isBoundaryCollar he₁
  refine ⟨g, s, ?_⟩
  rw [finrank_bhmvSpace_eq hp hA s, (stateSpaceEquiv hp hA hθ S).finrank_eq]
  exact bhmvSpace.finrank_eq_of_collar (S := S.toOther) hp hA hθ hc

end FurtherNotions.QuantumAction
