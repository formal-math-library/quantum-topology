/-
The endomorphisms of the space of a Heegaard splitting.
-/
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyBordism
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SplittingSpace
import Canon.Lemmas.FurtherNotions.QuantumAction.SplittingSurface
import Canon.Lemmas.QuantumRep.RepTransport
import Canon.Lemmas.Skein.AlgebraMap
import Canon.Surface.MappingClassGroup

/-!
# The operators of links on the space of a splitting

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  The space of the splitting is
the vector space `V_p(S)` of an extended surface `S` diffeomorphic to `F`.  So the operators of
framed links of `F × ℝ` span its endomorphisms, and an automorphism is determined up to a scalar by
the images of these operators.

## Main results

* `FurtherNotions.QuantumAction.span_range_skeinOperator_eq_top`: the operators of links span.
* `FurtherNotions.QuantumAction.mk_eq_mk_of_comp_skeinOperator`: uniqueness up to a scalar.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.ColouredCylinder

noncomputable section

namespace FurtherNotions.QuantumAction

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)
  {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)

/-- **Two implementers of a diffeomorphism agree up to a scalar.**  Suppose that the operators of
framed links span the endomorphisms of the space of the splitting.  Two automorphisms of the space
which carry the operator of every framed link to that of its image under `f × id` have the same
class modulo scalars. -/
theorem mk_eq_mk_of_comp_skeinOperator
    (hspan : Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤)
    (f : Surface.diffeoGroup oF (∅ : Set F)) {T T' : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (h : ∀ U ∈ ({T, T'} : Set (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)),
      ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
          U.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
            skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ
              U.toLinearMap) :
    (QuotientGroup.mk T : (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)) = QuotientGroup.mk T' := by
  have := s.t2Space
  have hf := Surface.contMDiff_of_mem_diffeoGroup f.2
  have hconj : ∀ U ∈ ({T, T'} : Set (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)),
      ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
        (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
          LinearEquiv.conjAlgAut ℂ _ U
            (skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) =
              skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') :=
    fun U hU L L' hL => by
      rw [LinearEquiv.conjAlgAut_apply, ← LinearMap.comp_assoc, h U hU L L' hL,
        LinearMap.comp_assoc, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
      rfl
  rw [QuotientGroup.eq, LinearEquiv.mem_center_iff, ← LinearEquiv.conjAlgAut_eq_one_iff, map_mul,
    map_inv, inv_mul_eq_one]
  refine AlgEquiv.toLinearMap_injective (LinearMap.ext_on_range hspan fun L => ?_)
  have hL := FramedLink.coe_map (hf.prodMap contMDiff_id)
    ((f : F ≃ₜ F).injective.prodMap injective_id)
    (preserves_prodMap_id_of_contMDiff hf f.2.1.1.2.2) L
  exact (hconj T (by simp) L _ hL).trans (hconj T' (by simp) L _ hL).symm

include hp hA

/-- The operators of skeins are all endomorphisms of the space of the splitting, and only the skeins
of the radical act by zero. -/
theorem exists_skeinOperator_eq_and_mem_radical :
    (∀ T : Module.End ℂ (BHMVSpace s ℂ A), ∃ x, skeinOperator s ℂ A x = T) ∧
      ∀ x : SkeinAlgebra oF ℂ A, skeinOperator s ℂ A x = 0 →
        x ∈ QuantumRep.radical (thickenedOrientation oF) A := by
  obtain ⟨-, hS, -⟩ := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero
  have : ConnectedSpace F := hS
  have := s.t2Space
  obtain ⟨S, e, he⟩ := s.exists_extendedSurface
  have : ConnectedSpace S.surface.carrier := e.surjective.connectedSpace e.continuous
  obtain ⟨H, -, ι, ε, -, -, -, -, -, -, hι, hε, hcol⟩ := exists_handlebody_isInside s S.surface he
  obtain ⟨Θ, -, hΘ⟩ := exists_linearEquiv_of_collar s hp hA he hε
    (H := (⟨H, 0⟩ : ExtendedBordismB ExtendedSurface.empty S)) hι hcol
  refine ⟨fun T => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ := surjective_surfaceMap hp hA S (Θ.conj T)
    obtain ⟨x, rfl⟩ := (SkeinModule.mapEquiv (R := ℂ) (A := A)
      (e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)) (preserves_prodMap_id he)).surjective y
    refine ⟨x, LinearMap.ext fun v => Θ.injective ?_⟩
    refine (LinearMap.congr_fun (hΘ x) v).symm.trans ((LinearMap.congr_fun hy (Θ v)).trans ?_)
    rw [LinearEquiv.conj_apply_apply, Θ.symm_apply_apply]
  · refine (QuantumRep.map_mem_radical_iff (e.prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))
      (preserves_prodMap_id he)).1 ?_
    rw [← ker_surfaceMap hp hA S, LinearMap.mem_ker]
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := Θ.surjective w
    refine (LinearMap.congr_fun (hΘ x) v).trans ?_
    rw [hx, LinearMap.comp_apply, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

/-- **The operators of framed links span the endomorphisms** of the space of every splitting. -/
theorem span_range_skeinOperator_eq_top :
    Submodule.span ℂ (range fun L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L)) = ⊤ := by
  have := s.t2Space
  obtain ⟨ρ, hρ⟩ := s.exists_algHom_skeinOperator ℂ A
  refine top_le_iff.1 fun T _ => ?_
  obtain ⟨x, rfl⟩ := (exists_skeinOperator_eq_and_mem_radical s hp hA).1 T
  have hx : x ∈ Submodule.span ℂ (range (SkeinModule.mk (thickenedOrientation oF) ℂ A)) :=
    SkeinModule.span_range_mk (thickenedOrientation oF) ℂ A ▸ Submodule.mem_top
  have h := Submodule.mem_map_of_mem (f := ρ.toLinearMap) hx
  rw [Submodule.map_span, ← range_comp] at h
  refine (show range (ρ.toLinearMap ∘ SkeinModule.mk _ ℂ A) = _ from
    congrArg range (funext fun L => hρ _)) ▸ ?_
  rw [← hρ]
  exact h

end FurtherNotions.QuantumAction
