/-
Khovanov's groups of webs as state spaces at zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovPairing
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovWebColouring

/-!
# Khovanov's groups of webs as state spaces at zero

The state space of a web with thicknesses one and two at `x₁ = x₂ = x₃ = 0` is the group that
Khovanov gives to the web without thicknesses, and the maps of foams without decorations and without
facets of thickness three are the same.

## Main definitions

* `GlFoam.HasIntegralSplitting.spaceEquiv`: the isomorphism.

## Main results

* `GlFoam.HasIntegralSplitting.spaceEquiv_mk`: what it does to the classes of foams.
* `GlFoam.HasIntegralSplitting.spaceEquiv_map`: the maps of foams.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

open StateSpace FoamBetween

namespace HasIntegralSplitting

variable {Γ Γ' : PlaneWeb} (hΓ : HasIntegralSplitting 3 Γ) (h : Γ.IsGl 2)

open Classical in
/-- The state space of a web at zero is a universal construction that agrees with Khovanov's. -/
noncomputable def toSpace :
    ((FoamBetween PlaneWeb.empty Γ →₀ ℤ) ⧸ LinearMap.ker (zeroPairing 3 ℤ Γ)) ≃ₗ[ℤ]
      KhovanovFoam.Space (Γ.thinWeb h) :=
  KhovanovFoam.Space.equiv (zeroPairing 3 ℤ Γ) (expansionMap _ _ _ _) (expansionMap _ _ _ _)
    (pairing_expansionMap h)
    (by rw [← Nat.card_eq_fintype_card]; exact Γ.card_isColouring_thinWeb_le h)
    hΓ.exists_dual_atZero.choose hΓ.exists_dual_atZero.choose_spec.choose
    hΓ.exists_dual_atZero.choose_spec.choose_spec

/-- **The group that Khovanov gives to a web** as the state space of the web at zero. -/
noncomputable def spaceEquiv : KhovanovFoam.Space (Γ.thinWeb h) ≃ₗ[ℤ] AtZero 3 ℤ Γ :=
  (hΓ.toSpace h).symm.trans hΓ.zeroEquiv

variable {h}

/-- The isomorphism sends a combination of foams that stands for a `gl₃` foam to the class of this
foam. -/
theorem spaceEquiv_mk {F : FoamBetween PlaneWeb.empty Γ}
    {u : KhovanovFoam.Foam KhovanovFoam.Web.empty (Γ.thinWeb h) →₀ ℤ} (hu : F.IsExpansion u) :
    hΓ.spaceEquiv h (Submodule.Quotient.mk u) = classAtZero 3 ℤ F := by
  have key : ∀ v, KhovanovFoam.pairing _ u (expansionMap _ _ _ _ v) =
      zeroPairing 3 ℤ Γ (Finsupp.single F 1) v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v v' hv hv' => rw [map_add, map_add, map_add, hv, hv']
    | single G n =>
      have hG : KhovanovFoam.pairing _ u (G.expansion _ KhovanovFoam.Web.empty) =
          evalZero 3 ℤ ((F.stack G).toDecoratedFoam.polynomialValue 3 ℤ) := by
        by_cases hG : ∃ v : KhovanovFoam.Foam (Γ.thinWeb h) KhovanovFoam.Web.empty →₀ ℤ,
          G.IsExpansion v
        · exact hu.pairing_eq h (isExpansion_expansion hG)
        · rw [← pairing_expansion h, expansion, dif_neg hG, map_zero, map_zero]
      simp [zeroPairing, hG]
  rw [spaceEquiv, LinearEquiv.trans_apply, ← hΓ.zeroEquiv_mk_single]
  refine congrArg _ ((LinearEquiv.symm_apply_eq _).2 ?_)
  exact (KhovanovFoam.Space.equiv_mk_eq _ _ _ _ _ _ _ _ key).symm

variable (hΓ' : HasIntegralSplitting 3 Γ') {h' : Γ'.IsGl 2}

/-- **The maps of foams** without decorations and without facets of thickness three agree. -/
theorem spaceEquiv_map {S : FoamBetween Γ Γ'} (hS : S.IsThinLocal) (h2 : ∀ f, S.thickness f ≤ 2)
    (hn : ∀ c : Colouring 3 S.toFoam, S.numerator c = 1) (x : KhovanovFoam.Space (Γ.thinWeb h)) :
    hΓ'.spaceEquiv h' (KhovanovFoam.Space.map
        (S.thinFoam hS (fun f => (h2 f).trans (by norm_num)) h h' 0) x) =
      mapAtZero 3 (foamMap 3 ℤ S) (hΓ.spaceEquiv h x) := by
  obtain ⟨y, rfl⟩ := (hΓ.toSpace h).surjective x
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have key : ((hΓ'.spaceEquiv h').toLinearMap ∘ₗ KhovanovFoam.Space.map
      (S.thinFoam hS (fun f => (h2 f).trans (by norm_num)) h h' 0)) ∘ₗ
        Submodule.mkQ _ ∘ₗ expansionMap PlaneWeb.empty Γ _ _ = (mapAtZero 3 (foamMap 3 ℤ S) ∘ₗ
          (hΓ.spaceEquiv h).toLinearMap) ∘ₗ Submodule.mkQ _ ∘ₗ
            expansionMap PlaneWeb.empty Γ _ _ := by
    refine Finsupp.lhom_ext' fun F => LinearMap.ext_ring ?_
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
      one_smul]
    by_cases hF : ∃ u : KhovanovFoam.Foam KhovanovFoam.Web.empty (Γ.thinWeb h) →₀ ℤ, F.IsExpansion u
    · have hu := isExpansion_expansion hF
      refine (hΓ'.spaceEquiv_mk (hu.stack h h' hS h2 hn)).trans ?_
      refine Eq.trans ?_ (congrArg (mapAtZero 3 (foamMap 3 ℤ S)) (hΓ.spaceEquiv_mk hu)).symm
      rw [classAtZero, classAtZero, mapAtZero_mk, foamMap_foamClass]
    · simp only [expansion, dif_neg hF, map_zero]
  exact LinearMap.congr_fun key w

end HasIntegralSplitting

end GlFoam
