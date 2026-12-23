/-
The Maslov index of the graphs of two mapping classes is Meyer's signature.
-/
import Canon.Lemmas.FurtherNotions.PantsBundle.Duality

/-!
# The graphs of two mapping classes

Over the two edges of a strip in the pair of pants a surface bundle has two copies of the fibre.
The monodromies and the strip give three subspaces of the sum of their cohomologies, with the
difference of the cup products as form.

## Main results

* `FurtherNotions.PantsBundle.maslovIndexB_edgeForm`: the Maslov index of these subspaces is Meyer's
  signature of the two mapping classes.
-/

open Set Function Module AlgebraicTopology BordismPresentation.SignatureLayer
open scoped Manifold

noncomputable section

namespace FurtherNotions.PantsBundle

/-- **Meyer's signature as the Maslov index of three graphs.** -/
theorem maslovIndexB_graphs_eq_meyerFormSig {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (hω : ω.IsAlt) {β : LinearMap.BilinForm ℝ (V × V)}
    (hβ : ∀ p q, β p q = ω p.1 q.1 - ω p.2 q.2) (A B : V ≃ₗ[ℝ] V) :
    β.maslovIndexB (LinearMap.range (A.symm.toLinearMap.prod LinearMap.id))
        (LinearMap.range (LinearMap.id.prod B.symm.toLinearMap))
        (LinearMap.range (LinearMap.id.prod LinearMap.id)) =
      LinearMap.BilinForm.meyerFormSig ω A B := by
  let D := LinearMap.BilinForm.maslovDomain
    (LinearMap.range (A.symm.toLinearMap.prod LinearMap.id))
    (LinearMap.range (LinearMap.id.prod B.symm.toLinearMap))
    (LinearMap.range (LinearMap.id.prod (LinearMap.id : V →ₗ[ℝ] V)))
  let M := LinearMap.BilinForm.meyerSpace A B
  have hD : ∀ p : M, (((A.symm p.1.1, p.1.1), (B p.1.2, p.1.2)) : (V × V) × V × V) ∈ D := by
    rintro ⟨⟨x, y⟩, hp⟩
    refine ⟨⟨⟨x, rfl⟩, B y, by simp⟩, x + y, ?_⟩
    have := LinearMap.BilinForm.mem_meyerSpace.1 hp
    simp_all
  let F : M →ₗ[ℝ] D := LinearMap.codRestrict D
    (((A.symm.toLinearMap.prod LinearMap.id) ∘ₗ LinearMap.fst ℝ V V).prod
      ((B.toLinearMap.prod LinearMap.id) ∘ₗ LinearMap.snd ℝ V V) ∘ₗ M.subtype) hD
  have hF : Function.Bijective F := by
    constructor
    · intro p q h
      obtain ⟨h1, h2⟩ := Prod.mk.inj (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2)
    · rintro ⟨⟨p, q⟩, ⟨⟨x, hx⟩, u, hu⟩, s, hs⟩
      obtain rfl : (A.symm x, x) = p := hx
      obtain rfl : (u, B.symm u) = q := hu
      obtain ⟨h1, h2⟩ := Prod.mk.inj hs
      refine ⟨⟨(x, B.symm u), LinearMap.BilinForm.mem_meyerSpace.2 ?_⟩, Subtype.ext ?_⟩
      · rw [B.apply_symm_apply, eq_sub_iff_add_eq]
        exact h1.symm.trans h2
      · exact Prod.ext rfl (Prod.ext (B.apply_symm_apply u) rfl)
  have h : QuadraticMap.Equivalent (LinearMap.BilinForm.meyerForm ω A B).toQuadraticMap
      (β.maslovForm (LinearMap.range (A.symm.toLinearMap.prod LinearMap.id))
        (LinearMap.range (LinearMap.id.prod B.symm.toLinearMap))
        (LinearMap.range (LinearMap.id.prod LinearMap.id))) := by
    refine ⟨⟨LinearEquiv.ofBijective F hF, fun p => ?_⟩⟩
    have h1 := LinearMap.BilinForm.mem_meyerSpace.1 p.2
    refine (hβ (B p.1.2, p.1.2) ((A.symm p.1.1, p.1.1) + (B p.1.2, p.1.2))).trans ?_
    change ω (B p.1.2) (A.symm p.1.1 + B p.1.2) - ω p.1.2 (p.1.1 + p.1.2) =
      ω (p.1.1 + p.1.2) (p.1.2 - B p.1.2)
    rw [h1, sub_add_cancel, ← hω.neg_eq (p.1.2 - B p.1.2), map_sub, LinearMap.sub_apply]
    ring
  rw [LinearMap.BilinForm.maslovIndexB, LinearMap.BilinForm.meyerFormSig, h.sigPos_eq, h.sigNeg_eq]

section Surface

variable {F : Type} [TopologicalSpace F] {w : singularChain F (1 + 1)}

/-- The difference of the cup forms of the two edges. -/
def edgeForm (hw : singularChainBoundary F (1 + 1) w = 0) :
    LinearMap.BilinForm ℝ (singularCohomologyB ℝ F ℝ 1 × singularCohomologyB ℝ F ℝ 1) :=
  (cupOn hw).compl₁₂ (LinearMap.fst ℝ _ _) (LinearMap.fst ℝ _ _) -
    (cupOn hw).compl₁₂ (LinearMap.snd ℝ _ _) (LinearMap.snd ℝ _ _)

/-- **The Maslov index of the graphs of two homeomorphisms and the diagonal is Meyer's signature**
of their actions on the real cohomology. -/
theorem maslovIndexB_edgeForm (f h : F ≃ₜ F) (hw : singularChainBoundary F (1 + 1) w = 0) :
    (edgeForm hw).maslovIndexB
        (LinearMap.range ((singularCohomologyB.map ℝ ℝ 1 (f : C(F, F))).prod LinearMap.id))
        (LinearMap.range (LinearMap.id.prod (singularCohomologyB.map ℝ ℝ 1 (h : C(F, F)))))
        (LinearMap.range (LinearMap.id.prod LinearMap.id)) =
      LinearMap.BilinForm.meyerFormSig (cupOn hw) (cohomologyAction f) (cohomologyAction h) :=
  maslovIndexB_graphs_eq_meyerFormSig (cupOn_isAlt (hw := hw)) (fun _ _ => rfl)
    (cohomologyAction f) (cohomologyAction h)

end Surface

end FurtherNotions.PantsBundle
