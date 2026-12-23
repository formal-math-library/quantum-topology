/-
The sheet over the complement of a Seifert surface and the lifted collar.
-/
import Canon.Lemmas.Covering.CollarSheet
import Canon.Lemmas.Knot.Blanchfield.Monodromy

/-!
# The sheet over the complement of a Seifert surface

Let `p : E → S³ ∖ K` be the covering of the linking number, `ι` a chart of `ℝ³` that carries `k`
to `K` and keeps linking numbers, and `U` a part of the complement of `k` all of whose loops have
linking number `0` with `k`.  Then `ι` lifts over `U` to a sheet `s`, and a collar crossed with
linking number `-1` lifts from `s` to `t⁻¹ ∘ s`.

## Main results

* `Knot.IsLinkingNumberCovering.exists_sheet`: the sheet and the lifted collar.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Knot

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **The sheet and the lifted collar.** -/
theorem IsLinkingNumberCovering.exists_sheet {E : Type} [TopologicalSpace E]
    {p : E → K.complement} {t : E ≃ₜ E} (h : IsLinkingNumberCovering K p t)
    (ι : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hιs : ContDiff ℝ ∞ (fun x => (ι x : EuclideanSpace ℝ (Fin 4))))
    (hιd : ∀ x, Function.Injective (fderiv ℝ (fun y => (ι y : EuclideanSpace ℝ (Fin 4))) x))
    (hιi : Function.Injective ι) (hιk : ∀ s, ι (k 0 s) = K 0 s)
    (hιl : ∀ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2)
      (k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2), (∀ i s, L i s = ι (k' i s)) →
        L.sphereLinkingNumber 0 1 = k'.linkingNumber 0 1)
    (j : C(k.complement, K.complement))
    (hj : ∀ x, (j x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) = ι x)
    {U : Set k.complement} [PathConnectedSpace U] [LocallyPathConnectedSpace U] (u₀ : U)
    (hzero : ∀ γ : FundamentalGroup U u₀, k.componentLinkingHom 0 (u₀ : k.complement)
      (FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ u₀ γ) = 1)
    {B : Type} [TopologicalSpace B] [PreconnectedSpace B] {Φ : B × ℝ → k.complement}
    (hΦ : Continuous Φ) (ip im : C(B, U)) (hip : ∀ b, (ip b : k.complement) = Φ (b, 1))
    (him : ∀ b, (im b : k.complement) = Φ (b, -1)) (b₀ : B) (δp : Path u₀ (ip b₀))
    (δm : Path u₀ (im b₀))
    (hcross : k.componentLinkingHom 0 (u₀ : k.complement) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (VanKampen.crossLoop hΦ ip im hip him δp δm))) =
        Multiplicative.ofAdd (-1)) :
    ∃ (s : C(U, E)) (G : C(I × B, E)), (∀ u, p (s u) = j u) ∧
      (∀ x : I × B, p (G x) = j (Φ (x.2, 1 - 2 * (x.1 : ℝ)))) ∧
      (∀ b, G (0, b) = s (ip b)) ∧ ∀ b, G (1, b) = (t ^ (-1 : ℤ)) (s (im b)) := by
  have h' := h
  obtain ⟨⟨hp, hsurj, hE, hfib, hfree⟩, -⟩ := h
  obtain ⟨e₀, he₀⟩ := hsurj (j u₀)
  let _ := t.zpowAddAction
  have hq : IsAddQuotientCoveringMap p ℤ := hp.isAddQuotientCoveringMap_zpow hsurj hfib
    fun n hn => hfree n e₀ (by rw [hn]; rfl)
  have hmon := fun γ : Path (u₀ : k.complement) u₀ =>
    h'.monodromy_eq_componentLinkingHom ι hιs hιd hιi hιk hιl j hj ⟨e₀, he₀⟩ γ
  obtain ⟨s, hs, hs0⟩ := hq.exists_section_of_monodromy_eq j u₀ ⟨e₀, he₀⟩ fun γ => by
    refine Subtype.ext ((hmon _).trans ?_)
    rw [show k.componentLinkingHom 0 (u₀ : k.complement) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (γ.map continuous_subtype_val))) = 1 from
        hzero (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)), toAdd_one, zpow_zero]
    rfl
  obtain ⟨m, G, hG, hG0, hG1, hm⟩ := hq.exists_collar_lift j hΦ ip im hip him s hs b₀ δp δm
  have hm1 : m = -1 := by
    have h1 : (t ^ (-1 : ℤ)) e₀ = (t ^ m) e₀ := by
      have hpt : (⟨s u₀, hs u₀⟩ : p ⁻¹' {j (u₀ : k.complement)}) = ⟨e₀, he₀⟩ := Subtype.ext hs0
      rw [hpt, hs0] at hm
      refine Eq.trans ?_ ((hmon (VanKampen.crossLoop hΦ ip im hip him δp δm)).symm.trans hm)
      rw [hcross, toAdd_ofAdd]
    exact (hq.isCancelVAdd.right_cancel _ _ e₀ h1).symm
  subst hm1
  exact ⟨s, G, hs, hG, hG0, hG1⟩

end Knot
