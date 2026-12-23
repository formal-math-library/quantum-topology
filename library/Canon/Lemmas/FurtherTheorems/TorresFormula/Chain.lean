/-
The Alexander polynomial of the complement of a chain of three circles in the 3-sphere.
-/
import Canon.Lemmas.Alexander.IntProdFreeGroup
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Knot.ChainLinkGroup
import Canon.Lemmas.FurtherTheorems.TorresFormula.FreeHomology

/-!
# The chain of three circles

## Main result

* `FurtherTheorems.TorresFormula.exists_isAlexanderPolynomial_chainLink`: in the coordinates of the
  meridians, `t₀ - 1` is an Alexander polynomial of the complement of the chain, `t₀` belonging to
  the middle circle.
-/

open scoped Manifold

open Knot.ChainLink

namespace FurtherTheorems.TorresFormula

/-- In the coordinates of the meridians on the first homology, `t₀ - 1` is an Alexander polynomial
of the complement of the chain of three circles. -/
theorem exists_isAlexanderPolynomial_chainLink :
    ∃ (x : chainLink.complement)
      (e : Manifold3.FreeFirstHomology chainLink.complement x ≃+ (Fin 3 → ℤ))
      (Δ₀ : AddMonoidAlgebra ℤ (Manifold3.FreeFirstHomology chainLink.complement x)),
      (∀ (i : Fin 3) (g : FundamentalGroup chainLink.complement x), chainLink.IsMeridian i g →
        e (Manifold3.freeClass (Additive.ofMul (Abelianization.of g))) = Pi.single i 1) ∧
        Manifold3.IsAlexanderPolynomial x Δ₀ ∧
        AddMonoidAlgebra.mapDomain e Δ₀ = AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1 := by
  obtain ⟨e, he⟩ := exists_mulEquiv
  obtain ⟨ψ, hψ, hker, hmer⟩ := chainLink.exists_monoidHom_meridian base
  have hΔ := Alexander.isOrder_multiModule_iff_single_sub_one e ψ hψ hker 0 fun j hj =>
    Knot.Link.toAdd_apply_eq_zero_of_map_complementInclusion_eq_one ψ hker hmer (he j hj)
  obtain ⟨f, hf⟩ := exists_freeFirstHomology_addEquiv ψ hψ hker
  refine ⟨base, f,
    AddMonoidAlgebra.mapDomain f.symm (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1),
    fun i g hg => (hf g).trans (congrArg Multiplicative.toAdd (hmer i g hg)),
    (isOrder_multiModule_iff_isAlexanderPolynomial ψ hψ (MulEquiv.refl _) f
        (fun g => (hf g).symm) _).1 ((hΔ _).2 ?_), mapDomain_mapDomain_symm f _⟩
  rw [mapDomain_mapDomain_symm]
  exact associated_mapDomain_neg_single_sub_one _

/-- In the coordinates of the meridians numbered backwards, `t₂ - 1` is an Alexander polynomial of
the complement of the chain of three circles. -/
theorem exists_isAlexanderPolynomial_chainLink_rev :
    ∃ (x : chainLink.complement)
      (e : Manifold3.FreeFirstHomology chainLink.complement x ≃+ (Fin 3 → ℤ))
      (Δ₀ : AddMonoidAlgebra ℤ (Manifold3.FreeFirstHomology chainLink.complement x)),
      (∀ (i : Fin 3) (g : FundamentalGroup chainLink.complement x), chainLink.IsMeridian i g →
        e (Manifold3.freeClass (Additive.ofMul (Abelianization.of g))) = Pi.single i.rev 1) ∧
        Manifold3.IsAlexanderPolynomial x Δ₀ ∧
        AddMonoidAlgebra.mapDomain e Δ₀ = AddMonoidAlgebra.single (Pi.single 2 1) 1 - 1 := by
  obtain ⟨x, e, Δ₀, he, hΔ₀, h⟩ := exists_isAlexanderPolynomial_chainLink
  let σ : (Fin 3 → ℤ) ≃+ (Fin 3 → ℤ) := (LinearEquiv.funCongrLeft ℤ ℤ Fin.revPerm).toAddEquiv
  have hσ : ∀ i : Fin 3, σ (Pi.single i 1) = Pi.single i.rev 1 := fun i => by
    funext j
    change (Pi.single i 1 : Fin 3 → ℤ) j.rev = _
    simp only [Pi.single_apply]
    exact if_congr Fin.rev_eq_iff rfl rfl
  refine ⟨x, e.trans σ, Δ₀, fun i g hg => (congrArg σ (he i g hg)).trans (hσ i), hΔ₀, ?_⟩
  have h1 : AddMonoidAlgebra.mapDomain (e.trans σ) Δ₀ =
      AddMonoidAlgebra.mapDomainRingEquiv ℤ σ (AddMonoidAlgebra.mapDomain e Δ₀) :=
    (AddMonoidAlgebra.mapDomain_mapDomain' σ e Δ₀).symm
  rw [h1, h, map_sub, map_one, AddMonoidAlgebra.mapDomainRingEquiv_single, hσ]
  rfl

/-- The polynomials `t₂ - 1` and `t₀ - 1` do not differ by a unit. -/
theorem not_associated_single_sub_one :
    ¬ Associated (AddMonoidAlgebra.single (Pi.single 2 1 : Fin 3 → ℤ) (1 : ℤ) - 1)
      (AddMonoidAlgebra.single (Pi.single 0 1) 1 - 1) := by
  intro h
  have h' := h.map (AddMonoidAlgebra.mapDomainRingHom ℤ
    (Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2))
  have h2 : Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2 (Pi.single 2 1) = 1 := by simp
  have h0 : Pi.evalAddMonoidHom (fun _ : Fin 3 => ℤ) 2 (Pi.single 0 1) = 0 := by simp
  rw [map_sub, map_sub, map_one, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single,
    AddMonoidAlgebra.mapDomain_single, h2, h0, AddMonoidAlgebra.one_def, sub_self,
    associated_zero_iff_eq_zero, sub_eq_zero] at h'
  exact one_ne_zero (AddMonoidAlgebra.single_left_injective one_ne_zero h')

end FurtherTheorems.TorresFormula
