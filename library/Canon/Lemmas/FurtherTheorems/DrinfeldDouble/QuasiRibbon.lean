/-
Quasi-ribbon elements: the ribbon conditions without centrality, in a quasitriangular Hopf algebra
and in the Drinfeld double.
-/
import Canon.Lemmas.Hopf.DoubleKauffmanRadford
import Canon.Lemmas.Hopf.TwistElement

/-!
# Quasi-ribbon elements and square roots of the distinguished group-like elements

Let `R` be a universal R-matrix of a Hopf algebra with Drinfeld element `u`. An element `v` with
`v² = u S(u)`, `S(v) = v`, `ε(v) = 1` and `Δ(v) R₂₁ R = v ⊗ v`, not assumed central, commutes with
`u`, and `G = u v⁻¹` is a group-like element with `G² S(u) = u`; every such `G` arises in this way.
In the Drinfeld double of `H` one has `u S(u)⁻¹ = α g` for the distinguished character `α` and the
distinguished group-like element `g`, and the group-like elements are the products `β l`, so that
`G² = u S(u)⁻¹` says `β² = α` and `l² = g`.

## Main results

* `FurtherTheorems.DrinfeldDouble.exists_quasiRibbon_iff_exists_isGroupLikeElem`: the criterion in a
  quasitriangular Hopf algebra.
* `FurtherTheorems.DrinfeldDouble.exists_quasiRibbon_iff_exists_sqrt`: the criterion in the double.
-/

open TensorProduct HopfAlgebra WithConv

namespace FurtherTheorems.DrinfeldDouble

open Hopf Hopf.DrinfeldDouble

section General

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-- An element whose square is `u S(u)`, for the Drinfeld element `u` of a universal R-matrix, is
invertible. -/
theorem isUnit_of_mul_self_eq {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) {v : A}
    (hv : v * v = drinfeldElement k R * antipode k (drinfeldElement k R)) : IsUnit v := by
  have hw : IsUnit (v * v) := by
    rw [hv]
    exact hR.isUnit_drinfeldElement.mul (isUnit_antipode hR.isUnit_drinfeldElement)
  exact (isUnit_pow_iff two_ne_zero).1 (by rwa [pow_two])

/-- **Kauffman–Radford**: a quasitriangular Hopf algebra has an element that satisfies all the
ribbon conditions except centrality exactly when it has a group-like element `G` with
`G² S(u) = u`, for the Drinfeld element `u`; the two are related by `u = G v`. -/
theorem exists_quasiRibbon_iff_exists_isGroupLikeElem {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) :
    (∃ v : A, v * v = drinfeldElement k R * antipode k (drinfeldElement k R) ∧
        antipode k v = v ∧ Coalgebra.counit (R := k) v = 1 ∧
        Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) ↔
      ∃ G : A, IsGroupLikeElem k G ∧
        G * G * antipode k (drinfeldElement k R) = drinfeldElement k R := by
  constructor
  · rintro ⟨v, hsq, hS, -, hΔ⟩
    have hv := isUnit_of_mul_self_eq hR hsq
    have h1 := Ring.mul_inverse_cancel v hv
    have h2 := Ring.inverse_mul_cancel v hv
    refine ⟨balancingElement k R v, hR.isGroupLikeElem_balancingElement hv hΔ, ?_⟩
    have hc : v * drinfeldElement k R = drinfeldElement k R * v := by
      rw [← hR.antipode_antipode_mul_drinfeldElement v, hS, hS]
    have hc' : Ring.inverse v * drinfeldElement k R = drinfeldElement k R * Ring.inverse v := by
      calc Ring.inverse v * drinfeldElement k R
          = Ring.inverse v * (drinfeldElement k R * v) * Ring.inverse v := by
            rw [mul_assoc, mul_assoc, h1, mul_one]
        _ = drinfeldElement k R * Ring.inverse v := by rw [← hc, ← mul_assoc, h2, one_mul]
    calc balancingElement k R v * balancingElement k R v * antipode k (drinfeldElement k R)
        = drinfeldElement k R * (Ring.inverse v * (Ring.inverse v * (drinfeldElement k R *
            antipode k (drinfeldElement k R)))) := by
          rw [balancingElement, ← mul_assoc (Ring.inverse v) (drinfeldElement k R), hc']
          simp only [mul_assoc]
      _ = drinfeldElement k R := by
          rw [← hsq, ← mul_assoc (Ring.inverse v) v, h2, one_mul, h2, mul_one]
  · rintro ⟨G, hG, hGu⟩
    have hSG : IsGroupLikeElem k (antipode k G) := hG.antipode
    have hSS : antipode k (antipode k G) = G := by
      calc antipode k (antipode k G) = antipode k (antipode k G) * (antipode k G * G) := by
            rw [hG.antipode_mul_cancel, mul_one]
        _ = G := by rw [← mul_assoc, hSG.antipode_mul_cancel, one_mul]
    have hc : drinfeldElement k R * antipode k G = antipode k G * drinfeldElement k R := by
      rw [← hR.antipode_antipode_mul_drinfeldElement (antipode k G), hSS]
    have hu : antipode k (drinfeldElement k R) =
        antipode k G * (antipode k G * drinfeldElement k R) := by
      conv_rhs => rw [← hGu]
      rw [mul_assoc G, ← mul_assoc (antipode k G) G, hG.antipode_mul_cancel, one_mul, ← mul_assoc,
        hG.antipode_mul_cancel, one_mul]
    refine ⟨drinfeldElement k R * antipode k G, ?_, ?_, ?_, ?_⟩
    · rw [hu, ← hc, mul_assoc, ← mul_assoc (antipode k G), ← hc]
    · rw [antipode_mul_antidistrib, hSS, hu, ← mul_assoc, hG.mul_antipode_cancel, one_mul, hc]
    · rw [Bialgebra.counit_mul, hR.counit_drinfeldElement, hSG.counit_eq_one, one_mul]
    · rw [Bialgebra.comul_mul, hSG.comul_eq_tmul_self, mul_assoc,
        ← hSG.comul_eq_tmul_self, ← hR.comm_mul_mul_comul, ← mul_assoc,
        hR.comul_drinfeldElement_mul, hSG.comul_eq_tmul_self, Algebra.TensorProduct.tmul_mul_tmul]

end General

section Double

variable {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- **Kauffman–Radford**: the Drinfeld double of `H` has an element that satisfies all the ribbon
conditions except centrality exactly when there are group-like elements `l` of `H` and `β` of `H*`
with `l² = g` and `β² = α`, for the distinguished character `α` and the distinguished group-like
element `g` of a right integral. -/
theorem exists_quasiRibbon_iff_exists_sqrt {α : H →ₐ[k] k} {g : H}
    (hα : IsDistinguishedCharacter k α) (hg : IsRightDistinguishedGroupLike k g) :
    (∃ v : Hopf.DrinfeldDouble k H,
        v * v = drinfeldElement k (rMatrix k H) *
          HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)) ∧
        HopfAlgebra.antipode k v = v ∧ Coalgebra.counit (R := k) v = 1 ∧
        Coalgebra.comul (R := k) v *
          (TensorProduct.comm k _ _ (rMatrix k H) * rMatrix k H) = v ⊗ₜ[k] v) ↔
      ∃ (l : H) (β : Dual k H), IsGroupLikeElem k l ∧ IsGroupLikeElem k β ∧ l * l = g ∧
        ∀ h : H, (β * β) h = α h := by
  have hR := isUniversalRMatrix_rMatrix k H
  have hu := isUnit_antipode (k := k) hR.isUnit_drinfeldElement
  have hsq : ∀ (β : Dual k H) (b : H), IsGroupLikeElem k β → IsGroupLikeElem k b →
      inl k H β * inr k H b * (inl k H β * inr k H b) = inl k H (β * β) * inr k H (b * b) := by
    intro β b hβ hb
    rw [← inl_mul_inl, ← inr_mul_inr, mul_assoc, ← mul_assoc (inr k H b),
      inr_mul_inl_comm_of_isGroupLikeElem hb hβ]
    simp only [mul_assoc]
  have hiff : ∀ G : Hopf.DrinfeldDouble k H,
      G * G * HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)) =
          drinfeldElement k (rMatrix k H) ↔
        G * G = inl k H ((Dual.linearEquiv k H).symm α.toLinearMap) * inr k H g := by
    intro G
    rw [← drinfeldElement_mul_inverse_antipode_eq hα hg]
    constructor
    · intro h
      have h1 := congrArg (· * Ring.inverse
        (HopfAlgebra.antipode k (drinfeldElement k (rMatrix k H)))) h
      simp only [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one] at h1
      exact h1
    · intro h
      rw [h, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  rw [exists_quasiRibbon_iff_exists_isGroupLikeElem hR]
  constructor
  · rintro ⟨G, hG, hGu⟩
    have hβ := isGroupLikeElem_projLeft hG
    have hb := isGroupLikeElem_projRight hG
    have h := (hiff G).1 hGu
    rw [← inl_projLeft_mul_inr_projRight hG, hsq _ _ hβ hb] at h
    obtain ⟨h1, h2⟩ := inl_mul_inr_inj_of_isGroupLikeElem (hβ.mul hβ) (hb.mul hb)
      (Dual.isGroupLikeElem_of_algHom α) hg.1 h
    exact ⟨_, _, hb, hβ, h2, fun h => DFunLike.congr_fun h1 h⟩
  · rintro ⟨l, β, hl, hβ, hlg, hβα⟩
    refine ⟨_, (isGroupLikeElem_inl_iff.2 hβ).mul (isGroupLikeElem_inr_iff.2 hl), (hiff _).2 ?_⟩
    rw [hsq _ _ hβ hl, hlg, Dual.ext (f := β * β) (g := (Dual.linearEquiv k H).symm α.toLinearMap)
      hβα]

end Double

end FurtherTheorems.DrinfeldDouble
