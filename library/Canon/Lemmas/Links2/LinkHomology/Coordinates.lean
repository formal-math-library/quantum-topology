/-
Coordinates of the first homology group of a link complement on the meridians.
-/
import Canon.Lemmas.Alexander.LinkAbelianization
import Canon.Lemmas.Links2.Homology.Hurewicz
import Canon.Published2.Homology.HurewiczIso

/-!
# The first homology group of a link complement

## Main results

* `Published2.LinkHomology.exists_linearEquiv_meridian`: the first homology group of the complement
  of a link with `n` components in the 3-sphere has an isomorphism onto `ℤⁿ` that sends every
  meridian of the `i`-th component to the `i`-th standard vector.
-/

open scoped Manifold
open Metric AlgebraicTopology

namespace Published2.LinkHomology

variable {n : ℕ}

/-- The homology classes of the meridians of a link in the 3-sphere form a basis of the first
homology group of the complement, the class of a meridian depending only on its component. -/
theorem exists_linearEquiv_meridian
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of L.complement) ≃ₗ[ℤ] (Fin n → ℤ),
      ∀ (i : Fin n) (x : L.complement) (g : FundamentalGroup L.complement x), L.IsMeridian i g →
        e (Homology.hurewiczMap x g).toAdd = Pi.single i 1 := by
  have := L.pathConnectedSpace_complement_sphere
  obtain ⟨x₀⟩ := (inferInstance : Nonempty L.complement)
  obtain ⟨ψ, hψ, hker, hmer⟩ := L.exists_monoidHom_meridian x₀
  have hb : Function.Bijective (Abelianization.lift ψ) := by
    refine ⟨(injective_iff_map_eq_one _).2 fun a ha => ?_, fun v => ?_⟩
    · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective a
      have h : g ∈ ψ.ker := ha
      rw [hker] at h
      exact (QuotientGroup.eq_one_iff g).2 h
    · obtain ⟨g, rfl⟩ := hψ v
      exact ⟨Abelianization.of g, Abelianization.lift_apply_of _ _⟩
  let e := (Homology.hurewiczIso x₀).symm.trans (MulEquiv.ofBijective _ hb)
  refine ⟨(AddEquiv.toMultiplicative.symm e).toIntLinearEquiv, fun i x g hg => ?_⟩
  let δ : Path x x₀ := PathConnectedSpace.somePath x x₀
  obtain ⟨T, hT, γ, rfl⟩ := hg
  have h1 : L.IsMeridian i (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass i))) :=
    ⟨T, hT, γ.trans δ, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans _ _ _⟩
  have h2 : (Homology.hurewiczMap x (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (T.meridianClass i))) = Homology.hurewiczIso x₀ (Abelianization.of
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
          (FundamentalGroup.fundamentalGroupMulEquivOfPath γ (T.meridianClass i)))) := by
    refine Multiplicative.toAdd.injective ?_
    refine (Homology.toAdd_hurewiczMap x _).trans ?_
    rw [← Hurewicz.loopClass_fundamentalGroupMulEquivOfPath _ δ]
    exact (Homology.toAdd_hurewiczMap x₀ _).symm
  have h3 : e (Homology.hurewiczMap x (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (T.meridianClass i))) = Multiplicative.ofAdd (Pi.single i 1) := by
    rw [h2]
    exact (congrArg (MulEquiv.ofBijective _ hb)
      ((Homology.hurewiczIso x₀).symm_apply_apply _)).trans (hmer i _ h1)
  exact congrArg Multiplicative.toAdd h3

end Published2.LinkHomology
