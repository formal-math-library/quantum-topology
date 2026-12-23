import Canon.Lemmas.Lie.ClassicalRMatrix.CartanForm
import Canon.Lemmas.Lie.ClassicalRMatrix.Transport

/-!
# Adapted root vectors give a transport

An isomorphism of the two subalgebras of a triple which sends the vector of every root in the
domain to the vector of its image is a transport: it carries root spaces and the elements of
linear forms along the bijection.

## Main results

* `LieAlgebra.BelavinDrinfeld.isTransport_of_adapted`: the transport property.
-/

noncomputable section

open Module LieModule
open LieAlgebra.IsKilling LieAlgebra.BelavinDrinfeldTriple

namespace LieAlgebra.BelavinDrinfeld

variable {K g : Type*} [Field K] [CharZero K] [LieRing g] [LieAlgebra K g] [FiniteDimensional K g]
  [IsKilling K g] {H : LieSubalgebra K g} [H.IsCartanSubalgebra] [IsTriangularizable K H g]
  {base : (rootSystem H).Base} {B : LinearMap.BilinForm K g} {c : K} {e : Dual K H → g}
  {Φ : LinearMap.BilinForm K (Dual K H)} {T : BelavinDrinfeldTriple Φ (simpleRoot base)}
  {θ : rootSubalgebra (simpleRoot base) T.source ≃ₗ⁅K⁆ rootSubalgebra (simpleRoot base) T.target}

/-- An isomorphism with adapted normalised root vectors is a transport. -/
theorem isTransport_of_adapted (hT : T.IsIsometric) (hc : c ≠ 0)
    (hB : ∀ x y, B x y = c * killingForm K g x y) (he : IsNormalisedRootVectors B H e)
    (hadapt : ∀ (k : H.root) (y : Dual K H), T.Maps ((rootSystem H).root k) y →
      ∃ hk : e ((rootSystem H).root k) ∈ rootSubalgebra (simpleRoot base) T.source,
        (θ ⟨_, hk⟩ : g) = e y) : T.IsTransport θ := by
  let := (rootSystem H).indexNeg
  have hne : ∀ k : H.root, e ((rootSystem H).root k) ≠ 0 := fun k h ↦ by
    have := (he k).2
    rw [h, map_zero, LinearMap.zero_apply] at this
    exact zero_ne_one this
  -- some transport exists, so images of roots are roots
  choose x hx hx0 using fun i : T.source ↦ i.1.1.1.exists_ne_zero
  choose x' hx' hx'0 using fun i : T.source ↦ (T.map i).1.1.1.exists_ne_zero
  obtain ⟨θ₀, hθ₀, -⟩ := exists_isTransport hT x x' hx hx0 hx' hx'0
  have hlie : ∀ k : H.root, ⁅e ((rootSystem H).root k), e (-(rootSystem H).root k)⁆ =
      c⁻¹ • ((cartanEquivDual H).symm ((rootSystem H).root k) : g) := fun k ↦ by
    have hmem : e (-(rootSystem H).root k) ∈ rootSpace H (-(k.1 : H → K)) := by
      rw [← root_neg]
      have h : ((-k : H.root).1 : H → K) = -(k.1 : H → K) := congrArg DFunLike.coe (root_neg k)
      rw [← h]
      exact (he (-k)).1
    have h1 := (he k).2
    rw [hB] at h1
    rw [lie_root_root_neg (he k).1 hmem, eq_inv_of_mul_eq_one_right h1]
  refine ⟨fun μ ν h z hz ↦ ?_, fun k y h z hz ↦ ?_⟩
  · obtain ⟨a, hμ, hν⟩ := h
    have hsimple : ∀ γ : T.source, ∃ w : rootSubalgebra (simpleRoot base) T.source,
        (w : g) = (cartanEquivDual H).symm (simpleRoot base γ) ∧
          (θ w : g) = (cartanEquivDual H).symm (simpleRoot base (T.map γ)) := fun γ ↦ by
      obtain ⟨h1, hv1⟩ := hadapt γ.1.1 _ (T.maps_simple γ)
      have hm : T.Maps ((rootSystem H).root (-γ.1.1)) (-simpleRoot base (T.map γ)) := by
        rw [root_neg]; exact T.maps_neg (T.maps_simple γ)
      obtain ⟨h2, hv2⟩ := hadapt _ _ hm
      let u : rootSubalgebra (simpleRoot base) T.source := ⟨_, h1⟩
      let u' : rootSubalgebra (simpleRoot base) T.source := ⟨_, h2⟩
      refine ⟨c • ⁅u, u'⁆, ?_, ?_⟩
      · change c • ⁅e ((rootSystem H).root γ.1.1), e ((rootSystem H).root (-γ.1.1))⁆ = _
        rw [root_neg, hlie, smul_inv_smul₀ hc]
        rfl
      · rw [map_smul, LieEquiv.map_lie, SetLike.val_smul, LieSubalgebra.coe_bracket, hv1, hv2]
        change c • ⁅e ((rootSystem H).root (T.map γ).1.1),
          e (-(rootSystem H).root (T.map γ).1.1)⁆ = _
        rw [hlie, smul_inv_smul₀ hc]
        rfl
    choose w hw hθw using hsimple
    have hz' : z = ∑ γ, a γ • w γ := Subtype.ext (by
      rw [hz, hμ, map_sum, AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum]
      simp only [map_zsmul, AddSubgroupClass.coe_zsmul, hw])
    rw [hz', hν, map_sum, map_sum, AddSubmonoidClass.coe_finsetSum,
      AddSubmonoidClass.coe_finsetSum]
    simp only [map_zsmul, AddSubgroupClass.coe_zsmul, hθw]
  · obtain ⟨hk, hv⟩ := hadapt k y h
    obtain ⟨j, rfl, -⟩ := hθ₀.exists_root h
    obtain ⟨a, rfl⟩ := exists_smul_eq_of_mem_rootSpace (H.isNonZero_coe_root k) (he k).1 (hne k) hz
    refine ⟨(rootSubalgebra (simpleRoot base) T.source).smul_mem a hk, ?_⟩
    have hsmul : θ ⟨a • e ((rootSystem H).root k),
        (rootSubalgebra (simpleRoot base) T.source).smul_mem a hk⟩ = a • θ ⟨_, hk⟩ :=
      map_smul θ a ⟨_, hk⟩
    rw [hsmul, SetLike.val_smul, hv]
    exact Submodule.smul_mem _ a (he j).1

end LieAlgebra.BelavinDrinfeld
