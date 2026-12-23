/-
The determinant line of a surface that is glued from two others.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.EndLines
import Mathlib.LinearAlgebra.TensorProduct.Associator

/-!
# The determinant line of a glued surface

The exact sequence of a surface that is glued from two pieces makes its determinant line the tensor
product of the lines of the pieces.

## Main results

* `FurtherNotions.OpenClosedModuli.existsUnique_isGluing`, `existsUnique_isUnionIso`
-/

open AlgebraicTopology ChainFactorization DetCohomology Function Module Set
  StatementNotions.OpenModuli TensorProduct

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

/-- Coordinates on three lines give a unique isomorphism of the tensor product of the first two with
the third that multiplies coordinates. -/
theorem existsUnique_tensorEquiv {K : Type*} [CommRing K] {M M' M'' : Type*} [AddCommGroup M]
    [Module K M] [AddCommGroup M'] [Module K M'] [AddCommGroup M''] [Module K M''] (e : M ≃ₗ[K] K)
    (e' : M' ≃ₗ[K] K) (e'' : M'' ≃ₗ[K] K) :
    ∃! φ : M' ⊗[K] M ≃ₗ[K] M'', ∀ s s', e'' (φ (s' ⊗ₜ s)) = e' s' * e s := by
  have h : ∀ s s', e'' ((TensorProduct.congr e' e ≪≫ₗ TensorProduct.lid K K ≪≫ₗ e''.symm)
      (s' ⊗ₜ s)) = e' s' * e s := fun s s' => by simp
  exact ⟨_, h, fun ψ hψ => LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun s' s =>
    e''.injective ((hψ s s').trans (h s s').symm))⟩

variable {L K : Type u} [CommRing K] {d : ℤ} {α α' β β' γ γ' : OpenClosedBoundary L} {n : ℕ}

variable {X : OpenClosedFamily α α' n} {Y : OpenClosedFamily β β' n} {Z : OpenClosedFamily γ γ' n}
  {f : C(ExtendedSimplex n × X.carrier, ExtendedSimplex n × Z.carrier)}
  {g : C(ExtendedSimplex n × Y.carrier, ExtendedSimplex n × Z.carrier)}

theorem eq_of_smul_power_eq {o : PairOrientation (outgoingEnds X)} {r r' : K}
    (h : r • o.power K d = r' • o.power K d) : r = r' :=
  let ⟨_, _, ⟨b⟩, ⟨c⟩⟩ := exists_bases_outgoingEnds X
  PairOrientation.eq_of_smul_power_eq h b c

variable (K d) in
/-- The coordinate of the elements of the determinant line of a family with respect to an
orientation. -/
theorem exists_coordinate (X : OpenClosedFamily α β n) (o : PairOrientation (outgoingEnds X)) :
    ∃ e : surfaceLine K d X.outgoingPart ≃ₗ[K] K,
      ∀ s t, IsEndRelative X s t ↔ t = e s • o.power K d := by
  obtain ⟨p, hp⟩ := o.exists_powerEquiv K d
  obtain ⟨u, hu⟩ := exists_endEquiv K d X
  refine ⟨u ≪≫ₗ p.symm, fun s t => ?_⟩
  rw [hu, ← hp, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  exact eq_comm

variable (K d) in
/-- There is a unique isomorphism of determinant lines that takes tensor products to the products
along the exact sequence of the glued surface. -/
theorem existsUnique_isProductIso
    (h : IsPairGluing (outgoingEnds X) (outgoingEnds Y) (outgoingEnds Z) f g) :
    ∃! φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart, IsProductIso f g φ := by
  obtain ⟨a⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary
    (outgoingEnds X))))
  obtain ⟨b⟩ := Orientation.nonempty_of_res (Classical.arbitrary (Res (relCoboundary
    (outgoingEnds Y))))
  obtain ⟨c, H⟩ := h.exists_isGlued a.toPair b.toPair
  obtain ⟨u, hu⟩ := exists_coordinate K d X a.toPair
  obtain ⟨v, hv⟩ := exists_coordinate K d Y b.toPair
  obtain ⟨w, hw⟩ := exists_coordinate K d Z c
  obtain ⟨φ, hφ, H'⟩ := existsUnique_tensorEquiv u v w
  have key : ∀ s s' t t' t'', IsEndRelative X s t → IsEndRelative Y s' t' →
      IsEndRelative Z (φ (s' ⊗ₜ s)) t'' → IsLineProduct f g t t' t'' := by
    intro s s' t t' t'' ht ht' ht''
    rw [h.isLineProduct_iff H ((hu _ _).1 ht) ((hv _ _).1 ht'), ← hφ]
    exact (hw _ _).1 ht''
  refine ⟨φ, fun ψ => ⟨fun e => e ▸ key, fun hψ => H' ψ fun s s' => ?_⟩,
    fun ψ hψ => ((hψ φ).2 key).symm⟩
  exact eq_of_smul_power_eq ((h.isLineProduct_iff H rfl rfl).1 (hψ s s' _ _ _
    ((hu _ _).2 rfl) ((hv _ _).2 rfl) ((hw _ _).2 rfl)))

variable (K d) in
theorem existsUnique_isGluing {X : OpenClosedFamily α β n} {Y : OpenClosedFamily β γ n}
    {Z : OpenClosedFamily α γ n} {i : ExtendedSimplex n → X.carrier → Z.carrier}
    {j : ExtendedSimplex n → Y.carrier → Z.carrier} (h : OpenClosedFamily.IsComposite X Y Z i j) :
    ∃! φ : surfaceLine K d Y.outgoingPart ⊗[K] surfaceLine K d X.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart, IsGluing h φ :=
  existsUnique_isProductIso K d (isPairGluing_composite h)

variable (K d) in
theorem existsUnique_isUnionIso {Z : OpenClosedFamily (α.union β) (α'.union β') n}
    {i : ExtendedSimplex n → X.carrier → Z.carrier} {j : ExtendedSimplex n → Y.carrier → Z.carrier}
    (h : OpenClosedFamily.IsUnion X Y Z i j) :
    ∃! φ : surfaceLine K d X.outgoingPart ⊗[K] surfaceLine K d Y.outgoingPart ≃ₗ[K]
      surfaceLine K d Z.outgoingPart, IsUnionIso h φ :=
  existsUnique_isProductIso K d (isPairGluing_union h)

end FurtherNotions.OpenClosedModuli
