/-
Lifts of maps and derivations along injective maps of torsors.
-/
import Canon.Lemmas.AffineGroup.Torsor.HomInjective
import Canon.Lemmas.LanglandsStatement.LocalSystems.Atlas.CechModel.Connections

/-!
# Lifts along injective maps of torsors

* `HopfAlgebra.AffineTorsor.Hom.exists_lift_of_injective`: maps of torsors with values in the
  image.
* `HopfAlgebra.AffineTorsor.Hom.exists_isRestriction`: derivations that preserve the image.
-/

noncomputable section

open TensorProduct RightComodule

universe u

namespace HopfAlgebra.AffineTorsor.Hom

variable {k H B B' C : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B'] [CommRing C] [Algebra k C]
  {ψ : B →ₐ[k] B'} {T : AffineTorsor k H B} {T' : AffineTorsor k H B'} {U : AffineTorsor k H C}

/-- **Maps of torsors lift** along an injective one if their values lie in its image. -/
theorem exists_lift_of_injective (i : Hom ψ T T') (hi : Function.Injective i.toAlgHom)
    {χ : C →ₐ[k] B} {χ' : C →ₐ[k] B'} (hχ : ∀ c, χ' c = ψ (χ c)) (g : Hom χ' U T')
    (hg : ∀ x, g.toAlgHom x ∈ i.toAlgHom.range) :
    ∃ e : Hom χ U T, ∀ x, i.toAlgHom (e.toAlgHom x) = g.toAlgHom x := by
  let e := (AlgEquiv.ofInjective i.toAlgHom hi).symm.toAlgHom.comp
    (g.toAlgHom.codRestrict i.toAlgHom.range hg)
  have he (x : U.A) : i.toAlgHom (e x) = g.toAlgHom x :=
    congrArg Subtype.val ((AlgEquiv.ofInjective i.toAlgHom hi).apply_symm_apply ⟨_, hg x⟩)
  exact ⟨i.ofComp hi hχ g e he, he⟩

/-- Restrictions with the factor one. -/
theorem isRestriction_one {i : Hom ψ T T'} {δ : Derivation k T.A T.A}
    {δ' : Derivation k T'.A T'.A} :
    i.IsRestriction 1 δ δ' ↔ ∀ x, δ' (i.toAlgHom x) = i.toAlgHom (δ x) := by
  simp [IsRestriction]

/-- **Connections restrict** to the source of an injective map whose image they preserve. -/
theorem exists_isRestriction (i : Hom ψ T T') (hi : Function.Injective i.toAlgHom)
    {d : Derivation k B B} {d' : Derivation k B' B'} (hd : ∀ b, d' (ψ b) = ψ (d b))
    {δ' : Derivation k T'.A T'.A} (h' : T'.IsConnectionOver d' δ')
    (hδ' : ∀ x, δ' (i.toAlgHom x) ∈ i.toAlgHom.range) :
    ∃ δ : Derivation k T.A T.A, T.IsConnectionOver d δ ∧ i.IsRestriction 1 δ δ' := by
  let e := (AlgEquiv.ofInjective i.toAlgHom hi).symm
  let δ₀ : T.A →ₗ[k] T.A := e.toLinearMap ∘ₗ
    ((δ' : T'.A →ₗ[k] T'.A) ∘ₗ i.toAlgHom.toLinearMap).codRestrict
      (Subalgebra.toSubmodule i.toAlgHom.range) hδ'
  have h₀ (x : T.A) : i.toAlgHom (δ₀ x) = δ' (i.toAlgHom x) :=
    congrArg Subtype.val ((AlgEquiv.ofInjective i.toAlgHom hi).apply_symm_apply ⟨_, hδ' x⟩)
  let δ : Derivation k T.A T.A := Derivation.mk' δ₀ fun x y ↦ hi (by
    simp only [smul_eq_mul, map_add, map_mul, h₀, δ'.leibniz])
  refine ⟨δ, ⟨LinearMap.ext fun x ↦ ?_, fun b ↦ hi ?_⟩, isRestriction_one.2 fun x ↦ (h₀ x).symm⟩
  · refine Module.Flat.rTensor_preserves_injective_linearMap (M := H) i.toAlgHom.toLinearMap hi ?_
    have e : i.toAlgHom.toLinearMap ∘ₗ (δ : T.A →ₗ[k] T.A) =
        (δ' : T'.A →ₗ[k] T'.A) ∘ₗ i.toAlgHom.toLinearMap := LinearMap.ext h₀
    simp only [LinearMap.comp_apply]
    rw [← LinearMap.rTensor_comp_apply, e, LinearMap.rTensor_comp_apply, i.isEquivariant.apply,
      h'.isEquivariant.apply, i.isEquivariant.apply]
    exact congrArg T'.coaction.coact (h₀ x).symm
  · rw [i.map_algebraMap, ← hd, ← h'.apply_algebraMap, ← i.map_algebraMap]
    exact h₀ _

/-- Restrictions of derivations between the sources of maps of torsors, the second injective. -/
theorem isRestriction_of_injective {B₀ B₀' : Type u} [CommRing B₀] [Algebra k B₀] [CommRing B₀']
    [Algebra k B₀'] {ψ₀ : B₀ →ₐ[k] B₀'} {χ : B₀ →ₐ[k] B} {χ' : B₀' →ₐ[k] B'}
    {T₀ : AffineTorsor k H B₀} {T₀' : AffineTorsor k H B₀'} {i : Hom ψ T T'}
    (hi : Function.Injective i.toAlgHom) {i₀ : Hom ψ₀ T₀ T₀'} {r : Hom χ T₀ T} {r' : Hom χ' T₀' T'}
    (comm : ∀ x, i.toAlgHom (r.toAlgHom x) = r'.toAlgHom (i₀.toAlgHom x)) {e : B}
    {δ₀ : Derivation k T₀.A T₀.A} {δ₀' : Derivation k T₀'.A T₀'.A} {δ : Derivation k T.A T.A}
    {δ' : Derivation k T'.A T'.A} (h : r'.IsRestriction (ψ e) δ₀' δ')
    (h₀ : i₀.IsRestriction 1 δ₀ δ₀') (h₁ : i.IsRestriction 1 δ δ') : r.IsRestriction e δ₀ δ :=
  fun x ↦ hi (by
    have := h (i₀.toAlgHom x)
    rw [isRestriction_one.1 h₀, ← comm, isRestriction_one.1 h₁, ← comm] at this
    rw [this, map_mul, i.map_algebraMap])

end HopfAlgebra.AffineTorsor.Hom
