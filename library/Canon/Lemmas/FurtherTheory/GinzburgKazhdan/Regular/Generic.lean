/-
Generic elements of the Lie algebra of a semisimple group.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.ChevalleyRestriction
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Cartan
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.Constant
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.FiniteGroup
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Regular.TorusCentralizer

/-!
# Generic elements

Let `G = Spec H` be connected with semisimple Lie algebra, and let a torus `T` in it have a root
decomposition.  Outside the zeros of an invariant polynomial function an element of `Lie G` is
conjugate to an element of `Lie T` that no root kills and no nontrivial element of the Weyl group
fixes.  The invariants determine such an element up to conjugacy, and its centraliser in `G` is a
conjugate of `T`, so connected.

## Main results

* `FurtherTheory.exists_invariant_generic`: the statement above.
-/

noncomputable section

open WithConv Module HopfAlgebra

universe u

namespace FurtherTheory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y} (F : RootDecomposition φ R)
  [ConnectedSpace (PrimeSpectrum H)] [R.IsReduced]

include F in
/-- **The centraliser of a generic element of the torus is the torus.** -/
theorem mem_range_torusPointHom_of_apply_eq {h : PointDerivation k (AddMonoidAlgebra k X)}
    (hroot : ∀ i, characterDifferential (R.root i) h ≠ 0)
    (hW : ∀ σ ∈ torusWeylGroup φ, σ h = h → σ = 1) {z : WithConv (H →ₐ[k] k)}
    (hz : lieAdjointRepresentation k H z (PointDerivation.map φ h) = PointDerivation.map φ h) :
    z ∈ Set.range (torusPointHom φ) := by
  have hmem : ∀ x, lieAdjointRepresentation k H z (PointDerivation.map φ x) ∈
      LinearMap.range (PointDerivation.map φ).toLinearMap := fun x ↦
    F.isRootSpanned.apply_mem_of_apply_mem (ρ := lieAdjointRepresentation k H)
      (fun g ↦ PointDerivation.adjoint_bracket g.ofConv) (x := ⟨PointDerivation.map φ h, h, rfl⟩)
      (fun l ↦ (F.rootForm_map _ h).trans_ne (hroot _)) (by rw [hz]; exact ⟨h, rfl⟩) ⟨x, rfl⟩
  obtain ⟨σ, hσ, hσx⟩ := exists_mem_torusWeylGroup_of_adjoint_mem F.surjective hmem
  have h1 : σ = 1 := hW σ hσ (map_injective_of_surjective F.surjective ((hσx h).trans hz))
  refine mem_range_torusPointHom_of_adjoint_eq F fun x ↦ ?_
  have := hσx x
  rw [h1] at this
  exact this.symm

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The condition to be regular is that an invariant polynomial function does not vanish. -/
theorem exists_invariant_isRegular :
    ∃ δ ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, δ ≠ 0 ∧
      ∀ x, δ x ≠ 0 ↔ LieAlgebra.IsRegular k x := by
  let b := Module.finBasis k (PointDerivation k H)
  let D := ((LieAlgebra.ad k (PointDerivation k H)).toLinearMap.polyCharpoly b).coeff
    (LieAlgebra.rank k (PointDerivation k H))
  have hD : ∀ x, b.polynomialFunctionHom D x =
      (LieAlgebra.ad k (PointDerivation k H) x).charpoly.coeff
        (LieAlgebra.rank k (PointDerivation k H)) := fun x ↦ by
    rw [b.polynomialFunctionHom_apply]
    exact LinearMap.polyCharpoly_coeff_eval _ b x _
  refine ⟨b.polynomialFunctionHom D, ⟨b.polynomialFunctionHom_mem D, fun g x ↦ ?_⟩, ?_, fun x ↦ ?_⟩
  · let e : PointDerivation k H ≃ₗ[k] PointDerivation k H :=
      .ofLinearMap (lieAdjointRepresentation k H g) (lieAdjointRepresentation k H g⁻¹)
        (LinearMap.ext (Representation.self_inv_apply (lieAdjointRepresentation k H) g))
        (LinearMap.ext (Representation.inv_self_apply (lieAdjointRepresentation k H) g))
    have he : LieAlgebra.ad k (PointDerivation k H) (lieAdjointRepresentation k H g x) =
        e.conj (LieAlgebra.ad k (PointDerivation k H) x) := LinearMap.ext fun y ↦
      ((PointDerivation.adjoint_bracket g.ofConv x (e.symm y)).trans
        (congrArg _ (e.apply_symm_apply y))).symm
    rw [hD, hD, he, e.charpoly_conj]
  · obtain ⟨x, hx⟩ := LieAlgebra.exists_isRegular k (PointDerivation k H)
    exact fun h ↦ hx ((hD x).symm.trans (congrFun h x))
  · rw [hD]; rfl

include F in
/-- **Generic elements.**  There is a nonzero invariant function `δ` on the Lie algebra such that
each `x` with `δ x ≠ 0` is conjugate to every element with the same invariants, and a function on
the group killed by the derivations of the centraliser of `x` is constant along the right
translations by the points that fix `x`. -/
theorem exists_invariant_generic [LieAlgebra.IsKilling k (PointDerivation k H)] :
    ∃ δ ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, δ ≠ 0 ∧ ∀ x, δ x ≠ 0 →
      (∀ y, (∀ f ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, f x = f y) →
        ∃ g, lieAdjointRepresentation k H g x = y) ∧
      ∀ f : H, (∀ ξ, ⁅ξ, x⁆ = 0 → invariantDerivation k H ξ f = 0) →
        ∀ g z, lieAdjointRepresentation k H z x = x → (g * z).ofConv f = g.ofConv f := by
  have := finite_torusWeylGroup F.surjective
  obtain ⟨δ₁, hδ₁, hδ₁0, hreg⟩ := exists_invariant_isRegular (k := k) (H := H)
  obtain ⟨e, he, -⟩ := F.exists_restrictionEquiv
  obtain ⟨ψ, hψ, hψ0, hψv⟩ := exists_invariant_free (W := torusWeylGroup φ)
    (μ := fun i ↦ characterDifferential (k := k) (R.root i)) fun i h ↦
      two_ne_zero ((characterDifferential_root_coroot k R i).symm.trans (LinearMap.congr_fun h _))
  have hbr := fun g : WithConv (H →ₐ[k] k) ↦ PointDerivation.adjoint_bracket g.ofConv
  have hconj : ∀ x, δ₁ x ≠ 0 → ∃ g h, lieAdjointRepresentation k H g x = PointDerivation.map φ h :=
    fun x hx ↦ by
      obtain ⟨g, h, hg⟩ := exists_apply_mem_of_isRegular (ρ := lieAdjointRepresentation k H)
        hasExponentials_adjointRepresentation hbr F.isRootSpanned ((hreg x).1 hx)
      exact ⟨g, h, hg.symm⟩
  set δ₂ := e.symm ⟨ψ, hψ⟩
  have hδ₂ : ∀ h, δ₂.1 (PointDerivation.map φ h) = ψ h := fun h ↦ by
    rw [← he, AlgEquiv.apply_symm_apply]
  refine ⟨δ₁ * δ₂.1, mul_mem hδ₁ δ₂.2, fun h0 ↦ ?_, fun x hx ↦ ?_⟩
  · let b := Module.finBasis k (PointDerivation k H)
    obtain ⟨D₁, rfl⟩ := b.exists_polynomialFunctionHom_eq hδ₁.1
    obtain ⟨D₂, hD₂⟩ := b.exists_polynomialFunctionHom_eq δ₂.2.1
    rw [← hD₂, ← map_mul, map_eq_zero_iff _ b.polynomialFunctionHom_injective, mul_eq_zero] at h0
    rcases h0 with rfl | rfl
    · exact hδ₁0 (map_zero _)
    · refine hψ0 (funext fun h ↦ ?_)
      rw [← hδ₂, ← hD₂, map_zero]
      rfl
  obtain ⟨hx₁, hx₂⟩ := mul_ne_zero_iff.1 hx
  obtain ⟨g, h, hg⟩ := hconj x hx₁
  have hψh : ψ h ≠ 0 := by rwa [← hδ₂, ← hg, δ₂.2.2]
  obtain ⟨hroot, hW⟩ := hψv h hψh
  refine ⟨fun y hy ↦ ?_, fun f hf g' z hz ↦ ?_⟩
  · obtain ⟨g', h', hg'⟩ := hconj y (by rwa [← hy δ₁ hδ₁])
    obtain ⟨σ, hσ, rfl⟩ := exists_apply_eq_of_forall_invariant (W := torusWeylGroup φ) (v := h)
      (w := h') fun f hf ↦ by
        have key : ∀ h, f h = (e.symm ⟨f, hf⟩).1 (PointDerivation.map φ h) := fun h ↦ by
          rw [← he, AlgEquiv.apply_symm_apply]
        rw [key, key, ← hg, ← hg', (e.symm ⟨f, hf⟩).2.2, (e.symm ⟨f, hf⟩).2.2]
        exact hy _ (e.symm ⟨f, hf⟩).2
    obtain ⟨w, -, hw⟩ := exists_adjointRepresentation_of_mem_torusWeylGroup hσ
    refine ⟨g'⁻¹ * (w * g), ?_⟩
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hg, ← hw, ← hg',
      Representation.inv_self_apply]
  · have hxg : lieAdjointRepresentation k H g⁻¹ (PointDerivation.map φ h) = x := by
      rw [← hg, Representation.inv_self_apply]
    obtain ⟨t, ht⟩ := mem_range_torusPointHom_of_apply_eq F hroot hW (z := g * z * g⁻¹) (by
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hxg, hz, hg])
    have h1 := apply_mul_conj_eq (φ := φ) (f := f) g⁻¹ (fun x' ↦ hf _ ?_) g' t
    · rw [ht] at h1
      simpa [mul_assoc] using h1
    · have h2 : ⁅PointDerivation.map φ x', PointDerivation.map φ h⁆ = 0 :=
        F.isRootSpanned.lie_eq_zero ⟨_, x', rfl⟩ ⟨_, h, rfl⟩
      rw [← hxg, lieAdjointRepresentation_apply, ← hbr, h2, map_zero]

end FurtherTheory

end
