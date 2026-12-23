import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Isomorphism.Site
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ChernClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.StackMap

/-!
# Composites and restrictions of affine bundles

A universal point over a universal point is universal. So composites of affine bundles of quotient
stacks are affine bundles, and so are their restrictions to open substacks of the target.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsUniversal.comp`
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.comp`
* `WebsterWilliamson.QuotientStack.Map.IsAffineBundle.openMap`
-/

open MvPolynomial FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.QuotientStack.Map

variable {k : Type} [CommRing k] {S T U : QuotientStack k} {φ : Map S T} {ψ : Map T U}

section Universal

variable {A B C : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C]
  [Algebra k C] [Algebra A B] [IsScalarTower k A B] [Algebra A C] [IsScalarTower k A C]
  {z : U.Points A} {y : T.Points B} {g : U.Group B} (hy : ψ.IsUniversal z y g)

include hy

/-- Universal points over universal points are universal. -/
theorem IsUniversal.comp [Algebra B C] [IsScalarTower k B C] [IsScalarTower A B C]
    {x : S.Points C} {h : T.Group C} (hx : φ.IsUniversal y x h) : (ψ.comp φ).IsUniversal z x
      (mapGroup (IsScalarTower.toAlgHom k B C) g * ψ.onGroup C h) := by
  let j : B →ₐ[k] C := IsScalarTower.toAlgHom k B C
  have hj : j.comp (IsScalarTower.toAlgHom k A B) = IsScalarTower.toAlgHom k A C :=
    AlgHom.ext fun a ↦ (IsScalarTower.algebraMap_apply A B C a).symm
  refine ⟨?_, fun {D} _ _ f x' h' hx' ↦ ?_⟩
  · change (mapGroup j g * ψ.onGroup C h) • ψ.onPoints (φ.onPoints x) = _
    rw [mul_smul, ← ψ.onPoints_smul, hx.smul_onPoints, ψ.onPoints_mapPoint, ← mapPoint_smul,
      hy.smul_onPoints, ← mapPoint_comp, hj]
  · obtain ⟨⟨σ, t⟩, ⟨h₁, h₂, h₃⟩, h₄⟩ := hy.existsUnique f (φ.onPoints x') h' hx'
    obtain ⟨⟨τ, s⟩, ⟨e₁, e₂, e₃⟩, e₄⟩ := hx.existsUnique σ x' t h₂
    have key (τ : C →ₐ[k] D) (s : S.Group D) : mapGroup τ (mapGroup j g * ψ.onGroup C h) *
        (ψ.comp φ).onGroup D s = mapGroup (τ.comp j) g * ψ.onGroup D
          (mapGroup τ h * φ.onGroup D s) := by
      rw [map_mul, map_mul, mapGroup_comp, ψ.onGroup_mapGroup, mul_assoc]
      rfl
    refine ⟨(τ, s), ⟨?_, e₂, ?_⟩, ?_⟩
    · rw [← hj, ← AlgHom.comp_assoc, e₁, h₁]
    · rw [key, e₁, e₃, h₃]
    · rintro ⟨τ', s'⟩ ⟨e₁', e₂', e₃'⟩
      have h₀ := h₄ (τ'.comp j, mapGroup τ' h * φ.onGroup D s')
        ⟨by rw [AlgHom.comp_assoc, hj, e₁'], by
          rw [mul_smul, ← φ.onPoints_smul, e₂', φ.onPoints_mapPoint, ← mapPoint_smul,
            hx.smul_onPoints, ← mapPoint_comp], (key _ _).symm.trans e₃'⟩
      exact e₄ (τ', s') ⟨congr($(h₀).1), e₂', congr($(h₀).2)⟩

/-- Universal points can be replaced by isomorphic ones. -/
theorem IsUniversal.map_algEquiv (e : B ≃ₐ[A] C) :
    ψ.IsUniversal z (mapPoint (e.restrictScalars k : B →ₐ[k] C) y)
      (mapGroup (e.restrictScalars k : B →ₐ[k] C) g) := by
  let i : B →ₐ[k] C := e.restrictScalars k
  let i' : C →ₐ[k] B := e.symm.restrictScalars k
  have hi : i.comp (IsScalarTower.toAlgHom k A B) = IsScalarTower.toAlgHom k A C :=
    AlgHom.ext e.commutes
  have h₀ : i.comp i' = AlgHom.id k C := AlgHom.ext e.apply_symm_apply
  have h₀' : i'.comp i = AlgHom.id k B := AlgHom.ext e.symm_apply_apply
  refine ⟨?_, fun {D} _ _ f x' h' hx' ↦ ?_⟩
  · rw [ψ.onPoints_mapPoint, ← mapPoint_smul, hy.smul_onPoints, ← mapPoint_comp]
    exact congrArg (mapPoint · z) hi
  · obtain ⟨⟨σ, t⟩, ⟨h₁, h₂, h₃⟩, h₄⟩ := hy.existsUnique f x' h' hx'
    refine ⟨(σ.comp i', t), ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [← hi, AlgHom.comp_assoc, ← AlgHom.comp_assoc i', h₀', AlgHom.id_comp, h₁]
    · rw [← mapPoint_comp, AlgHom.comp_assoc]
      exact h₂.trans (congrArg (fun i ↦ mapPoint (σ.comp i) y) h₀').symm
    · rw [← mapGroup_comp, AlgHom.comp_assoc]
      exact (congrArg (fun i ↦ mapGroup (σ.comp i) g * _) h₀').trans h₃
    · rintro ⟨σ', t'⟩ ⟨e₁, e₂, e₃⟩
      have key := h₄ (σ'.comp i, t') ⟨by rw [AlgHom.comp_assoc, hi, e₁],
        e₂.trans (mapPoint_comp ..).symm, (congrArg (· * _) (mapGroup_comp ..)).trans e₃⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj key
      rw [AlgHom.comp_assoc, h₀, AlgHom.comp_id]

end Universal

variable {ι κ : Type}

/-- The composite of affine bundles is an affine bundle. -/
theorem IsAffineBundle.comp (hψ : ψ.IsAffineBundle κ) (hφ : φ.IsAffineBundle ι) :
    (ψ.comp φ).IsAffineBundle (ι ⊕ κ) := by
  intro A _ _ z
  obtain ⟨y, g, hy⟩ := hψ A z
  obtain ⟨x, h, hx⟩ := hφ _ y
  exact ⟨_, _, (hy.comp hx).map_algEquiv (sumAlgEquiv A ι κ).symm⟩

/-- The restriction of an affine bundle to an open substack of the target. -/
theorem IsAffineBundle.openMap (hφ : φ.IsAffineBundle ι) (V : OpenPart T) :
    (openMap φ V).IsAffineBundle ι := by
  intro A _ _ y
  obtain ⟨x, g, hx⟩ := hφ A y.1
  have hx₀ : φ.onPoints x ∈ V.1 (MvPolynomial ι A) :=
    ((V.1 _).smul_mem_iff' g).1 (hx.smul_onPoints.symm ▸ V.map _ y.2)
  refine ⟨⟨x, hx₀⟩, g, Subtype.ext hx.smul_onPoints, fun f x' h' hx' ↦ ?_⟩
  obtain ⟨σ, ⟨h₁, h₂, h₃⟩, h⟩ := hx.existsUnique f x'.1 h' (congrArg Subtype.val hx')
  exact ⟨σ, ⟨h₁, Subtype.ext h₂, h₃⟩, fun τ hτ ↦ h τ ⟨hτ.1, congrArg Subtype.val hτ.2.1, hτ.2.2⟩⟩

end WebsterWilliamson.QuotientStack.Map
