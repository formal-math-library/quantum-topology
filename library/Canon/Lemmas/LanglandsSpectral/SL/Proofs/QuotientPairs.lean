import Canon.DerivedGeometry.QuotientPrestack
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Pairs of maps out of a point of a quotient prestack

When the points of a functor are maps out of an algebra, two maps out of a point `(R, x)` of the
quotient by `Spec H` are a map out of `R ⊗ R ⊗ H` on which the two translates of `x` agree.  So
the pairs of maps out of every point have a universal one.

## Main results

* `LanglandsSpectral.exists_universalPair`: the universal pair.
-/

universe u

open CategoryTheory TensorProduct DerivedGeometry HopfAlgebra

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : ActedFunctor (affineGroupFunctor k H)} {A₀ : CommAlgCat.{u} k}
  (ev : ∀ R : CommAlgCat.{u} k, A.space.obj R → (A₀ ⟶ R))
  (hev : ∀ R, Function.Injective (ev R))
  (hnat : ∀ {R S : CommAlgCat.{u} k} (g : R ⟶ S) (x : A.space.obj R),
    ev S (A.space.map g x) = ev R x ≫ g)

include hev hnat in
/-- **The universal pair of maps out of a point of the quotient.** -/
theorem exists_universalPair (a : A.QuotientPoint) :
    ∃ (c : A.QuotientPoint) (u₀ u₁ : a ⟶ c), ∀ (b : A.QuotientPoint) (φ₀ φ₁ : a ⟶ b),
      ∃! m : c ⟶ b, u₀ ≫ m = φ₀ ∧ u₁ ≫ m = φ₁ := by
  let G := affineGroupFunctor k H
  let R₂ : CommAlgCat.{u} k := .of k ((a.base ⊗[k] a.base) ⊗[k] H)
  let p₀ : a.base ⟶ R₂ := CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeLeft)
  let p₁ : a.base ⟶ R₂ := CommAlgCat.ofHom
    (Algebra.TensorProduct.includeLeft.comp Algebra.TensorProduct.includeRight)
  let h₀ : G.obj R₂ := Points.ofAlgHom k H Algebra.TensorProduct.includeRight
  let y₀ := ev R₂ (A.space.map p₀ a.point)
  let y₁ := ev R₂ (A.act R₂ h₀ (A.space.map p₁ a.point))
  let I : Ideal R₂ := Ideal.span (Set.range fun t => y₀.hom t - y₁.hom t)
  let S : CommAlgCat.{u} k := .of k (R₂ ⧸ I)
  let q : R₂ ⟶ S := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  have hq : y₀ ≫ q = y₁ ≫ q := CommAlgCat.hom_ext <| AlgHom.ext fun t =>
    Ideal.Quotient.eq.2 (Ideal.subset_span ⟨t, rfl⟩)
  let c : A.QuotientPoint := ⟨S, A.space.map (p₀ ≫ q) a.point⟩
  let u₀ : a ⟶ c := ⟨p₀ ≫ q, 1, by rw [map_one]; rfl⟩
  let u₁ : a ⟶ c := ⟨p₁ ≫ q, G.map q h₀, by
    change A.act S (G.map q h₀) (A.space.map (p₁ ≫ q) a.point) = A.space.map (p₀ ≫ q) a.point
    rw [Functor.map_comp_apply, Functor.map_comp_apply, ← A.natural]
    exact hev S ((hnat q _).trans (hq.symm.trans (hnat q _).symm))⟩
  refine ⟨c, u₀, u₁, fun b φ₀ φ₁ => ?_⟩
  let h : G.obj b.base := φ₀.elem⁻¹ * φ₁.elem
  have hh : A.act b.base h (A.space.map φ₁.base a.point) = A.space.map φ₀.base a.point := by
    rw [map_mul]
    change A.act _ φ₀.elem⁻¹ (A.act _ φ₁.elem _) = _
    rw [φ₁.act_map, ← φ₀.act_map]
    change (A.act _ φ₀.elem⁻¹ * A.act _ φ₀.elem) _ = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  let χ₀ : R₂ ⟶ b.base := CommAlgCat.ofHom (Algebra.TensorProduct.productMap
    (Algebra.TensorProduct.productMap φ₀.base.hom φ₁.base.hom) h.val.ofConv)
  have hp₀ : p₀ ≫ χ₀ = φ₀.base := CommAlgCat.hom_ext <| AlgHom.ext fun t =>
    (Algebra.TensorProduct.productMap_left_apply _ _ _).trans
      (Algebra.TensorProduct.productMap_left_apply _ _ _)
  have hp₁ : p₁ ≫ χ₀ = φ₁.base := CommAlgCat.hom_ext <| AlgHom.ext fun t =>
    (Algebra.TensorProduct.productMap_left_apply _ _ _).trans
      (Algebra.TensorProduct.productMap_right_apply _ _ _)
  have hh₀ : G.map χ₀ h₀ = h := Units.ext <| WithConv.ofConv_injective <| AlgHom.ext fun t => by
    exact Algebra.TensorProduct.productMap_right_apply _ _ _
  have hy : y₀ ≫ χ₀ = y₁ ≫ χ₀ := by
    rw [← hnat, ← hnat, A.natural, ← Functor.map_comp_apply, ← Functor.map_comp_apply, hp₀, hp₁,
      hh₀, hh]
  let χ : S ⟶ b.base := CommAlgCat.ofHom <| Ideal.Quotient.liftₐ I χ₀.hom fun t ht => by
    refine (Ideal.span_le (I := RingHom.ker χ₀.hom.toRingHom)).2 ?_ ht
    rintro _ ⟨s, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrArg (fun F : A₀ ⟶ b.base => F.hom s) hy
  have hχ : q ≫ χ = χ₀ := rfl
  have hm : A.act b.base φ₀.elem (A.space.map χ c.point) = b.point := by
    change A.act b.base φ₀.elem (A.space.map χ (A.space.map (p₀ ≫ q) a.point)) = _
    rw [← Functor.map_comp_apply, Category.assoc, hχ, hp₀, φ₀.act_map]
  refine ⟨⟨χ, φ₀.elem, hm⟩, ⟨?_, ?_⟩, ?_⟩
  · refine ActedFunctor.QuotientPoint.Hom.ext ((Category.assoc _ _ _).trans hp₀) ?_
    change φ₀.elem * G.map χ 1 = φ₀.elem
    rw [map_one, mul_one]
  · refine ActedFunctor.QuotientPoint.Hom.ext ((Category.assoc _ _ _).trans hp₁) ?_
    change φ₀.elem * G.map χ (G.map q h₀) = φ₁.elem
    rw [← Functor.map_comp_apply, hχ, hh₀, mul_inv_cancel_left]
  · rintro ⟨χ', g', hm'⟩ ⟨e₀, e₁⟩
    have hg : g' = φ₀.elem := by
      refine Eq.trans ?_ (congrArg ActedFunctor.QuotientPoint.Hom.elem e₀)
      change g' = g' * G.map χ' 1
      rw [map_one, mul_one]
    subst hg
    refine ActedFunctor.QuotientPoint.Hom.ext (CommAlgCat.hom_ext
      (Ideal.Quotient.algHom_ext k ?_)) rfl
    have h₂ : G.map (q ≫ χ') h₀ = h := by
      rw [Functor.map_comp_apply, eq_inv_mul_iff_mul_eq]
      exact congrArg ActedFunctor.QuotientPoint.Hom.elem e₁
    refine Algebra.TensorProduct.ext (Algebra.TensorProduct.ext ?_ ?_) ?_ <;> refine AlgHom.ext ?_
    · intro t
      exact (congrArg (fun F : a.base ⟶ b.base => F.hom t)
        ((Category.assoc p₀ q χ').symm.trans
          (congrArg ActedFunctor.QuotientPoint.Hom.base e₀))).trans
        (congrArg (fun F : a.base ⟶ b.base => F.hom t) hp₀).symm
    · intro t
      exact (congrArg (fun F : a.base ⟶ b.base => F.hom t)
        ((Category.assoc p₁ q χ').symm.trans
          (congrArg ActedFunctor.QuotientPoint.Hom.base e₁))).trans
        (congrArg (fun F : a.base ⟶ b.base => F.hom t) hp₁).symm
    · intro t
      exact congrArg (fun P : G.obj b.base => P.val.ofConv t) (h₂.trans hh₀.symm)

end LanglandsSpectral

end
