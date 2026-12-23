/-
Mapping classes of the torus permute the slope power sums.
-/
import Canon.Homfly.TorusSkein
import Canon.Lemmas.Skein.UnknotComplement.ThickTorusEmbedding

/-!
# The action of `SL₂(ℤ)` on the skein algebra of the torus

A matrix acts on the skein algebra by an automorphism of algebras, with inverse the action of
the inverse matrix, and carries the decorated curve of slope `γ'` to that of slope `γ γ'`; so it
takes the element `P_x` to `P_(γ x)`.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open scoped Manifold ContDiff
open Matrix TorusPlacement Skein

variable {K : Type*} [Field K] (v s : Kˣ)

section Monomial

variable {R : Type*} [CommRing R] {a z δ : R}

/-- The action on the class of a link. -/
theorem map_thickMatrix_mk (γ : SpecialLinearGroup (Fin 2) ℤ) {n : ℕ}
    (b : Fin n → ℝ × ℝ → (Circle × Circle) × ℝ)
    (hb : IsBandFamily (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) b) :
    mappingClassMap a z δ γ (FramedSkein.mk _ a z δ b hb) =
      FramedSkein.mk _ a z δ (fun i p => thickMatrix γ (b i p))
        (hb.comp_of_preserves (contMDiff_thickMatrix γ) (injective_thickMatrix γ)
          (preserves_thickMatrix γ)) :=
  FramedSkein.map_mk a z δ (contMDiff_thickMatrix γ) (injective_thickMatrix γ)
    (preserves_thickMatrix γ) b hb

/-- The thickened monomial map of a product is the composite. -/
theorem thickMatrix_product (γ γ' : SpecialLinearGroup (Fin 2) ℤ) (p : (Circle × Circle) × ℝ) :
    thickMatrix (γ * γ') p = thickMatrix γ (thickMatrix γ' p) := by
  simp only [thickMatrix_eq, map_mul]
  rfl

/-- The action of a product is the composite. -/
theorem map_thickMatrix_product (γ γ' : SpecialLinearGroup (Fin 2) ℤ)
    (x : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ (γ * γ') x = mappingClassMap a z δ γ (mappingClassMap a z δ γ' x) := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext
    (g := (mappingClassMap a z δ γ).comp (mappingClassMap a z δ γ')) fun n b hb => ?_) x
  rw [LinearMap.comp_apply, map_thickMatrix_mk, map_thickMatrix_mk, map_thickMatrix_mk]
  congr 1
  funext i p
  exact thickMatrix_product γ γ' _

/-- The identity matrix acts trivially. -/
theorem map_thickMatrix_id (x : FramedSkeinAlgebra Surface.torusOrientation a z δ) :
    mappingClassMap a z δ 1 x = x := by
  refine LinearMap.congr_fun (FramedSkein.hom_ext (g := LinearMap.id) fun n b hb => ?_) x
  rw [map_thickMatrix_mk, LinearMap.id_apply]
  congr 1
  funext i p
  simp [thickMatrix_eq, Prod.map]

end Monomial

/-- A matrix acts on the skein algebra of the torus as an automorphism of algebras that takes
every element `P_x` to an element `P_(γ x)`. -/
theorem exists_algEquiv_mappingClassMap (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ∃ Φ : TorusAlgebra v s ≃ₐ[K] TorusAlgebra v s,
      (∀ e, Φ e = mappingClassMap _ _ _ γ e) ∧
      ∀ (x : ℤ × ℤ) (P : TorusAlgebra v s), IsSlopePowerSum v s x P →
        IsSlopePowerSum v s (γ 0 0 * x.1 + γ 0 1 * x.2, γ 1 0 * x.1 + γ 1 1 * x.2) (Φ P) := by
  have hone : mappingClassMap _ _ _ γ (1 : TorusAlgebra v s) = 1 :=
    (map_thickMatrix_mk γ Fin.elim0 (IsBandFamily.of_fin_zero _)).trans
      (FramedSkein.mk_congr _ _ _ _
        (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => i.elim0))
  have hmul : ∀ x y : TorusAlgebra v s, mappingClassMap _ _ _ γ (x * y) =
      mappingClassMap _ _ _ γ x * mappingClassMap _ _ _ γ y := by
    let ψ := mappingClassMap ((↑v⁻¹ : K)) ((s : K) - ↑s⁻¹)
      (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹)) γ
    have h : (LinearMap.llcomp K _ _ _ ψ).comp
        (FramedSkeinAlgebra.mul Surface.torusOrientation _ _ _) =
        ((FramedSkeinAlgebra.mul Surface.torusOrientation _ _ _).compl₂ ψ).comp ψ := by
      refine FramedSkein.hom_ext fun n b hb => FramedSkein.hom_ext fun n' b' hb' => ?_
      simp only [ψ, LinearMap.comp_apply, LinearMap.llcomp_apply, LinearMap.compl₂_apply,
        FramedSkeinAlgebra.mul_mk, map_thickMatrix_mk]
      refine FramedSkein.mk_congr _ _ _ _
        (OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_)
      funext q
      induction i using Fin.addCases <;> simp [thickMatrix]
    exact fun x y => LinearMap.congr_fun (LinearMap.congr_fun h x) y
  let φ : TorusAlgebra v s →ₐ[K] TorusAlgebra v s := AlgHom.ofLinearMap _ hone hmul
  have hbij : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun x => mappingClassMap _ _ _ γ⁻¹ x, fun x => ?_, fun x => ?_⟩
    · show mappingClassMap _ _ _ γ⁻¹ (mappingClassMap _ _ _ γ x) = x
      rw [← map_thickMatrix_product, inv_mul_cancel, map_thickMatrix_id]
    · show mappingClassMap _ _ _ γ (mappingClassMap _ _ _ γ⁻¹ x) = x
      rw [← map_thickMatrix_product, mul_inv_cancel, map_thickMatrix_id]
  refine ⟨AlgEquiv.ofBijective φ hbij, fun e => rfl, ?_⟩
  rintro x P ⟨hs, γ', k, hk, rfl, rfl⟩
  have hgcd : ∀ g : SpecialLinearGroup (Fin 2) ℤ,
      Int.gcd ((k : ℤ) * g 0 0) ((k : ℤ) * g 1 0) = k := fun g => by
    have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    rw [Int.gcd_mul_left, Int.isCoprime_iff_gcd_eq_one.1
      ⟨g 1 1, -g 0 1, by linear_combination hdet⟩]
    simp
  have hx : (γ 0 0 * ((k : ℤ) * γ' 0 0) + γ 0 1 * ((k : ℤ) * γ' 1 0),
      γ 1 0 * ((k : ℤ) * γ' 0 0) + γ 1 1 * ((k : ℤ) * γ' 1 0)) =
      ((k : ℤ) * (γ * γ') 0 0, (k : ℤ) * (γ * γ') 1 0) := by
    show (_, _) = ((k : ℤ) * (γ.1 * γ'.1) 0 0, (k : ℤ) * (γ.1 * γ'.1) 1 0)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Prod.mk.injEq]
    constructor <;> ring
  refine ⟨fun j hj hj' => hs j hj ?_, γ * γ', k, hk, hx, ?_⟩
  · rw [hx, hgcd] at hj'
    rwa [hgcd]
  · show mappingClassMap _ _ _ γ (decorate _ _ _ γ' _) = decorate _ _ _ (γ * γ') _
    refine LinearMap.congr_fun (FramedSkein.hom_ext
      (f := (mappingClassMap _ _ _ γ).comp (decorate _ _ _ γ')) fun n b hb => ?_) _
    rw [LinearMap.comp_apply, decorate, decorate, FramedSkein.map_mk, FramedSkein.map_mk,
      map_thickMatrix_mk]
    congr 1
    funext i p
    exact (thickMatrix_product γ γ' _).symm

end Homfly.TorusAlgebra
