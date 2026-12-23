/-
The two formulas for the copairing of a BP Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.RibbonIdentities

/-!
# The two formulas for the copairing

The copairing of a BP Hopf algebra is the coproduct of the inverse ribbon morphism, normalised by
the ribbon morphism on both legs, and also that of the ribbon morphism, normalised by the inverse
ribbon morphism on both legs and the antipode on one.  For a pair with the law of the right leg the
two formulas are equivalent.

## Main results

* `FurtherTheory.BP.eq_comul_iff_eq_antipode`: the equivalence of `(r6)` and `(p4)`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheory.BP

open BPHopfObj HandleCalculus HandleCalculus.BP
open RibbonCopairing hiding monodromy_one one_monodromy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  [HopfObj X]

/-- The coproducts of a central element and of its inverse, multiplied by pairs of these, are
inverse pairs. -/
theorem comul_pair_mul {p q : 𝟙_ C ⟶ X} (hc : mulL p = mulR p) (h₁ : pmul p q = η[X])
    (h₂ : pmul q p = η[X]) :
    pmul (p ≫ Δ[X] ≫ mulL (pair q q)) (q ≫ Δ[X] ≫ mulL (pair p p)) = pair η[X] η[X] := by
  have hp : mulL (pair p p) = mulR (pair p p) := by rw [mulL_pair, mulR_pair, hc]
  have hqp : pmul (pair q q) (pair p p) = pair η[X] η[X] := by
    rw [← comp_mulR, mulR_pair, pair, Category.assoc, tensorHom_comp_tensorHom, comp_mulR, h₂]
    rfl
  have hone : pair η[X] η[X] = η[X ⊗ X] := by simp [pair, MonObj.tensorObj.one_def]
  rw [hp, ← Category.assoc q, comp_mulR, ← Category.assoc p, comp_mulL, pmul_assoc,
    ← pmul_assoc (p ≫ Δ[X]), ← comul_pmul, h₁, Bimon.one_comul, ← pair, hone, one_pmul, hqp, hone]

variable {S' : X ⟶ X} (hS : 𝒮[X] ≫ S' = 𝟙 X) {w : 𝟙_ C ⟶ X ⊗ X}
  (h7 : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))

include hS h7

/-- The formula for a pair through the inverse of a ribbon element gives that through the ribbon
element. -/
theorem eq_comul_of_eq_antipode {p q : 𝟙_ C ⟶ X} (hc : mulL p = mulR p) (h₁ : pmul p q = η[X])
    (h₂ : pmul q p = η[X]) (he : p ≫ ε[X] = 𝟙 _) (hs : p ≫ 𝒮[X] = p)
    (h : w = q ≫ Δ[X] ≫ X ◁ 𝒮[X] ≫ (mulL p ⊗ₘ mulR p)) :
    w = p ≫ Δ[X] ≫ (mulL q ⊗ₘ mulR q) := by
  have hR : mulR p ≫ 𝒮[X] = 𝒮[X] ≫ mulR p := by rw [← hc, mulL_antipode, hs, hc]
  have hW : (q ≫ Δ[X] ≫ mulL (pair p p)) ≫ X ◁ 𝒮[X] = w := by
    rw [h, mulL_pair, Category.assoc, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp, hc, hR]
  have hε : w ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X] := by
    have hp : 𝒮[X] ≫ mulR p ≫ ε[X] = ε[X] := by
      rw [← hc, mulL_counit p he, HopfObj.antipode_counit]
    have e : X ◁ 𝒮[X] ≫ (mulL p ⊗ₘ mulR p) ≫ X ◁ ε[X] = X ◁ ε[X] ≫ mulL p ▷ 𝟙_ C := by
      rw [← id_tensorHom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom,
        tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, hp]
      simp
    rw [h]
    simp only [Category.assoc]
    rw [reassoc_of% e, ComonObj.comul_counit_assoc, rightUnitor_naturality, Iso.inv_hom_id_assoc,
      comp_mulL, h₁]
  have hw := monodromy_antipode h7 hε
  have h₀ := pmul_antipode (p ≫ Δ[X] ≫ mulL (pair q q)) (q ≫ Δ[X] ≫ mulL (pair p p))
  rw [comul_pair_mul hc h₁ h₂, hW, pair, Category.assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
    Category.comp_id, HopfObj.one_antipode] at h₀
  set w₀ := p ≫ Δ[X] ≫ mulL (pair q q)
  have h' : w₀ ≫ X ◁ 𝒮[X] = w ≫ X ◁ 𝒮[X] := by
    rw [id_tensorHom] at h₀
    calc _ = (w₀ ≫ X ◁ 𝒮[X]) ≫ monodromy (w ≫ monodromy (w ≫ X ◁ 𝒮[X])) := by
          rw [hw, monodromy_one, Category.comp_id]
      _ = ((w₀ ≫ X ◁ 𝒮[X]) ≫ monodromy w) ≫ monodromy (w ≫ X ◁ 𝒮[X]) := by
          simp only [← monodromy_comp, Category.assoc]
      _ = _ := by rw [← h₀, Category.assoc, one_monodromy]
  have h'' := congrArg (· ≫ X ◁ S') h'
  simp only [Category.assoc, ← whiskerLeft_comp, hS, whiskerLeft_id, Category.comp_id] at h''
  rw [← h'']
  simp only [w₀, mulL_pair, central_inverse hc h₁]

/-- `(r6)` and `(p4)` are equivalent for a pair that satisfies `(r7)`. -/
theorem eq_comul_iff_eq_antipode (v : X ≅ X) (h3 : v.hom ≫ 𝒮[X] = 𝒮[X] ≫ v.hom)
    (h4 : v.hom ≫ ε[X] = ε[X]) (h5 : v.hom ▷ X ≫ μ[X] = μ[X] ≫ v.hom)
    (h5' : X ◁ v.hom ≫ μ[X] = μ[X] ≫ v.hom) :
    w = η[X] ≫ v.inv ≫ Δ[X] ≫ (v.hom ⊗ₘ v.hom) ↔
      w = η[X] ≫ v.hom ≫ Δ[X] ≫ (v.inv ⊗ₘ (v.inv ≫ 𝒮[X])) := by
  have i3 : v.inv ≫ 𝒮[X] = 𝒮[X] ≫ v.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, h3]
  have i4 : v.inv ≫ ε[X] = ε[X] := (Iso.inv_comp_eq _).2 h4.symm
  have i5 : v.inv ▷ X ≫ μ[X] = μ[X] ≫ v.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← h5, inv_hom_whiskerRight_assoc]
  have i5' : X ◁ v.inv ≫ μ[X] = μ[X] ≫ v.inv := by
    rw [Iso.eq_comp_inv, Category.assoc, ← h5', whiskerLeft_inv_hom_assoc]
  have hv : mulL (η[X] ≫ v.hom) = v.hom ∧ mulR (η[X] ≫ v.hom) = v.hom := one_comp_mul h5 h5'
  have hi : mulL (η[X] ≫ v.inv) = v.inv ∧ mulR (η[X] ≫ v.inv) = v.inv := one_comp_mul i5 i5'
  have hc := hi.1.trans hi.2.symm
  have h₁ : pmul (η[X] ≫ v.inv) (η[X] ≫ v.hom) = η[X] := by simp [← comp_mulL, hi.1]
  have h₂ : pmul (η[X] ≫ v.hom) (η[X] ≫ v.inv) = η[X] := by simp [← comp_mulL, hv.1]
  have he : (η[X] ≫ v.inv) ≫ ε[X] = 𝟙 _ := by rw [Category.assoc, i4, BimonObj.one_counit]
  have hs : (η[X] ≫ v.inv) ≫ 𝒮[X] = η[X] ≫ v.inv := by
    rw [Category.assoc, i3, HopfObj.one_antipode_assoc]
  have e : X ◁ 𝒮[X] ≫ (v.inv ⊗ₘ v.inv) = v.inv ⊗ₘ (v.inv ≫ 𝒮[X]) := by
    rw [i3, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  constructor
  · intro h
    have h' := eq_antipode_form hc h₁ h₂ he hs (by rw [hv.1, hv.2, Category.assoc]; exact h) h7
    rw [hi.1, hi.2, e, Category.assoc] at h'
    exact h'.symm
  · intro h
    have h' := eq_comul_of_eq_antipode hS h7 hc h₁ h₂ he hs
      (by rw [hi.1, hi.2, e, Category.assoc]; exact h)
    rwa [hv.1, hv.2, Category.assoc] at h'

end FurtherTheory.BP
