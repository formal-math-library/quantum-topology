import Canon.Lemmas.FurtherProofs.EmergentFermions.Classes.Cells
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Commutation
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.ModelSigns
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Shift
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Sides
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.TensorAutomorphism

/-!
# The normal form of associators

Let an associator of the tensor product of the delooping over an Ising category have a pentagonator.
An automorphism of the tensor product carries it to the associator of a charge. The automorphism
removes the signs at the fermions of the first two variables, the twist is what remains of those of
the third one, and the charge is read off from the components at one object in every class.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_normalForm`: the normal form.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.Bicategory (Pentagonator tensorLeftAssoc tensorRightAssoc)
open Bicategory.TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}
  (a : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c))))

/-- Equivalences between objects of the same element are lines. -/
theorem exists_iso_line (hF : F.IsIsing) (hc : c.elt ≠ 1) {x y : FermionDelooping F c} {f : x ⟶ y}
    (h : Bicategory.IsEquivalence f) (hxy : x.elt = y.elt) :
    ∃ e, Nonempty (Hom.obj f ≅ F.line e) := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have := TensorCat.IsInvertible.simple_tensor_left ℂ (isInvertible_obj h) (𝟙_ M)
  have hf : Simple (Hom.obj f) := Simple.of_iso (ρ_ _).symm
  obtain ⟨e, he, h'⟩ := (Hom.isStep f).resolve_left (Simple.not_isZero _)
  obtain rfl : e = 0 := c.eq_of_shift_eq hc (h'.symm.trans (hxy.symm.trans (c.shift_zero _).symm))
  obtain ⟨σ, hσ, hσ₁, hF⟩ := hF
  refine (hF _ hf).resolve_right fun ⟨i⟩ => ?_
  exact absurd (he.eq (hσ₁.of_retract (.ofIso i)) (Simple.not_isZero _)) zero_ne_one

/-- Some line makes the two sides of an associativity cell isomorphic. -/
theorem exists_charge (hF : F.IsIsing) (hc : c.elt ≠ 1)
    (Λ : Bicategory.Equivalence (((Pseudofunctor.id (FermionDelooping F c)).prod
        (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)))
          ((tensor (F.steps c)).comp (Pseudofunctor.id _))) (x y z : FermionDelooping F c) :
    ∃ q, Nonempty ((Hom.obj (Λ.hom.app (x, y)) ⊗ 𝟙_ M) ⊗
        (Hom.obj (Λ.hom.app ((tensor (F.steps c)).obj (x, y), z)) ⊗ F.line q) ≅
      Hom.obj ((assocSideRight (S := withAssociator a) (S' := withAssociator a) Λ.hom).app
        ((x, y), z))) := by
  have hΛ := FurtherTheory.isEquivalence_app (θ := Λ.hom) ⟨_, ⟨Λ.unit⟩, ⟨Λ.counit⟩⟩
  have h : Bicategory.IsEquivalence ((assocSideRight (S := withAssociator a)
      (S' := withAssociator a) Λ.hom).app ((x, y), z)) :=
    (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := withAssociator a) x y z).comp
      ((SymBicatGeneral.isEquivalence_tensorHom (withAssociator a) (.id x) (hΛ (y, z))).comp
        (hΛ (x, (tensor (F.steps c)).obj (y, z))))
  obtain ⟨p, ⟨i⟩⟩ := exists_iso_line hF hc (hΛ (x, y)) rfl
  obtain ⟨p', ⟨i'⟩⟩ := exists_iso_line hF hc (hΛ ((tensor (F.steps c)).obj (x, y), z)) rfl
  obtain ⟨r, ⟨j⟩⟩ := exists_iso_line hF hc h (mul_assoc x.elt y.elt z.elt)
  have hr : p + (p' + (p + p' + r)) = r := by grind
  exact ⟨p + p' + r, ⟨((ρ_ _ ≪≫ i) ⊗ᵢ ((i' ⊗ᵢ Iso.refl _) ≪≫ F.mul rfl)) ≪≫ F.mul hr ≪≫ j.symm⟩⟩

omit [TensorCat.IsFusion ℂ M] in
/-- The threefold tensor product sends 1-morphisms between different classes to zero. -/
theorem isZero_tensorTriple {X Y : (FermionDelooping F c × FermionDelooping F c) ×
    FermionDelooping F c} (f : X ⟶ Y)
    (h : ((cls X.1.1, cls X.1.2), cls X.2) ≠ ((cls Y.1.1, cls Y.1.2), cls Y.2)) :
    IsZero (Hom.obj ((tensorTriple F c).map f)) := by
  by_cases h₁ : cls X.1.1 = cls Y.1.1
  · by_cases h₂ : cls X.1.2 = cls Y.1.2
    · refine isZero_tensor_right _ ((isZero_iff _).1 (isZero_of_cls_ne f.2 fun h₃ => h ?_))
      rw [h₁, h₂, h₃]
    · exact isZero_tensor_left (isZero_tensor_right _
        ((isZero_iff _).1 (isZero_of_cls_ne f.1.2 h₂))) _
  · exact isZero_tensor_left (isZero_tensor_left
      ((isZero_iff _).1 (isZero_of_cls_ne f.1.1 h₁)) _) _

variable {a}

/-- **Normal form of associators.** -/
theorem exists_normalForm (P : LineCrossing F) (hF : F.IsIsing) (hc : c.elt ≠ 1)
    (π : Pentagonator (withAssociator a)) :
    ∃ (x : AssociatorCochain c) (Λ : Bicategory.Equivalence
        (((Pseudofunctor.id (FermionDelooping F c)).prod
          (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)))
            ((tensor (F.steps c)).comp (Pseudofunctor.id _)))
      (ω : ∀ p q r, AssocCell (S := tensorAssociator P x) (S' := withAssociator a) Λ.hom p q r),
      AssocCellNatural (S := tensorAssociator P x) (S' := withAssociator a) Λ.hom ω := by
  obtain ⟨κ₁, κ₂, κ₃, h⟩ := exists_associatorSigns a
  have hp := h.pentagon π hc
  have hs := h.shift hF
  -- an automorphism of the tensor product that removes the signs of the first two variables
  let l₁ (y z : K) := κ₁ 1 y z
  let l₂ (x z : K) := κ₂ x 1 z + κ₁ 1 x z
  have hl₁ (e e' : ZMod 2) (x y : K) : l₁ (c.shift e x) (c.shift e' y) = l₁ x y := by
    simpa using (hs 0 e e' 1 x y).1
  have hl₂ (e e' : ZMod 2) (x y : K) : l₂ (c.shift e x) (c.shift e' y) = l₂ x y := by
    have h₁ := (hs 0 e e' 1 x y).1
    have h₂ := (hs e 0 e' x 1 y).2.1
    rw [c.shift_zero] at h₁ h₂
    simp only [l₂, h₁, h₂]
  obtain ⟨Λ, hΛ⟩ := exists_tensorSigns P hc hl₁ hl₂
  -- the twist is what remains of the signs of the third variable
  let τ (x y : K) := κ₃ x y 1 + l₂ (x * y) 1 + l₂ y 1 + l₂ x y
  have hτ (e e' : ZMod 2) (x y : K) : τ (c.shift e x) (c.shift e' y) = τ x y := by
    have h₁ := (hs e e' 0 x y 1).2.2
    have h₂ := hl₂ (e + e') 0 (x * y) 1
    have h₃ := hl₂ e' 0 y 1
    rw [c.shift_zero] at h₁ h₂ h₃
    simp only [τ, h₁, c.shift_mul_shift, h₂, h₃, hl₂]
  have hκ₁ (x y z : K) : κ₁ x y z + l₁ x (y * z) = l₁ x y + (l₁ (x * y) z + 0) := by
    have h₁ := (hp 1 x y z).1
    rw [one_mul] at h₁
    grind
  have hκ₂ (x y z : K) : κ₂ x y z + (l₁ y z + l₂ x (y * z)) = l₂ x y + (l₁ (x * y) z + 0) := by
    have h₁ := (hp x 1 y z).2.1
    have h₂ := hκ₁ x y z
    rw [one_mul, mul_one] at h₁
    grind
  have hκ₃ (x y z : K) : κ₃ x y z + (l₂ y z + l₂ x (y * z)) = l₂ (x * y) z + τ x y := by
    have h₁ := (hp x y 1 z).2.2.1
    have h₂ := hκ₂ x y z
    have h₃ := hκ₂ y 1 z
    have h₄ := hκ₂ (x * y) 1 z
    rw [one_mul, mul_one] at h₁ h₃ h₄
    grind
  -- the charge makes the components isomorphic at the points
  obtain ⟨i, hi, hi₀⟩ := exists_position F hc
  choose q hq using exists_charge a hF hc Λ
  let x : AssociatorCochain c :=
    { twist := τ
      charge k l m := q (point F k) (point F l) (point F m) + τ k l * i m
      twist_shift := hτ
      charge_shift e e' e'' k l m := by
        rw [c.mk_shift, c.mk_shift, c.mk_shift, hτ, hi]
        ring }
  have hx (γ δ ε : K ⧸ c.subgroup) : x.charge (point F γ).elt (point F δ).elt (point F ε).elt =
      q (point F γ) (point F δ) (point F ε) := by
    have h (γ : K ⧸ c.subgroup) : ((point F γ).elt : K ⧸ c.subgroup) = γ := cls_point (F := F) γ
    simp only [x, h, hi₀, mul_zero, add_zero]
  -- isomorphisms at the points commute with the fermions and extend
  let θ := assocSideLeft (S := tensorAssociator P x) (S' := withAssociator a) Λ.hom
  let θ' := assocSideRight (S := tensorAssociator P x) (S' := withAssociator a) Λ.hom
  let e (γ : ((K ⧸ c.subgroup) × (K ⧸ c.subgroup)) × (K ⧸ c.subgroup)) :
      θ.app ((point F γ.1.1, point F γ.1.2), point F γ.2) ≅
        θ'.app ((point F γ.1.1, point F γ.1.2), point F γ.2) :=
    homIso (whiskerLeftIso _ (whiskerLeftIso _ (eqToIso (congrArg F.line (hx _ _ _)))) ≪≫
      (hq (point F γ.1.1) (point F γ.1.2) (point F γ.2)).some)
  choose r _ _ using fun y => exists_pointRetraction hF (c := c) y
  have hμ := associatorSigns_tensorAssociator P x
  refine Exists.elim (exists_isoFamily_of_points (θ := θ) (θ' := θ')
    (cls := fun X => ((cls X.1.1, cls X.1.2), cls X.2))
    (R := fun γ => ((point F γ.1.1, point F γ.1.2), point F γ.2)) (fun γ => by simp [cls_point])
    (fun X => ((r X.1.1).prod (r X.1.2)).prod (r X.2))
    (fun f hf _ g => (isZero_iff _).2 (isZero_tensor_left (isZero_tensorTriple f hf) _)) e
    fun γ => commutes_of_loops hF hc ?_ ?_ ?_)
    fun m hm => ⟨x, Λ, fun A B C => m ((A, B), C), fun f g h => hm.1 ((f ×ₘ g) ×ₘ h)⟩
  · exact Passes.commutes (sideLeft_first hΛ hμ _ _ _)
      ((sideRight_first hΛ h _ _ _).congr (congrArg sign (hκ₁ _ _ _)) rfl rfl) _
  · exact Passes.commutes (sideLeft_second hΛ hμ _ _ _)
      ((sideRight_second hΛ h _ _ _).congr (congrArg sign (hκ₂ _ _ _)) rfl rfl) _
  · exact Passes.commutes (sideLeft_third hΛ hμ _ _ _ hc)
      ((sideRight_third hΛ h _ _ _).congr (congrArg sign (hκ₃ _ _ _)) rfl rfl) _

end FurtherProofs.EmergentFermions.FermionDelooping
