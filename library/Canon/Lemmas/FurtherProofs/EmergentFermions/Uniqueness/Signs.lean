/-
The signs of a comparison of two associators in normal form.
-/
import Canon.Lemmas.Bicategory.HomomorphismCellSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.ModelSigns
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Shift
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Sides

/-!
# The signs of a comparison

An automorphism of the tensor product of the delooping over an Ising category passes the fermion of
either variable as the braiding does, up to a sign.  If it carries one associator in normal form to
another one, then these signs are made of two functions on the group.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_signs`: automorphisms have signs.
* `FurtherProofs.EmergentFermions.FermionDelooping.TensorSigns.shift`: the signs do not see the
  involution.
* `FurtherProofs.EmergentFermions.FermionDelooping.exists_comparisonSigns`: **the signs of a
  comparison**.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.Bicategory (tensorLeftAssoc tensorRightAssoc)
open Bicategory.TensorComparison
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} {K : Type w} [Group K] {c : CentralInvolution K}

/-- The equations between the signs of a comparison and the twists, solved. -/
private theorem eq_of_signs {K : Type*} [Group K] {a b l₁ l₂ : K → K → ZMod 2}
    (h : ∀ k l m, l₁ k l + l₁ (k * l) m = l₁ k (l * m) ∧
      l₂ k l + l₁ (k * l) m = l₁ l m + l₂ k (l * m) ∧
      l₂ (k * l) m + a k l = b k l + (l₂ l m + l₂ k (l * m))) :
    (∀ k l, l₁ k l = l₁ 1 k + l₁ 1 (k * l)) ∧
      (∀ k l, l₂ k l = l₂ k 1 + l₁ 1 k + l₁ 1 1 + (l₁ 1 (k * l) + l₁ 1 l)) ∧
      ∀ k l, a k l + (l₂ (k * l) 1 + l₁ 1 (k * l) + l₁ 1 1) =
        b k l + ((l₂ l 1 + l₁ 1 l + l₁ 1 1) + (l₂ k 1 + l₁ 1 k + l₁ 1 1)) := by
  have h₁ (k l : K) : l₁ k l = l₁ 1 k + l₁ 1 (k * l) := by
    have := (h 1 k l).1
    rw [one_mul] at this
    grind
  have h₂ (k l : K) : l₂ k l = l₂ k 1 + l₁ 1 k + l₁ 1 1 + (l₁ 1 (k * l) + l₁ 1 l) := by
    have := (h k 1 l).2.1
    rw [one_mul, mul_one, h₁ k l, h₁ 1 l, one_mul] at this
    grind
  refine ⟨h₁, h₂, fun k l => ?_⟩
  have := (h k l 1).2.2
  rw [mul_one, h₂ k l] at this
  grind

section Signs

variable (Λ : Bicategory.Equivalence (((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)))
      ((tensor (F.steps c)).comp (Pseudofunctor.id _)))

/-- An automorphism of the tensor product has signs. -/
theorem exists_signs : ∃ l₁ l₂ : K → K → ZMod 2, TensorSigns Λ.hom l₁ l₂ := by
  have hΛ := FurtherTheory.isEquivalence_app (θ := Λ.hom) ⟨_, ⟨Λ.unit⟩, ⟨Λ.counit⟩⟩
  have h₁ (x y : FermionDelooping F c) : ∃ ε, HasSign ε (fstLoop x y) (fstLoop x y)
      (Λ.hom.naturality (loop F x ×ₘ 𝟙 y)) := by
    refine exists_hasSign Λ.hom (hΛ (x, y)) (f := loop F x ×ₘ 𝟙 y)
      (Iso.prod (loopCancel x) (Bicategory.leftUnitor (𝟙 y))) _ _ ?_ ?_
    · change (((𝟙 (F.line 1 ⊗ F.line 1) ⊗ₘ 𝟙 (𝟙_ M ⊗ 𝟙_ M)) ≫
        tensorμ (F.line 1) (F.line 1) (𝟙_ M) (𝟙_ M)) ≫
          ((ρ_ (F.line 1)).hom ⊗ₘ (ρ_ (F.line 1)).hom)) ≫ F.cancel.hom =
        (F.cancel.hom ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
      rw [tensorμ, braiding_tensorUnit_right]
      monoidal
    · change ((tensorμ (F.line 1) (F.line 1) (𝟙_ M) (𝟙_ M) ≫ 𝟙 _) ≫
          ((ρ_ (F.line 1)).hom ⊗ₘ (ρ_ (F.line 1)).hom)) ≫ F.cancel.hom =
        (F.cancel.hom ⊗ₘ (λ_ (𝟙_ M)).hom) ≫ (λ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M)
      rw [tensorμ, braiding_tensorUnit_right]
      monoidal
  have h₂ (x y : FermionDelooping F c) : ∃ ε, HasSign ε (sndLoop x y) (sndLoop x y)
      (Λ.hom.naturality (𝟙 x ×ₘ loop F y)) := by
    refine exists_hasSign Λ.hom (hΛ (x, y)) (f := 𝟙 x ×ₘ loop F y)
      (Iso.prod (Bicategory.leftUnitor (𝟙 x)) (loopCancel y)) _ _ ?_ ?_
    · change (((𝟙 (𝟙_ M ⊗ 𝟙_ M) ⊗ₘ 𝟙 (F.line 1 ⊗ F.line 1)) ≫
        tensorμ (𝟙_ M) (𝟙_ M) (F.line 1) (F.line 1)) ≫
          ((λ_ (F.line 1)).hom ⊗ₘ (λ_ (F.line 1)).hom)) ≫ F.cancel.hom =
        ((λ_ (𝟙_ M)).hom ⊗ₘ F.cancel.hom) ≫ (𝟙 (𝟙_ M) ⊗ₘ 𝟙 (𝟙_ M)) ≫ (λ_ (𝟙_ M)).hom
      rw [tensorμ, braiding_tensorUnit_left]
      monoidal
    · change ((tensorμ (𝟙_ M) (𝟙_ M) (F.line 1) (F.line 1) ≫ 𝟙 _) ≫
          ((λ_ (F.line 1)).hom ⊗ₘ (λ_ (F.line 1)).hom)) ≫ F.cancel.hom =
        ((λ_ (𝟙_ M)).hom ⊗ₘ F.cancel.hom) ≫ (λ_ (𝟙_ M)).hom ≫ 𝟙 (𝟙_ M)
      rw [tensorμ, braiding_tensorUnit_left]
      monoidal
  choose l₁ hl₁ using h₁
  choose l₂ hl₂ using h₂
  exact ⟨fun k l => l₁ ⟨k⟩ ⟨l⟩, fun k l => l₂ ⟨k⟩ ⟨l⟩, hl₁, hl₂⟩

end Signs

section Shift

variable (a : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c))))
  (Λ : ((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)) ⟶
      (tensor (F.steps c)).comp (Pseudofunctor.id _)) {x x' y y' : FermionDelooping F c}

omit [TensorCat.IsFusion ℂ M] in
include a in
/-- The sign at lines does not change along 1-morphisms that have a charge. -/
theorem tensorSign_eq_of_hasCharge {p : x ⟶ x'} {q : y ⟶ y'} {X Y W : M} {d e ε ε' : ZMod 2}
    (hp : F.HasCharge e (Hom.obj p))
    (hz : ¬ IsZero (W ⊗ (Hom.obj (Λ.app (x, y)) ⊗ (Hom.obj p ⊗ Hom.obj q))))
    {hX : (F.steps c).IsStep x.elt x.elt X} {hX' : (F.steps c).IsStep x'.elt x'.elt X}
    {hY : (F.steps c).IsStep y.elt y.elt Y} {hY' : (F.steps c).IsStep y'.elt y'.elt Y}
    (i : Y ≅ F.line d) (w : X ⊗ Y ≅ W)
    (h : SquarePasses (sign ε) w.hom w.hom
      (pairNat Λ (⟨X, hX⟩ : Hom x x) (⟨Y, hY⟩ : Hom y y)))
    (h' : SquarePasses (sign ε') w.hom w.hom
      (pairNat Λ (⟨X, hX'⟩ : Hom x' x') (⟨Y, hY'⟩ : Hom y' y'))) : ε' = ε := by
  have key {x x' : FermionDelooping F c} (p : x ⟶ x') {X : M}
      (hX : (F.steps c).IsStep x.elt x.elt X) (hX' : (F.steps c).IsStep x'.elt x'.elt X) :
      ∃ σ : (⟨X, hX⟩ : Hom x x) ≫ p ≅ p ≫ (⟨X, hX'⟩ : Hom x' x'),
        SquarePasses (sign 0) (𝟙 X) (𝟙 X) σ :=
    ⟨homIso (β_ X (Hom.obj p)), by simp [SquarePasses, Passes, mor, homIso]⟩
  obtain ⟨σ, hσ⟩ := key p hX hX'
  obtain ⟨τ, hτ⟩ := key q hY hY'
  have hw : (𝟙 X ⊗ₘ 𝟙 Y) ≫ w.hom = w.hom := by simp
  have h₀ := ((hσ.tensorNat a hτ (hp.braiding_inv i)).comp w.hom).congr rfl hw hw
  have hn := χNat_squareComm (S := withAssociator a) (S' := withAssociator a) Λ σ τ
  rw [Bicategory.id_mapSquare, Bicategory.id_mapSquare, Bicategory.id_mapSquare] at hn
  have e := Passes.unique (X := X ⊗ Y) (u := w.hom) ((h₀.pasteNat h' rfl).conj _ hn)
    (h.pasteNat h₀ rfl) hz
  simp only [← sign_add] at e
  linear_combination sign_injective e

variable {Λ}

include a in
/-- **The signs do not see the involution.** -/
theorem TensorSigns.shift {l₁ l₂ : K → K → ZMod 2} (h : TensorSigns Λ l₁ l₂)
    (hΛ : ∀ x, Bicategory.IsEquivalence (Λ.app x)) (hF : F.IsIsing) (e e' : ZMod 2) (k l : K) :
    l₁ (c.shift e k) (c.shift e' l) = l₁ k l ∧ l₂ (c.shift e k) (c.shift e' l) = l₂ k l := by
  obtain ⟨σ, hσ, hσ₁, -⟩ := hF
  have := TensorCat.IsFusion.simple_unit ℂ M
  have := F.simple_line 1
  have key (e : ZMod 2) (k : K) : ∃ p : (⟨k⟩ : FermionDelooping F c) ⟶ ⟨c.shift e k⟩,
      F.HasCharge e (Hom.obj p) ∧ ¬ IsZero (Hom.obj p) := by
    obtain rfl | rfl := bit_cases e
    · exact ⟨⟨𝟙_ M, .inr ⟨0, F.hasCharge_unit, rfl⟩⟩, F.hasCharge_unit, Simple.not_isZero (𝟙_ M)⟩
    · exact ⟨⟨σ, .inr ⟨1, hσ₁, rfl⟩⟩, hσ₁, Simple.not_isZero σ⟩
  obtain ⟨p, hp, hp'⟩ := key e k
  obtain ⟨q, -, hq'⟩ := key e' l
  have hA := isInvertible_obj (hΛ (⟨k⟩, ⟨l⟩))
  have hz := not_isZero_tensor (Simple.not_isZero (F.line 1)) (not_isZero_tensor
    (fun hz => TensorCat.not_isInvertible_of_isZero hz (id_nonzero _) hA)
      (not_isZero_tensor hp' hq'))
  exact ⟨tensorSign_eq_of_hasCharge a Λ (X := F.line 1) hp hz F.unit (ρ_ (F.line 1))
      (h.first ⟨k⟩ ⟨l⟩) (h.first _ _),
    tensorSign_eq_of_hasCharge a Λ (X := 𝟙_ M) hp hz (.refl (F.line 1)) (λ_ (F.line 1))
      (h.second ⟨k⟩ ⟨l⟩) (h.second _ _)⟩

end Shift

section Comparison

variable (P : LineCrossing F) {x y : AssociatorCochain c}
  {Λ : Bicategory.Equivalence (((Pseudofunctor.id (FermionDelooping F c)).prod
    (Pseudofunctor.id (FermionDelooping F c))).comp (tensor (F.steps c)))
      ((tensor (F.steps c)).comp (Pseudofunctor.id _))}
  {ω : ∀ A B C, AssocCell (S := tensorAssociator P x) (S' := tensorAssociator P y) Λ.hom A B C}

/-- The scalars of the two sides of an associativity cell agree. -/
theorem scalar_eq
    (hω : AssocCellNatural (S := tensorAssociator P x) (S' := tensorAssociator P y) Λ.hom ω)
    {A B C : FermionDelooping F c} {f : A ⟶ A} {g : B ⟶ B} {h : C ⟶ C} {s s' : ℂ}
    (e : (Hom.obj f ⊗ Hom.obj g) ⊗ Hom.obj h ≅ F.line 1)
    {v : Hom.obj f ⊗ (Hom.obj g ⊗ Hom.obj h) ⟶ F.line 1}
    (hs : SquarePasses s e.hom v (leftNat (tensorAssociator P y).associator
      (tensorAssociator P x).associator Λ.hom f g h))
    (hs' : SquarePasses s' e.hom v (rightNat (tensorAssociator P y).associator
      (tensorAssociator P x).associator Λ.hom f g h)) : s = s' := by
  have := TensorCat.IsFusion.simple_unit ℂ M
  have hΛ := FurtherTheory.isEquivalence_app (θ := Λ.hom) ⟨_, ⟨Λ.unit⟩, ⟨Λ.counit⟩⟩
  have hR : Bicategory.IsEquivalence ((assocSideRight (S := tensorAssociator P x)
      (S' := tensorAssociator P y) Λ.hom).app ((A, B), C)) :=
    (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := tensorAssociator P y) A B C).comp
      ((SymBicatGeneral.isEquivalence_tensorHom (tensorAssociator P y) (.id A) (hΛ (B, C))).comp
        (hΛ (A, (tensor (F.steps c)).obj (B, C))))
  exact Passes.unique (u := e.hom) (hs.conj (ω A B C) (hω f g h)) hs' fun hz =>
    TensorCat.not_isInvertible_of_isZero hz (id_nonzero _)
      (F.isInvertible.tensor (isInvertible_obj hR))

/-- The signs of a comparison. -/
theorem signs_eq (hc : c.elt ≠ 1)
    (hω : AssocCellNatural (S := tensorAssociator P x) (S' := tensorAssociator P y) Λ.hom ω)
    {l₁ l₂ : K → K → ZMod 2} (hl : TensorSigns Λ.hom l₁ l₂) (k l m : K) :
    l₁ k l + l₁ (k * l) m = l₁ k (l * m) ∧ l₂ k l + l₁ (k * l) m = l₁ l m + l₂ k (l * m) ∧
      l₂ (k * l) m + x.twist k l = y.twist k l + (l₂ l m + l₂ k (l * m)) := by
  have hx := associatorSigns_tensorAssociator P x
  have hy := associatorSigns_tensorAssociator P y
  have h₁ := scalar_eq P hω (A := ⟨k⟩) (B := ⟨l⟩) (C := ⟨m⟩) (f := loop F _) (g := 𝟙 _)
    (h := 𝟙 _) (⊗𝟙 : (F.line 1 ⊗ 𝟙_ M) ⊗ 𝟙_ M ≅ F.line 1)
    (sideLeft_first hl hx ⟨k⟩ ⟨l⟩ ⟨m⟩) (sideRight_first hl hy ⟨k⟩ ⟨l⟩ ⟨m⟩)
  have h₂ := scalar_eq P hω (A := ⟨k⟩) (B := ⟨l⟩) (C := ⟨m⟩) (f := 𝟙 _) (g := loop F _)
    (h := 𝟙 _) (⊗𝟙 : (𝟙_ M ⊗ F.line 1) ⊗ 𝟙_ M ≅ F.line 1)
    (sideLeft_second hl hx ⟨k⟩ ⟨l⟩ ⟨m⟩) (sideRight_second hl hy ⟨k⟩ ⟨l⟩ ⟨m⟩)
  have h₃ := scalar_eq P hω (A := ⟨k⟩) (B := ⟨l⟩) (C := ⟨m⟩) (f := 𝟙 _) (g := 𝟙 _)
    (h := loop F _) (⊗𝟙 : (𝟙_ M ⊗ 𝟙_ M) ⊗ F.line 1 ≅ F.line 1)
    (sideLeft_third hl hx ⟨k⟩ ⟨l⟩ ⟨m⟩ hc) (sideRight_third hl hy ⟨k⟩ ⟨l⟩ ⟨m⟩)
  have h₁' := sign_injective h₁
  have h₂' := sign_injective h₂
  have h₃' := sign_injective h₃
  simp only [Pi.zero_apply, add_zero, zero_add] at h₁' h₂' h₃'
  exact ⟨h₁', h₂', h₃'⟩

/-- **The signs of a comparison of two associators in normal form.** -/
theorem exists_comparisonSigns (hF : F.IsIsing) (hc : c.elt ≠ 1)
    (hω : AssocCellNatural (S := tensorAssociator P x) (S' := tensorAssociator P y) Λ.hom ω) :
    ∃ s t : K → ZMod 2, (∀ e k, s (c.shift e k) = s k) ∧ (∀ e k, t (c.shift e k) = t k) ∧
      TensorSigns Λ.hom (fun k l => s k + s (k * l)) (fun k l => t k + (s (k * l) + s l)) ∧
      ∀ k l, x.twist k l + t (k * l) = y.twist k l + (t l + t k) := by
  obtain ⟨l₁, l₂, hl⟩ := exists_signs Λ
  have hs := hl.shift (tensorAssociator P x).associator
    (FurtherTheory.isEquivalence_app (θ := Λ.hom) ⟨_, ⟨Λ.unit⟩, ⟨Λ.counit⟩⟩) hF
  obtain ⟨h₁, h₂, h₃⟩ := eq_of_signs (signs_eq P hc hω hl)
  refine ⟨fun k => l₁ 1 k, fun k => l₂ k 1 + l₁ 1 k + l₁ 1 1, fun e k => ?_, fun e k => ?_, ?_, h₃⟩
  · have := (hs 0 e 1 k).1
    rwa [c.shift_zero] at this
  · have h := (hs 0 e 1 k).1
    have h' := (hs e 0 k 1).2
    rw [c.shift_zero] at h h'
    simp only [h, h']
  · exact (show l₁ = _ from funext fun k => funext (h₁ k)) ▸
      (show l₂ = _ from funext fun k => funext (h₂ k)) ▸ hl

end Comparison

end FurtherProofs.EmergentFermions.FermionDelooping
