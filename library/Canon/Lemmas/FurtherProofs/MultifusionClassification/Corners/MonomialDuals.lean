import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Monomial
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.ArrowClasses

/-!
# Duals of monomial matrices

A monomial matrix whose shape is invertible has a dual if its entries have duals.

## Main results

* `FurtherProofs.GrayCategories.Monomial.isDualPair`: matrices with dual entries are dual.
-/

universe w u

open CategoryTheory HigherFusion

namespace FurtherProofs.GrayCategories.Monomial

open ArrowClasses

variable {k : Type w} [Field k] {ι : Type} [Finite ι] {S : Submonoid (Function.End ι)}
  {D : LinearGrayCat.{w, u} k ι}

/-- Families of inverse 1-morphisms give inverse 1-morphisms of matrices. -/
theorem cls_of_mul_cls_of {σ : S} {X Y Y' X' : shape S D σ} (f : X ⟶ Y) (g : Y' ⟶ X')
    (hY : (⟨σ, Y⟩ : matrices S D) = ⟨σ, Y'⟩) (hX : (⟨σ, X'⟩ : matrices S D) = ⟨σ, X⟩)
    (h : ∀ i, cls (B := D.hom i (σ.1 i)) (f i) * cls (B := D.hom i (σ.1 i)) (g i) = 1) :
    cls ((inclusion (shape S D) σ X Y).obj f) * cls ((inclusion (shape S D) σ Y' X').obj g) =
      1 := by
  obtain rfl := sigma_mk_injective hY
  obtain rfl := sigma_mk_injective hX
  have e (i : ι) : Nonempty (f i ≫ g i ≅ 𝟙 (X' i)) :=
    cls_eq_iff.1 ((cls_comp _ _).trans ((h i).trans (cls_id _).symm))
  rw [← cls_comp, ← cls_id (B := matrices S D) ⟨σ, X'⟩, cls_eq_iff]
  exact ⟨(inclusion (shape S D) σ X' X').mapIso (familiesIso fun i => (e i).some)⟩

/-- Matrices with equal entries are equal. -/
theorem ext {A A' : matrices S D} (h : ∀ i, A.1.1 i = A'.1.1 i) (h' : ∀ i, A.2 i ≍ A'.2 i) :
    A = A' := by
  obtain ⟨⟨σ, hσ⟩, A⟩ := A
  obtain ⟨⟨σ', hσ'⟩, A'⟩ := A'
  obtain rfl : σ = σ' := funext h
  obtain rfl : A = A' := funext fun i => eq_of_heq (h' i)
  rfl

omit [Finite ι] in
/-- Products of equal objects are equal. -/
private theorem tensor_heq {i i' j l l' : ι} (hi : i = i') (hl : l = l') {x : D.hom i j}
    {x' : D.hom i' j} {y : D.hom j l} {y' : D.hom j l'} (hx : x ≍ x') (hy : y ≍ y') :
    D.tensor x y ≍ D.tensor x' y' := by
  subst hi hl
  cases hx
  cases hy
  rfl

variable {σ τ : S} {a : ∀ i, D.hom i (σ.1 i)} {b : ∀ j, D.hom j (τ.1 j)}

/-- Matrices with dual entries are dual. -/
theorem isDualPair (h₁ : ∀ i, τ.1 (σ.1 i) = i) (h₂ : ∀ j, σ.1 (τ.1 j) = j)
    (a' : ∀ j, D.hom (τ.1 j) j) (ha : ∀ j, a (τ.1 j) ≍ a' j) (hd : ∀ j, D.IsDualPair (a' j) (b j)) :
    (monomialMatrices S D).IsDualPair (i := 0) (j := 0) ⟨σ, a⟩ ⟨τ, b⟩ := by
  choose ev coev h using fun j => isDualPair_iff.1 (hd j)
  have ha' (i : ι) : a i ≍ a' (σ.1 i) := (congr_arg_heq a (h₁ i)).symm.trans (ha (σ.1 i))
  have hc (i j : ι) (hj : τ.1 j = i) : ∃ (C : D.hom i i) (c : D.unit i ⟶ C),
      C ≍ D.tensor (a' j) (b j) ∧ c ≍ coev j := by
    subst hj
    exact ⟨_, _, HEq.rfl, HEq.rfl⟩
  choose C c hC hc using fun i => hc i (σ.1 i) (h₁ i)
  let U : shape S D 1 := fun i => D.unit i
  let E : shape S D 1 := fun j => D.tensor (b j) (a' j)
  let C' : shape S D 1 := C
  have hx : tensor (S := S) ⟨σ, a⟩ ⟨τ, b⟩ = ⟨1, C'⟩ := ext h₁ fun i =>
    (tensor_heq (h₁ i).symm rfl (ha' i) HEq.rfl).trans (hC i).symm
  have hy : tensor (S := S) ⟨τ, b⟩ ⟨σ, a⟩ = ⟨1, E⟩ := ext h₂ fun j =>
    tensor_heq rfl (h₂ j) HEq.rfl (ha j)
  let e := (inclusion (shape S D) 1 E U).obj ev
  let d := (inclusion (shape S D) 1 U C').obj c
  have he : cls (eqToHom hy ≫ e) = cls e :=
    (cls_comp _ _).trans ((congrArg (· * _) (cls_eqToHom hy)).trans (one_mul _))
  have hd : cls (d ≫ eqToHom hx.symm) = cls d :=
    (cls_comp _ _).trans ((congrArg (_ * ·) (cls_eqToHom hx.symm)).trans (mul_one _))
  refine isDualPair_iff.2 ⟨eqToHom hy ≫ e, d ≫ eqToHom hx.symm,
    (congrArg₂ (· * ·) (congrArg (tensorRight (monomialMatrices S D) _) hd)
      (congrArg (tensorLeft (monomialMatrices S D) _) he)).trans ?_,
    (congrArg₂ (· * ·) (congrArg (tensorLeft (monomialMatrices S D) _) hd)
      (congrArg (tensorRight (monomialMatrices S D) _) he)).trans ?_⟩
  · have zigzag (i j : ι) (hj : τ.1 j = i) (x : D.hom i j) (hx : x ≍ a' j) (C : D.hom i i)
        (c : D.unit i ⟶ C) (hC : C ≍ D.tensor (a' j) (b j)) (hc : c ≍ coev j) :
        tensorRight D x (cls c) * tensorLeft D x (cls (ev j)) = 1 := by
      subst hj
      cases hx
      cases hC
      cases hc
      exact (h j).1
    exact cls_of_mul_cls_of (σ := σ) (X := fun i => D.tensor (D.unit i) (a i))
      (Y := fun i => D.tensor (C i) (a i)) (Y' := fun i => D.tensor (a i) (E (σ.1 i)))
      (X' := fun i => D.tensor (a i) (D.unit (σ.1 i)))
      (fun i => ((D.right (a i)).map _ _).obj (c i))
      (fun i => ((D.left (a i)).map _ _).obj (ev (σ.1 i)))
      ((congrArg (tensor · ⟨σ, a⟩) hx.symm).trans ((tensor_assoc _ _ _).trans
        (congrArg (tensor ⟨σ, a⟩) hy)))
      ((tensor_unit ⟨σ, a⟩).trans (unit_tensor ⟨σ, a⟩).symm)
      fun i => zigzag i (σ.1 i) (h₁ i) (a i) (ha' i) (C i) (c i) (hC i) (hc i)
  · have zigzag (j : ι) (C : D.hom (τ.1 j) (τ.1 j)) (c : D.unit (τ.1 j) ⟶ C)
        (hC : C ≍ D.tensor (a' j) (b j)) (hc : c ≍ coev j) :
        tensorLeft D (b j) (cls c) * tensorRight D (b j) (cls (ev j)) = 1 := by
      cases hC
      cases hc
      exact (h j).2
    exact cls_of_mul_cls_of (σ := τ) (X := fun j => D.tensor (b j) (D.unit (τ.1 j)))
      (Y := fun j => D.tensor (b j) (C (τ.1 j))) (Y' := fun j => D.tensor (E j) (b j))
      (X' := fun j => D.tensor (D.unit j) (b j))
      (fun j => ((D.left (b j)).map _ _).obj (c (τ.1 j)))
      (fun j => ((D.right (b j)).map _ _).obj (ev j))
      ((congrArg (tensor ⟨τ, b⟩) hx.symm).trans ((tensor_assoc _ _ _).symm.trans
        (congrArg (tensor · ⟨τ, b⟩) hy)))
      ((unit_tensor ⟨τ, b⟩).trans (tensor_unit ⟨τ, b⟩).symm)
      fun j => zigzag j (C (τ.1 j)) (c (τ.1 j))
        ((hC (τ.1 j)).trans (congr_arg_heq (fun j => D.tensor (a' j) (b j)) (h₂ j)))
        ((hc (τ.1 j)).trans (congr_arg_heq coev (h₂ j)))

end FurtherProofs.GrayCategories.Monomial
