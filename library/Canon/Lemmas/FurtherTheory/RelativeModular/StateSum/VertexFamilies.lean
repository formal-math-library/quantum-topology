/-
Dual families of vectors on the two sides of a face.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.VertexBases

/-!
# Dual families of vectors

The vectors on three ends and those on the flipped ends in the opposite order correspond linearly
to the morphisms out of and into a tensor product of two of the ends, and the theta pairing to
their weighted composite. So finite families that span both spaces and are dual exist as soon as
that product has generic degree.

## Main results

* `SpineCalculus.thetaPairing_eq_bends`: the theta pairing in terms of bent vertices.
* `SpineCalculus.isGenericSimple_signedEnd`: the object of an end with generic simple colour.
* `SpineCalculus.exists_dual_vertexFamilies`: the dual spanning families.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The theta pairing at a first colour in `I₀` in terms of the bent vertices. -/
theorem thetaPairing_eq_bends (I₀ : ObjectProperty C) (d : C → k) (e₁ e₂ e₃ : C × Bool)
    (h₁ : I₀ e₁.1) (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k I₀ d x y = d e₁.1 * endScalar k
      (letI := endPairing (e := e₁) (e' := flipEnd e₁) rfl
       letI := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
       letI := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
       Pivotal.splitLast (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁) y ≫
        mergeVertex (signedEnd id e₃) (signedEnd id e₂) x) := by
  rw [thetaPairing, if_pos h₁, MarkedDrawing.cutValue, cutEnd_thetaGraph]
  rfl

/-- The object of an end with a generic simple colour is generic simple, of the same modified
dimension. -/
theorem isGenericSimple_signedEnd (hC : IsAmbidextrousSpherical k 𝒞 X d) :
    ∀ (e : C × Bool), IsGenericSimple k 𝒞 X e.1 →
      IsGenericSimple k 𝒞 X (signedEnd id e) ∧ d (signedEnd id e) = d e.1
  | (_, true), h => ⟨h, rfl⟩
  | (V, false), h => ⟨hC.isGenericSimple_rightDual h, hC.dim_rightDual V h⟩

/-- The two spaces of vectors at a face have finite spanning families that are dual for the theta
pairing, when two of the ends have a product of generic degree. -/
theorem exists_dual_vertexFamilies (hC : IsAmbidextrousSpherical k 𝒞 X d) {g : G} (hg : g ∉ X)
    (e₁ e₂ e₃ : C × Bool) (h₁ : IsGenericSimple k 𝒞 X e₁.1)
    (hP : 𝒞 g (signedEnd id (flipEnd e₃) ⊗ signedEnd id (flipEnd e₂))) :
    ∃ (n : ℕ) (x : Fin n → (𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])))
      (y : Fin n → (𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))),
      (∀ z, ∃ a : Fin n → k, z = ∑ i, a i • x i) ∧ (∀ z, ∃ a : Fin n → k, z = ∑ i, a i • y i) ∧
        ∀ i j, thetaPairing k (IsGenericSimple k 𝒞 X) d (x i) (y j) = if i = j then 1 else 0 := by
  let := endPairing (e := e₁) (e' := flipEnd e₁) rfl
  let := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
  let := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
  obtain ⟨hU, hd⟩ := isGenericSimple_signedEnd hC e₁ h₁
  obtain ⟨D⟩ := exists_dualBases_of_generic hC hU hg hP
  let s := LinearEquiv.ofBijective (splitLastLinearMap (k := k) (A := signedEnd id (flipEnd e₃))
      (B := signedEnd id (flipEnd e₂)) (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁))
    (bijective_splitLast _)
  let m := LinearEquiv.ofBijective (mergeVertexLinearMap (k := k)
      (A := signedEnd id (flipEnd e₃)) (B := signedEnd id (flipEnd e₂)) (Z := signedEnd id e₁)
      (signedEnd id e₃) (signedEnd id e₂)) (bijective_mergeVertex _ _)
  refine ⟨D.card, fun i => m.symm (D.out i), fun i => s.symm (D.into i), fun z => ?_, fun z => ?_,
    fun i j => ?_⟩
  · refine ⟨fun r => hC.isTrivalentAmbidextrous.value hU (D.into r ≫ m z), m.injective ?_⟩
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact D.expand_out (m z)
  · refine ⟨fun r => hC.isTrivalentAmbidextrous.value hU (s z ≫ D.out r), s.injective ?_⟩
    simp only [map_sum, map_smul, LinearEquiv.apply_symm_apply]
    exact D.expand_into (s z)
  · rw [thetaPairing_eq_bends (IsGenericSimple k 𝒞 X) d e₁ e₂ e₃ h₁, ← hd,
      show Pivotal.splitLast (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁)
        (s.symm (D.into j)) = D.into j from s.apply_symm_apply _,
      show mergeVertex (signedEnd id e₃) (signedEnd id e₂) (m.symm (D.out i)) = D.out i from
        m.apply_symm_apply _, ← value_eq_endScalar hC.isTrivalentAmbidextrous hU, D.value_comp]
    simp [eq_comm]

end SpineCalculus
