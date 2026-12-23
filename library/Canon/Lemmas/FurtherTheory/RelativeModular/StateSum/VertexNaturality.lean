/-
The theta pairing and the modified 6j-symbol under isomorphisms of the ends.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.ThetaPairing

/-!
# Isomorphisms of the ends at trivalent vertices

With generic simple colours the theta pairing is bilinear. Isomorphisms of the ends that respect
the evaluations keep it, commute with the cyclic isomorphisms of a labelled tetrahedron and keep
its modified 6j-symbol.

## Main results

* `SpineCalculus.thetaPairingLinearMap`: the pairing as a bilinear map.
* `SpineCalculus.thetaPairing_map`: it is natural.
* `SpineCalculus.vertexMap`: vectors carried along isomorphisms of the ends.
* `SpineCalculus.modifiedSixJ_vertexMap`: the symbol is natural.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB ModifiedTrace TensorCat RelativeModular TetrahedralLabelling

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing edgePairing

section Theta

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) {e₁ e₂ e₃ : C × Bool}

/-- The theta pairing at a generic simple first colour as a bilinear map. -/
noncomputable def thetaPairingLinearMap (h₁ : IsGenericSimple k 𝒞 X e₁.1) :
    (𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])) →ₗ[k]
      (𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) →ₗ[k] k :=
  letI := endPairing (e := e₁) (e' := flipEnd e₁) rfl
  letI := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
  letI := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
  have hs := (isGenericSimple_signedEnd hC e₁ h₁).1.1
  LinearMap.mk₂ k (fun x y => thetaPairing k (IsGenericSimple k 𝒞 X) d x y)
    (fun x x' y => by
      simp only [thetaPairing_eq_bends _ d e₁ e₂ e₃ h₁]
      refine (congrArg (fun z => d e₁.1 * endScalar k
          (Pivotal.splitLast (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁) y ≫ z))
        (map_add (mergeVertexLinearMap (k := k) (signedEnd id e₃) (signedEnd id e₂)) x x')).trans ?_
      rw [Preadditive.comp_add, hs.endScalar_add, mul_add]
      rfl)
    (fun c x y => by
      simp only [thetaPairing_eq_bends _ d e₁ e₂ e₃ h₁]
      refine (congrArg (fun z => d e₁.1 * endScalar k
          (Pivotal.splitLast (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁) y ≫ z))
        (map_smul (mergeVertexLinearMap (k := k) (signedEnd id e₃) (signedEnd id e₂)) c x)).trans ?_
      rw [Linear.comp_smul, hs.endScalar_smul, smul_eq_mul, mul_left_comm]
      rfl)
    (fun x y y' => by
      simp only [thetaPairing_eq_bends _ d e₁ e₂ e₃ h₁]
      refine (congrArg (fun z => d e₁.1 * endScalar k
          (z ≫ mergeVertex (signedEnd id e₃) (signedEnd id e₂) x))
        (map_add (splitLastLinearMap (k := k) (D := signedEnd id (flipEnd e₁))
          (signedEnd id e₁)) y y')).trans ?_
      rw [Preadditive.add_comp, hs.endScalar_add, mul_add]
      rfl)
    (fun c x y => by
      simp only [thetaPairing_eq_bends _ d e₁ e₂ e₃ h₁]
      refine (congrArg (fun z => d e₁.1 * endScalar k
          (z ≫ mergeVertex (signedEnd id e₃) (signedEnd id e₂) x))
        (map_smul (splitLastLinearMap (k := k) (D := signedEnd id (flipEnd e₁))
          (signedEnd id e₁)) c y)).trans ?_
      rw [Linear.smul_comp, hs.endScalar_smul, smul_eq_mul, mul_left_comm]
      rfl)

variable {e₁' e₂' e₃' : C × Bool}

include hC in
/-- Isomorphisms of the ends that respect the evaluations keep the theta pairing. -/
theorem thetaPairing_map (h₁ : IsGenericSimple k 𝒞 X e₁.1) (h₁' : IsGenericSimple k 𝒞 X e₁'.1)
    (w₁ : signedEnd id e₁ ≅ signedEnd id e₁') (w₂ : signedEnd id e₂ ⟶ signedEnd id e₂')
    (w₃ : signedEnd id e₃ ⟶ signedEnd id e₃')
    (v₁ : signedEnd id (flipEnd e₁) ⟶ signedEnd id (flipEnd e₁'))
    (v₂ : signedEnd id (flipEnd e₂) ⟶ signedEnd id (flipEnd e₂'))
    (v₃ : signedEnd id (flipEnd e₃) ⟶ signedEnd id (flipEnd e₃'))
    (c₁ : (v₁ ⊗ₘ w₁.hom) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id e₁') (signedEnd id (flipEnd e₁'))
          (endPairing rfl) =
      @ExactPairing.evaluation _ _ _ (signedEnd id e₁) (signedEnd id (flipEnd e₁)) (endPairing rfl))
    (c₂ : (w₂ ⊗ₘ v₂) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (flipEnd e₂')) (signedEnd id e₂')
          (endPairing (by simp [flipEnd])) =
      @ExactPairing.evaluation _ _ _ (signedEnd id (flipEnd e₂)) (signedEnd id e₂)
        (endPairing (by simp [flipEnd])))
    (c₃ : (w₃ ⊗ₘ v₃) ≫
        @ExactPairing.evaluation _ _ _ (signedEnd id (flipEnd e₃')) (signedEnd id e₃')
          (endPairing (by simp [flipEnd])) =
      @ExactPairing.evaluation _ _ _ (signedEnd id (flipEnd e₃)) (signedEnd id e₃)
        (endPairing (by simp [flipEnd])))
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d (e₁ := e₁') (e₂ := e₂') (e₃ := e₃')
        (x ≫ (w₁.hom ⊗ₘ (w₂ ⊗ₘ w₃))) (y ≫ (v₃ ⊗ₘ (v₂ ⊗ₘ v₁))) =
      thetaPairing k (IsGenericSimple k 𝒞 X) d x y := by
  let := endPairing (e := e₁) (e' := flipEnd e₁) rfl
  let := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
  let := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
  let := endPairing (e := e₁') (e' := flipEnd e₁') rfl
  let := endPairing (e := flipEnd e₃') (e' := e₃') (by simp [flipEnd])
  let := endPairing (e := flipEnd e₂') (e' := e₂') (by simp [flipEnd])
  obtain ⟨hU, hd⟩ := isGenericSimple_signedEnd hC e₁ h₁
  obtain ⟨hU', hd'⟩ := isGenericSimple_signedEnd hC e₁' h₁'
  refine (thetaPairing_eq_bends _ d e₁' e₂' e₃' h₁' _ _).trans
    (Eq.trans ?_ (thetaPairing_eq_bends _ d e₁ e₂ e₃ h₁ x y).symm)
  rw [← hd, ← hd', hC.dim_eq_of_iso _ _ hU hU' w₁]
  refine congrArg (_ * ·) (endScalar_eq_of_iso k w₁ ?_).symm
  have hs := Pivotal.splitLast_naturality (signedEnd id e₁) (signedEnd id e₁') v₃ v₂ v₁ w₁.hom c₁ y
  have hm : (v₃ ⊗ₘ v₂) ≫
      mergeVertex (Z := signedEnd id e₁') (signedEnd id e₃') (signedEnd id e₂')
        (x ≫ (w₁.hom ⊗ₘ (w₂ ⊗ₘ w₃))) =
      mergeVertex (Z := signedEnd id e₁) (signedEnd id e₃) (signedEnd id e₂) x ≫ w₁.hom :=
    Pivotal.lowerRight_naturality (signedEnd id (flipEnd e₂)) (signedEnd id (flipEnd e₂')) w₁.hom
      w₂ v₂ v₃ c₂ _ _
      (Pivotal.splitLast_naturality (signedEnd id (flipEnd e₃)) (signedEnd id (flipEnd e₃'))
        w₁.hom w₂ w₃ v₃ c₃ x).symm
  rw [Category.assoc, ← hm, ← Category.assoc]
  erw [← hs]
  rw [Category.assoc]

end Theta

section Tetrahedron

variable {L L' : TetrahedralLabelling C}

/-- A vector at a first edge carried along isomorphisms of the ends. -/
def vertexMap (u : ∀ a b h, L.edgeObj a b h ≅ L'.edgeObj a b h) (τ : alternatingGroup (Fin 4))
    (φ : L.multiplicitySpace τ) : L'.multiplicitySpace τ :=
  φ ≫ ((u (τ.1 0) (τ.1 1) (τ.1.injective.ne (by decide))).hom ⊗ₘ
    ((u (τ.1 0) (τ.1 3) (τ.1.injective.ne (by decide))).hom ⊗ₘ
      (u (τ.1 0) (τ.1 2) (τ.1.injective.ne (by decide))).hom))

variable (u : ∀ a b h, L.edgeObj a b h ≅ L'.edgeObj a b h)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Isomorphisms of the ends carry symmetrised families to symmetrised families. -/
theorem isSymmetrized_vertexMap {x : ∀ τ, L.multiplicitySpace τ} (hx : L.IsSymmetrized x) :
    L'.IsSymmetrized fun τ => vertexMap u τ (x τ) := by
  intro τ
  have ne : ∀ i j : Fin 4, i ≠ j → τ.1 i ≠ τ.1 j := fun i j hij => τ.1.injective.ne hij
  refine Eq.trans ?_ (L'.cyclicMap_eq τ _).symm
  refine Eq.trans ?_ (rotateFirst_naturality (L.edgeObj (τ.1 1) (τ.1 0) (ne 1 0 (by decide))) _
    (L.edgePairing_compatible _ _ _) (L'.edgePairing_compatible _ _ _)
    (u _ _ (ne 0 1 (by decide))).hom (u _ _ (ne 0 3 (by decide))).hom
    (u _ _ (ne 0 2 (by decide))).hom (x τ)).symm
  dsimp only [vertexMap]
  rw [hx τ, L.cyclicMap_eq]
  rfl

/-- Isomorphisms of the ends as a linear map of the vectors at a first edge. -/
noncomputable def vertexMapLinearMap (τ : alternatingGroup (Fin 4)) :
    L.multiplicitySpace τ →ₗ[k] L'.multiplicitySpace τ where
  toFun := vertexMap u τ
  map_add' φ ψ := Preadditive.add_comp _ _ _ φ ψ _
  map_smul' c φ := Linear.smul_comp _ _ _ c φ _

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] in
/-- Carrying vectors along isomorphisms of the ends is surjective. -/
theorem surjective_vertexMap (τ : alternatingGroup (Fin 4)) :
    Function.Surjective (vertexMap u τ) := fun ψ =>
  ⟨vertexMap (fun a b h => (u a b h).symm) τ ψ, by
    dsimp only [vertexMap]
    erw [Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
    simp only [Iso.symm_hom, Iso.inv_hom_id, id_tensorHom_id]
    exact (congrArg (ψ ≫ ·) (id_tensorHom_id _ _)).trans (Category.comp_id ψ)⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Isomorphisms of the ends that respect the evaluations keep the modified 6j-symbol. -/
theorem modifiedSixJ_vertexMap
    {I₀ : ObjectProperty C} (hA : I₀ (L.edgeEnd 2 0 (vertex_ne rfl)).1)
    (hA' : I₀ (L'.edgeEnd 2 0 (vertex_ne rfl)).1)
    (hd : d (L.edgeEnd 2 0 (vertex_ne rfl)).1 = d (L'.edgeEnd 2 0 (vertex_ne rfl)).1)
    (hu : ∀ a b (h : a ≠ b), ((u a b h).hom ⊗ₘ (u b a h.symm).hom) ≫
      ε_ (L'.edgeObj b a h.symm) (L'.edgeObj a b h) = ε_ (L.edgeObj b a h.symm) (L.edgeObj a b h))
    (x : ∀ τ, L.multiplicitySpace τ) :
    L'.modifiedSixJ k I₀ d (fun τ => vertexMap u τ (x τ)) = L.modifiedSixJ k I₀ d x := by
  rw [modifiedSixJ_eq_tetraEnd L hA x, modifiedSixJ_eq_tetraEnd L' hA', hd]
  refine congrArg (_ * ·) (endScalar_eq_of_iso k (u 2 0 (vertex_ne rfl)) ?_).symm
  exact L.tetraEnd_naturality L' (fun a b h => (u a b h).hom) hu _ _ _ _

end Tetrahedron

end SpineCalculus
