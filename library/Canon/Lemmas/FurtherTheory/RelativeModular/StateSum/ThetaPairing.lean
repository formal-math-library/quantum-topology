/-
The theta pairing of the two sides of a face with generic simple colours.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.VertexFamilies

/-!
# The theta pairing with generic simple colours

With three colours in a trivalent-ambidextrous pair the theta pairing does not depend on which of
its edges comes first. In a relative spherical category it is bilinear and perfect, so the two
multiplicity spaces have dual spanning families.

## Main results

* `SpineCalculus.weightedScalar_split_merge_turn`: the cyclic symmetry in bent vertices.
* `SpineCalculus.thetaPairing_turnEnds`: the cyclic symmetry of the theta pairing.
* `SpineCalculus.exists_thetaBases`: dual spanning families.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB ModifiedTrace TensorCat FurtherTheory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C]
  [MonoidalLinear k C] {I₀ : ObjectProperty C} {d : C → k}

attribute [local instance] leftDualPairing

section Turn

variable {A B D : C} (A' B' D' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing B B']
  [ExactPairing B' B] [ExactPairing D D'] [ExactPairing D' D]

/-- A splitting vertex followed by a merging one gives the same number when both vectors are
rotated, the cut moving from the first leg to the last. -/
theorem weightedScalar_split_merge_turn (h : IsTrivalentAmbidextrous k I₀ d)
    (hA : Pivotal.MatesAgree A A' A (Aᘁ : C) (𝟙 A))
    (hB : Pivotal.MatesAgree B B' B (Bᘁ : C) (𝟙 B))
    (hD : Pivotal.MatesAgree D D' D (Dᘁ : C) (𝟙 D))
    (hD' : Pivotal.MatesAgree D' D D' (D'ᘁ : C) (𝟙 D'))
    (hIA : I₀ A) (hIB' : I₀ B') (hID : I₀ D) (hID' : I₀ D') (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D))
    (y : 𝟙_ C ⟶ D' ⊗ (B' ⊗ A')) :
    d A * endScalar k (Pivotal.splitLast A y ≫ mergeVertex (A := D') (B := B') D B x) =
      d D * endScalar k (Pivotal.splitLast D (Pivotal.rotateFirst D y) ≫
        mergeVertex (A := B') (B := A') B A
          (Pivotal.rotateFirst B' (Pivotal.rotateFirst A' x))) := by
  have h1 : d A * endScalar k (Pivotal.splitLast A y ≫ mergeVertex (A := D') (B := B') D B x) =
      d B' * endScalar k
        (Pivotal.splitLast B' (Pivotal.rotateFirst B' (Pivotal.rotateFirst A' x)) ≫
          mergeVertex (A := D) (B := A) D' A' (Pivotal.rotateFirst D y)) := by
    rw [h.mul_endScalar_bendLeft hID' hIB' hIA _ _ D hD', lowerLeft_splitLast]
    conv_lhs => rw [← rotateFirst_rotateFirst_rotateFirst A' B' D' hA hB hD x]
    rw [raiseLeft_mergeVertex]
  rw [h1]
  exact weightedScalar_split_merge_comm (X := D) (Y := A) (Z := B') D' A' B h hA hID hIA hIB' _ _

end Turn

section Ends

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
  [Preadditive C] [MonoidalPreadditive C] in
/-- An end seen from the other vertex and back is the end. -/
theorem flipEnd_flipEnd (e : C × Bool) : flipEnd (flipEnd e) = e :=
  Prod.ext rfl (Bool.not_not _)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The cyclic isomorphism at a vertex with three ends carries the first leg round. -/
theorem turnEnds_eq_rotateFirst {e e' a c : C × Bool} (h : e' = flipEnd e)
    (x : 𝟙_ C ⟶ rowObj (endRow id [e, a, c])) :
    turnEnds x =
      (letI := endPairing (e := e) (e' := e') h
       letI := endPairing (e := e') (e' := e) (by simp [h, flipEnd])
       Pivotal.rotateFirst (A := signedEnd id e) (B := signedEnd id a) (D := signedEnd id c)
        (signedEnd id e') x) :=
  denote_map_bendVertex_triple h (by simp [h, flipEnd]) x

/-- The theta pairing does not change when both vertices are turned. -/
theorem thetaPairing_turnEnds (h : IsTrivalentAmbidextrous k I₀ d) {e₁ e₂ e₃ : C × Bool}
    (h₁ : I₀ e₁.1) (h₂ : I₀ e₂.1) (h₃ : I₀ e₃.1)
    (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
    (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])) :
    thetaPairing k I₀ d (turnEnds x) (turnEnds (turnEnds y)) = thetaPairing k I₀ d x y := by
  have key : ∀ {e₁ e₂ e₃ : C × Bool}, I₀ e₁.1 → I₀ e₂.1 → I₀ e₃.1 →
      ∀ (x : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]))
        (y : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁])),
      thetaPairing k I₀ d x y = thetaPairing k I₀ d (turnEnds (turnEnds x)) (turnEnds y) := by
    intro e₁ e₂ e₃ h₁ h₂ h₃ x y
    let := endPairing (e := e₁) (e' := flipEnd e₁) rfl
    let := endPairing (e := flipEnd e₁) (e' := e₁) (by simp [flipEnd])
    let := endPairing (e := e₂) (e' := flipEnd e₂) rfl
    let := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
    let := endPairing (e := e₃) (e' := flipEnd e₃) rfl
    let := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
    have hd₁ := h.signedEnd (e := e₁) h₁
    have hd₂ := h.signedEnd (e := flipEnd e₂) h₂
    have hd₃ := h.signedEnd (e := e₃) h₃
    have hd₃' := h.signedEnd (e := flipEnd e₃) h₃
    refine (thetaPairing_eq_bends I₀ d e₁ e₂ e₃ h₁ x y).trans (Eq.trans ?_
      (thetaPairing_eq_bends I₀ d e₃ e₁ e₂ h₃ (turnEnds (turnEnds x)) (turnEnds y)).symm)
    rw [← hd₁.2, ← hd₃.2]
    erw [turnEnds_eq_rotateFirst (flipEnd_flipEnd e₃).symm y,
      turnEnds_eq_rotateFirst rfl (turnEnds x), turnEnds_eq_rotateFirst rfl x]
    exact weightedScalar_split_merge_turn (A := signedEnd id e₁) (B := signedEnd id e₂)
      (D := signedEnd id e₃) (signedEnd id (flipEnd e₁)) (signedEnd id (flipEnd e₂))
      (signedEnd id (flipEnd e₃)) h (endPairing_compatible rfl (by simp))
      (endPairing_compatible rfl (by simp))
      (endPairing_compatible rfl (by simp))
      (endPairing_compatible (by simp) rfl) hd₁.1 hd₂.1 hd₃.1 hd₃'.1 x y
  have hthree : ∀ {e₁ e₂ e₃ : C × Bool} (z : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])),
      turnEnds (turnEnds (turnEnds z)) = z := by
    intro e₁ e₂ e₃ z
    let := endPairing (e := e₁) (e' := flipEnd e₁) rfl
    let := endPairing (e := flipEnd e₁) (e' := e₁) (by simp [flipEnd])
    let := endPairing (e := e₂) (e' := flipEnd e₂) rfl
    let := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
    let := endPairing (e := e₃) (e' := flipEnd e₃) rfl
    let := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
    rw [turnEnds_eq_rotateFirst rfl, turnEnds_eq_rotateFirst rfl, turnEnds_eq_rotateFirst rfl z]
    exact rotateFirst_rotateFirst_rotateFirst (A := signedEnd id e₁) (B := signedEnd id e₂)
      (D := signedEnd id e₃) (signedEnd id (flipEnd e₁)) (signedEnd id (flipEnd e₂))
      (signedEnd id (flipEnd e₃)) (endPairing_compatible rfl (by simp))
      (endPairing_compatible rfl (by simp))
      (endPairing_compatible rfl (by simp)) z
  rw [key h₂ h₃ h₁ (turnEnds x) (turnEnds (turnEnds y)), hthree, hthree]

end Ends

section Bases

variable {G : Type w₁} [AddCommGroup G] {𝒞 : G → ObjectProperty C} {X : Set G}
  (hC : RelativeModular.IsAmbidextrousSpherical k 𝒞 X d)

include hC in
/-- The object of an end of a generic simple colour has a degree outside `X`. -/
theorem exists_degree_signedEnd {e : C × Bool}
    (he : RelativeModular.IsGenericSimple k 𝒞 X e.1) :
    ∃ g, g ∉ X ∧ 𝒞 g (signedEnd id e) :=
  (isGenericSimple_signedEnd hC e he).1.2

include hC in
/-- The two sides of a theta graph with generic simple colours have spanning families dual for
the theta pairing. -/
theorem exists_thetaBases {e₁ e₂ e₃ : C × Bool}
    (h₁ : RelativeModular.IsGenericSimple k 𝒞 X e₁.1)
    (h₂ : RelativeModular.IsGenericSimple k 𝒞 X e₂.1)
    (h₃ : RelativeModular.IsGenericSimple k 𝒞 X e₃.1) :
    ∃ (n : ℕ) (x : Fin n → (𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃])))
      (y : Fin n → (𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]))),
      (∀ v, ∃ a : Fin n → k, v = ∑ i, a i • x i) ∧ (∀ v, ∃ a : Fin n → k, v = ∑ i, a i • y i) ∧
        ∀ i j, thetaPairing k (RelativeModular.IsGenericSimple k 𝒞 X) d (x i) (y j) =
          if i = j then 1 else 0 := by
  obtain ⟨g₁, hg₁, hU⟩ := exists_degree_signedEnd hC h₁
  obtain ⟨g₃, -, hV⟩ := exists_degree_signedEnd hC (e := flipEnd e₃) h₃
  obtain ⟨g₂, -, hW⟩ := exists_degree_signedEnd hC (e := flipEnd e₂) h₂
  have hP := hC.grading.tensor_mem hV hW
  by_cases h : g₃ + g₂ = g₁
  · exact exists_dual_vertexFamilies hC (h.symm ▸ hg₁) e₁ e₂ e₃ h₁ hP
  let := endPairing (e := e₁) (e' := flipEnd e₁) rfl
  let := endPairing (e := flipEnd e₃) (e' := e₃) (by simp [flipEnd])
  let := endPairing (e := flipEnd e₂) (e' := e₂) (by simp [flipEnd])
  -- otherwise both spaces vanish
  have hx : ∀ v : 𝟙_ C ⟶ rowObj (endRow id [e₁, e₂, e₃]), v = 0 := fun v => by
    refine (bijective_mergeVertex (A := signedEnd id (flipEnd e₃))
      (B := signedEnd id (flipEnd e₂)) (Z := signedEnd id e₁) (signedEnd id e₃)
      (signedEnd id e₂)).1 ?_
    exact (hC.grading.eq_zero_of_ne hP hU h _).trans
      (map_zero (mergeVertexLinearMap (k := k) (A := signedEnd id (flipEnd e₃))
        (B := signedEnd id (flipEnd e₂)) (signedEnd id e₃) (signedEnd id e₂))).symm
  have hy : ∀ v : 𝟙_ C ⟶ rowObj (endRow id [flipEnd e₃, flipEnd e₂, flipEnd e₁]), v = 0 :=
    fun v => by
      refine (bijective_splitLast (A := signedEnd id (flipEnd e₃))
        (B := signedEnd id (flipEnd e₂)) (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁)).1 ?_
      exact (hC.grading.eq_zero_of_ne hU hP (Ne.symm h) _).trans
        (map_zero (splitLastLinearMap (k := k) (A := signedEnd id (flipEnd e₃))
          (B := signedEnd id (flipEnd e₂)) (D := signedEnd id (flipEnd e₁)) (signedEnd id e₁))).symm
  exact ⟨0, Fin.elim0, Fin.elim0, fun v => ⟨0, by simpa using hx v⟩,
    fun v => ⟨0, by simpa using hy v⟩, fun i => i.elim0⟩

end Bases

end SpineCalculus
