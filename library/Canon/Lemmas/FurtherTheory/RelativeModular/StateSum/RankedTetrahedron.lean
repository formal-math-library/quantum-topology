/-
The symbol of a tetrahedron listed by rank as a modified 6j-symbol.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.CategorySymbols
import Canon.Lemmas.FurtherTheory.RelativeModular.StateSum.VertexFamilies

/-!
# Tetrahedra listed by rank

When every edge is directed from its higher end to its lower one, the labelled graph of a positive
tetrahedron, numbered by an even rearrangement of the listing by rank, is `posLabelling`, that of
a negative one `negLabelling`. The chosen bases give vectors on the two sides of a face, dual for
the theta pairing in both orders, and with them the modified 6j-symbol is the scalar symbol.

## Main results

* `SpineCalculus.intoVector`, `SpineCalculus.outVector`: the basis vectors of a face.
* `SpineCalculus.thetaPairing_outVector`, `SpineCalculus.thetaPairing_intoVector`: their pairings.
* `SpineCalculus.modifiedSixJ_posLabelling`, `SpineCalculus.modifiedSixJ_negLabelling`: the
  symbols.
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w₁ w v u

namespace SpineCalculus

open PivotalCategoryB RelativeModular TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [MonoidalPreadditive C]
  [MonoidalLinear k C] {G : Type w₁} [AddCommGroup G]
  {𝒞 : G → ObjectProperty C} {X : Set G} {d : C → k}

attribute [local instance] leftDualPairing

section FaceVectors

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) (U A B : C)

/-- The vector on the ends `(A, out), (B, out), (U, in)` of a chosen basis morphism
`U ⟶ A ⊗ B`. -/
noncomputable def intoVector (r : ℕ) :
    𝟙_ C ⟶ rowObj (endRow id [(A, true), (B, true), (U, false)]) :=
  (Equiv.ofBijective _ (bijective_splitLast (A := A) (B := B) (D := (Uᘁ : C)) U)).symm
    (baseInto hC U (A ⊗ B) r)

/-- The vector on the ends `(U, out), (B, in), (A, in)` of a chosen basis morphism
`A ⊗ B ⟶ U`. -/
noncomputable def outVector (r : ℕ) :
    𝟙_ C ⟶ rowObj (endRow id [(U, true), (B, false), (A, false)]) :=
  (Equiv.ofBijective _ (bijective_mergeVertex (A := A) (B := B) (Z := U) (Aᘁ : C) (Bᘁ : C))).symm
    (baseOut hC U (A ⊗ B) r)

/-- The vector on the splitting side bends into the basis morphism. -/
theorem splitLast_intoVector (r : ℕ) :
    Pivotal.splitLast (A := A) (B := B) (D := (Uᘁ : C)) U (intoVector hC U A B r) =
      baseInto hC U (A ⊗ B) r :=
  (Equiv.ofBijective _
    (bijective_splitLast (A := A) (B := B) (D := (Uᘁ : C)) U)).apply_symm_apply _

/-- The vector on the merging side bends into the basis morphism. -/
theorem mergeVertex_outVector (r : ℕ) :
    mergeVertex (A := A) (B := B) (Z := U) (Aᘁ : C) (Bᘁ : C) (outVector hC U A B r) =
      baseOut hC U (A ⊗ B) r :=
  (Equiv.ofBijective _
    (bijective_mergeVertex (A := A) (B := B) (Z := U) (Aᘁ : C) (Bᘁ : C))).apply_symm_apply _

variable {hC U A B}

/-- The chosen vectors are dual, the merging side first. -/
theorem thetaPairing_outVector (h : HasBases hC U (A ⊗ B)) {r s : ℕ}
    (hr : r < baseCard hC U (A ⊗ B)) (hs : s < baseCard hC U (A ⊗ B)) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d (e₁ := (U, true)) (e₂ := (B, false))
      (e₃ := (A, false)) (outVector hC U A B r) (intoVector hC U A B s) =
      if r = s then 1 else 0 := by
  refine (thetaPairing_eq_bends _ d (U, true) (B, false) (A, false) h.1 _ _).trans ?_
  erw [splitLast_intoVector, mergeVertex_outVector]
  have key := value_baseInto_baseOut h hs hr
  rw [value_eq_endScalar] at key
  exact key.trans (by simp [eq_comm])

/-- The chosen vectors are dual, the splitting side first. -/
theorem thetaPairing_intoVector (h : HasBases hC U (A ⊗ B)) (hA : IsGenericSimple k 𝒞 X A)
    (hB : IsGenericSimple k 𝒞 X B) {r s : ℕ} (hr : r < baseCard hC U (A ⊗ B))
    (hs : s < baseCard hC U (A ⊗ B)) :
    thetaPairing k (IsGenericSimple k 𝒞 X) d (e₁ := (A, true)) (e₂ := (B, true))
      (e₃ := (U, false)) (intoVector hC U A B r) (outVector hC U A B s) =
      if r = s then 1 else 0 := by
  refine (thetaPairing_eq_bends _ d (A, true) (B, true) (U, false) hA _ _).trans ?_
  have key := weightedScalar_split_merge_comm (X := A) (Y := B) (Z := U) (Aᘁ : C) (Bᘁ : C)
    (Uᘁ : C) hC.isTrivalentAmbidextrous (CenterInduction.matesAgree_id B (Bᘁ : C)) hA hB h.1
    (outVector hC U A B s) (intoVector hC U A B r)
  rw [splitLast_intoVector, mergeVertex_outVector] at key
  rw [← value_baseInto_baseOut h hr hs, value_eq_endScalar, key]
  rfl

end FaceVectors

section Labellings

variable (i j e l m n : C)

/-- The labelled graph of a positive tetrahedron listed by rank: with `i, j, e, l, m, n` the labels
of `01, 12, 02, 23, 03, 13`. -/
def posLabelling : TetrahedralLabelling C where
  edgeEnd a b _ :=
    (![![(m, true), (e, true), (m, false), (l, true)],
      ![(e, false), (m, true), (i, true), (j, true)],
      ![(m, true), (i, false), (m, true), (n, false)],
      ![(l, false), (j, false), (n, true), (m, true)]]) a b
  edgeEnd_symm a b h := by fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

/-- The labelled graph of a negative tetrahedron listed by rank: with `i, j, e, l, m, n` the labels
of `01, 12, 02, 23, 03, 13`. -/
def negLabelling : TetrahedralLabelling C where
  edgeEnd a b _ :=
    (![![(m, true), (j, true), (n, false), (l, true)],
      ![(j, false), (m, true), (i, false), (e, true)],
      ![(n, true), (i, true), (m, true), (m, false)],
      ![(l, false), (e, false), (m, true), (m, true)]]) a b
  edgeEnd_symm a b h := by fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

open TetrahedralLabelling

variable (hC : IsAmbidextrousSpherical k 𝒞 X d) (a₁ a₂ a₃ a₄ : ℕ)

/-- The modified 6j-symbol of a positive tetrahedron at basis vectors is its scalar symbol. -/
theorem modifiedSixJ_posLabelling (x : ∀ τ, (posLabelling i j e l m n).multiplicitySpace τ)
    (hA : IsGenericSimple k 𝒞 X ((posLabelling i j e l m n).edgeEnd 2 0 (vertex_ne rfl)).1)
    (hx : (posLabelling i j e l m n).IsSymmetrized x)
    (h₁ : x (frame 0) = intoVector hC m e l a₁) (h₂ : x (frame 1) = intoVector hC e i j a₂)
    (h₃ : x (frame 3 * turn * turn) = outVector hC n j l a₃)
    (h₄ : x (frame 2) = outVector hC m i n a₄) :
    (posLabelling i j e l m n).modifiedSixJ k (IsGenericSimple k 𝒞 X) d x =
      categorySixJ hC true i j e l m n a₁ a₂ a₃ a₄ := by
  rw [modifiedSixJ_eq_tetraComp _ x hA d hx, tetraVertices, h₁, h₂, h₃, h₄]
  erw [splitLast_intoVector, splitLast_intoVector, mergeVertex_outVector, mergeVertex_outVector]
  rfl

/-- The modified 6j-symbol of a negative tetrahedron at basis vectors is its scalar symbol. -/
theorem modifiedSixJ_negLabelling (x : ∀ τ, (negLabelling i j e l m n).multiplicitySpace τ)
    (hI : ∀ a b (h : a ≠ b), IsGenericSimple k 𝒞 X
      ((negLabelling i j e l m n).edgeEnd a b h).1)
    (hx : (negLabelling i j e l m n).IsSymmetrized x)
    (h₁ : x (frame 3 * turn * turn) = outVector hC m e l a₁)
    (h₂ : x (frame 1 * turn) = outVector hC e i j a₂)
    (h₃ : x (frame 0) = intoVector hC n j l a₃)
    (h₄ : x (frame 2 * turn * turn) = intoVector hC m i n a₄) :
    (negLabelling i j e l m n).modifiedSixJ k (IsGenericSimple k 𝒞 X) d x =
      categorySixJ hC false i j e l m n a₁ a₂ a₃ a₄ := by
  rw [modifiedSixJ_eq_mirrorVertices _ x hC.isTrivalentAmbidextrous hI hx, mirrorVertices, h₁, h₂,
    h₃, h₄]
  erw [splitLast_intoVector, splitLast_intoVector, mergeVertex_outVector, mergeVertex_outVector]
  rfl

end Labellings

end SpineCalculus
