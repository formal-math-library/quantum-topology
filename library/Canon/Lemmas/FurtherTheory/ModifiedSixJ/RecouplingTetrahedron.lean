/-
The tetrahedron of two splits and two joins.
-/
import Canon.Lemmas.FurtherTheory.ModifiedSixJ.TetrahedralRotations

/-!
# Recoupling and the modified 6j-symbol

Morphisms `s₁ : M ⟶ K ⊗ L`, `s₂ : K ⟶ I ⊗ J`, `g₃ : J ⊗ L ⟶ N` and `g₄ : I ⊗ N ⟶ M` are the
vectors at the four vertices of a labelled tetrahedron
(`CategoryTheory.PivotalCategoryB.TetrahedralLabelling.recoupling`), written as vectors of the
multiplicity spaces by `Pivotal.ofSplit` and `Pivotal.ofJoin`. Its modified 6j-symbol is `d(M)`
times the scalar of the composite endomorphism of `M`
(`CategoryTheory.PivotalCategoryB.TetrahedralLabelling.IsSymmetrized.modifiedSixJ_recoupling`).
-/

open CategoryTheory MonoidalCategory StringDiagram

universe w v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The vector of a morphism to a product of two. -/
def ofSplit {A B D : C} (D' : C) [ExactPairing D D'] (s : D ⟶ A ⊗ B) : 𝟙_ C ⟶ A ⊗ (B ⊗ D') :=
  η_ D D' ≫ s ▷ D' ≫ (α_ A B D').hom

/-- The morphism to a product of two is got back from its vector. -/
theorem splitLast_ofSplit {A B D : C} (D' : C) [ExactPairing D D'] (s : D ⟶ A ⊗ B) :
    splitLast D (ofSplit D' s) = s := by
  dsimp only [splitLast, ofSplit]
  calc
    _ = 𝟙 _ ⊗≫ η_ D D' ▷ D ⊗≫ (s ▷ (D' ⊗ D) ≫ (A ⊗ B) ◁ ε_ D D') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (η_ D D' ▷ D ⊗≫ D ◁ ε_ D D') ⊗≫ s ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The vector of a morphism from a product of two. -/
def ofJoin {A B D : C} (A' B' : C) [ExactPairing A A'] [ExactPairing B B'] (g : A ⊗ B ⟶ D) :
    𝟙_ C ⟶ D ⊗ (B' ⊗ A') :=
  η_ (A ⊗ B) (B' ⊗ A') ≫ g ▷ (B' ⊗ A')

/-- The morphism from a product of two is got back from its vector. -/
theorem lower_splitLast_ofJoin {A B D : C} (A' B' : C) [ExactPairing A A'] [ExactPairing B B']
    (g : A ⊗ B ⟶ D) :
    (tensorRightHomEquiv A B B' D).symm (splitLast A (ofJoin A' B' g)) = g := by
  dsimp only [splitLast, ofJoin, tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  calc
    _ = 𝟙 _ ⊗≫ η_ (A ⊗ B) (B' ⊗ A') ▷ (A ⊗ B) ⊗≫ (g ▷ ((B' ⊗ A') ⊗ (A ⊗ B)) ≫
          D ◁ ε_ (A ⊗ B) (B' ⊗ A')) ⊗≫ 𝟙 _ := by
      rw [ExactPairing.tensor_evaluation]; monoidal
    _ = (λ_ (A ⊗ B)).inv ≫ (η_ (A ⊗ B) (B' ⊗ A') ▷ (A ⊗ B) ≫ (α_ _ _ _).hom ≫
          (A ⊗ B) ◁ ε_ (A ⊗ B) (B' ⊗ A')) ≫ (ρ_ (A ⊗ B)).hom ≫ g := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation]; simp

/-- The same from the vector with another first factor. -/
theorem lower_splitFirst_of_rotateFirst {A B D : C} (A' B' : C) [ExactPairing A A']
    [ExactPairing A' A] [ExactPairing B B'] [ExactPairing B' B] (g : A ⊗ B ⟶ D)
    (y : 𝟙_ C ⟶ B' ⊗ (A' ⊗ D)) (hy : rotateFirst A (rotateFirst B y) = ofJoin A' B' g) :
    (tensorLeftHomEquiv B A' A D).symm (splitFirst B y) = g := by
  rw [← splitLast_rotateFirst, lower_splitLast, hy, lower_splitLast_ofJoin]

end Pivotal

namespace CategoryTheory.PivotalCategoryB.TetrahedralLabelling

variable {C : Type u}

/-- The ends of the edges of the tetrahedron of two splits and two joins. -/
def recouplingEdge (I J K L M N : C) : Fin 4 → Fin 4 → C × Bool :=
  ![![(I, true), (K, true), (M, false), (L, true)],
    ![(K, false), (I, true), (I, true), (J, true)],
    ![(M, true), (I, false), (I, true), (N, false)],
    ![(L, false), (J, false), (N, true), (I, true)]]

/-- The labelled tetrahedron whose vertices `0` and `1` stand for splits `M ⟶ K ⊗ L` and
`K ⟶ I ⊗ J` and whose vertices `3` and `2` stand for joins `J ⊗ L ⟶ N` and `I ⊗ N ⟶ M`. -/
def recoupling (I J K L M N : C) : TetrahedralLabelling C where
  edgeEnd a b _ := recouplingEdge I J K L M N a b
  edgeEnd_symm a b h := by fin_cases a <;> fin_cases b <;> first | exact absurd rfl h | rfl

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

variable {I J K L M N : C} {x : ∀ τ, (recoupling I J K L M N).multiplicitySpace τ}

attribute [local instance] leftDualPairing edgePairing

/-- The endomorphism left when the tetrahedron is cut at the edge `M`. -/
theorem IsSymmetrized.tetraEnd_recoupling (hx : (recoupling I J K L M N).IsSymmetrized x)
    (s₁ : M ⟶ K ⊗ L) (s₂ : K ⟶ I ⊗ J) (g₃ : J ⊗ L ⟶ N) (g₄ : I ⊗ N ⟶ M)
    (h₀ : x (frame 0) = Pivotal.ofSplit (Mᘁ : C) s₁)
    (h₁ : x (frame 1) = Pivotal.ofSplit (Kᘁ : C) s₂)
    (h₂ : x (frame 2) = Pivotal.ofJoin (Iᘁ : C) (Nᘁ : C) g₄)
    (h₃ : x (frame 3 * turn * turn) = Pivotal.ofJoin (Jᘁ : C) (Lᘁ : C) g₃) :
    (recoupling I J K L M N).tetraEnd (x (frame 2)) (x (frame 1)) (x (frame 0)) (x (frame 3)) =
      s₁ ≫ s₂ ▷ L ≫ (α_ I J L).hom ≫ I ◁ g₃ ≫ g₄ := by
  have e₀ : Pivotal.splitLast (D := (recoupling I J K L M N).edgeObj 0 2 (vertex_ne rfl))
      ((recoupling I J K L M N).edgeObj 2 0 (vertex_ne rfl)) (x (frame 0)) = s₁ :=
    (congrArg (Pivotal.splitLast (A := K) (B := L) (D := (Mᘁ : C)) M) h₀).trans
      (Pivotal.splitLast_ofSplit (Mᘁ : C) s₁)
  have e₁ : Pivotal.splitLast (D := (recoupling I J K L M N).edgeObj 1 0 (vertex_ne rfl))
      ((recoupling I J K L M N).edgeObj 0 1 (vertex_ne rfl)) (x (frame 1)) = s₂ :=
    (congrArg (Pivotal.splitLast (A := I) (B := J) (D := (Kᘁ : C)) K) h₁).trans
      (Pivotal.splitLast_ofSplit (Kᘁ : C) s₂)
  have e₂ : (tensorRightHomEquiv I N (Nᘁ : C) M).symm (Pivotal.splitLast (A := M) (B := (Nᘁ : C))
      (D := (Iᘁ : C)) I (x (frame 2))) = g₄ :=
    (congrArg (fun y => (tensorRightHomEquiv I N (Nᘁ : C) M).symm (Pivotal.splitLast (A := M)
      (B := (Nᘁ : C)) (D := (Iᘁ : C)) I y)) h₂).trans
      (Pivotal.lower_splitLast_ofJoin (Iᘁ : C) (Nᘁ : C) g₄)
  have e₃ : (tensorLeftHomEquiv L (Jᘁ : C) J N).symm (Pivotal.splitFirst (A := (Lᘁ : C))
      (W := (Jᘁ : C) ⊗ N) L (x (frame 3))) = g₃ := by
    refine Pivotal.lower_splitFirst_of_rotateFirst (Jᘁ : C) (Lᘁ : C) g₃ (x (frame 3))
      (Eq.trans ?_ h₃)
    exact (((hx (frame 3 * turn)).trans (cyclicMap_eq _ _ _)).trans (congrArg
      (Pivotal.rotateFirst (A := (Jᘁ : C)) (B := N) (D := (Lᘁ : C)) J)
        ((hx (frame 3)).trans (cyclicMap_eq _ _ _)))).symm
  exact congr (congr (congr (congrArg tetraComp e₀) e₁) e₃) e₂

variable {k : Type w} [Field k] [Preadditive C] [Linear k C]

/-- The modified 6j-symbol of two splits and two joins is `d(M)` times the scalar of their
composite. -/
theorem IsSymmetrized.modifiedSixJ_recoupling (hx : (recoupling I J K L M N).IsSymmetrized x)
    (s₁ : M ⟶ K ⊗ L) (s₂ : K ⟶ I ⊗ J) (g₃ : J ⊗ L ⟶ N) (g₄ : I ⊗ N ⟶ M)
    (h₀ : x (frame 0) = Pivotal.ofSplit (Mᘁ : C) s₁)
    (h₁ : x (frame 1) = Pivotal.ofSplit (Kᘁ : C) s₂)
    (h₂ : x (frame 2) = Pivotal.ofJoin (Iᘁ : C) (Nᘁ : C) g₄)
    (h₃ : x (frame 3 * turn * turn) = Pivotal.ofJoin (Jᘁ : C) (Lᘁ : C) g₃)
    {I₀ : ObjectProperty C} (hM : I₀ M) (d : C → k) :
    (recoupling I J K L M N).modifiedSixJ k I₀ d x =
      d M * TensorCat.endScalar k (s₁ ≫ s₂ ▷ L ≫ (α_ I J L).hom ≫ I ◁ g₃ ≫ g₄) := by
  rw [modifiedSixJ_eq_cutValue _ hM, ← hx.tetraEnd_recoupling s₁ s₂ g₃ g₄ h₀ h₁ h₂ h₃,
    ← cutEnd_tetrahedralGraph]
  rfl

end CategoryTheory.PivotalCategoryB.TetrahedralLabelling
