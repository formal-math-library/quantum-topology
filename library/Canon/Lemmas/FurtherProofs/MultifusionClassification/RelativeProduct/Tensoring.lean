/-
Tensor products with pairs of objects.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Laws

/-!
# Tensor products with pairs of objects

The strict 2-functors of a relative tensor product given by the tensor product with a pair of
objects, and their laws.
-/

universe w u v

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open scoped MonoidalCategory

variable {k : Type w} [Field k] [IsAlgClosed k] {ι : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {X D : CentralCat.{w, u} k ι E} {i j l m : ι}

theorem TwoHom.map_id {P Q : Pair X D i j} {p q : PairHom P Q} (α : TwoHom p q) :
    TwoHom.map (EquivariantFun.id X i j) (EquivariantFun.id D i j) α = α :=
  (PureTensor.moves_map_id (PureTensor.ofHom α)).toHom_eq.trans (PureTensor.toHom_ofHom α)

/-- The unit pair. -/
def Pair.unit (X D : CentralCat.{w, u} k ι E) (i : ι) : Pair X D i i :=
  ⟨X.toGrayCat.unit i, D.toGrayCat.unit i⟩

/-- The tensor product of pairs. -/
def tensor (P : (homCore X D i j).toTwoCat) (Q : (homCore X D j l).toTwoCat) :
    (homCore X D i l).toTwoCat :=
  Pair.mk (X.toGrayCat.tensor (Pair.fst P) (Pair.fst Q))
    (D.toGrayCat.tensor (Pair.snd P) (Pair.snd Q))

/-- Tensoring with a pair on the left. -/
noncomputable def tensorLeft (P : (homCore X D i j).toTwoCat) (l : ι) :
    LinearTwoFun (homCore X D j l).toTwoCat (homCore X D i l).toTwoCat (tensor P) :=
  mapTwoFun (EquivariantFun.tensorLeft X (Pair.fst P) l)
    (EquivariantFun.tensorLeft D (Pair.snd P) l)

/-- Tensoring with a pair on the right. -/
noncomputable def tensorRight (i : ι) (Q : (homCore X D j l).toTwoCat) :
    LinearTwoFun (homCore X D i j).toTwoCat (homCore X D i l).toTwoCat (fun P => tensor P Q) :=
  mapTwoFun (EquivariantFun.tensorRight X i (Pair.fst Q))
    (EquivariantFun.tensorRight D i (Pair.snd Q))

omit [IsAlgClosed k] [IsMultifusion k E] in
theorem Pair.ext' {P Q : Pair X D i j} (h : P.fst = Q.fst) (h' : P.snd = Q.snd) : P = Q := by
  obtain ⟨_, _⟩ := P
  obtain ⟨_, _⟩ := Q
  dsimp only at h h'
  rw [h, h']

theorem cell_map_id {P Q : Pair X D i j} {p q : PairHom P Q} (α : p ⟶ q) :
    GrayCategories.cell (B := (homCore X D i j).toTwoCat)
        ((mapFunctor (EquivariantFun.id X i j) (EquivariantFun.id D i j) P Q).map α) =
      GrayCategories.cell (B := (homCore X D i j).toTwoCat) α :=
  congrArg (GrayCategories.cell (B := (homCore X D i j).toTwoCat)) (TwoHom.map_id α)

theorem tensorLeft_unit (P Q : (homCore X D i j).toTwoCat) :
    (tensorLeft (Pair.unit X D i) j).map P Q ≍ 𝟭 (P ⟶ Q) :=
  GrayCategories.heq_functor
    (Pair.ext' (X.toGrayCat.unit_tensor _) (D.toGrayCat.unit_tensor _))
    (Pair.ext' (X.toGrayCat.unit_tensor _) (D.toGrayCat.unit_tensor _)) fun α =>
      (cell_map_id _).symm.trans ((cell_map_map (EquivariantFun.commutes_left_unit X i j)
        (EquivariantFun.commutes_left_unit D i j) α).trans ((cell_map_id _).trans (cell_map_id _)))

theorem tensorRight_unit (P Q : (homCore X D i j).toTwoCat) :
    (tensorRight i (Pair.unit X D j)).map P Q ≍ 𝟭 (P ⟶ Q) :=
  GrayCategories.heq_functor
    (Pair.ext' (X.toGrayCat.tensor_unit _) (D.toGrayCat.tensor_unit _))
    (Pair.ext' (X.toGrayCat.tensor_unit _) (D.toGrayCat.tensor_unit _)) fun α =>
      (cell_map_id _).symm.trans ((cell_map_map (EquivariantFun.commutes_right_unit X i j)
        (EquivariantFun.commutes_right_unit D i j) α).trans ((cell_map_id _).trans (cell_map_id _)))

theorem tensorLeft_tensor (P : (homCore X D i j).toTwoCat) (Q : (homCore X D j l).toTwoCat)
    (S T : (homCore X D l m).toTwoCat) :
    (tensorLeft Q m).map S T ⋙ (tensorLeft P m).map _ _ ≍ (tensorLeft (tensor P Q) m).map S T :=
  GrayCategories.heq_functor
    (Pair.ext' (X.toGrayCat.tensor_assoc _ _ _) (D.toGrayCat.tensor_assoc _ _ _)).symm
    (Pair.ext' (X.toGrayCat.tensor_assoc _ _ _) (D.toGrayCat.tensor_assoc _ _ _)).symm fun α =>
      (cell_map_map (EquivariantFun.commutes_left_tensor X (Pair.fst P) (Pair.fst Q) m)
        (EquivariantFun.commutes_left_tensor D (Pair.snd P) (Pair.snd Q) m) α).trans (cell_map_id _)

theorem tensorRight_tensor (P : (homCore X D j l).toTwoCat) (Q : (homCore X D l m).toTwoCat)
    (S T : (homCore X D i j).toTwoCat) :
    (tensorRight i P).map S T ⋙ (tensorRight i Q).map _ _ ≍ (tensorRight i (tensor P Q)).map S T :=
  GrayCategories.heq_functor
    (Pair.ext' (X.toGrayCat.tensor_assoc _ _ _) (D.toGrayCat.tensor_assoc _ _ _))
    (Pair.ext' (X.toGrayCat.tensor_assoc _ _ _) (D.toGrayCat.tensor_assoc _ _ _)) fun α =>
      (cell_map_map (EquivariantFun.commutes_right_tensor X (Pair.fst P) (Pair.fst Q) i)
        (EquivariantFun.commutes_right_tensor D (Pair.snd P) (Pair.snd Q) i) α).trans
          (cell_map_id _)

theorem tensorLeft_tensorRight (P : (homCore X D i j).toTwoCat) (Q : (homCore X D l m).toTwoCat)
    (S T : (homCore X D j l).toTwoCat) : (tensorRight j Q).map S T ⋙ (tensorLeft P m).map _ _ ≍
      (tensorLeft P l).map S T ⋙ (tensorRight i Q).map _ _ :=
  GrayCategories.heq_functor
    (Pair.ext' (X.toGrayCat.tensor_assoc _ _ _) (D.toGrayCat.tensor_assoc _ _ _)).symm
    (Pair.ext' (X.toGrayCat.tensor_assoc _ _ _) (D.toGrayCat.tensor_assoc _ _ _)).symm fun α =>
      cell_map_map (EquivariantFun.commutes_left_right X (Pair.fst P) (Pair.fst Q))
        (EquivariantFun.commutes_left_right D (Pair.snd P) (Pair.snd Q)) α

end FurtherProofs.RelativeProduct
