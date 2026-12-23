/-
Equivariant 2-functors act on the 2-morphisms of relative tensor products.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.RelativeProduct.Maps

/-!
# Images of 2-morphisms

The image of a 2-morphism of a relative tensor product under two equivariant 2-functors, which is
linear.
-/

universe w u v v'

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.RelativeProduct

open Cells LinearTwoCat
open MultifusionClassification (centralAct)

variable {k : Type w} [Field k] [IsAlgClosed k] {ι ι' : Type} {E : Type v} [Category.{u} E]
  [Preadditive E] [Linear k E] [MonoidalCategory E] [BraidedCategory E] [IsMultifusion k E]
  {E' : Type v'} [Category.{u} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [BraidedCategory E'] [IsMultifusion k E'] {t : E ⥤ E'} [t.LaxMonoidal]
  {X D : CentralCat.{w, u} k ι E} {Y D' : CentralCat.{w, u} k ι' E'} {i j : ι} {i' j' : ι'}
  (F : EquivariantFun t X Y i j i' j') (G : EquivariantFun t D D' i j i' j')
  {O P Q R : Pair X D i j} {p q r : PairHom P Q}

/-- The value of a 2-morphism. -/
noncomputable def TwoHom.map (α : TwoHom p q) : TwoHom (p.map F G) (q.map F G) :=
  ((PureTensor.ofHom α).map F G).toHom

theorem TwoHom.map_toHom (a : PureTensor p q) : TwoHom.map F G a.toHom = (a.map F G).toHom :=
  ((PureTensor.moves_ofHom a).map F G).toHom_eq.symm

/-- The 2-morphism of a pure tensor is additive in the first factor. -/
theorem PureTensor.toHom_add (e : E) (a a' : p.fst ⟶ q.fst ≫ act X Q.fst e)
    (b : act D P.snd e ≫ p.snd ⟶ q.snd) :
    (⟨e, a + a', b⟩ : PureTensor p q).toHom =
      (⟨e, a, b⟩ : PureTensor p q).toHom + (⟨e, a', b⟩ : PureTensor p q).toHom :=
  Preadditive.add_comp _ _ _ _ _ _

theorem PureTensor.toHom_smul (e : E) (c : k) (a : p.fst ⟶ q.fst ≫ act X Q.fst e)
    (b : act D P.snd e ≫ p.snd ⟶ q.snd) :
    (⟨e, c • a, b⟩ : PureTensor p q).toHom = c • (⟨e, a, b⟩ : PureTensor p q).toHom :=
  Linear.smul_comp _ _ _ _ _ _

theorem TwoHom.map_add (α β : TwoHom p q) :
    TwoHom.map F G (α + β) = TwoHom.map F G α + TwoHom.map F G β :=
  (congrArg (fun a => PureTensor.toHom ⟨_, a, _⟩) (F.mapFst_add α β)).trans
    (PureTensor.toHom_add _ _ _ _)

theorem TwoHom.map_smul (c : k) (α : TwoHom p q) :
    TwoHom.map F G (c • α) = c • TwoHom.map F G α :=
  (congrArg (fun a => PureTensor.toHom ⟨_, a, _⟩) (F.mapFst_smul c α)).trans
    (PureTensor.toHom_smul _ _ _ _)

end FurtherProofs.RelativeProduct
