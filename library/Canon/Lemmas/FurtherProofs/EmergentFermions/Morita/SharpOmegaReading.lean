/-
The associativity cell of the comparison of tensor products, at an object.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.SharpOmega
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorComparisonReading
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TripleBraid

/-!
# The associativity cell of the comparison at an object

The comparison of tensor products for half-braided endofunctors has an associativity cell. At an
object, where the comparison is the braiding, this cell compares the two orders in which three
half-braided endofunctors pass each other.

* `FurtherProofs.EmergentFermions.reads_sharpOmega`.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A cell given by readings of its sides. -/
theorem core_readsSharpOmegaSplit {a b c e : Q} {T t : a ⟶ b} {c₁ j : b ⟶ c}
    {V v : a ⟶ e} {W w' : e ⟶ c} (r : T ≅ t) (i : c₁ ≅ j) (l : V ≅ v) (s : W ≅ w')
    (K : t ≫ j ≅ v ≫ w') :
    Reads (readComp r (ρ_ c₁ ≪≫ i) ≪≫ K ≪≫ (λ_ _ ≪≫ readComp l s).symm).hom
      (readComp r (readComp i (Iso.refl (𝟙 c)))) (readComp (Iso.refl (𝟙 a)) (readComp l s))
      ((whiskerLeftIso t (ρ_ j) ≪≫ K).hom ≫ (λ_ (v ≫ w')).inv) := by
  simp [Reads, readComp]

/-- A cell given by readings of its sides, the last one of which is read further. -/
theorem core_readsSharpOmega {a b c e : Q} {T t : a ⟶ b} {c₁ j : b ⟶ c}
    {V v : a ⟶ e} {W w' w'' : e ⟶ c} (r : T ≅ t) (i : c₁ ≅ j) (l : V ≅ v) (s : W ≅ w'')
    (s' : w'' ≅ w') (K : t ≫ j ≅ v ≫ w') {K' : t ≫ j ≅ v ≫ w''}
    (hK : K' = K ≪≫ whiskerLeftIso v s'.symm) :
    Reads (readComp r (ρ_ c₁ ≪≫ i) ≪≫ K ≪≫ (λ_ _ ≪≫ readComp l (s ≪≫ s')).symm).hom
      (readComp r (readComp i (Iso.refl (𝟙 c)))) (readComp (Iso.refl (𝟙 a)) (readComp l s))
      (t ◁ (ρ_ j).hom ≫ K'.hom ≫ (λ_ (v ≫ w'')).inv) := by
  subst hK
  simp [Reads, readComp]

/-- The last of four isomorphisms is set apart. -/
theorem core_transLast {a b : Q} {f₀ f₁ f₂ f₃ f₄ : a ⟶ b} (e₀ : f₀ ≅ f₁) (e₁ : f₁ ≅ f₂)
    (e₂ : f₂ ≅ f₃) (e₃ : f₃ ≅ f₄) : e₀ ≪≫ e₁ ≪≫ e₂ ≪≫ e₃ = (e₀ ≪≫ e₁ ≪≫ e₂) ≪≫ e₃ := by
  simp only [Iso.trans_assoc]

end Plain

open HigherFusion.LinearModuleEnd (cellApp)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  (L : CentreLaws (LinearModuleEnd.monoidal k A))
  (X Y Z : HalfBraided (LinearModuleEnd.monoidal k A)) (m : M)

/-- **The associativity cell at an object** compares the two orders of three half-braidings. -/
theorem reads_sharpOmega :
    Reads (cellApp k (evalModule k A) (sharpOmega L X Y Z).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) m ≪≫
          readSharpTensor L X Y (Z.obj.1.obj m))
        (readComp (readSharpTensor L (L.tensor.obj (X, Y)) Z m) (Iso.refl (𝟙 _))))
      (readComp (OppEnd.readAssoc k (evalModule k A) (sharpObj X) (sharpObj Y) (sharpObj Z) m)
        (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) m ≪≫
            X.obj.1.map₂Iso (readSharpTensor L Y Z m))
          (readSharpTensor L X (L.tensor.obj (Y, Z)) m)))
      (sharpApp Y X.obj (Z.obj.1.obj m) ◁ (ρ_ _).hom ≫ (tripleBraid X Y Z m).hom ≫ (λ_ _).inv) :=
  core_readsSharpOmega (Q := M) _ _ _ (λ_ _) (readTensorBraiding Y Z X.obj m)
    (sharpTripleApp X Y Z m) ((tripleBraid_eq X Y Z m).trans (core_transLast (Q := M) _ _ _ _))

/-- The associativity cell at an object, between half-braidings. -/
theorem reads_sharpOmega_split :
    Reads (cellApp k (evalModule k A) (sharpOmega L X Y Z).hom m)
      (readComp (OppEnd.readRight k (evalModule k A) ((sharpTensor L).app (X, Y)) (sharpObj Z) m ≪≫
          readSharpTensor L X Y (Z.obj.1.obj m))
        (readComp (readSharpTensor L (L.tensor.obj (X, Y)) Z m) (Iso.refl (𝟙 _))))
      (readComp (OppEnd.readAssoc k (evalModule k A) (sharpObj X) (sharpObj Y) (sharpObj Z) m)
        (readComp (OppEnd.readLeft k (evalModule k A) (sharpObj X) ((sharpTensor L).app (Y, Z)) m ≪≫
            X.obj.1.map₂Iso (readSharpTensor L Y Z m))
          (readSharpTensor L X (L.tensor.obj (Y, Z)) m ≪≫ readTensorBraiding Y Z X.obj m)))
      ((whiskerLeftIso _ (ρ_ _) ≪≫ sharpTripleApp X Y Z m).hom ≫ (λ_ _).inv) :=
  core_readsSharpOmegaSplit (Q := M) _ _ _ _ _

end FurtherProofs.EmergentFermions

end
