/-
Endofunctors of a module 2-category that pass through the acting 2-category, next to endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionSquareTensor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAfter
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ThroughEndofunctors

/-!
# Endofunctors through the acting 2-category, next to endofunctors

Let `M` be a module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. An
endofunctor `F` of `M` gives 1-morphisms `G n ▷ F m ⟶ F (G n ▷ m)`, so a transformation from the
endofunctor `G - ▷ F m` to the tensor product of `F` with `G - ▷ m`. It is natural in `m` and in
`F`.

* `FurtherProofs.EmergentFermions.throughPass`: the transformation.
* `FurtherProofs.EmergentFermions.throughPassMap`: the naturality in the object.
* `FurtherProofs.EmergentFermions.throughPassNat`: the naturality in the endofunctor.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open HigherFusion.ModuleTwoFunctor (evalAfter evalAfterMap evalAfterNat)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- A component between padded 1-morphisms reads as the cell without the padding. -/
theorem core_readsAfter {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {o p q r : Q} {f : o ⟶ p} {g : p ⟶ r}
    {h : o ⟶ q} {l l' : q ⟶ r} {c : f ≫ g ≫ 𝟙 r ⟶ (h ≫ 𝟙 q) ≫ l} {e : f ≫ g ⟶ h ≫ l}
    (hc : c ≫ (ρ_ h).hom ▷ l = f ◁ (ρ_ g).hom ≫ e) {i : l ⟶ l'} (r' : l' ≅ l)
    (hi : i ≫ r'.hom = 𝟙 l) :
    Reads (c ≫ (h ≫ 𝟙 q) ◁ i) (readComp (Iso.refl f) (ρ_ g)) (readComp (ρ_ h) r') e := by
  simp only [Reads, readComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    id_whiskerRight, Category.id_comp, Category.assoc]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp, hi, Bicategory.whiskerLeft_id,
    Category.comp_id, hc]

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)

/-- An endofunctor takes `G n ▷ m` to `G n ▷ F m`. -/
def throughPass (F : LinearModuleEnd k A) (m : M) :
    through hG (F.1.obj m) ⟶ (OppEnd.monoidal k A).tensorObj F (through hG m) :=
  InducedBicategory.mkHom (evalAfter G F.1 m)

/-- It is natural in the object. -/
def throughPassMap (F : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    throughMap hG (F.1.map x) ≫ throughPass hG F m' ≅
      throughPass hG F m ≫ (OppEnd.monoidal k A).tensorHom (𝟙 F) (throughMap hG x) :=
  InducedBicategory.isoMk (evalAfterMap G F.1 x ≪≫
    whiskerLeftIso _ (tensorLeftIso F (throughMap hG x)).symm)

/-- The components of the naturality in the object. -/
theorem reads_throughPassMap (F : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') (n : M) :
    Reads (cellIso k A (throughPassMap hG F x) n).hom
      (readComp (Iso.refl (A.actHom (𝟙 (G.obj n)) (F.1.map x))) (ρ_ (F.1.χApp (G.obj n) m')))
      (readComp (ρ_ (F.1.χApp (G.obj n) m)) (OppEnd.readLeft k A F (throughMap hG x) n))
      (F.1.χNat (𝟙 (G.obj n)) x).hom :=
  core_readsAfter (Q := M) (ModuleTwoFunctor.evalAfterMap_hom_app G F.1 x n)
    (OppEnd.readLeft k A F (throughMap hG x) n)
    ((congrArg ((tensorLeftIso F (throughMap hG x)).inv.1.as.app n ≫ ·)
      (tensorLeftIso_hom_app F (throughMap hG x) n).symm).trans
        (congrArg (fun Δ => Δ.1.as.app n) (tensorLeftIso F (throughMap hG x)).inv_hom_id))

variable {F F' : LinearModuleEnd k A} (θ : F ⟶ F') (m : M)

/-- It is natural in the endofunctor. -/
def throughPassNat :
    throughMap hG (θ.hom.trans.app m) ≫ throughPass hG F' m ≅
      throughPass hG F m ≫ (OppEnd.monoidal k A).tensorHom θ (𝟙 (through hG m)) :=
  InducedBicategory.isoMk (evalAfterNat G θ.hom m ≪≫
    whiskerLeftIso _ (tensorRightIso θ (through hG m)).symm)

/-- The components of the naturality in the endofunctor. -/
theorem reads_throughPassNat (n : M) :
    Reads (cellIso k A (throughPassNat hG θ m) n).hom
      (readComp (Iso.refl (A.actHom (𝟙 (G.obj n)) (θ.hom.trans.app m)))
        (ρ_ (F'.1.χApp (G.obj n) m)))
      (readComp (ρ_ (F.1.χApp (G.obj n) m)) (OppEnd.readRight k A θ (through hG m) n))
      (θ.hom.comparison (G.obj n) m).symm.hom :=
  core_readsAfter (Q := M) (ModuleTwoFunctor.evalAfterNat_hom_app G θ.hom m n)
    (OppEnd.readRight k A θ (through hG m) n)
    ((congrArg ((tensorRightIso θ (through hG m)).inv.1.as.app n ≫ ·)
      (tensorRightIso_hom_app θ (through hG m) n).symm).trans
        (congrArg (fun Δ => Δ.1.as.app n) (tensorRightIso θ (through hG m)).inv_hom_id))

end FurtherProofs.EmergentFermions

end
