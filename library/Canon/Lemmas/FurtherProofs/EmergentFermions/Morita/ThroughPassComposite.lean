/-
Endofunctors that pass through the acting 2-category, next to composites of endofunctors.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationAfterComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ThroughPass

/-!
# Passing composites of endofunctors

Let `M` be a module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. The
1-morphism `G n ▷ F (H m) ⟶ F (H (G n ▷ m))` of a composite of two endofunctors passes one after the
other.

* `FurtherProofs.EmergentFermions.throughPassComp`: the comparison of transformations.
* `FurtherProofs.EmergentFermions.reads_throughPassComp`: its components.
* `FurtherProofs.EmergentFermions.readsOver_exchangeImage`: images of squares read as images.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.LinearModuleEnd (cellIso)
open HigherFusion.ModuleTwoFunctor (evalAfterComp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A component between padded composites reads as the padding. -/
theorem core_readsAfterComp {o p q : Q} {g : o ⟶ q} {h : o ⟶ p} {l l' l₀ : p ⟶ q}
    {c : (g ≫ 𝟙 q) ≫ 𝟙 q ⟶ (h ≫ 𝟙 p) ≫ l} {s : l ≅ l₀} {d : g ⟶ h ≫ l₀}
    (hc : c ≫ (ρ_ h).hom ▷ l ≫ h ◁ s.hom = (ρ_ _).hom ≫ (ρ_ g).hom ≫ d) {i : l ⟶ l'} (r' : l' ≅ l)
    (hi : i ≫ r'.hom = 𝟙 l) :
    Reads (c ≫ (h ≫ 𝟙 p) ◁ i) (readComp (ρ_ g) (Iso.refl (𝟙 q))) (readComp (ρ_ h) (r' ≪≫ s))
      ((ρ_ g).hom ≫ d) := by
  simp only [Reads, readComp, Iso.trans_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.whiskerLeft_id, Category.comp_id, Category.assoc, Bicategory.whiskerLeft_comp]
  rw [whisker_exchange_assoc, ← Bicategory.whiskerLeft_comp_assoc, hi, Bicategory.whiskerLeft_id,
    Category.id_comp, hc]
  simp

/-- The image of a square, pasted with a natural cell, reads as that of what the square reads as. -/
theorem readsOver_mapSquare {D : Type u₁} [Bicategory.{w₁, v₁} D] {Y : D ⥤ᵖ Q} {G : Q ⥤ᵖ Q}
    {H : D ⥤ᵖ D} {z z' : Q} {a a' : D} {e e₂ : z ⟶ Y.obj a} {e' e₂' : z' ⟶ Y.obj a'}
    {u u₀ : z ⟶ z'} {p p₀ : a ⟶ a'} {n : u ≫ e' ≅ e ≫ Y.map p} {N : u₀ ≫ e₂' ≅ e₂ ≫ Y.map p₀}
    {eu : u ≅ u₀} {ep : p ≅ p₀} {L : e ≅ e₂} {R : e' ≅ e₂'} (h : ReadsOver Y n eu ep L R N)
    {σ : G.obj (Y.obj a) ⟶ Y.obj (H.obj a)} {σ' : G.obj (Y.obj a') ⟶ Y.obj (H.obj a')}
    {ν : G.map (Y.map p) ≫ σ' ≅ σ ≫ Y.map (H.map p)}
    {ν₀ : G.map (Y.map p₀) ≫ σ' ≅ σ ≫ Y.map (H.map p₀)}
    (hν : Y.OverCell ν ν₀ (G.map₂ (Y.map₂ ep.hom)) (H.map₂ ep.hom)) :
    ReadsOver Y (pasteNat (G.mapSquare n) ν) (G.map₂Iso eu) (H.map₂Iso ep)
      (whiskerRightIso (G.map₂Iso L) σ) (whiskerRightIso (G.map₂Iso R) σ')
      (pasteNat (G.mapSquare N) ν₀) := by
  have e {o p q : Q} {f f' : o ⟶ p} (i : f ≅ f') (g : p ⟶ q) :
      readComp i (Iso.refl g) = whiskerRightIso i g := by
    ext
    simp [readComp]
  have h₃ := Reads.pasteNat (Reads.mapSquare G h)
    ((readsOver_refl_iff (F := Y) (eu := G.map₂Iso (Y.map₂Iso ep)) (ep := H.map₂Iso ep)).2 hν)
  rw [e, e] at h₃
  exact h₃

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Image

variable (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (F : LinearModuleEnd k A)
  {z z' a a' : M}

/-- The image of a square reads as the image of what the square reads as. -/
theorem readsOver_exchangeImage {e e₂ : z ⟶ Y.obj a} {e' e₂' : z' ⟶ Y.obj a'} {u u₀ : z ⟶ z'}
    {p p₀ : a ⟶ a'} {n : u ≫ e' ≅ e ≫ Y.map p} {N : u₀ ≫ e₂' ≅ e₂ ≫ Y.map p₀} {eu : u ≅ u₀}
    {ep : p ≅ p₀} {L : e ≅ e₂} {R : e' ≅ e₂'} (h : ReadsOver Y.toPseudofunctor n eu ep L R N) :
    ReadsOver Y.toPseudofunctor (exchangeImage Y F n) (F.1.map₂Iso eu) (F.1.map₂Iso ep)
      (whiskerRightIso (F.1.map₂Iso L) _) (whiskerRightIso (F.1.map₂Iso R) _)
      (exchangeImage Y F N) :=
  readsOver_mapSquare (Y := Y.toPseudofunctor) (G := F.1.toPseudofunctor) (H := F.1.toPseudofunctor)
    h (exchangeNat_map₂ Y F ep.hom)

end Image

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)
  (F H : LinearModuleEnd k A) (m : M)

/-- Passing a composite is passing its factors. -/
def throughPassComp :
    throughPass hG ((OppEnd.monoidal k A).tensorObj F H) m ≫
        (OppEnd.monoidal k A).assocApp F H (through hG m) ≅
      throughPass hG F (H.1.obj m) ≫ (OppEnd.monoidal k A).tensorHom (𝟙 F) (throughPass hG H m) :=
  InducedBicategory.isoMk (evalAfterComp G H.1 F.1 m ≪≫
    whiskerLeftIso _ (tensorLeftIso F (throughPass hG H m)).symm)

/-- The components of the comparison. -/
theorem reads_throughPassComp (n : M) :
    Reads (cellIso k A (throughPassComp hG F H m) n).hom
      (readComp (ρ_ (((OppEnd.monoidal k A).tensorObj F H).1.χApp (G.obj n) m)) (Iso.refl (𝟙 _)))
      (readComp (ρ_ (F.1.χApp (G.obj n) (H.1.obj m)))
        (OppEnd.readLeft k A F (throughPass hG H m) n ≪≫ F.1.map₂Iso (ρ_ (H.1.χApp (G.obj n) m))))
      (ρ_ _).hom := by
  have h := core_readsAfterComp (Q := M) (s := F.1.map₂Iso (ρ_ (H.1.χApp (G.obj n) m)))
    (d := 𝟙 _) ((ModuleTwoFunctor.evalAfterComp_hom_app G H.1 F.1 m n).trans
      (congrArg ((ρ_ _).hom ≫ ·) (Category.comp_id _).symm))
    (OppEnd.readLeft k A F (throughPass hG H m) n)
    ((congrArg ((tensorLeftIso F (throughPass hG H m)).inv.1.as.app n ≫ ·)
      (tensorLeftIso_hom_app F (throughPass hG H m) n).symm).trans
        (congrArg (fun Δ => Δ.1.as.app n) (tensorLeftIso F (throughPass hG H m)).inv_hom_id))
  exact h.of_eq rfl (Category.comp_id _)

end FurtherProofs.EmergentFermions

end
