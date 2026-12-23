/-
Naturality squares of half-braidings at tensor products of 1-morphisms.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.Reading.CrossSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareTensor

/-!
# Naturality squares at tensor products of 1-morphisms

A tensor product `u ⊗ v` of 1-morphisms is `𝟙 ⊗ v` followed by `u ⊗ 𝟙`. At an object the naturality
square of a half-braiding at `u ⊗ v`, between half-braidings split into two factors, is therefore
pasted from the squares at `u` and `v` and from two naturality squares of module functors.

* `FurtherProofs.EmergentFermions.legsComm_natSquare_tensorHom`: the square at `u ⊗ v` is pasted
  from those at `𝟙 ⊗ v` and `u ⊗ 𝟙`.
* `FurtherProofs.EmergentFermions.tensorSquare_split`: the square against the split
  half-braidings.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FarTopology.Fusion.OppEnd
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] (G : P ⥤ᵖ D)
  {X Y Z : P}

/-- Commuting squares that are pasted stay commuting over a composite. -/
theorem core_underComp_squareComm {x y z : D} {h h₀ : G.obj X ⟶ x} {h' h₀' : G.obj Y ⟶ y}
    {h'' h₀'' : G.obj Z ⟶ z} {u : X ⟶ Y} {v : Y ⟶ Z} {u' : x ⟶ y} {v' : y ⟶ z}
    {N : G.map u ≫ h' ≅ h ≫ u'} {M : G.map v ≫ h'' ≅ h' ≫ v'} {N₀ : G.map u ≫ h₀' ≅ h₀ ≫ u'}
    {M₀ : G.map v ≫ h₀'' ≅ h₀' ≫ v'} {σ : h ⟶ h₀} {τ : h'' ⟶ h₀''}
    (H : SquareComm (sqVPaste N M) (sqVPaste N₀ M₀) σ τ) :
    SquareComm (underComp G N M) (underComp G N₀ M₀) σ τ := by
  unfold SquareComm at H ⊢
  simp only [underComp, Iso.trans_hom, whiskerRightIso_hom, whisker_exchange_assoc, H,
    Category.assoc]

/-- The image of a split 1-morphism whose factors are read. -/
theorem core_splitLegs {u u' : X ⟶ Y} {v v' : Y ⟶ Z} {e : u ≅ u'} {e' : v ≅ v'}
    {c : u' ≫ v' ⟶ u ≫ v} (hc : Reads c (Iso.refl _) (readComp e e') (𝟙 _)) :
    (G.map₂ c ≫ (G.mapComp u v).hom) ≫
      ((G.map₂Iso e).hom ▷ G.map v ≫ G.map u' ◁ (G.map₂Iso e').hom) = (G.mapComp u' v').hom := by
  have h : G.map₂ c ≫ G.map₂ (readComp e e').hom = 𝟙 _ := by
    rw [← G.map₂_comp, hc]
    simp
  have h' := congrArg (· ≫ (G.mapComp u' v').hom) h
  simpa [readComp] using h'

/-- A split 1-morphism whose factors are read. -/
theorem core_splitLegs' {u u' : X ⟶ Y} {v v' : Y ⟶ Z} {e : u ≅ u'} {e' : v ≅ v'}
    {c : u' ≫ v' ⟶ u ≫ v} (hc : Reads c (Iso.refl _) (readComp e e') (𝟙 _)) :
    (c ≫ 𝟙 _) ≫ (e.hom ▷ v ≫ u' ◁ e'.hom) = 𝟙 _ := by
  have h : c ≫ (readComp e e').hom = 𝟙 _ := Eq.trans hc (by simp)
  rw [← h]
  simp [readComp]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (k : Type w) [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] (A : ModuleTwoCategory MC M)
  {a : LinearModuleEnd k A} (h : TwoHalfBraiding (OppEnd.monoidal k A) a)
  {X X' Z Z' : LinearModuleEnd k A} (u : X ⟶ X') (v : Z ⟶ Z') (m : M)

/-- The naturality square at a tensor product of two 1-morphisms, pasted from those at the
factors. -/
theorem legsComm_natSquare_tensorHom :
    LegsComm (natSquare k A h.squares ((OppEnd.monoidal k A).tensorHom u v) m)
      (sqVPaste (leftSquare k A h.squares X v m) (rightSquare k A h.squares u Z' m))
      (a.1.mapComp (X.1.map (v.hom.trans.app m)) (u.hom.trans.app (Z'.1.obj m))).hom (𝟙 _) := by
  let S := tensorAssociator k A
  have h₁ := (natSquare_map₂ k A h (tensorSplit k A u v).hom m).comp
    (natSquare_comp k A h (S.tensorHom (𝟙 X) v) (S.tensorHom u (𝟙 Z')) m)
  have h₂ := (core_legsConj (Q := M) (a.1.toPseudofunctor.map₂Iso (readLeft k A X v m))
    (readLeft k A X v (a.1.obj m)) (natSquare k A h.squares (S.tensorHom (𝟙 X) v) m)).sqVPaste
    (core_legsConj (Q := M) (a.1.toPseudofunctor.map₂Iso (readRight k A u Z' m))
      (readRight k A u Z' (a.1.obj m)) (natSquare k A h.squares (S.tensorHom u (𝟙 Z')) m))
  have h₃ := h₁.comp h₂
  have e₁ := reads_tensorHom_split k A u v m
  have e₂ := reads_tensorHom_split k A u v (a.1.obj m)
  exact h₃.of_eq (core_splitLegs (P := M) (D := M) a.1.toPseudofunctor e₁)
    (core_splitLegs' (P := M) e₂)

/-- **The naturality square at a tensor product of two 1-morphisms**, against the split
half-braidings. -/
theorem tensorSquare_split :
    SquareComm (natSquare k A h.squares ((OppEnd.monoidal k A).tensorHom u v) m)
      (underComp (P := M) (D := M) a.1.toPseudofunctor
        (CategoryTheory.Bicategory.pasteNat
          ((h.app X).hom.trans.naturality (v.hom.trans.app m))
          (X.1.toPseudofunctor.mapSquare (natSquare k A h.squares v m)))
        (CategoryTheory.Bicategory.pasteNat (natSquare k A h.squares u (Z'.1.obj m))
          (u.hom.trans.naturality ((h.app Z').hom.trans.app m)).symm))
      (splitIso k A (h.monoidality X Z) m).hom (splitIso k A (h.monoidality X' Z') m).hom := by
  have h₁ := (leftSquare_split k A h X v m).sqVPaste (rightSquare_split k A h u Z' m)
  rw [core_eq_underComp (P := M) (D := M) (legsComm_natSquare_tensorHom k A h u v m)]
  exact core_underComp_squareComm (P := M) (D := M) a.1.toPseudofunctor h₁

end FurtherProofs.EmergentFermions

end
