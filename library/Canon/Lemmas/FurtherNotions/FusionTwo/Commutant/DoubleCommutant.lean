/-
A fusion 2-category is the double commutant of its action on a module 2-category.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.AlphaUnit.TriangleLegs
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassComposite
import Canon.Lemmas.TopologicalTheories.Fusion.JoinLaw.FreeSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.LinearEndHom
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Evaluation
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.AbsorptionNatural
import Canon.Lemmas.FurtherNotions.FusionTwo.Commutant.JoinThrough
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CommutantHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorAbsorption
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitSummand

/-!
# The double commutant

Let `M` be a module 2-category over a fusion 2-category `C`, a retract of a free one, that is not
zero. It is a module 2-category over its endofunctors too, and the endofunctors over these are the
objects of `C`.

* `FurtherNotions.FusionTwo.isEquivalence_comm`: the double commutant.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion FurtherProofs.EmergentFermions
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open HigherFusion.Reduction (FreeRetraction)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherNotions.FusionTwo

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Legs that commute with two squares commute with them after isomorphisms of one leg. -/
theorem core_legsConjugate {a b a' b' : Q} {x : a ⟶ b} {x' : a' ⟶ b'} {u u' : a ⟶ a'}
    {v v' v₂ v₂' : b ⟶ b'} {n : u ≫ x' ≅ x ≫ v} {n' : u' ≫ x' ≅ x ≫ v'} {s : u ⟶ u'} {t : v ⟶ v'}
    (h : LegsComm n n' s t) (r : v₂ ≅ v) (r' : v₂' ≅ v') {δ : v₂ ⟶ v₂'}
    (hδ : δ ≫ r'.hom = r.hom ≫ t) :
    s ▷ x' ≫ n'.hom ≫ x ◁ r'.inv = (n.hom ≫ x ◁ r.inv) ≫ x ◁ δ := by
  have h₁ : r.inv ≫ δ = t ≫ r'.inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% hδ, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, ← Bicategory.whiskerLeft_comp, h₁, Bicategory.whiskerLeft_comp,
    ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) h

/-- A 2-morphism next to an identity, read without it. -/
theorem core_besideId {a b : Q} {i : a ⟶ a} (e : i ≅ 𝟙 a) {j : i ⟶ i} (hj : j = 𝟙 i) {t t' : a ⟶ b}
    (γ : t ⟶ t') :
    (j ▷ t ≫ i ◁ γ) ≫ (whiskerRightIso e t' ≪≫ λ_ t').hom =
      (whiskerRightIso e t ≪≫ λ_ t).hom ≫ γ := by
  simp [hj, whisker_exchange_assoc]

/-- A unit that is natural in squares is natural in these squares with other legs. -/
theorem core_unitNatural {a b c a' b' c' : Q} {u f v : a ⟶ a'} {w : b ⟶ b'} {w₂ : c ⟶ c'}
    {x₁ : a ⟶ b} {x₁' : a' ⟶ b'} {x₂ : b ⟶ c} {x₂' : b' ⟶ c'} {y : c ⟶ a} {y' : c' ⟶ a'}
    {J : u ≫ x₁' ≅ x₁ ≫ w} {N₁ : f ≫ x₁' ≅ x₁ ≫ w} {p : f ≅ u}
    (hJ : whiskerRightIso p x₁' ≪≫ J = N₁) {N₂ : w ≫ x₂' ≅ x₂ ≫ w₂} {K : w₂ ≫ y' ≅ y ≫ f}
    {q : v ≅ f} {K' : w₂ ≫ y' ≅ y ≫ v} (hK : K'.hom = K.hom ≫ y ◁ q.inv) {T : u ⟶ v}
    (hT : T = p.inv ≫ q.inv) {σ : 𝟙 a ⟶ (x₁ ≫ x₂) ≫ y} {σ' : 𝟙 a' ⟶ (x₁' ≫ x₂') ≫ y'}
    {N : f ≫ x₁' ≫ x₂' ≅ (x₁ ≫ x₂) ≫ w₂} (hN : N.hom = (pasteNat N₁ N₂).hom)
    (h : SquareComm (idNat f) (pasteNat N K) σ σ') {I : u ≫ 𝟙 a' ≅ 𝟙 a ≫ v}
    (hI : I.hom = (ρ_ u).hom ≫ T ≫ (λ_ v).inv) :
    SquareComm I (pasteNat (pasteNat J N₂) K') σ σ' := by
  have hJ' : J.hom = p.inv ▷ x₁' ≫ N₁.hom := by
    rw [← hJ]
    simp
  have e : (pasteNat (pasteNat J N₂) K').hom =
      p.inv ▷ _ ≫ (pasteNat N K).hom ≫ ((x₁ ≫ x₂) ≫ y) ◁ q.inv := by
    simp [pasteNat, hN, hK, hJ']
  unfold SquareComm at *
  rw [hI, hT, e, whisker_exchange_assoc, reassoc_of% h, ← whisker_exchange]
  simp [idNat]

/-- A 2-morphism of identities next to a 1-morphism, from the ways to remove them. -/
theorem core_removeIds {a b : Q} {i j : a ⟶ a} (e : j ≅ 𝟙 a) (f : a ⟶ b) (s : j ≅ i) {r : i ⟶ j}
    (h : r = s.inv) : r ▷ f ≫ j ◁ 𝟙 f =
      ((λ_ f).symm ≪≫ whiskerRightIso (e.symm ≪≫ s) f).inv ≫
        (whiskerRightIso e f ≪≫ λ_ f).inv := by
  simp [h]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]

section Natural

variable {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)}
  (hG : G.toPseudofunctor.IsLinear k)

/-- Absorption commutes with the 2-morphisms. -/
theorem absorbNat_legsComm {S T : LinearModuleEnd k (evalModule k A)} {t t' : S ⟶ T} (γ : t ⟶ t')
    (n : M) : LegsComm (absorbNat hG t n) (absorbNat hG t' n)
      ((comm k A).map₂ (G.map₂ (cellApp k (evalModule k A) γ n)))
      ((OppEnd.monoidal k (evalModule k A)).tensor.map₂
        (γ ×ₘ 𝟙 (𝟙 ((comm k A).obj (G.obj n))))) :=
  eq_of_cellApp fun m => core_legsConjugate (Q := M)
    ((isModuleModification_iff γ.hom.1).1 γ.hom.2 (through hG m) n)
    (OppEnd.readRight k (evalModule k A) t ((comm k A).obj (G.obj n)) m)
    (OppEnd.readRight k (evalModule k A) t' ((comm k A).obj (G.obj n)) m)
    (core_besideId (Q := M) (S.1.mapId _) (S.1.map₂_id _) (cellApp k (evalModule k A) γ _))

/-- That absorption inverts joining is natural in the object that is joined. -/
theorem joinThroughUnit_naturality {c d : C} (f : c ⟶ d) (n : M) :
    SquareComm
      (ρ_ _ ≪≫ (OppEnd.monoidal k (evalModule k A)).tensorHomIso (Iso.refl ((comm k A).map f))
        ((comm k A).mapId (G.obj n)) ≪≫ (λ_ _).symm)
      (pasteNat (pasteNat (pairPassNat k A f (𝟙 (G.obj n)))
          ((comm k A).mapSquare (FarTopology.Fusion.passNat G f n)))
        (absorbNat hG ((comm k A).map f) n))
      (joinThroughUnit hG c n).hom (joinThroughUnit hG d n).hom := by
  refine eq_of_cellApp fun m => ?_
  have h : SquareComm
      (cellIso k (evalModule k A) (ρ_ _ ≪≫
        (OppEnd.monoidal k (evalModule k A)).tensorHomIso (Iso.refl ((comm k A).map f))
          ((comm k A).mapId (G.obj n)) ≪≫ (λ_ _).symm) m)
      (pasteNat (pasteNat (joinNat A f (𝟙 (G.obj n)) m)
          ((A.freeFunctor m).toPseudofunctor.mapSquare (FarTopology.Fusion.passNat G f n)))
        (cellIso k (evalModule k A) (absorbNat hG ((comm k A).map f) n) m))
      (backUnit (through hG m) c n).hom (backUnit (through hG m) d n).hom := by
    refine core_unitNatural (Q := M) (joinNat_idLeg A c (G.obj n) f m)
      (q := OppEnd.readRight k (evalModule k A) ((comm k A).map f) ((comm k A).obj (G.obj n)) m)
      (K := actionSquare ((comm k A).map f).hom (through hG m) n) rfl (T := _)
      (core_removeIds (Q := M) ((A.actBy c).mapId _) (A.actHom f (𝟙 _))
        ((A.actBy c).map₂Iso (A.actIdIso (G.obj n) m).symm)
        (congrArg (A.actBy c).map₂ (curryPseudo_act_mapId_app A (G.obj n) m))) ?_
      (isInverseSquare_actPassComparison f (through hG m) n) rfl
    refine (passNat_compFunctor G (A.freeFunctor m) f n).trans ?_
    rw [passNat_free]
    rfl
  exact h

end Natural

variable [LocallyLinear k M]

variable (k A) in
/-- The values at an object of the endofunctors over the endofunctors, in `C`. -/
def fibre (G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)) (m : M) :
    LinearModuleEnd k (evalModule k A) ⥤ᵖ C :=
  have := isLinear_evalModule k A
  (LinearModuleEnd.evaluation k (evalModule k A) m).comp G.toPseudofunctor

/-- **The double commutant.** A fusion 2-category is equivalent to the endofunctors of a module
2-category over its endofunctors, if this is a retract of a free one and not zero. -/
theorem isEquivalence_comm (hC : IsFusionTwoCategory k MC)
    [∀ a b : M, IsIdempotentComplete (a ⟶ b)] (R : FreeRetraction k A) {m : M}
    (hm : ¬ Limits.IsZero (𝟙 m)) : (comm k A).IsEquivalence := by
  have := hC.isLinear.toLocallyLinear
  obtain ⟨G, hG, l, hl⟩ := exists_unit_summand hC R hm
  refine isEquivalence_of_tensorAbsorption (commHomomorphism k A) (fibre k A G m) (y := G.obj m) hl
    (fun T => absorb hG T m) (fun T => isEquivalence_absorb hG T m) (fun t => absorbNat hG t m)
    (fun γ => absorbNat_legsComm hG γ m) (fun c => G.χApp c m)
    (fun c => G.isEquivalence_χApp c m) (fun f => FarTopology.Fusion.passNat G f m)
    (fun η => (G.evalTrans m).naturality_naturality η) (fun c => (joinThroughUnit hG c m).symm)
    (fun f => SquareComm.inv _ _ (joinThroughUnit_naturality hG f m)) (fun c d => ?_)
    (fun S T => ?_) hC.isFiniteSemisimpleTwoCategory.separableMonadsSplit
  · have := (hC.isFiniteSemisimpleTwoCategory.isFiniteSemisimple c d).1
    infer_instance
  · have := isLinear_evalModule k A
    have := ModuleTwoFunctor.isIdempotentComplete_hom k S.1 T.1
    exact (Idempotents.isIdempotentComplete_iff_of_equivalence
      (FreeRetraction.homEquivalence S T)).2 this

end FurtherNotions.FusionTwo

end
