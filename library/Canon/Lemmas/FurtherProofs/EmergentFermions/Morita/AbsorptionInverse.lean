/-
The absorption of the action of an object is inverse to joining two actions.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionTransformation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PairPassNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.PassBraid

/-!
# Absorption at the action of an object

Let `M` be a module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. For the
action of an object `c` the absorption `G (c ▷ m) ▷ - ⟶ c ▷ (G m ▷ -)` is inverse to joining the
actions of `c` and `G m` and comparing `c ⊗ G m` with `G (c ▷ m)`.

* `FurtherProofs.EmergentFermions.joinValue`: the joined 1-morphism.
* `FurtherProofs.EmergentFermions.joinAbsorb`: it is inverse to the absorption.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square whose ends are inverted in both directions, with one end a composite. -/
theorem core_joinAbsorb {a a' b e e' : Q} {g : a ⟶ b} {g' : b ⟶ a} {f : b ⟶ e} {f' : e ⟶ b}
    {p : a ⟶ a'} {p' : a' ⟶ a} {q : e ⟶ e'} {q' : e' ⟶ e} {h : a' ⟶ e'} {h' : e' ⟶ a'}
    {ηg : 𝟙 a ≅ g ≫ g'} {ηf : 𝟙 b ≅ f ≫ f'} {ηp : 𝟙 a ≅ p ≫ p'} {ηq : 𝟙 e ≅ q ≫ q'}
    {ηh : 𝟙 a' ≅ h ≫ h'} {N : p ≫ h ≅ (g ≫ f) ≫ q} {σ : q ≫ h' ≅ (f' ≫ g') ≫ p}
    {E : p' ≫ g ≅ h ≫ q' ≫ f'} {τ : q' ≫ f' ≫ g' ≅ h' ≫ p'}
    (hk : Bicategory.IsEquivalence (g ≫ f)) (h₁ : IsInverseSquare (pasteUnit ηg ηf) ηh N σ)
    (h₂ : IsInverseSquare ηh ηg E (α_ q' f' g' ≪≫ τ))
    (h₃ : IsInverseSquare ηp (pasteUnit ηf ηq) ((α_ g f q).symm ≪≫ N.symm) E.symm) :
    IsInverseSquare ηq ηp σ.symm τ.symm := by
  unfold IsInverseSquare SquareComm at *
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom] at *
  have ek : (pasteUnit ηg ηf).hom = ηg.hom ⊗≫ g ◁ ηf.hom ▷ g' ⊗≫ 𝟙 _ := by
    simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have ew : (pasteUnit ηf ηq).hom = ηf.hom ⊗≫ f ◁ ηq.hom ▷ f' ⊗≫ 𝟙 _ := by
    simp only [pasteUnit, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
    bicategory
  have e₁ : (pasteUnit ηg ηf).hom ▷ p = (λ_ p).hom ≫ (ρ_ p).inv ≫ p ◁ ηh.hom ≫ (α_ _ _ _).inv ≫
      N.hom ▷ h' ≫ (α_ _ _ _).hom ≫ (g ≫ f) ◁ σ.hom ≫ (α_ _ _ _).inv := by
    rw [h₁]; simp
  have e₂ : ηh.hom ▷ p' = (λ_ p').hom ≫ (ρ_ p').inv ≫ p' ◁ ηg.hom ≫ (α_ _ _ _).inv ≫
      E.hom ▷ g' ≫ (α_ _ _ _).hom ≫ h ◁ ((α_ q' f' g').hom ≫ τ.hom) ≫ (α_ _ _ _).inv := by
    rw [h₂]; simp
  have e₃ : ηp.hom ▷ g = (λ_ g).hom ≫ (ρ_ g).inv ≫ g ◁ (pasteUnit ηf ηq).hom ≫ (α_ _ _ _).inv ≫
      ((α_ _ _ _).inv ≫ N.inv) ▷ (q' ≫ f') ≫ (α_ _ _ _).hom ≫ p ◁ E.inv ≫ (α_ _ _ _).inv := by
    rw [h₃]; simp
  refine hk.whiskerLeft_injective ?_
  rw [← cancel_epi ((pasteUnit ηg ηf).hom ▷ 𝟙 a ≫ (α_ _ _ _).hom)]
  calc
    _ = 𝟙 _ ⊗≫ ((pasteUnit ηg ηf).hom ▷ 𝟙 a ≫ ((g ≫ f) ≫ f' ≫ g') ◁ ηp.hom) ⊗≫
          (g ≫ f) ◁ σ.inv ▷ p' ⊗≫ ((g ≫ f) ≫ q) ◁ τ.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ ηp.hom ⊗≫ ((pasteUnit ηg ηf).hom ▷ p) ▷ p' ⊗≫
          (g ≫ f) ◁ σ.inv ▷ p' ⊗≫ ((g ≫ f) ≫ q) ◁ τ.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ηp.hom ⊗≫ p ◁ ηh.hom ▷ p' ⊗≫ N.hom ▷ h' ▷ p' ⊗≫
          (g ≫ f) ◁ (σ.hom ≫ σ.inv) ▷ p' ⊗≫ ((g ≫ f) ≫ q) ◁ τ.inv ⊗≫ 𝟙 _ := by
      rw [e₁]; bicategory
    _ = 𝟙 _ ⊗≫ ηp.hom ⊗≫ p ◁ (ηh.hom ▷ p') ⊗≫ (N.hom ▷ (h' ≫ p') ≫
          ((g ≫ f) ≫ q) ◁ τ.inv) ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ηp.hom ⊗≫ p ◁ (ηh.hom ▷ p') ⊗≫ (p ≫ h) ◁ τ.inv ⊗≫
          N.hom ▷ (q' ≫ f' ≫ g') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ηp.hom ⊗≫ p ◁ p' ◁ ηg.hom ⊗≫ p ◁ E.hom ▷ g' ⊗≫ (p ≫ h) ◁ (τ.hom ≫ τ.inv) ⊗≫
          N.hom ▷ (q' ≫ f' ≫ g') ⊗≫ 𝟙 _ := by
      rw [e₂]; bicategory
    _ = 𝟙 _ ⊗≫ (ηp.hom ▷ 𝟙 a ≫ (p ≫ p') ◁ ηg.hom) ⊗≫ p ◁ E.hom ▷ g' ⊗≫
          N.hom ▷ (q' ≫ f' ≫ g') ⊗≫ 𝟙 _ := by
      rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ ηg.hom ⊗≫ (ηp.hom ▷ g) ▷ g' ⊗≫ p ◁ E.hom ▷ g' ⊗≫
          N.hom ▷ (q' ≫ f' ≫ g') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ ηg.hom ⊗≫ g ◁ (pasteUnit ηf ηq).hom ▷ g' ⊗≫ N.inv ▷ (q' ≫ f' ≫ g') ⊗≫
          p ◁ (E.inv ≫ E.hom) ▷ g' ⊗≫ N.hom ▷ (q' ≫ f' ≫ g') ⊗≫ 𝟙 _ := by
      rw [e₃]; bicategory
    _ = 𝟙 _ ⊗≫ ηg.hom ⊗≫ g ◁ (pasteUnit ηf ηq).hom ▷ g' ⊗≫
          (N.inv ≫ N.hom) ▷ (q' ≫ f' ≫ g') ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = 𝟙 _ ⊗≫ ηg.hom ⊗≫ g ◁ (pasteUnit ηf ηq).hom ▷ g' ⊗≫ 𝟙 _ := by
      rw [Iso.inv_hom_id]; bicategory
    _ = _ := by rw [ek, ew]; bicategory

/-- The comparison of a transformation after a reassociation, without identities. -/
theorem core_throughPass {R : Type u₁} [Bicategory.{w₁, v₁} R] (P : R ⥤ᵖ Q) {r₀ r₁ r₂ : R}
    {a a₁ a' b : Q} {i₁ : a ⟶ a₁} {i₂ : a₁ ⟶ a'} {g g₂ : a ⟶ b} {f : b ⟶ P.obj r₀}
    {e₁ : a₁ ⟶ P.obj r₁} {h : a' ⟶ P.obj r₂} {r : r₀ ⟶ r₁} {s : r₁ ⟶ r₂} {j : b ⟶ b}
    (n : i₁ ≫ e₁ ≅ (g ≫ f) ≫ P.map r) (m : i₂ ≫ h ≅ e₁ ≫ P.map s)
    (κ : (i₁ ≫ i₂) ≫ h ≅ g ≫ (f ≫ P.map r) ≫ P.map s)
    (hκ : κ.symm = pasteNat ((α_ g f (P.map r)).symm ≪≫ n.symm) m.symm) (μ : j ≅ 𝟙 b)
    (ζ : g ≫ j ⟶ g₂) (t : g₂ ⟶ g) (ht : ζ ≫ t = g ◁ μ.hom ≫ (ρ_ g).hom)
    (κ₂ : (i₁ ≫ i₂) ≫ h ≫ 𝟙 _ ≅ g₂ ≫ f ≫ P.map (r ≫ s))
    (h₂ : κ₂.hom = (pasteNat κ (whiskerRightIso (whiskerLeftIso f (P.mapComp r s) ≪≫
      (α_ _ _ _).symm).symm (𝟙 _) ≪≫ ρ_ _ ≪≫ (λ_ _).symm ≪≫
        whiskerRightIso μ.symm (f ≫ P.map (r ≫ s)))).hom ≫ ζ ▷ _) :
    LegsComm κ₂.symm ((α_ g f _).symm ≪≫ (P.compOver n m).symm) t (ρ_ h).hom := by
  have e : κ.hom = ((pasteNat ((α_ g f (P.map r)).symm ≪≫ n.symm) m.symm).symm).hom :=
    congrArg Iso.inv hκ
  unfold LegsComm
  rw [Iso.symm_hom, Iso.eq_inv_comp, ← cancel_mono ((α_ g f _).symm ≪≫ (P.compOver n m).symm).inv,
    Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id, h₂]
  rw [Category.assoc, ← comp_whiskerRight, ht]
  have e₂ : μ.inv ▷ (f ≫ P.map (r ≫ s)) ≫ μ.hom ▷ _ = 𝟙 _ := by simp
  simp only [pasteNat, Iso.trans_hom, e, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_hom, whiskerRightIso_hom, whiskerLeftIso_inv, whiskerRightIso_inv,
    Pseudofunctor.compOver, sqVPaste]
  calc
    _ = 𝟙 _ ⊗≫ i₁ ◁ m.hom ⊗≫ n.hom ▷ P.map s ⊗≫ (g ≫ f) ◁ (P.mapComp r s).inv ⊗≫
          g ◁ (μ.inv ▷ (f ≫ P.map (r ≫ s)) ≫ μ.hom ▷ _) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [e₂]; bicategory

/-- Merging with an identity. -/
theorem core_mergeIdentity {R : Type u₁} [Bicategory.{w₁, v₁} R] (P : R ⥤ᵖ Q) {r s : R}
    (x : r ⟶ s) : (P.mapComp x (𝟙 s)).inv ≫ P.map₂ (ρ_ x).hom =
      P.map x ◁ (P.mapId s).hom ≫ (ρ_ (P.map x)).hom := by
  simp

/-- An inverse square with other legs and an other inverse end. -/
theorem core_joinEnds {a b p q : Q} {u u₂ : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v v₂ : b ⟶ q}
    {y : b ⟶ a} {y' y₂ : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {ξ : 𝟙 p ≅ x' ≫ y₂}
    {n : u ≫ x' ≅ x ≫ v} {n₂ : u₂ ≫ x' ≅ x ≫ v₂} {Z : v ≫ y' ≅ y ≫ u}
    (h : IsInverseSquare η η' n Z) (s : u ≅ u₂) (t : v ≅ v₂) (hn : LegsComm n n₂ s.hom t.hom)
    (e : y' ≅ y₂) (he : η'.hom ≫ x' ◁ e.hom = ξ.hom) :
    IsInverseSquare η ξ n₂ (conjSquare Z.symm t s ≪≫ whiskerLeftIso v₂ e).symm := by
  have h₁ := isInverseSquare_changeLegs h (σ := s) (τ := t) (Z₂ := (conjSquare Z.symm t s).symm) hn
    (by simp [LegsComm, conjSquare])
  have h₂ := h₁.conj (Iso.refl x) (Iso.refl x') (Iso.refl y) e (ξ := η) (ξ' := ξ) (by simp)
    (by simpa using he)
  convert h₂ using 1
  · ext
    simp [conjSquare]
  · ext
    simp [conjSquare]

/-- A change of a leg moved to the other square. -/
theorem core_moveLeg {a b p q : Q} {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v v₂ : b ⟶ q}
    {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ x ≫ v}
    (e : v ≅ v₂) {Z : v₂ ≫ y' ≅ y ≫ u} (h : IsInverseSquare η η' n (whiskerRightIso e y' ≪≫ Z)) :
    IsInverseSquare η η' (n ≪≫ whiskerLeftIso x e) Z := by
  convert h.changeLeg e using 1
  ext
  simp

/-- Dropping the end of a unit square. -/
theorem core_unitLeg {a b : Q} {f : a ⟶ a} {χ : a ⟶ b} {μ : f ≅ 𝟙 a} {s : f ≫ χ ≅ χ ≫ 𝟙 b}
    (h : s = whiskerRightIso μ χ ≪≫ λ_ χ ≪≫ (ρ_ χ).symm) :
    LegsComm s (λ_ χ ≪≫ (ρ_ χ).symm) μ.hom (𝟙 _) := by
  simp [h, LegsComm]

/-- A square and an inverse of it paste to an identity. -/
theorem core_unitLegs {a b p q : Q} {x : a ⟶ b} {y : b ⟶ a} {x' : p ⟶ q} {y' : q ⟶ p} {u : a ⟶ p}
    {v : b ⟶ q} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {σ : x ≫ v ≅ u ≫ x'} {τ : y ≫ u ≅ v ≫ y'}
    (h : IsInverseSquare η η' σ.symm τ.symm) :
    LegsComm (sqVPaste σ τ) (λ_ u ≪≫ (ρ_ u).symm) η.inv η'.inv := by
  have h₁ : (idNat u).symm = λ_ u ≪≫ (ρ_ u).symm := by
    ext
    simp [idNat]
  rw [← h₁]
  refine LegsComm.inv η η' (LegsComm.of_squareComm_symm ?_)
  rw [sqVPaste_symm]
  exact h

/-- The inverse of the image of a unit. -/
theorem core_mapUnitInv {R : Type u₁} [Bicategory.{w₁, v₁} R] (P : R ⥤ᵖ Q) {r s : R} {x : r ⟶ s}
    {y : s ⟶ r} (η : 𝟙 r ≅ x ≫ y) :
    ((P.mapComp x y).hom ≫ (P.mapUnitIso η).inv) ≫ (P.mapId r).inv = P.map₂ η.inv := by
  simp [Pseudofunctor.mapUnitIso]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

/-- The comparison of free module 2-functors is the inverse lift cell. -/
theorem evalSquare_eq (F : LinearModuleEnd k A) (z : M) (c d : C) :
    F.1.evalSquare z c d = (liftCell F.1 c d z).symm :=
  (F.1.evalSquare_spec z c d).unique (A.isEquivalence_assocApp c d (F.1.obj z))
    (isInverseSquare_liftCell F c d z)

variable [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)
  (c : C) (m : M)

variable (k G) in
/-- Joining `c ▷ -` and `G m ▷ -` and comparing with `G (c ▷ m) ▷ -`. -/
def joinValue : (OppEnd.monoidal k (evalModule k A)).tensorObj ((comm k A).obj c)
    ((comm k A).obj (G.obj m)) ⟶ (comm k A).obj (G.obj (A.actObj c m)) :=
  pairPass k A c (G.obj m) ≫ (comm k A).map (G.χApp c m)

/-- Its naturality is the comparison of the endofunctors `G - ▷ z`. -/
theorem joinValue_naturality {z z' : M} (y : z ⟶ z') :
    (joinValue k G c m).hom.trans.naturality y = ((throughMap hG y).hom.comparison c m).symm := by
  have e : ((A.freeMap y).trans.naturality (G.χApp c m)).symm =
      (actTrans A (G.χApp c m)).naturality y :=
    (A.toActionData.actNat_symm _ _).trans (actTrans_naturality A _ y).symm
  refine (naturality_comp_eq_pasteNat _ _ y).trans ?_
  refine Eq.trans ?_ (ModuleTwoFunctor.preComparison_symm G (A.freeMap y) c m).symm
  exact congrArg (pasteNat _) e.symm

/-- The joined 1-morphism is inverse to `absorb`, as a modification. -/
def joinAbsorbTrans : ((joinValue k G c m).hom ≫ (absorb hG ((comm k A).obj c) m).hom).trans ≅
    ModuleTwoFunctor.Transformation.trans
      (𝟙 ((actPassFunctor k A (G.obj m)).comp (actPassFunctor k A c))) :=
  Pseudofunctor.StrongTrans.isoMk (fun z => (backUnit (through hG z) c m).symm) fun {z z'} y => by
    have h := isInverseSquare_exchangeSquare (throughMap hG y) c m
    rw [← joinValue_naturality] at h
    have h' := SquareComm.inv _ _ h
    exact h'

variable (F : LinearModuleEnd k A) (z : M)

/-- The comparison of `throughPass` is the inverse of the joined exchange, without identities. -/
theorem legsComm_throughPass : LegsComm ((throughPass hG F z).hom.comparison c m).symm
    ((α_ _ _ _).symm ≪≫ (F.1.toPseudofunctor.compOver (liftCell F.1 c (G.obj m) z)
      (FarTopology.Fusion.passNat F.1 (G.χApp c m) z)).symm)
    ((A.actBy c).map₂ (ρ_ (F.1.χApp (G.obj m) z)).hom)
    (ρ_ (F.1.χApp (G.obj (A.actObj c m)) z)).hom := by
  refine core_throughPass (R := M) (Q := M) F.1.toPseudofunctor (liftCell F.1 c (G.obj m) z)
    (FarTopology.Fusion.passNat F.1 (G.χApp c m) z)
    (ModuleTwoFunctor.preComparison G (F.1.evalHom z) c m) ?_ (A.actIdIso c _)
    (A.mergeRight c (F.1.χApp (G.obj m) z) (𝟙 _)).hom _ ?_ _ ?_
  · have e : (F.1.evalComparison z c (G.obj m)).symm = (α_ _ _ _).symm ≪≫
        (liftCell F.1 c (G.obj m) z).symm := by
      rw [← evalSquare_eq]; rfl
    exact (ModuleTwoFunctor.preComparison_symm G (F.1.evalHom z) c m).trans
      (congrArg (pasteNat · _) e)
  · exact (congrArg (· ≫ (A.actBy c).map₂ (ρ_ (F.1.χApp (G.obj m) z)).hom)
      (congrArg Iso.hom (A.actBy_mapComp c (F.1.χApp (G.obj m) z) (𝟙 _))).symm).trans
      ((core_mergeIdentity (A.actBy c) (F.1.χApp (G.obj m) z)).trans
        (congrArg (_ ◁ · ≫ (ρ_ _).hom) (actBy_mapId A c _)))
  · exact ModuleTwoFunctor.comp_comparison_hom _ _ c m

/-- The squares of `joinValue` invert the exchange. -/
theorem isInverseSquare_joinValue : IsInverseSquare
    (pasteUnit ((A.actBy c).mapUnitIso (backUnit F (G.obj m) z))
      (backUnit F c (A.actObj (G.obj m) z)))
    (backUnit F (G.obj (A.actObj c m)) z)
    (F.1.toPseudofunctor.compOver (liftCell F.1 c (G.obj m) z)
      (FarTopology.Fusion.passNat F.1 (G.χApp c m) z))
    (actionSquare (joinValue k G c m).hom F z) :=
  isInverseSquare_compOver (θ := (pairPass k A c (G.obj m)).hom) (θ' := actPassMap (G.χApp c m)) F
    (isInverseSquare_pairPass F c (G.obj m) z)
    (isInverseSquare_actPassComparison (G.χApp c m) F z)

/-- The squares of `joinValue` and of `absorb` are inverse. -/
theorem isInverseSquare_joinAbsorb : IsInverseSquare
    (F.1.toPseudofunctor.mapUnitIso (backUnit (through hG z) c m))
    (backUnit (through hG (F.1.obj z)) c m) (actionSquare (joinValue k G c m).hom F z).symm
    (actionSquare (absorb hG ((comm k A).obj c) m).hom F z).symm :=
  core_joinAbsorb (Q := M) (isEquivalence_pairEnd F c (G.obj m) z)
    (isInverseSquare_joinValue c m F z)
    (core_moveLeg (Q := M) _ (isInverseSquare_absorbEnds hG F z ((comm k A).obj c) m))
    (core_joinEnds (Q := M) (isInverseSquare_exchangeSquare (throughPass hG F z) c m) _ _
      (legsComm_throughPass hG c m F z) _ (backUnit_exchangeSplit F (through hG z) m c))

/-- **The joined 1-morphism is inverse to the absorption.** -/
def joinAbsorb : joinValue k G c m ≫ absorb hG ((comm k A).obj c) m ≅ 𝟙 _ :=
  InducedBicategory.isoMk (ModuleTwoFunctor.isoMk (joinAbsorbTrans hG c m)
    ((isModuleModification_iff _).2 fun F z => by
      have h := ((actionSquare_comp (joinValue k G c m).hom (absorb hG ((comm k A).obj c) m).hom F
        z).comp (core_unitLegs (Q := M) (isInverseSquare_joinAbsorb hG c m F z))).comp
          (LegsComm.inv (F.1.mapId _) (Iso.refl _) (core_unitLeg
            (actionSquare_id ((actPassFunctor k A (G.obj m)).comp (actPassFunctor k A c)) F z)))
      refine h.of_eq ?_ ?_
      · exact core_mapUnitInv (R := M) (Q := M) F.1.toPseudofunctor (backUnit (through hG z) c m)
      · exact (Category.comp_id _).trans (Category.id_comp _)))

end FurtherProofs.EmergentFermions

end
