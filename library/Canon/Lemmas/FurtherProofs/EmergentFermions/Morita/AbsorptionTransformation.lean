/-
The absorption of an endofunctor is natural in the endofunctor.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.Evaluation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionAssociative

/-!
# Absorption is natural in the endofunctor

Let `M` be a module 2-category over `C` and `G` a linear module 2-functor from `M` to `C`. An
endofunctor `T` of `M` over the endofunctors of `M` has 1-morphisms `G (T m) ▷ x ⟶ T (G m ▷ x)`.
They are natural in `T`: the squares of a transformation at the endofunctors `G - ▷ x` give a
modification over the endofunctors.

* `FurtherProofs.EmergentFermions.valueFunctor`: the pseudofunctor that takes `T` to `G (T m)`.
* `FurtherProofs.EmergentFermions.absorbNat`: absorption is natural in the endofunctor.
* `FurtherProofs.EmergentFermions.absorbNat_legs`: it is compatible with modifications.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open HigherFusion.ModuleTwoFunctor (preModification preTransformation)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A square pasted with a unit square. -/
theorem core_pasteNat_unit {a b a' b' : Q} {u : a ⟶ a'} {x : a ⟶ b} {x' : a' ⟶ b'} {v : b ⟶ b'}
    (n : u ≫ x' ≅ x ≫ v) :
    SquareComm (pasteNat n (ρ_ v ≪≫ (λ_ v).symm)) n (ρ_ x).hom (ρ_ x').hom := by
  simp [SquareComm, pasteNat]

/-- Inverse squares of two pastings that agree along a common pair of legs. -/
theorem core_absorbLegs {a a' b e f g h p p' q : Q} {f' : a' ⟶ p'} {fp : a ⟶ p} {b₀ : a' ⟶ a}
    {b₁ : p' ⟶ p} {v_T : p' ⟶ e} {w_T : e ⟶ g} {y_T : g ⟶ q} {u_T : p ⟶ q} {v_S : a' ⟶ f}
    {w_S : f ⟶ h} {y_S : h ⟶ b} {u_S : a ⟶ b} {X_T : p' ⟶ g} {X_S : a' ⟶ h} {d : h ⟶ g} {d₀ : b ⟶ q}
    {c : f ⟶ e} (φ : f' ≫ b₁ ≅ b₀ ≫ fp) (σ_T : v_T ≫ w_T ≫ y_T ≅ b₁ ≫ u_T)
    (σ_S : v_S ≫ w_S ≫ y_S ≅ b₀ ≫ u_S) (x_T : X_T ≅ v_T ≫ w_T) (x_S : X_S ≅ v_S ≫ w_S)
    {D : f' ≫ X_T ≅ X_S ≫ d} (ν : d ≫ y_T ≅ y_S ≫ d₀) {Γ : f' ≫ v_T ≅ v_S ≫ c}
    {τ : c ≫ w_T ≅ w_S ≫ d} {Γ' : fp ≫ u_T ⟶ u_S ≫ d₀}
    (h : SquareComm D (pasteNat Γ τ) x_S.hom x_T.hom)
    (H : LegsComm (sqVPaste φ (whiskerRightIso x_T y_T ≪≫ α_ _ _ _ ≪≫ σ_T))
      (sqVPaste (whiskerRightIso x_S y_S ≪≫ α_ _ _ _ ≪≫ σ_S) ν) D.hom Γ') :
    LegsComm (sqVPaste φ σ_T) (sqVPaste σ_S (pasteNat τ ν)) Γ.hom Γ' := by
  unfold LegsComm SquareComm at *
  simp only [sqVPaste, pasteNat, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Iso.symm_hom] at *
  rw [← cancel_epi ((α_ _ _ _).hom ≫ f' ◁ (x_T.hom ▷ y_T ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv)]
  calc
    _ = (f' ◁ x_T.hom ≫ (α_ _ _ _).inv ≫ Γ.hom ▷ w_T ≫ (α_ _ _ _).hom ≫ v_S ◁ τ.hom ≫
          (α_ _ _ _).inv) ▷ y_T ⊗≫ v_S ◁ w_S ◁ ν.hom ⊗≫ σ_S.hom ▷ d₀ ⊗≫ 𝟙 _ := by bicategory
    _ = D.hom ▷ y_T ⊗≫ (x_S.hom ▷ (d ≫ y_T) ≫ (v_S ≫ w_S) ◁ ν.hom) ⊗≫ σ_S.hom ▷ d₀ ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = D.hom ▷ y_T ≫ (α_ X_S d y_T).hom ≫ X_S ◁ ν.hom ≫ (α_ X_S y_S d₀).inv ≫
          (x_S.hom ▷ y_S ≫ (α_ v_S w_S y_S).hom ≫ σ_S.hom) ▷ d₀ ≫ (α_ b₀ u_S d₀).hom := by
      rw [← whisker_exchange]; bicategory
    _ = _ := by rw [H]; bicategory

/-- The image of a square, with the comparisons of composites removed. -/
theorem core_mapSquare_hom {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a b c d : P}
    {u : a ⟶ b} {x' : b ⟶ d} {x : a ⟶ c} {v : c ⟶ d} (σ : u ≫ x' ≅ x ≫ v) :
    ((F.mapComp u x').hom ≫ (F.mapSquare σ).hom) ≫ (F.mapComp x v).inv = F.map₂ σ.hom := by
  simp [Pseudofunctor.mapSquare]

/-- An inverse square with a change of a leg moved to the inverse. -/
theorem core_absorbEnds {a b p q : Q} {u : a ⟶ p} {x₀' x' : p ⟶ q} {x x₀ : a ⟶ b} {v v₂ : b ⟶ q}
    {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} (i' : x₀' ≅ x') (i : x₀ ≅ x)
    (s : u ≫ x₀' ≅ x₀ ≫ v) (e : v ≅ v₂) {Z : v₂ ≫ y' ≅ y ≫ u}
    (h : IsInverseSquare η η' (whiskerLeftIso u i'.symm ≪≫ s ≪≫ readComp i e) Z) :
    IsInverseSquare η η' (conjSquare s i i') (whiskerRightIso e y' ≪≫ Z) := by
  convert h.changeLeg e.symm using 1
  · ext
    simp [conjSquare, readComp]
  · rfl

/-- Dropping an identity is natural in the other 1-morphism. -/
theorem core_dropNatural {a b : Q} {i : a ⟶ a} (μ : i ≅ 𝟙 a) {ν : i ⟶ i} (hν : ν = 𝟙 i)
    {f g : a ⟶ b} (η : f ⟶ g) :
    (ν ▷ f ≫ i ◁ η) ≫ μ.hom ▷ g ≫ (λ_ g).hom = (μ.hom ▷ f ≫ (λ_ f).hom) ≫ η := by
  rw [hν, id_whiskerRight, Category.id_comp, whisker_exchange_assoc, leftUnitor_naturality,
    Category.assoc]

/-- The last legs of two squares can be replaced along isomorphisms. -/
theorem core_lastLegs {a b p q : Q} {u u' : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v v' v₂ v₂' : b ⟶ q}
    {n : u ≫ x' ≅ x ≫ v} {n' : u' ≫ x' ≅ x ≫ v'} {s : u ⟶ u'} {t : v ⟶ v'} (h : LegsComm n n' s t)
    (e : v₂ ≅ v) (e' : v₂' ≅ v') {t₂ : v₂ ⟶ v₂'} (ht : t₂ ≫ e'.hom = e.hom ≫ t) :
    LegsComm (n ≪≫ whiskerLeftIso x e.symm) (n' ≪≫ whiskerLeftIso x e'.symm) s t₂ := by
  have ht' : t ≫ e'.inv = e.inv ≫ t₂ := by rw [Iso.comp_inv_eq, Category.assoc, ht,
    Iso.inv_hom_id_assoc]
  unfold LegsComm at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h, ← whiskerLeft_comp, ← whiskerLeft_comp, ht']

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]

/-- Tensor products with an identity on the right are restrictions, naturally. -/
theorem tensorRightIso_natural {B : ModuleTwoCategory MC M} {Y Y' : LinearModuleEnd k B}
    {φ φ' : Y ⟶ Y'} (γ : φ ⟶ φ') (X : LinearModuleEnd k B) :
    ((OppEnd.monoidal k B).tensor.map₂ (γ ×ₘ 𝟙 (𝟙 X))).hom ≫ (tensorRightIso φ' X).hom =
      (tensorRightIso φ X).hom ≫ ModuleTwoFunctor.preModification X.1 γ.hom :=
  ModuleTwoFunctor.modification_ext fun x => by
    exact core_dropNatural (Q := M) (Y.1.mapId (X.1.obj x)) (Y.1.map₂_id _)
      (γ.hom.1.as.app (X.1.obj x))

variable {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)
  (F : LinearModuleEnd k A) (x : M)

/-- The exchange of `T` with the comparison of `F` and `G - ▷ x`. -/
def absorbEnds (T : ModuleTwoFunctor (evalModule k A) (evalModule k A)) (n : M) :
    T.χApp (through hG (F.1.obj x)) n ≫ T.map (F.1.χApp (G.obj n) x) ≅
      F.1.χApp (G.obj (T.obj n)) x ≫
        T.χApp ((OppEnd.monoidal k A).tensorObj F (through hG x)) n :=
  conjSquare (exchangeSquare T (throughPass hG F x) n).symm (ρ_ (F.1.χApp (G.obj (T.obj n)) x))
    (T.map₂Iso (ρ_ (F.1.χApp (G.obj n) x)))

/-- The squares of `absorb` invert it. -/
theorem isInverseSquare_absorbEnds (T : LinearModuleEnd k (evalModule k A)) (n : M) :
    IsInverseSquare (backUnit F (G.obj (T.1.obj n)) x)
      (T.1.toPseudofunctor.mapUnitIso (backUnit F (G.obj n) x)) (absorbEnds hG F x T.1 n)
      (whiskerRightIso (exchangeSplit T.1 F (through hG x) n)
        (T.1.map (backApp F (G.obj n) x)) ≪≫ α_ _ _ _ ≪≫ actionSquare (absorb hG T n).hom F x) :=
  core_absorbEnds (Q := M) (T.1.map₂Iso (ρ_ (F.1.χApp (G.obj n) x))) _ _ _
    (isInverseSquare_absorb hG T.1 n F x)

/-- The naturality of `throughPass` is the exchange with the action of a 1-morphism. -/
theorem squareComm_throughPass {n n' : M} (g : n ⟶ n') :
    SquareComm ((throughPass hG F x).hom.trans.naturality g)
      (FarTopology.Fusion.passNat F.1 (G.map g) x) (ρ_ (F.1.χApp (G.obj n) x)).hom
      (ρ_ (F.1.χApp (G.obj n') x)).hom :=
  core_pasteNat_unit (Q := M) (FarTopology.Fusion.passNat F.1 (G.map g) x)

variable {S T : LinearModuleEnd k (evalModule k A)} (t : S ⟶ T) (m : M)

/-- The squares of `t` at the endofunctors `G - ▷ x` commute with the exchange of these with `F`. -/
theorem legsComm_absorbEnds : LegsComm
    (sqVPaste (FarTopology.Fusion.passNat F.1 (G.map (t.hom.trans.app m)) x)
      (absorbEnds hG F x T.1 m))
    (sqVPaste (absorbEnds hG F x S.1 m) (t.hom.trans.naturality (F.1.χApp (G.obj m) x)).symm)
    (actionSquare t.hom (through hG (F.1.obj x)) m).hom
    (actionSquare t.hom ((OppEnd.monoidal k A).tensorObj F (through hG x)) m).hom :=
  LegsComm.congr_ends (B := M) (ρ_ (F.1.χApp (G.obj (S.1.obj m)) x))
    (T.1.map₂Iso (ρ_ (F.1.χApp (G.obj m) x)))
    ((squareComm_throughPass hG F x (t.hom.trans.app m)).sqVPaste (conjSquare_squareComm _ _ _))
    ((conjSquare_squareComm _ _ _).sqVPaste
      (SquareComm.of_legsComm (t.hom.trans.naturality_naturality (ρ_ (F.1.χApp (G.obj m) x)).hom)))
    (LegsComm.of_cube (actionSquare_exchangeSquare t.hom (throughPass hG F x) m))

/-- The squares of `t` at the endofunctors `G - ▷ x` commute with `absorb`. -/
theorem legsComm_absorb : LegsComm
    (sqVPaste (actionSquare (actPassMap (k := k) (A := A) (G.map (t.hom.trans.app m))) F x)
      (actionSquare (absorb hG T m).hom F x))
    (sqVPaste (actionSquare (absorb hG S m).hom F x)
      (actionSquare (preTransformation (actPassFunctor k A (G.obj m)) t.hom) F x))
    (F.1.toPseudofunctor.mapSquare (actionSquare t.hom (through hG x) m)).hom
    (actionSquare t.hom (through hG (F.1.obj x)) m).hom := by
  rw [actionSquare_pre]
  exact core_absorbLegs (Q := M) _ _ _ _ _ _ (actionSquare_split t.hom F (through hG x) m)
    (IsInverseSquare.legs (F.1.isEquivalence_χApp _ x)
      ((isInverseSquare_actPassComparison (G.map (t.hom.trans.app m)) F x).vPaste
        (isInverseSquare_absorbEnds hG F x T m))
      ((isInverseSquare_absorbEnds hG F x S m).vPaste
        (isInverseSquare_naturality t.hom.trans (backUnit F (G.obj m) x)))
      (legsComm_absorbEnds hG F x t m))

/-- The squares of `t` at the endofunctors `G - ▷ x` are natural in `x`. -/
theorem squareComm_actionSquare_through {x' : M} (y : x ⟶ x') :
    SquareComm ((actPassMap (k := k) (A := A) (G.map (t.hom.trans.app m)) ≫
        (absorb hG T m).hom).trans.naturality y)
      (((absorb hG S m).hom ≫
        preTransformation (actPassFunctor k A (G.obj m)) t.hom).trans.naturality y)
      (actionSquare t.hom (through hG x) m).hom (actionSquare t.hom (through hG x') m).hom := by
  have h := ((comparisonNatural_iff (t := t.hom.trans) t.hom.comparison).1
    t.hom.comparison_naturality).2 (throughMap hG y) m
  have e : ((throughMap hG y).hom.trans.naturality (t.hom.trans.app m)).symm =
      (actTrans A (G.map (t.hom.trans.app m))).naturality y :=
    (A.toActionData.actNat_symm _ _).trans (actTrans_naturality A _ y).symm
  rw [e] at h
  exact h

/-- `absorb` is natural in the endofunctor. -/
def absorbPreNat :
    actPassMap (k := k) (A := A) (G.map (t.hom.trans.app m)) ≫ (absorb hG T m).hom ≅
      (absorb hG S m).hom ≫ preTransformation (actPassFunctor k A (G.obj m)) t.hom :=
  ModuleTwoFunctor.isoMk (Pseudofunctor.StrongTrans.isoMk
      (fun x ↦ actionSquare t.hom (through hG x) m)
      fun {x x'} y ↦ squareComm_actionSquare_through hG x t m y) <|
    (isModuleModification_iff _).2 fun F x ↦ by
      have h := ((actionSquare_comp (actPassMap (k := k) (A := A) (G.map (t.hom.trans.app m)))
        (absorb hG T m).hom F x).comp (legsComm_absorb hG F x t m)).comp
        ((actionSquare_comp (absorb hG S m).hom
          (preTransformation (actPassFunctor k A (G.obj m)) t.hom) F x).inv (F.1.mapComp _ _)
            (Iso.refl _))
      refine h.of_eq ?_ ?_
      · exact core_mapSquare_hom (P := M) (Q := M) F.1.toPseudofunctor _
      · exact (Category.comp_id _).trans (Category.id_comp _)

/-- The naturality of `absorb` is compatible with module modifications. -/
theorem absorbPreNat_legs {t t' : S ⟶ T} (γ : t ⟶ t') :
    LegsComm (absorbPreNat hG t m) (absorbPreNat hG t' m)
      (⟨(curryPseudo A.act).map₂ (G.map₂ (γ.hom.1.as.app m)), actPassMap₂_mem k A _⟩ :
        actPassMap (G.map (t.hom.trans.app m)) ⟶ actPassMap (G.map (t'.hom.trans.app m)))
      (preModification (actPassFunctor k A (G.obj m)) γ.hom) :=
  ModuleTwoFunctor.modification_ext fun x ↦
    (isModuleModification_iff γ.hom.1).1 γ.hom.2 (through hG x) m

variable (k) in
/-- `G` at the value of an endofunctor at `m`. -/
abbrev valueFunctor (G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)) (m : M) :
    LinearModuleEnd k (evalModule k A) ⥤ᵖ C :=
  (LinearModuleEnd.evaluation k (evalModule k A) m).comp G.toPseudofunctor

/-- **Absorption is natural in the endofunctor.** -/
def absorbNat : (comm k A).map ((valueFunctor k G m).map t) ≫ absorb hG T m ≅
    absorb hG S m ≫ (OppEnd.monoidal k (evalModule k A)).tensorHom t
      (𝟙 ((comm k A).obj (G.obj m))) :=
  InducedBicategory.isoMk (absorbPreNat hG t m ≪≫
    whiskerLeftIso _ (tensorRightIso t ((comm k A).obj (G.obj m))).symm)

/-- The naturality is compatible with modifications. -/
theorem absorbNat_legs {t t' : S ⟶ T} (γ : t ⟶ t') :
    LegsComm (absorbNat hG t m) (absorbNat hG t' m) ((comm k A).map₂ ((valueFunctor k G m).map₂ γ))
      ((OppEnd.monoidal k (evalModule k A)).tensor.map₂
        (γ ×ₘ 𝟙 (𝟙 ((comm k A).obj (G.obj m))))) :=
  InducedBicategory.hom₂_ext (core_lastLegs (absorbPreNat_legs hG m γ) _ _
    (tensorRightIso_natural γ ((comm k A).obj (G.obj m))))

end FurtherProofs.EmergentFermions

end
