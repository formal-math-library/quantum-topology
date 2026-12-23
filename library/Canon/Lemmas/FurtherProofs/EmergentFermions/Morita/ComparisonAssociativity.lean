/-
Comparisons with composites of endofunctors of a module 2-category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ComparisonSquare
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeSplit

/-!
# Associative comparisons with the endofunctors

Let `t : P ⟶ Q` be a transformation of module 2-functors over the evaluation action of the
endofunctors of a module 2-category. A comparison of `t` with the action is associative exactly if
its square at a composite of two endofunctors is pasted from the squares at the factors.

* `FurtherProofs.EmergentFermions.comparisonAssoc_iff`: the criterion.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- A cell padded with identities reads as the cell without them. -/
theorem core_readsPadding {a b e : Q} {t : a ⟶ b} {tH : a ⟶ e} {tG : e ⟶ b} {i : b ⟶ b}
    (m : i ≅ 𝟙 b) (ω : t ≫ i ≅ 𝟙 a ≫ (tH ≫ 𝟙 e) ≫ tG) :
    Reads ω.hom (whiskerLeftIso t m ≪≫ ρ_ t)
      (whiskerRightIso (eqToIso rfl) _ ≪≫ λ_ _ ≪≫ whiskerRightIso (eqToIso rfl ≪≫ ρ_ tH) tG)
      (((whiskerLeftIso t m ≪≫ ρ_ t).symm ≪≫ ω ≪≫ λ_ _) ≪≫ whiskerRightIso (ρ_ tH) tG).hom := by
  simp [Reads]

/-- The cell of a 1-morphism reads as its inverse square. -/
theorem core_readsComparison {a b c d : Q} {s : a ⟶ d} {t' : d ⟶ c} {t : a ⟶ b} {φ : b ⟶ c}
    (σ : s ≫ t' ≅ t ≫ φ) :
    Reads (σ.inv ≫ (ρ_ s).inv ▷ t') (Iso.refl _) (whiskerRightIso (eqToIso rfl ≪≫ ρ_ s) t')
      σ.inv := by
  simp [Reads]

/-- The action on the cell of a 1-morphism reads as the image of its inverse square. -/
theorem core_readsAct {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a b c d : P}
    {s w : a ⟶ d} {t' : d ⟶ c} {t : a ⟶ b} {φ : b ⟶ c} (σ : s ≫ t' ≅ t ≫ φ) (r : s ⟶ w)
    (τ : t ≫ φ ≅ w ≫ t') (hτ : τ.hom = σ.inv ≫ r ▷ t')
    {N : (F.map t ≫ 𝟙 _) ≫ F.map φ ≫ 𝟙 _ ≅ (F.map w ≫ 𝟙 _) ≫ F.map t' ≫ 𝟙 _}
    (hN : SquareComm N (sqVPaste (F.mapSquare τ) (ρ_ (F.map φ) ≪≫ (λ_ _).symm).symm)
      (ρ_ _).hom (ρ_ _).hom) :
    Reads N.hom (readComp (eqToIso rfl ≪≫ ρ_ (F.map t)) (eqToIso rfl ≪≫ ρ_ (F.map φ)))
      (readComp (eqToIso rfl ≪≫ ρ_ (F.map w)) (eqToIso rfl ≪≫ ρ_ (F.map t')))
      ((F.mapSquare σ).inv ≫ F.map₂ r ▷ F.map t') := by
  unfold SquareComm at hN
  have e : (F.mapSquare τ).hom = (F.mapSquare σ).inv ≫ F.map₂ r ▷ F.map t' := by
    simp [Pseudofunctor.mapSquare, hτ, F.map₂_whisker_right]
  simp only [Reads, readComp, eqToIso_refl, Iso.refl_trans, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom]
  rw [← Category.assoc N.hom, ← hN]
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, e,
    Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The rebracketing of the action at identities reads as a unitor. -/
theorem core_readsRebracket {P : Type u₁} [Bicategory.{w₁, v₁} P] (F : P ⥤ᵖ Q) {a b : P}
    (h : a ⟶ b) {i : h ⟶ h} (hi : i = 𝟙 h) (j : F.map (𝟙 b) ≫ 𝟙 (F.obj b) ≅ 𝟙 (F.obj b))
    (hj : j.hom = (ρ_ _).hom ≫ (F.mapId b).hom) :
    Reads ((F.map₂ i ▷ 𝟙 _ ≫ F.map h ◁ j.inv) ▷ 𝟙 _ ≫ mergeHom F h (𝟙 b) (𝟙 (F.obj b)))
      (readComp (eqToIso rfl ≪≫ ρ_ (F.map h)) (eqToIso rfl) ≪≫ ρ_ (F.map h))
      (readComp (eqToIso rfl) (eqToIso rfl ≪≫ ρ_ (F.map (h ≫ 𝟙 b))) ≪≫ λ_ _)
      (F.map₂ (ρ_ h).inv) := by
  obtain rfl : j = ρ_ _ ≪≫ F.mapId b := Iso.ext hj
  simp only [Reads, readComp, eqToIso_refl, Iso.refl_trans, Iso.trans_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, mergeHom, Iso.trans_inv, hi, F.map₂_id,
    Pseudofunctor.mapComp_id_right_inv]
  calc
    _ = 𝟙 _ ⊗≫ F.map h ◁ ((F.mapId b).inv ≫ (F.mapId b).hom) ⊗≫ F.map₂ (ρ_ h).inv := by bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The associativity of a comparison, from the equation of the squares read from it. -/
theorem core_comparisonAssoc_iff {a b c d e e' : Q} {t : a ⟶ b} {φ : b ⟶ c} {t' : d ⟶ c}
    {s w : a ⟶ d} {tH : a ⟶ e} {tG : e ⟶ b} {t'H : d ⟶ e'} {t'G : e' ⟶ c} {ψ : e ⟶ e'}
    (σ : s ≫ t' ≅ t ≫ φ) (σG : ψ ≫ t'G ≅ tG ≫ φ) (σH : s ≫ t'H ≅ tH ≫ ψ) (x : t ≅ tH ≫ tG)
    (y : t' ≅ t'H ≫ t'G)
    {iX : b ⟶ b} {iY : c ⟶ c} (mX : iX ≅ 𝟙 b) (mY : iY ≅ 𝟙 c) (n : iX ≫ φ ≅ φ ≫ iY)
    (hn : n.hom ≫ φ ◁ mY.hom = mX.hom ▷ φ ≫ (λ_ φ).hom ≫ (ρ_ φ).inv) (r : s ≅ w) {p : a ⟶ a}
    {p' : d ⟶ d} {uH : a ⟶ e} {u'H : d ⟶ e'} {S S₂ W : a ⟶ d} {Ψ : e ⟶ e'} (hp : p = 𝟙 a)
    (hp' : p' = 𝟙 d) (huH : uH = tH ≫ 𝟙 e) (hu'H : u'H = t'H ≫ 𝟙 e') (hS : S = s ≫ 𝟙 d)
    (hW : W = w ≫ 𝟙 d) (hΨ : Ψ = ψ ≫ 𝟙 e') {ω : t ≫ iX ≅ p ≫ uH ≫ tG}
    {ω' : t' ≫ iY ≅ p' ≫ u'H ≫ t'G} {κ : t ≫ φ ≅ S ≫ t'} {κG : tG ≫ φ ≅ Ψ ≫ t'G}
    {N : uH ≫ Ψ ⟶ W ≫ u'H} {E : S ⟶ S₂} {A : S₂ ≫ p' ⟶ p ≫ W}
    (hω : Reads ω.hom (whiskerLeftIso t mX ≪≫ ρ_ t) (whiskerRightIso (eqToIso hp) _ ≪≫ λ_ _ ≪≫
      whiskerRightIso (eqToIso huH ≪≫ ρ_ tH) tG) x.hom)
    (hω' : Reads ω'.hom (whiskerLeftIso t' mY ≪≫ ρ_ t') (whiskerRightIso (eqToIso hp') _ ≪≫ λ_ _ ≪≫
      whiskerRightIso (eqToIso hu'H ≪≫ ρ_ t'H) t'G) y.hom)
    (hκ : Reads κ.hom (Iso.refl _) (whiskerRightIso (eqToIso hS ≪≫ ρ_ s) t') σ.inv)
    (hκG : Reads κG.hom (Iso.refl _) (whiskerRightIso (eqToIso hΨ ≪≫ ρ_ ψ) t'G) σG.inv)
    (hN : Reads N (readComp (eqToIso huH ≪≫ ρ_ tH) (eqToIso hΨ ≪≫ ρ_ ψ))
      (readComp (eqToIso hW ≪≫ ρ_ w) (eqToIso hu'H ≪≫ ρ_ t'H)) (σH.inv ≫ r.hom ▷ t'H))
    (hA : Reads (E ▷ p' ≫ A) (readComp (eqToIso hS ≪≫ ρ_ s) (eqToIso hp') ≪≫ ρ_ s)
      (readComp (eqToIso hp) (eqToIso hW ≪≫ ρ_ w) ≪≫ λ_ w) r.hom) :
    t ◁ n.inv ⊗≫ ω.hom ▷ φ ⊗≫ (p ≫ uH) ◁ κG.hom ⊗≫ p ◁ N ▷ t'G =
        𝟙 _ ⊗≫ κ.hom ▷ iY ⊗≫ S ◁ ω'.hom ⊗≫ (E ▷ p' ≫ A) ▷ (u'H ≫ t'G) ⊗≫ 𝟙 _ ↔
      s ◁ y.hom ≫ (pasteNat σH σG).hom = σ.hom ≫ x.hom ▷ φ := by
  subst hp hp' huH hu'H hS hW hΨ
  simp only [Reads, readComp, eqToIso_refl, Iso.refl_trans, Iso.refl_hom, Iso.trans_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, Bicategory.id_whiskerRight,
    Bicategory.whiskerLeft_id, Category.id_comp, Category.comp_id] at hω hω' hκ hκG hN hA
  have eω : ω.hom = 𝟙 _ ⊗≫ t ◁ mX.hom ⊗≫ x.hom ⊗≫ 𝟙 _ := by
    calc
      _ = (ω.hom ≫ (λ_ ((tH ≫ 𝟙 e) ≫ tG)).hom ≫ (ρ_ tH).hom ▷ tG) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hω]; bicategory
  have eω' : ω'.hom = 𝟙 _ ⊗≫ t' ◁ mY.hom ⊗≫ y.hom ⊗≫ 𝟙 _ := by
    calc
      _ = (ω'.hom ≫ (λ_ ((t'H ≫ 𝟙 e') ≫ t'G)).hom ≫ (ρ_ t'H).hom ▷ t'G) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hω']; bicategory
  have eκ : κ.hom = σ.inv ⊗≫ 𝟙 _ := by
    calc
      _ = (κ.hom ≫ (ρ_ s).hom ▷ t') ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hκ]
  have eκG : κG.hom = σG.inv ⊗≫ 𝟙 _ := by
    calc
      _ = (κG.hom ≫ (ρ_ ψ).hom ▷ t'G) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hκG]
  have eN : N = 𝟙 _ ⊗≫ σH.inv ⊗≫ r.hom ▷ t'H ⊗≫ 𝟙 _ := by
    calc
      _ = (N ≫ (ρ_ w).hom ▷ (t'H ≫ 𝟙 e') ≫ w ◁ (ρ_ t'H).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hN]; bicategory
  have eA : E ▷ 𝟙 d ≫ A = 𝟙 _ ⊗≫ r.hom ⊗≫ 𝟙 _ := by
    calc
      _ = ((E ▷ 𝟙 d ≫ A) ≫ 𝟙 a ◁ (ρ_ w).hom ≫ (λ_ w).hom) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [hA]; bicategory
  have en : n.inv ≫ mX.hom ▷ φ = φ ◁ mY.hom ⊗≫ 𝟙 _ := by
    rw [Iso.inv_comp_eq]
    calc
      _ = (mX.hom ▷ φ ≫ (λ_ φ).hom ≫ (ρ_ φ).inv) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← hn]; bicategory
  have eh : (pasteNat σH σG).inv =
      𝟙 _ ⊗≫ tH ◁ σG.inv ⊗≫ σH.inv ▷ t'G ⊗≫ 𝟙 (s ≫ t'H ≫ t'G) := by
    simp only [pasteNat, Iso.trans_inv, whiskerRightIso_inv, whiskerLeftIso_inv, Iso.symm_inv]
    bicategory
  let U := whiskerLeftIso t (n.symm ≪≫ whiskerRightIso mX φ ≪≫ λ_ φ)
  let V := whiskerRightIso r (t'H ≫ t'G) ≪≫
    bicategoricalIso (w ≫ t'H ≫ t'G) (𝟙 a ≫ ((w ≫ 𝟙 d) ≫ t'H ≫ 𝟙 e') ≫ t'G)
  refine (Eq.congr (?_ : _ = U.hom ≫ (x.hom ▷ φ ≫ (pasteNat σH σG).inv) ≫ V.hom)
    (?_ : _ = U.hom ≫ (σ.inv ≫ s ◁ y.hom) ≫ V.hom)).trans ?_
  · simp only [U, V, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [eω, eκG, eN, eh]
    calc
      _ = 𝟙 _ ⊗≫ t ◁ (n.inv ≫ mX.hom ▷ φ) ⊗≫ x.hom ▷ φ ⊗≫ tH ◁ σG.inv ⊗≫ σH.inv ▷ t'G ⊗≫
            r.hom ▷ (t'H ≫ t'G) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by bicategory
  · simp only [U, V, Iso.trans_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.symm_hom]
    rw [eω', eκ, eA]
    calc
      _ = 𝟙 _ ⊗≫ (σ.inv ▷ iY ≫ (s ≫ t') ◁ mY.hom) ⊗≫ s ◁ y.hom ⊗≫ r.hom ▷ (t'H ≫ t'G) ⊗≫ 𝟙 _ := by
        bicategory
      _ = 𝟙 _ ⊗≫ t ◁ (φ ◁ mY.hom ⊗≫ 𝟙 (𝟙 b ≫ φ)) ⊗≫ σ.inv ⊗≫ s ◁ y.hom ⊗≫
            r.hom ▷ (t'H ≫ t'G) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
      _ = _ := by rw [← en]; bicategory
  · rw [cancel_epi, cancel_mono, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, eq_comm]

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {P Q : ModuleTwoFunctor (evalModule k A) (evalModule k A)}
  {t : P.toPseudofunctor ⟶ Q.toPseudofunctor}
  (κ : ∀ (G : LinearModuleEnd k A) (m : M), P.χApp G m ≫ t.app ((evalModule k A).actObj G m) ≅
    (evalModule k A).actHom (𝟙 G) (t.app m) ≫ Q.χApp G m)

/-- **A comparison is associative if and only if its squares at composites are pasted from those at
the factors.** -/
theorem comparisonAssoc_iff : ComparisonAssoc (F := P) (G := Q) (t := t) κ ↔
    ∀ (G H : LinearModuleEnd k A) (m : M),
      SquareComm (comparisonSquare κ ((OppEnd.monoidal k A).tensorObj G H) m)
        (pasteNat (G.1.toPseudofunctor.mapSquare (comparisonSquare κ H m))
          (comparisonSquare κ G (H.1.obj m)))
        (exchangeSplit P G H m).hom (exchangeSplit Q G H m).hom := by
  refine forall_congr' fun G ↦ forall_congr' fun H ↦ forall_congr' fun m ↦ ?_
  refine core_comparisonAssoc_iff (Q := M) _ _ _ _ _ (P.mapId _)
    (Q.mapId _) _ (t.naturality_id _)
    (G.1.map₂Iso (ρ_ (H.1.map (t.app m))).symm) rfl rfl rfl rfl rfl rfl rfl
    (core_readsPadding (Q := M) _ _) (core_readsPadding (Q := M) _ _) ?_ ?_ ?_ ?_
  · rw [comparison_hom]
    exact core_readsComparison (Q := M) _
  · rw [comparison_hom]
    exact core_readsComparison (Q := M) _
  · rw [← idNat_id_eq_refl]
    exact core_readsAct (P := M) (Q := M) _ _ _ _ (comparison_hom κ H m)
      (squareComm_actNat k A (𝟙 G) (κ H m))
  · exact core_readsRebracket (P := M) (Q := M) G.1.toPseudofunctor _ (H.1.map₂_id _)
      (cellIso k A ((OppEnd.monoidal k A).tensorIdIso G H) (Q.obj m))
      (cellApp_tensorIdIso k A (Q.obj m))

end FurtherProofs.EmergentFermions

end
