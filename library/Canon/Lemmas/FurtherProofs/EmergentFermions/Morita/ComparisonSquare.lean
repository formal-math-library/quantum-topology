/-
Comparisons of transformations with the endofunctors of a module 2-category.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.CellMonoidalIff
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.EvaluationSquares
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchange

/-!
# Comparisons with the endofunctors as squares

The endofunctors of a module 2-category act on it by evaluation. Let `t : P ⟶ Q` be a transformation
of module 2-functors over this action. A comparison of `t` with the action gives squares
`G (t m) ≫ χ ≅ χ ≫ t (G m)`, and it is natural exactly if these are natural in the object `m` and in
the endofunctor `G`.

* `FurtherProofs.EmergentFermions.comparisonSquare`: the squares.
* `FurtherProofs.EmergentFermions.comparisonNatural_iff`: the criterion.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a a' b b' : Q}

/-- Two cubes stacked along a common face, with the outer squares replaced. -/
theorem core_stack {a a' b b' c c' d d' e e' o o' : Q} {u : a ⟶ b} {v : b ⟶ c}
    {p : a' ⟶ b'} {p' : b' ⟶ c'} {q : d ⟶ e} {q' : e ⟶ o} {r : d' ⟶ e'} {r' : e' ⟶ o'}
    {x : a ⟶ a'} {x₁ : b ⟶ b'} {x₂ : c ⟶ c'} {y : a' ⟶ d'} {y₁ : b' ⟶ e'} {y₂ : c' ⟶ o'}
    {z z' : a ⟶ d} {z₁ : b ⟶ e} {z₂ z₂' : c ⟶ o} {s : d ⟶ d'} {s₁ : e ⟶ e'} {s₂ : o ⟶ o'}
    {σ₁ : u ≫ x₁ ≅ x ≫ p} {σ₂ : p ≫ y₁ ≅ y ≫ r} {σ₃ : u ≫ z₁ ≅ z ≫ q} {σ₄ : q ≫ s₁ ≅ s ≫ r}
    {τ₁ : v ≫ x₂ ≅ x₁ ≫ p'} {τ₂ : p' ≫ y₂ ≅ y₁ ≫ r'} {τ₃ : v ≫ z₂ ≅ z₁ ≫ q'}
    {τ₄ : q' ≫ s₂ ≅ s₁ ≫ r'} {κ : x ≫ y ⟶ z ≫ s} {κ₁ : x₁ ≫ y₁ ⟶ z₁ ≫ s₁}
    {κ₂ : x₂ ≫ y₂ ⟶ z₂ ≫ s₂} (h : SquareComm (pasteNat σ₁ σ₂) (pasteNat σ₃ σ₄) κ κ₁)
    (h' : SquareComm (pasteNat τ₁ τ₂) (pasteNat τ₃ τ₄) κ₁ κ₂) {pp : a' ⟶ c'} {rr : d' ⟶ o'}
    {i : p ≫ p' ⟶ pp} {j : r ≫ r' ≅ rr} {N₁ : (u ≫ v) ≫ x₂ ≅ x ≫ pp} {N₂ : pp ≫ y₂ ≅ y ≫ rr}
    {N₃ : (u ≫ v) ≫ z₂' ≅ z' ≫ q ≫ q'} {N₄ : (q ≫ q') ≫ s₂ ≅ s ≫ rr} {ρ : z ⟶ z'} {ρ' : z₂ ⟶ z₂'}
    (h₁ : LegsComm (sqVPaste σ₁ τ₁) N₁ (𝟙 _) i) (h₂ : LegsComm (sqVPaste σ₂ τ₂) N₂ i j.hom)
    (h₃ : SquareComm (sqVPaste σ₃ τ₃) N₃ ρ ρ') (h₄ : LegsComm (sqVPaste σ₄ τ₄) N₄ (𝟙 _) j.hom) :
    SquareComm (pasteNat N₁ N₂) (pasteNat N₃ N₄) (κ ≫ ρ ▷ s) (κ₂ ≫ ρ' ▷ s₂) := by
  have H := h.sqVPaste h'
  rw [← pasteNat_sqVPaste, ← pasteNat_sqVPaste] at H
  exact (H.of_legsComm_iso (Iso.refl _) j (h₁.pasteNat h₂) ((LegsComm.refl _).pasteNat h₄)).comp
    (h₃.whiskerRight N₄)

/-- Squares with the same ends that commute with isomorphisms of their legs read alike. -/
theorem reads_of_legsComm {x : a ⟶ b} {x' : a' ⟶ b'} {u u₂ : a ⟶ a'} {v v₂ : b ⟶ b'}
    {n : u ≫ x' ≅ x ≫ v} {m : u₂ ≫ x' ≅ x ≫ v₂} {s : u ≅ u₂} {t : v ≅ v₂}
    (h : LegsComm n m s.hom t.hom) :
    Reads n.hom (readComp s (Iso.refl x')) (readComp (Iso.refl x) t) m.hom := by
  simpa [Reads, readComp, LegsComm] using h.symm

/-- A comparison is the inverse of its inverse square. -/
theorem core_inverseHom {c d : Q} {s s₁ : a ⟶ d} {t' : d ⟶ c} {t : a ⟶ b} {φ : b ⟶ c} (r : s₁ ≅ s)
    (κ : t ≫ φ ≅ s₁ ≫ t') :
    κ.hom = (whiskerRightIso r.symm t' ≪≫ κ.symm).inv ≫ r.inv ▷ t' := by
  simp

/-- A comparison reads as its inverse square. -/
theorem core_readsInv {c d : Q} {s : a ⟶ d} {t' : d ⟶ c} {t : a ⟶ b} {φ : b ⟶ c}
    {s₁ : a ⟶ d} (r : s₁ ≅ s) (κ : t ≫ φ ≅ s₁ ≫ t') :
    Reads κ.hom (readComp (Iso.refl _) (Iso.refl _)) (readComp r (Iso.refl _))
      (whiskerRightIso r.symm t' ≪≫ κ.symm).symm.hom := by
  simp [Reads, readComp]

/-- A square padded with identities reads as the square. -/
theorem core_readsPadded {u : a ⟶ a'} {t' : a' ⟶ b'} {t : a ⟶ b} {w : b ⟶ b'}
    (S : u ≫ t' ≅ t ≫ w) {N : (u ≫ 𝟙 a') ≫ t' ≫ 𝟙 b' ≅ (t ≫ 𝟙 b) ≫ w ≫ 𝟙 b'}
    (hN : SquareComm N (sqVPaste S (ρ_ t' ≪≫ (λ_ t').symm).symm) (ρ_ t).hom (ρ_ t').hom) :
    Reads N.hom (readComp (ρ_ u) (ρ_ t')) (readComp (ρ_ t) (ρ_ w)) S.hom := by
  unfold SquareComm at hN
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
  rw [← Category.assoc N.hom, ← hN]
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    Iso.trans_inv, Iso.symm_inv]
  bicategory

/-- The action of a transformation on a square between units reads as a naturality square. -/
theorem core_readsNaturality {R : Type u₁} [Bicategory.{w₁, v₁} R] {F F' : R ⥤ᵖ Q} (θ : F ⟶ F')
    {r s : R} {i : r ⟶ r} {j : s ⟶ s} {φ : r ⟶ s} (p : i ≅ 𝟙 r) (q : j ≅ 𝟙 s)
    (τ : i ≫ φ ≅ φ ≫ j) (hτ : τ.hom ≫ φ ◁ q.hom = p.hom ▷ φ ≫ (λ_ φ).hom ≫ (ρ_ φ).inv)
    {N : (F.map i ≫ θ.app r) ≫ F'.map φ ≫ 𝟙 _ ≅ (F.map φ ≫ 𝟙 _) ≫ F.map j ≫ θ.app s}
    (hN : SquareComm N (sqVPaste (F.mapSquare τ) (θ.naturality φ).symm) (ρ_ _).hom (ρ_ _).hom) :
    Reads N.hom (readComp (dropUnit p (θ.app r)) (ρ_ _)) (readComp (ρ_ _) (dropUnit q (θ.app s)))
      (θ.naturality φ).symm.hom := by
  unfold SquareComm at hN
  have e : (F.mapSquare τ).hom ≫ F.map φ ◁ (F.map₂ q.hom ≫ (F.mapId s).hom) =
      (F.map₂ p.hom ≫ (F.mapId r).hom) ▷ F.map φ ≫ (λ_ _).hom ≫ (ρ_ _).inv := by
    have e₁ : (F.mapComp φ j).hom ≫ F.map φ ◁ (F.map₂ q.hom ≫ (F.mapId s).hom) ≫ (ρ_ _).hom =
        F.map₂ (φ ◁ q.hom ≫ (ρ_ φ).hom) := by simp [Pseudofunctor.map₂_whisker_left]
    have e₂ : (F.mapComp i φ).hom ≫ (F.map₂ p.hom ≫ (F.mapId r).hom) ▷ F.map φ ≫ (λ_ _).hom =
        F.map₂ (p.hom ▷ φ ≫ (λ_ φ).hom) := by simp [Pseudofunctor.map₂_whisker_right]
    have e₃ : τ.hom ≫ φ ◁ q.hom ≫ (ρ_ φ).hom = p.hom ▷ φ ≫ (λ_ φ).hom := by
      rw [← Category.assoc, hτ]; simp
    rw [← cancel_mono (ρ_ (F.map φ)).hom, ← cancel_epi (F.mapComp i φ).hom]
    simp only [Pseudofunctor.mapSquare, Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom,
      Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id] at e₁ e₂ ⊢
    rw [e₁, e₂, ← PrelaxFunctor.map₂_comp, e₃]
  simp only [Reads, readComp, Iso.trans_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    PrelaxFunctor.map₂Iso_hom]
  rw [← Category.assoc N.hom, ← hN]
  simp only [sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ F.map i ◁ (θ.naturality φ).inv ⊗≫
          ((F.mapSquare τ).hom ≫ F.map φ ◁ (F.map₂ q.hom ≫ (F.mapId s).hom)) ▷ θ.app s ⊗≫
            𝟙 (F.map φ ≫ θ.app s) := by bicategory
    _ = 𝟙 _ ⊗≫ (F.map i ◁ (θ.naturality φ).inv ≫
          (F.map₂ p.hom ≫ (F.mapId r).hom) ▷ (F.map φ ≫ θ.app s)) ⊗≫ 𝟙 _ := by
      rw [e]; bicategory
    _ = _ := by rw [whisker_exchange]; bicategory

end Plain

open HigherFusion.LinearModuleEnd (cellApp cellIso)

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  {P Q : ModuleTwoFunctor (evalModule k A) (evalModule k A)}
  {t : P.toPseudofunctor ⟶ Q.toPseudofunctor}
  (κ : ∀ (G : LinearModuleEnd k A) (m : M), P.χApp G m ≫ t.app ((evalModule k A).actObj G m) ≅
    (evalModule k A).actHom (𝟙 G) (t.app m) ≫ Q.χApp G m)

/-- The square of a comparison with an endofunctor at an object. -/
def comparisonSquare (G : LinearModuleEnd k A) (m : M) :
    G.1.map (t.app m) ≫ Q.χApp G m ≅ P.χApp G m ≫ t.app (G.1.obj m) :=
  whiskerRightIso (ρ_ (G.1.map (t.app m))).symm _ ≪≫ (κ G m).symm

/-- A comparison is the inverse of its square. -/
theorem comparison_hom (G : LinearModuleEnd k A) (m : M) : (κ G m).hom =
    (comparisonSquare κ G m).inv ≫ (ρ_ (G.1.map (t.app m))).inv ▷ Q.χApp G m :=
  core_inverseHom (Q := M) (ρ_ (G.1.map (t.app m))) (κ G m)

/-- A comparison reads as the inverse of its square. -/
theorem reads_comparison (G : LinearModuleEnd k A) (m : M) :
    Reads (κ G m).hom (readComp (Iso.refl _) (Iso.refl _))
      (readComp (ρ_ (G.1.map (t.app m))) (Iso.refl _)) (comparisonSquare κ G m).symm.hom :=
  core_readsInv (Q := M) (ρ_ (G.1.map (t.app m))) (κ G m)

/-- The action of an endofunctor on a naturality square. -/
theorem reads_actNat_id (G : LinearModuleEnd k A) {m m' n n' : M} {u : m ⟶ m'} {t' : m' ⟶ n'}
    {t : m ⟶ n} {w : n ⟶ n'} (τ : u ≫ t' ≅ t ≫ w) :
    Reads ((evalModule k A).actNat (idNat (𝟙 G)) τ).hom (readComp (ρ_ _) (ρ_ _))
      (readComp (ρ_ _) (ρ_ _)) (G.1.toPseudofunctor.mapSquare τ).hom :=
  core_readsPadded (Q := M) (G.1.toPseudofunctor.mapSquare τ) (squareComm_actNat k A (𝟙 G) τ)

/-- Naturality in the object. -/
theorem comparison_id_iff (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m') :
    (evalModule k A).actHom (𝟙 G) (P.map x) ◁ (κ G m').hom ≫
        (pasteNat ((evalModule k A).actNat (idNat (𝟙 G)) (t.naturality x)) (Q.χNat (𝟙 G) x)).hom =
      (pasteNat (P.χNat (𝟙 G) x) (t.naturality ((evalModule k A).actHom (𝟙 G) x))).hom ≫
        (κ G m).hom ▷ Q.map ((evalModule k A).actHom (𝟙 G) x) ↔
    SquareComm (pasteNat (exchangeNat P G x) (t.naturality (G.1.map x)))
      (pasteNat (G.1.toPseudofunctor.mapSquare (t.naturality x)) (exchangeNat Q G x))
      (comparisonSquare κ G m).inv (comparisonSquare κ G m').inv := by
  have h₁ := reads_of_legsComm (Q := M) (s := ρ_ (G.1.map (P.map x)))
    (t := P.map₂Iso (ρ_ (G.1.map x))) (overCell_exchangeNat P G x)
  have h₂ := reads_of_legsComm (Q := M) (s := P.map₂Iso (ρ_ (G.1.map x)))
    (t := Q.map₂Iso (ρ_ (G.1.map x))) (t.naturality_naturality (ρ_ (G.1.map x)).hom)
  have h₄ := reads_of_legsComm (Q := M) (s := ρ_ (G.1.map (Q.map x)))
    (t := Q.map₂Iso (ρ_ (G.1.map x))) (overCell_exchangeNat Q G x)
  have h₃ := reads_actNat_id G (t.naturality x)
  have l := (Reads.whiskerLeft (ep := ρ_ (G.1.map (P.map x))) (reads_comparison κ G m')).comp
    (Reads.pasteNat h₃ h₄)
  have r := (Reads.pasteNat h₁ h₂).comp (Reads.whiskerRight (ep := Q.map₂Iso (ρ_ (G.1.map x)))
    (reads_comparison κ G m))
  exact reads_eq_iff l r

/-- Naturality in the endofunctor. -/
theorem comparison_unit_iff {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (m : M) :
    (evalModule k A).actHom θ (P.map (𝟙 m)) ◁ (κ G' m).hom ≫
        (pasteNat ((evalModule k A).actNat (idNat θ) (t.naturality (𝟙 m))) (Q.χNat θ (𝟙 m))).hom =
      (pasteNat (P.χNat θ (𝟙 m)) (t.naturality ((evalModule k A).actHom θ (𝟙 m)))).hom ≫
        (κ G m).hom ▷ Q.map ((evalModule k A).actHom θ (𝟙 m)) ↔
    SquareComm (pasteNat (exchangeSquare P θ m) (t.naturality (θ.hom.trans.app m)))
      (pasteNat (θ.hom.trans.naturality (t.app m)).symm (exchangeSquare Q θ m))
      (comparisonSquare κ G m).inv (comparisonSquare κ G' m).inv := by
  let d := dropUnit (F := G.1.toPseudofunctor) (Iso.refl (𝟙 m)) (θ.hom.trans.app m)
  have h₁ := reads_of_legsComm (Q := M) (s := dropUnit (F := G.1.toPseudofunctor) (P.mapId m)
    (θ.hom.trans.app (P.obj m))) (t := P.map₂Iso d) (overCell_exchangeSquare P θ m)
  have h₂ := reads_of_legsComm (Q := M) (s := P.map₂Iso d) (t := Q.map₂Iso d)
    (t.naturality_naturality d.hom)
  have h₄ := reads_of_legsComm (Q := M) (s := dropUnit (F := G.1.toPseudofunctor) (Q.mapId m)
    (θ.hom.trans.app (Q.obj m))) (t := Q.map₂Iso d) (overCell_exchangeSquare Q θ m)
  have h₃ := core_readsNaturality (Q := M) (R := M) θ.hom.trans (P.mapId m) (Q.mapId m)
    (t.naturality (𝟙 m)) (t.naturality_id m) (squareComm_actNat k A θ (t.naturality (𝟙 m)))
  have l := (Reads.whiskerLeft (ep := dropUnit (F := G.1.toPseudofunctor) (P.mapId m)
    (θ.hom.trans.app (P.obj m))) (reads_comparison κ G' m)).comp (Reads.pasteNat h₃ h₄)
  have r := (Reads.pasteNat h₁ h₂).comp (Reads.whiskerRight (ep := Q.map₂Iso d)
    (reads_comparison κ G m))
  exact reads_eq_iff l r

/-- The naturality of the comparison of a module 2-functor in both variables is a pasting. -/
theorem legsComm_χNat (Y : ModuleTwoFunctor (evalModule k A) (evalModule k A))
    {G G' : LinearModuleEnd k A} (θ : G ⟶ G') {m m' : M} (x : m ⟶ m') :
    LegsComm (sqVPaste (exchangeNat Y G x) (exchangeSquare Y θ m')) (Y.χNat θ x) (𝟙 _)
      (Y.mapComp (G.1.map x) (θ.hom.trans.app m')).inv := by
  rw [χNat_eq_compOver]
  exact Pseudofunctor.OverCell.compOver_legsComm (F := Y.toPseudofunctor) _ _

/-- **A comparison is natural if and only if its squares are natural in the object and in the
endofunctor.** -/
theorem comparisonNatural_iff : ComparisonNatural (F := P) (G := Q) (t := t) κ ↔
    (∀ (G : LinearModuleEnd k A) {m m' : M} (x : m ⟶ m'),
      SquareComm (pasteNat (G.1.toPseudofunctor.mapSquare (t.naturality x)) (exchangeNat Q G x))
        (pasteNat (exchangeNat P G x) (t.naturality (G.1.map x)))
        (comparisonSquare κ G m).hom (comparisonSquare κ G m').hom) ∧
    ∀ {G G' : LinearModuleEnd k A} (θ : G ⟶ G') (m : M),
      SquareComm (pasteNat (θ.hom.trans.naturality (t.app m)).symm (exchangeSquare Q θ m))
        (pasteNat (exchangeSquare P θ m) (t.naturality (θ.hom.trans.app m)))
        (comparisonSquare κ G m).hom (comparisonSquare κ G' m).hom := by
  refine ⟨fun h ↦ ⟨fun G m m' x ↦ ?_, fun θ m ↦ ?_⟩, fun h G G' m m' θ x ↦ ?_⟩
  · exact SquareComm.inv (comparisonSquare κ G m).symm (comparisonSquare κ G m').symm
      ((comparison_id_iff κ G x).1 (h (𝟙 G) x))
  · exact SquareComm.inv (comparisonSquare κ _ m).symm (comparisonSquare κ _ m).symm
      ((comparison_unit_iff κ θ m).1 (h θ (𝟙 m)))
  · rw [comparison_hom, comparison_hom]
    exact core_stack (Q := M) (SquareComm.inv _ _ (h.1 G x)) (SquareComm.inv _ _ (h.2 θ m'))
      (legsComm_χNat P θ x) (t.naturality_sqVPaste (G.1.map x) (θ.hom.trans.app m'))
      (j := (Q.mapComp (G.1.map x) (θ.hom.trans.app m')).symm)
      (SquareComm.inv _ _ (squareComm_actNat k A θ (t.naturality x))) (legsComm_χNat Q θ x)

end FurtherProofs.EmergentFermions

end
