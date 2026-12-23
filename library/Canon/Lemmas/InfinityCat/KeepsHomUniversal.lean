import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ExchangeAcrossEquivalences
import Canon.Lemmas.InfinityCat.PrLDuality.HomUniversal
import Canon.Lemmas.InfinityCat.ProductHoEquivalence

/-!
# Squares that keep universal arrows

In a square of functors `b : C ⟶ D`, `b' : C' ⟶ D'` with `a : C ⟶ C'`, `a' : D ⟶ D'` an arrow
`b c ⟶ d` is carried to an arrow `b' (a c) ⟶ a' d`.  If arrows universal for the homotopy
categories are carried to universal ones, the right adjoints of `b` and `b'` commute with `a` and
`a'`: this is base change, read on single arrows.  It is closed under pasting and is tested on the
factors of products.

## Main definitions and results

* `InfinityCat.KeepsHomUniversal b b' a a'`.
* `InfinityCat.KeepsHomUniversal.paste`, `InfinityCat.KeepsHomUniversal.stack`: pasting.
* `InfinityCat.KeepsHomUniversal.of_equivalence_squares`: transport along equivalences.
* `InfinityCat.isHomUniversal_iff_pi`: universal arrows of products.
* `InfinityCat.Adjunction.keepsHomUniversal_of_isExchangeEquivalence`: squares with base change.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace InfinityCat

variable {C D E C' D' E' C'' D'' : SSet.{u}}

/-- The square carries universal arrows for `b` to universal arrows for `b'`. -/
def KeepsHomUniversal (b : C ⟶ D) (b' : C' ⟶ D') (a : C ⟶ C') (a' : D ⟶ D') : Prop :=
  ∀ ⦃c : C _⦋0⦌⦄ ⦃d : D _⦋0⦌⦄ (α : Edge (b.app _ c) d), IsHomUniversal b α →
    ∀ β : Edge (b'.app _ (a.app _ c)) (a'.app _ d), β.edge = a'.app _ α.edge →
      IsHomUniversal b' β

/-- Universality in the homotopy categories is universality of the opposite functor. -/
theorem isHomUniversal_iff_op (f : C ⟶ D) {c : C _⦋0⦌} {d : D _⦋0⦌} (α : Edge (f.app _ c) d) :
    IsHomUniversal f α ↔ (mapHomotopyCategory ((truncation 2).map f)).op.IsUniversalArrowTo
      (M := op (HomotopyCategory.mk d)) (N := op (HomotopyCategory.mk c))
      (HomotopyCategory.homMk α.toTruncated).op := by
  refine ⟨fun h W => ?_, fun h x => ?_⟩
  · obtain ⟨x, hx⟩ := HomotopyCategory.mk_surjective W.unop
    obtain rfl : W = op (HomotopyCategory.mk x) := congrArg op hx.symm
    exact Quiver.Hom.opEquiv.bijective.comp ((h x).comp Quiver.Hom.opEquiv.symm.bijective)
  · exact Quiver.Hom.opEquiv.symm.bijective.comp
      ((h (op (HomotopyCategory.mk x))).comp Quiver.Hom.opEquiv.bijective)

/-- After a universal arrow an arrow is universal exactly when the composite is. -/
theorem isHomUniversal_comp_iff [Quasicategory C] [Quasicategory E] {f : C ⟶ D} {g : D ⟶ E}
    {c : C _⦋0⦌} {d : D _⦋0⦌} {e : E _⦋0⦌} (h : Edge (f.app _ c) d) (β : Edge (g.app _ d) e)
    (hβ : IsHomUniversal g β) (α : Edge ((f ≫ g).app _ c) e)
    (s : Edge.CompStruct (h.map g) β (α.ofEq rfl rfl)) :
    IsHomUniversal (f ≫ g) α ↔ IsHomUniversal f h := by
  refine forall_congr' fun x => ?_
  have hs := (TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩
  let hh : (mapHomotopyCategory ((truncation 2).map f)).obj (HomotopyCategory.mk c) ⟶
      HomotopyCategory.mk d := HomotopyCategory.homMk h.toTruncated
  let bb : (mapHomotopyCategory ((truncation 2).map g)).obj (HomotopyCategory.mk d) ⟶
      HomotopyCategory.mk e := HomotopyCategory.homMk β.toTruncated
  have key : (fun φ : HomotopyCategory.mk (V := (truncation 2).obj C) x ⟶ HomotopyCategory.mk c =>
      (mapHomotopyCategory ((truncation 2).map (f ≫ g))).map φ ≫
        HomotopyCategory.homMk α.toTruncated) =
      (fun ψ => (mapHomotopyCategory ((truncation 2).map g)).map ψ ≫ bb) ∘ fun φ =>
          (mapHomotopyCategory ((truncation 2).map f)).map φ ≫ hh := funext fun φ => by
    obtain ⟨p, rfl⟩ := TwoCells.exists_homMk_eq φ
    refine (congrArg (_ ≫ ·) hs.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ bb) ((mapHomotopyCategory ((truncation 2).map g)).map_comp
      ((mapHomotopyCategory ((truncation 2).map f)).map (HomotopyCategory.homMk p.toTruncated))
      hh).symm
  exact key ▸ Function.Bijective.of_comp_iff' (hβ _) _

namespace KeepsHomUniversal

/-- Squares paste horizontally. -/
theorem paste {b : C ⟶ D} {b' : C' ⟶ D'} {b'' : C'' ⟶ D''} {a : C ⟶ C'} {a' : D ⟶ D'}
    {a₁ : C' ⟶ C''} {a₁' : D' ⟶ D''} (w : b ≫ a' = a ≫ b')
    (h : KeepsHomUniversal b b' a a') (h₁ : KeepsHomUniversal b' b'' a₁ a₁') :
    KeepsHomUniversal b b'' (a ≫ a₁) (a' ≫ a₁') := fun c d α hα β hβ =>
  h₁ ((α.map a').ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) c) rfl)
    (h α hα _ rfl) β hβ

/-- Squares stack vertically when the second functor has universal arrows. -/
theorem stack [Quasicategory C] [Quasicategory C'] [Quasicategory D] [Quasicategory E] [Quasicategory E'] {b : C ⟶ D} {g : D ⟶ E}
    {b' : C' ⟶ D'} {g' : D' ⟶ E'} {a : C ⟶ C'} {a' : D ⟶ D'} {a'' : E ⟶ E'}
    (w : b ≫ a' = a ≫ b') (w' : g ≫ a'' = a' ≫ g')
    (hex : ∀ e : E _⦋0⦌, ∃ (d : D _⦋0⦌) (β : Edge (g.app _ d) e), IsHomUniversal g β)
    (h : KeepsHomUniversal b b' a a') (h' : KeepsHomUniversal g g' a' a'') :
    KeepsHomUniversal (b ≫ g) (b' ≫ g') a a'' := by
  intro c e α hα β hβ
  obtain ⟨d, σ, hσ⟩ := hex e
  obtain ⟨m, hm⟩ := (hσ (b.app _ c)).2 (HomotopyCategory.homMk (α.ofEq rfl rfl).toTruncated)
  obtain ⟨η, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (η.map g) σ (α.ofEq rfl rfl)).2 hm
  have hw : a'.app _ (b.app _ c) = b'.app _ (a.app _ c) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) c
  let η' : Edge (b'.app _ (a.app _ c)) (a'.app _ d) := (η.map a').ofEq hw rfl
  let σ' : Edge (g'.app _ (a'.app _ d)) (a''.app _ e) :=
    (σ.map a'').ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app w' (op ⦋0⦌)) d) rfl
  refine (isHomUniversal_comp_iff η' σ' (h' σ hσ σ' rfl) β ((s.map a'').ofEq ?_ rfl hβ.symm)).2
    (h η ((isHomUniversal_comp_iff η σ hσ α s).1 hα) η' rfl)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app w' (op ⦋1⦌)) η.edge

end KeepsHomUniversal

/-- Universality is kept and reflected along equivalences of homotopy categories. -/
theorem isHomUniversal_iff_of_equivalences [Quasicategory D'] {b : C ⟶ D} {b' : C' ⟶ D'}
    {a : C ⟶ C'} {a' : D ⟶ D'} (w : b ≫ a' = a ≫ b')
    [(mapHomotopyCategory ((truncation 2).map a)).IsEquivalence]
    [(mapHomotopyCategory ((truncation 2).map a')).IsEquivalence]
    {c : C _⦋0⦌} {d : D _⦋0⦌} (α : Edge (b.app _ c) d)
    (β : Edge (b'.app _ (a.app _ c)) (a'.app _ d)) (hβ : β.edge = a'.app _ α.edge) :
    IsHomUniversal b' β ↔ IsHomUniversal b α := by
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) c
  have e : (mapHomotopyCategory ((truncation 2).map b)).op ⋙
      (mapHomotopyCategory ((truncation 2).map a')).op =
        (mapHomotopyCategory ((truncation 2).map a)).op ⋙
          (mapHomotopyCategory ((truncation 2).map b')).op :=
    congrArg Functor.op ((Operators.mapHomotopyCategory_congr_comp rfl).trans
      ((congrArg (fun x => mapHomotopyCategory ((truncation 2).map x)) w).trans
        (Operators.mapHomotopyCategory_congr_comp rfl).symm))
  refine (isHomUniversal_iff_op b' β).trans (Iff.trans (Iff.of_eq (congrArg _ ?_))
    ((Functor.IsUniversalArrowTo.map_equivalence_congr_iff e _).trans
      (isHomUniversal_iff_op b α).symm))
  refine Quiver.Hom.unop_inj (Eq.trans ?_ unop_comp.symm)
  refine ((congrArg (· ≫ _) (eqToHom_unop _)).trans (Eq.trans
    (eqToHom_comp_homMk (α.map a') hc (congrArg HomotopyCategory.mk hc.symm)) ?_)).symm
  exact congrArg (fun x : Edge (b'.app _ (a.app _ c)) (a'.app _ d) =>
    HomotopyCategory.homMk x.toTruncated) (Edge.ext hβ.symm)

/-- Along an equivalence of homotopy categories the universal arrows are the isomorphisms. -/
theorem isHomUniversal_iff_isIso [Quasicategory C] [Quasicategory D] {f : C ⟶ D}
    [(mapHomotopyCategory ((truncation 2).map f)).IsEquivalence] {c : C _⦋0⦌} {d : D _⦋0⦌}
    (α : Edge (f.app _ c) d) :
    IsHomUniversal f α ↔ IsIso (HomotopyCategory.homMk α.toTruncated) := by
  let Φ := mapHomotopyCategory ((truncation 2).map f)
  have huniv : ∀ {c : C _⦋0⦌} (α : Edge (f.app _ c) d),
      IsIso (HomotopyCategory.homMk α.toTruncated) → IsHomUniversal f α := fun {c} α hi x =>
    (asIso (HomotopyCategory.homMk α.toTruncated)).homToEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful Φ).map_bijective _ _)
  refine ⟨fun h => ?_, huniv α⟩
  obtain ⟨c₀, hc₀⟩ := HomotopyCategory.mk_surjective (Φ.objPreimage (HomotopyCategory.mk d))
  let i := eqToIso (congrArg Φ.obj hc₀) ≪≫ Φ.objObjPreimageIso (HomotopyCategory.mk d)
  obtain ⟨β, hβ⟩ := TwoCells.exists_homMk_eq i.hom
  have hb : IsIso (HomotopyCategory.homMk β.toTruncated) := hβ ▸ i.isIso_hom
  obtain ⟨m, hm⟩ := (huniv β hb c).2 (HomotopyCategory.homMk α.toTruncated)
  have := h.isIso (huniv β hb) m hm
  have hm' : Φ.map m ≫ HomotopyCategory.homMk β.toTruncated =
      HomotopyCategory.homMk α.toTruncated := hm
  exact hm' ▸ @IsIso.comp_isIso _ _ _ _ _ (Φ.map m) _ (Functor.map_isIso Φ m) hb

/-- A square whose two functors are equivalences of homotopy categories keeps universal arrows. -/
theorem KeepsHomUniversal.of_equivalences [Quasicategory C] [Quasicategory D] [Quasicategory C']
    [Quasicategory D'] {b : C ⟶ D} {b' : C' ⟶ D'} {a : C ⟶ C'} {a' : D ⟶ D'}
    [(mapHomotopyCategory ((truncation 2).map b)).IsEquivalence]
    [(mapHomotopyCategory ((truncation 2).map b')).IsEquivalence] :
    KeepsHomUniversal b b' a a' := fun _ _ α hα β hβ =>
  (isHomUniversal_iff_isIso β).2 ((isInvertibleEdge_iff_isIso_class β).1
    (isInvertibleEdge_of_edge_eq (f := α.map a') hβ.symm
      (((isInvertibleEdge_iff_isIso_class α).2 ((isHomUniversal_iff_isIso α).1 hα)).map a')))

/-- A square that corresponds along equivalences to one that keeps universal arrows keeps
them. -/
theorem KeepsHomUniversal.of_equivalence_squares {C₁ D₁ C₁' D₁' : SSet.{u}} [Quasicategory D₁]
    [Quasicategory D₁'] {b : C ⟶ D} {b' : C' ⟶ D'} {a : C ⟶ C'} {a' : D ⟶ D'} {β : C₁ ⟶ D₁}
    {β' : C₁' ⟶ D₁'} {α : C₁ ⟶ C₁'} {α' : D₁ ⟶ D₁'} {eC : C ⟶ C₁} {eD : D ⟶ D₁} {eC' : C' ⟶ C₁'}
    {eD' : D' ⟶ D₁'}
    [(mapHomotopyCategory ((truncation 2).map eC)).IsEquivalence]
    [(mapHomotopyCategory ((truncation 2).map eD)).IsEquivalence]
    [(mapHomotopyCategory ((truncation 2).map eC')).IsEquivalence]
    [(mapHomotopyCategory ((truncation 2).map eD')).IsEquivalence]
    (wb : b ≫ eD = eC ≫ β) (wb' : b' ≫ eD' = eC' ≫ β') (wa : a ≫ eC' = eC ≫ α)
    (wa' : a' ≫ eD' = eD ≫ α') (h : KeepsHomUniversal β β' α α') :
    KeepsHomUniversal b b' a a' := by
  intro c d γ hγ δ hδ
  have hb := ConcreteCategory.congr_hom (NatTrans.congr_app wb (op ⦋0⦌)) c
  have hb' := ConcreteCategory.congr_hom (NatTrans.congr_app wb' (op ⦋0⦌)) (a.app _ c)
  have ha := ConcreteCategory.congr_hom (NatTrans.congr_app wa (op ⦋0⦌)) c
  have ha' := ConcreteCategory.congr_hom (NatTrans.congr_app wa' (op ⦋0⦌)) d
  refine (isHomUniversal_iff_of_equivalences wb' δ ((δ.map eD').ofEq hb' rfl) rfl).1 ?_
  let γ₁ : Edge (β.app _ (eC.app _ c)) (eD.app _ d) := (γ.map eD).ofEq hb rfl
  refine (h γ₁ ((isHomUniversal_iff_of_equivalences wb γ γ₁ rfl).2 hγ)
    ((δ.map eD').ofEq (hb'.trans (congrArg (β'.app _) ha)) ha') ?_).congr ha.symm rfl
  exact (congrArg (eD'.app _) hδ).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app wa' (op ⦋1⦌)) γ.edge)

section Pi

variable {I : Type} {Z Z' : I → SSet.{u}} [∀ i, Quasicategory (Z' i)]

/-- An arrow of products of categories is universal exactly when its components are. -/
theorem _root_.CategoryTheory.Functor.isUniversalArrowTo_pi_op_iff {A A' : I → Type*}
    [∀ i, Category (A i)] [∀ i, Category (A' i)] (G : ∀ i, A i ⥤ A' i) {d : ∀ i, A' i}
    {c : ∀ i, A i} (η : (Functor.pi G).obj c ⟶ d) :
    (Functor.pi G).op.IsUniversalArrowTo (M := op d) (N := op c) η.op ↔
      ∀ i, (G i).op.IsUniversalArrowTo (M := op (d i)) (N := op (c i)) (η i).op := by
  classical
  refine ⟨fun h i W => ?_, fun h W => ?_⟩
  · have hb := Quiver.Hom.opEquiv.symm.bijective.comp
      ((h (op (Function.update c i W.unop))).comp Quiver.Hom.opEquiv.bijective)
    have hb' : Function.Bijective (Pi.map fun j (φ : Function.update c i W.unop j ⟶ c j) =>
        (G j).map φ ≫ η j) := hb
    have hne : ∀ j, j ≠ i → Nonempty (Function.update c i W.unop j ⟶ c j) := fun j hj =>
      ⟨eqToHom (Function.update_of_ne hj _ _)⟩
    have key : Function.Bijective fun φ : Function.update c i W.unop i ⟶ c i =>
        (G i).map φ ≫ η i := by
      refine ⟨fun φ ψ hφψ => ?_, fun χ => ?_⟩
      · let base : ∀ j, Function.update c i W.unop j ⟶ c j := fun j =>
          if hj : j = i then hj ▸ φ else (hne j hj).some
        have := congrFun (hb'.1 (a₁ := Function.update base i φ)
          (a₂ := Function.update base i ψ) (funext fun j => ?_)) i
        · simpa using this
        · by_cases hj : j = i
          · subst hj; simpa [Pi.map_apply] using hφψ
          · simp [Pi.map_apply, hj]
      · obtain ⟨Φ, hΦ⟩ := hb'.2 (fun j => if hj : j = i then hj ▸ χ else
          (G j).map (hne j hj).some ≫ η j)
        exact ⟨Φ i, by simpa [Pi.map_apply] using congrFun hΦ i⟩
    rw [Function.update_self] at key
    exact Quiver.Hom.opEquiv.bijective.comp (key.comp Quiver.Hom.opEquiv.symm.bijective)
  · exact Quiver.Hom.opEquiv.bijective.comp ((Function.Bijective.piMap fun i =>
      Quiver.Hom.opEquiv.symm.bijective.comp ((h i (op (W.unop i))).comp
        Quiver.Hom.opEquiv.bijective)).comp Quiver.Hom.opEquiv.symm.bijective)

/-- **Universal arrows of a product are tested on the factors.** -/
theorem isHomUniversal_iff_pi {b : C ⟶ D} (p : ∀ i, C ⟶ Z i) (p' : ∀ i, D ⟶ Z' i)
    (bi : ∀ i, Z i ⟶ Z' i) (w : ∀ i, b ≫ p' i = p i ≫ bi i)
    [(Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (p i))).IsEquivalence]
    [(Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (p' i))).IsEquivalence]
    {c : C _⦋0⦌} {d : D _⦋0⦌} (α : Edge (b.app _ c) d)
    (β : ∀ i, Edge ((bi i).app _ ((p i).app _ c)) ((p' i).app _ d))
    (hβ : ∀ i, (β i).edge = (p' i).app _ α.edge) :
    IsHomUniversal b α ↔ ∀ i, IsHomUniversal (bi i) (β i) := by
  let P := Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (p i))
  let P' := Functor.pi' fun i => mapHomotopyCategory ((truncation 2).map (p' i))
  have e₀ : mapHomotopyCategory ((truncation 2).map b) ⋙ P' =
      P ⋙ Functor.pi fun i => mapHomotopyCategory ((truncation 2).map (bi i)) :=
    Functor.pi_ext _ _ fun i => (Operators.mapHomotopyCategory_congr_comp (f := b) (g := p' i) rfl).trans
      ((congrArg (fun x => mapHomotopyCategory ((truncation 2).map x)) (w i)).trans
        (Operators.mapHomotopyCategory_congr_comp (f := p i) (g := bi i) rfl).symm)
  have hc : ∀ i, (p' i).app _ (b.app _ c) = (bi i).app _ ((p i).app _ c) := fun i =>
    ConcreteCategory.congr_hom (NatTrans.congr_app (w i) (op ⦋0⦌)) c
  let Q := Functor.pi fun i => mapHomotopyCategory ((truncation 2).map (bi i))
  have e : (mapHomotopyCategory ((truncation 2).map b)).op ⋙ P'.op = P.op ⋙ Q.op :=
    congrArg Functor.op e₀
  let γ : Q.obj (P.obj (HomotopyCategory.mk c)) ⟶ P'.obj (HomotopyCategory.mk d) := fun i =>
    let γi : HomotopyCategory.mk (V := (truncation 2).obj (Z' i))
        ((bi i).app _ ((p i).app _ c)) ⟶ HomotopyCategory.mk ((p' i).app _ d) :=
      HomotopyCategory.homMk (β i).toTruncated
    γi
  refine (isHomUniversal_iff_op b α).trans
    (((Functor.IsUniversalArrowTo.map_equivalence_congr_iff e _).symm.trans
      (Iff.of_eq (congrArg _ ?_))).trans
    ((Functor.isUniversalArrowTo_pi_op_iff _ γ).trans
      (forall_congr' fun i => (isHomUniversal_iff_op (bi i) (β i)).symm)))
  refine Quiver.Hom.unop_inj (unop_comp.trans ?_)
  rw [eqToHom_unop]
  funext i
  rw [Pi.comp_apply, Functor.eqToHom_proj]
  refine (eqToHom_comp_homMk (α.map (p' i)) (hc i) ?_).trans ?_
  exact congrArg (fun x : Edge ((bi i).app _ ((p i).app _ c)) ((p' i).app _ d) =>
    HomotopyCategory.homMk x.toTruncated) (Edge.ext (hβ i).symm)

end Pi

namespace Adjunction

attribute [local instance] Adjunction.quasicategory_obj

variable {C D C' D' : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C} {F' : C' ⟶ D'} {G' : D' ⟶ C'}
  (adj : InfinityCat.Adjunction F G) (adj' : InfinityCat.Adjunction F' G')

include adj in
/-- For a left adjoint universality is finality among the objects over the target. -/
theorem isHomUniversal_iff_isStronglyFinal {c : C.obj _⦋0⦌} {d : D.obj _⦋0⦌}
    (α : Edge (F.hom.app _ c) d) :
    IsHomUniversal F.hom α ↔
      IsStronglyFinal (SSet.yonedaEquiv (overObjects.pointOfEdge α)) := by
  rw [adj.isStronglyFinal_pointOfEdge_iff α]
  let A := adj.homotopyCategoryAdjunction
  let g : (HoCat.functor F).obj (HomotopyCategory.mk c) ⟶ HomotopyCategory.mk d :=
    HomotopyCategory.homMk α.toTruncated
  have h : ∀ x, (fun φ : HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶
        HomotopyCategory.mk c => (HoCat.functor F).map φ ≫ g) =
      (A.homEquiv _ _).symm ∘ fun φ => φ ≫ A.homEquiv _ _ g := fun x => funext fun φ =>
    ((A.homEquiv_naturality_left_symm φ _).trans
      (congrArg (_ ≫ ·) (Equiv.symm_apply_apply _ _))).symm
  refine ⟨fun hu => isIso_of_yoneda_map_bijective _ fun X => ?_, fun hi x => ?_⟩
  · obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective X
    have hu' : Function.Bijective fun φ : HomotopyCategory.mk (V := (truncation 2).obj C.obj) x ⟶
        HomotopyCategory.mk c => (HoCat.functor F).map φ ≫ g := hu x
    rw [h x] at hu'
    exact (Function.Bijective.of_comp_iff' (A.homEquiv _ _).symm.bijective _).1 hu'
  · exact (h x).symm ▸ (A.homEquiv _ _).symm.bijective.comp
      (@asIso _ _ _ _ _ hi).homToEquiv.bijective

include adj in
/-- A square of left adjoints with invertible exchange map keeps universal arrows. -/
theorem keepsHomUniversal_of_isExchangeEquivalence {a : C ⟶ C'} {b : D ⟶ D'}
    (w : F.hom ≫ b.hom = a.hom ≫ F'.hom)
    (h : IsExchangeEquivalence adj adj' a b (CartesianMonoidalCategory.fst _ Δ[1] ≫ (a ≫ F').hom)) :
    KeepsHomUniversal F.hom F'.hom a.hom b.hom := by
  intro c d α hα β hβ
  have hx := (adj.isHomUniversal_iff_isStronglyFinal α).1 hα
  have hε := adj.isStronglyFinal_counitObject d
  have := quasicategory_overObjects F.hom d
  have := quasicategory_overObjects F'.hom (b.hom.app _ d)
  obtain ⟨e⟩ := hx.nonempty_edge (adj.counitObject d)
  refine (adj'.isHomUniversal_iff_isStronglyFinal β).2 ?_
  rw [← overObjects.pointOfEdge_mapSquare (h := w) (hd := rfl) α β hβ, SSet.yonedaEquiv_comp]
  exact (adj.isStronglyFinal_mapSquare_counitObject adj' a b w h d).of_edge_from
    ((hε.isInvertibleEdge hx e).map (overObjects.mapSquare a.hom b.hom w rfl))

end Adjunction

end InfinityCat
