import Canon.Lemmas.LanglandsTheory.Sections.Fibres.Positions
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepIsofibration

/-!
# Edges of sections that are invertible at the kept positions

The points over the kept parts of a tuple lie at its kept positions.  So an edge of sections over
the tuple that is invertible at each kept position becomes invertible when restricted to the kept
colours, and so does its image in the fibre of the family in that of the base change.

See more: Lurie, *Higher topos theory*, Proposition 3.1.3.3.

## Main results

* `LanglandsTheory.Sections.isInvertibleEdge_keep_toFibre`: invertibility on the kept colours.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Sections

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π') {B E W W' : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B}
  {p : E ⟶ B ⊗ NFin.{w}} (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ₀ : ComposableArrows O 0)

/-- A kept point lies at a kept position. -/
theorem exists_toParts_eq_keepPoints
    (x : (partPoints ω' (constantChain (σ₀ ⋙ Φ) 0)) _⦋0⦌) :
    ∃ (a : Fin (π'.obj (Φ.obj (σ₀.obj 0))).card)
      (y : (positionPoints ω σ₀ (ι.toFun _ a)) _⦋0⦌),
      (toParts ω σ₀ (ι.toFun _ a)).app _ y = (keepPoints ι α hω σ₀ 0).app _ x := by
  obtain ⟨⟨r, y⟩, hy⟩ := (toParts_bijective ω σ₀ (op ⦋0⦌)).2 ((keepPoints ι α hω σ₀ 0).app _ x)
  let P := partAt ω' _ x 0
  have h₁ : partAt ω _ ((keepPoints ι α hω σ₀ 0).app _ x) 0 = (SubOperation.keep ι (constantChain σ₀ 0)).obj P :=
    congrArg (fun F => F.obj 0) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (partPoints.keep_fst ι α hω (constantChain σ₀ 0)) (op ⦋0⦌)) x)
  have h₂ : partAt ω _ ((toParts ω σ₀ r.down).app _ y) 0 = positionPart σ₀ r.down :=
    congrArg (fun F => F.obj 0) (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show toParts ω σ₀ r.down ≫ pullback.fst (nerveMap (SubOperation.toOperation _)) ω = _
        from pullback.lift_fst _ _ _) (op ⦋0⦌)) y)
  have h := congr_arg_heq SubOperation.root (h₂.symm.trans ((congrArg (partAt ω _ · 0) hy).trans h₁))
  have key : ∀ (l : Fin 1) (b : Fin (π'.obj (Φ.obj ((constantChain σ₀ 0).obj l))).card),
      HEq r.down (ι.toFun _ b) → ∃ a, r.down = ι.toFun _ a := by
    intro l b hb
    obtain rfl : l = 0 := Subsingleton.elim _ _
    exact ⟨b, eq_of_heq hb⟩
  obtain ⟨a, ha⟩ := key P.last P.root h
  obtain ⟨r⟩ := r
  subst ha
  exact ⟨a, y, hy⟩

variable [InnerFibration p] [Quasicategory (B ⊗ NFin.{w})]

/-- An edge of sections invertible at the kept positions is invertible on the kept colours. -/
theorem isInvertibleEdge_keepSections (e : (vertexSections ω β p σ₀) _⦋1⦌)
    (he : ∀ a, (MarkedPair.sectionsOver p (positionBase ω β σ₀ (ι.toFun _ a))).IsInvertibleEdge
      ((MarkedPair.restriction p (toParts ω σ₀ (ι.toFun _ a)) rfl).app _ e)) :
    (vertexSections ω' β' p (σ₀ ⋙ Φ)).IsInvertibleEdge
      ((keepSections ι p α hω hβ σ₀).app _ e) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w} 0
  refine MarkedPair.nonempty_invStruct_sectionsAt (q := p) inferInstance _ fun x => ?_
  obtain ⟨a, y, hy⟩ := exists_toParts_eq_keepPoints ι α hω σ₀ x
  obtain ⟨J⟩ := he a
  have h := MarkedPair.isCoCartesianEdge_component_sectionsAt (q := p) inferInstance
    (Edge.mk' ((MarkedPair.restriction p (toParts ω σ₀ (ι.toFun _ a)) rfl).app _ e)) ⟨J⟩ y
  refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) h
  have h₁ := (congrArg (fun f => positionPoints ω σ₀ (ι.toFun _ a) ◁ f ≫
      MarkedPair.sectionFamily p _ _) (SSet.yonedaEquiv_symm_comp e
        (MarkedPair.restriction p (toParts ω σ₀ (ι.toFun _ a)) rfl)).symm).trans
    (MarkedPair.whiskerLeft_restrict_sectionFamily
      (MarkedPair.restriction_family (toParts ω σ₀ (ι.toFun _ a)) rfl) _)
  have h₂ := (congrArg (fun f => partPoints ω' (constantChain (σ₀ ⋙ Φ) 0) ◁ f ≫
      MarkedPair.sectionFamily p _ _) (SSet.yonedaEquiv_symm_comp e
        (keepSections ι p α hω hβ σ₀)).symm).trans
    (MarkedPair.whiskerLeft_restrict_sectionFamily (whiskerLeft_keepSections ι p α hω hβ σ₀) _)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋1⦌)) _).trans (Eq.trans ?_
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋1⦌)) _).symm)
  refine congrArg (fun z => (partPoints ω (constantChain σ₀ 0) ◁ SSet.yonedaEquiv.symm e ≫
    vertexFamily ω β p σ₀).app _ z) (Prod.ext ?_ rfl)
  exact (σ_naturality_apply (toParts ω σ₀ (ι.toFun _ a)) 0 y).trans
    ((congrArg (fun z => (partPoints ω (constantChain σ₀ 0)).σ 0 z) hy).trans (σ_naturality_apply (keepPoints ι α hω σ₀ 0) 0 x).symm)

/-- **An edge of the fibre over a tuple is invertible on the kept colours** over the base, when
it comes from sections invertible at the kept positions. -/
theorem isInvertibleEdge_keep_toFibre (e : (vertexSections ω β p σ₀) _⦋1⦌)
    (he : ∀ a, (MarkedPair.sectionsOver p (positionBase ω β σ₀ (ι.toFun _ a))).IsInvertibleEdge
      ((MarkedPair.restriction p (toParts ω σ₀ (ι.toFun _ a)) rfl).app _ e)) :
    (pullback (correspondenceFamily.proj ω' β' p) (nerveMap Φ)).IsInvertibleEdge
      ((pullback.lift (correspondenceFamily.keep ι p α hω hβ) (correspondenceFamily.proj ω β p)
        (correspondenceFamily.keep_proj ι p α hω hβ)).app _
          ((fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌)).ι.app _
            ((toFibre ω β p σ₀).app _ e))) := by
  let L := pullback.lift (correspondenceFamily.keep ι p α hω hβ) (correspondenceFamily.proj ω β p)
    (correspondenceFamily.keep_proj ι p α hω hβ)
  let f := fibreMap L (pullback.lift_snd _ _ _) (σ₀ : (nerve O) _⦋0⦌)
  have h₁ : (fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌)).ι ≫ L =
      f ≫ (fibre _ _).ι := (Subcomplex.lift_ι _ _).symm
  have h₂ : toFibre ω β p σ₀ ≫ f = keepSections ι p α hω hβ σ₀ ≫
      toFibre ω' β' p (σ₀ ⋙ Φ) ≫ (baseChangeFibreIso p σ₀).inv := by
    rw [← reassoc_of% (toFibre_keepFibre ι p α hω hβ σ₀), ← fibreMap_keep_comp ι p α hω hβ σ₀,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h := LocalizationExistence.isInvertibleEdge_app
    ((toFibre ω' β' p (σ₀ ⋙ Φ) ≫ (baseChangeFibreIso p σ₀).inv) ≫ (fibre _ _).ι)
    (isInvertibleEdge_keepSections ι α hω hβ σ₀ e he)
  have h' : toFibre ω β p σ₀ ≫ (fibre (correspondenceFamily.proj ω β p)
      (σ₀ : (nerve O) _⦋0⦌)).ι ≫ L = keepSections ι p α hω hβ σ₀ ≫
        (toFibre ω' β' p (σ₀ ⋙ Φ) ≫ (baseChangeFibreIso p σ₀).inv) ≫ (fibre _ _).ι := by
    rw [h₁, reassoc_of% h₂, Category.assoc]
  have h'' := ConcreteCategory.congr_hom (NatTrans.congr_app h' (op ⦋1⦌)) e
  simp only [NatTrans.comp_app_apply] at h'' h ⊢
  rwa [← h''] at h

end LanglandsTheory.Sections

end
