import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.CartesianArrows
import Canon.Lemmas.LanglandsSpectral.HK.Family.FamilyEdges
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepFibration

/-!
# Restriction to kept colours is fibred in isofibrations

Along an injective map of points, restriction of the coCartesian sections over a tuple to the kept
parts is an isofibration.  As invertible edges of fibres of families on correspondences come from
these sections up to homotopy, the restriction of a family to kept colours lifts invertible edges
fibre by fibre.

## Main results

* `LanglandsSpectral.isIsofibration_fibreMap_keep`: the map to the base change of the family of
  kept colours is fibred in isofibrations.
-/

universe w

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory HomotopyCategory.homMk)

noncomputable section

namespace LanglandsSpectral

open InfinityCat

variable {O O' : Type w} [Category.{0} O] [Category.{0} O'] {π : O ⥤ FinPtd.{w}}
  {π' : O' ⥤ FinPtd.{w}} {Φ : O ⥤ O'} (ι : PositionEmbedding Φ π π')
  {B E W W' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  (α : pullback (nerveMap (KeptOperation.toKept ι)) ω' ⟶ W)
  (hω : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι))
  (hβ : α ≫ β = pullback.snd _ _ ≫ β') (σ₀ : ComposableArrows O 0)

/-- The points over the kept parts of a constant chain among those over its parts. -/
abbrev keepPoints (n : ℕ) :
    partPoints ω' (constantChain (σ₀ ⋙ Φ) n) ⟶ partPoints ω (constantChain σ₀ n) :=
  partPoints.keep ι α hω (constantChain σ₀ n)

include hβ in
/-- Kept points lie over the base. -/
theorem keepPoints_base (n : ℕ) :
    keepPoints ι α hω σ₀ n ≫ partPoints.base ω β (constantChain σ₀ n) =
      partPoints.base ω' β' (constantChain (σ₀ ⋙ Φ) n) :=
  partPoints.keep_base ι α hω hβ (constantChain σ₀ n)

include hβ in
/-- Sections over a tuple restrict to the kept parts. -/
theorem exists_keepSections :
    ∃ R : vertexSections ω β p σ₀ ⟶ vertexSections ω' β' p (σ₀ ⋙ Φ),
      partPoints ω' (constantChain (σ₀ ⋙ Φ) 0) ◁ R ≫ vertexFamily ω' β' p (σ₀ ⋙ Φ) =
        keepPoints ι α hω σ₀ 0 ▷ _ ≫ vertexFamily ω β p σ₀ := by
  refine MarkedPair.exists_hom_sectionsAt _ ?_ fun e y => ?_
  · rw [Category.assoc, MarkedPair.sectionFamily_comp, whiskerRight_fst_assoc]
    refine congrArg (fst _ _ ≫ ·) ?_
    rw [MarkedPair.baseAt, MarkedPair.baseAt, lift_fst_assoc, lift_fst_assoc, Category.id_comp,
      Category.id_comp]
    exact keepPoints_base ι α hω hβ σ₀ 0
  · exact MarkedPair.isCoCartesianEdge_sectionFamily (q := p)
      ((keepPoints ι α hω σ₀ 0).app _ e) y

/-- **The restriction of sections over a tuple to the kept parts.** -/
def keepSections : vertexSections ω β p σ₀ ⟶ vertexSections ω' β' p (σ₀ ⋙ Φ) :=
  (exists_keepSections ι p α hω hβ σ₀).choose

/-- The family of restricted sections. -/
theorem whiskerLeft_keepSections :
    partPoints ω' (constantChain (σ₀ ⋙ Φ) 0) ◁ keepSections ι p α hω hβ σ₀ ≫
        vertexFamily ω' β' p (σ₀ ⋙ Φ) =
      keepPoints ι α hω σ₀ 0 ▷ _ ≫ vertexFamily ω β p σ₀ :=
  (exists_keepSections ι p α hω hβ σ₀).choose_spec

/-- Over an injective map of points restriction to the kept parts lifts invertible edges. -/
theorem isIsofibration_keepSections [Quasicategory (B ⊗ NFin.{w})] [Mono α]
    (hp : IsCoCartesianFibration p) :
    InfinityCat.IsIsofibration (keepSections ι p α hω hβ σ₀) := by
  have := SSet.ChainColimit.quasicategory_stdSimplex.{w} 0
  have : Mono (keepPoints ι α hω σ₀ 0) := by
    rw [NatTrans.mono_iff_mono_app]
    exact fun d => (mono_iff_injective _).2 (keep_app_injective ι α hω _ d)
  refine MarkedPair.isIsofibration_restrict hp ?_ (whiskerLeft_keepSections ι p α hω hβ σ₀)
  rw [whiskerRight_fst_assoc]
  exact congrArg (fst _ _ ≫ ·) (keepPoints_base ι α hω hβ σ₀ 0)

/-- Point and level of a kept point. -/
theorem keep_toLevel (n : ℕ) :
    keepPoints ι α hω σ₀ n ≫ toLevel ω σ₀ n =
      toLevel ω' (σ₀ ⋙ Φ) n ≫ keepPoints ι α hω σ₀ 0 ▷ _ := by
  rw [comp_lift, lift_whiskerRight]
  refine congrArg₂ lift ?_ ?_
  · exact partPoints.restrict_keep ι α hω (constantChain σ₀ 0) (OrderHom.const _ 0)
  · refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ SubOperation.levelMap _) (partPoints.keep_fst ι α hω _)).trans ?_
    exact Category.assoc _ _ _

/-- The fibre of the family over a tuple maps to that of the kept colours. -/
theorem range_keep_le :
    Subcomplex.range ((fibre (correspondenceFamily.proj ω β p) (σ₀ : (nerve O) _⦋0⦌)).ι ≫
        correspondenceFamily.keep ι p α hω hβ) ≤
      fibre (correspondenceFamily.proj ω' β' p) ((σ₀ ⋙ Φ : ComposableArrows O' 0)) :=
  range_le_fibre _ _ _ ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (correspondenceFamily.keep_proj ι p α hω hβ)).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ nerveMap Φ) (fibre_ι_comp _ _)).trans (const_comp _ _)))))

/-- The restriction to kept colours on the fibre over a tuple. -/
def keepFibre : tupleFibre ω β p σ₀ ⟶ tupleFibre ω' β' p (σ₀ ⋙ Φ) :=
  Subcomplex.lift _ (range_keep_le ι p α hω hβ σ₀)

/-- The fibre of the base change of kept colours is that of the kept colours. -/
def baseChangeFibreIso :
    (fibre (pullback.snd (correspondenceFamily.proj ω' β' p) (nerveMap Φ))
        (σ₀ : (nerve O) _⦋0⦌) : SSet.{w}) ≅ tupleFibre ω' β' p (σ₀ ⋙ Φ) :=
  fibreIsoOfIsPullback (IsPullback.of_hasPullback _ _) _

/-- Restriction on fibres is the fibre of the restriction to the base change. -/
theorem fibreMap_keep_comp :
    fibreMap (pullback.lift (correspondenceFamily.keep ι p α hω hβ)
      (correspondenceFamily.proj ω β p) (correspondenceFamily.keep_proj ι p α hω hβ))
      (pullback.lift_snd _ _ _) (σ₀ : (nerve O) _⦋0⦌) ≫ (baseChangeFibreIso p σ₀).hom =
      keepFibre ι p α hω hβ σ₀ := by
  refine (cancel_mono (fibre (correspondenceFamily.proj ω' β' p)
    ((nerveMap Φ).app _ (σ₀ : (nerve O) _⦋0⦌))).ι).1 ?_
  refine (Category.assoc _ _ _).trans ((congrArg (fibreMap _ _ _ ≫ ·)
    (fibreIsoOfIsPullback_hom_ι (IsPullback.of_hasPullback _ _) _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst _ _)
    (Subcomplex.lift_ι _ _)).trans ((Category.assoc _ _ _).trans ?_))
  exact (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans (Subcomplex.lift_ι _ _).symm

/-- Restriction commutes with sections over the tuple. -/
theorem toFibre_keepFibre :
    toFibre ω β p σ₀ ≫ keepFibre ι p α hω hβ σ₀ =
      keepSections ι p α hω hβ σ₀ ≫ toFibre ω' β' p (σ₀ ⋙ Φ) := by
  ext ⟨⟨n⟩⟩ x
  refine Subtype.ext (CorrespondenceSimplex.ext ω' β' p rfl ?_)
  refine Eq.trans ?_ (Category.id_comp _).symm
  change keepPoints ι α hω σ₀ n ≫ toLevel ω σ₀ n ≫
      _ ◁ SSet.yonedaEquiv.symm x ≫ vertexFamily ω β p σ₀ =
    toLevel ω' (σ₀ ⋙ Φ) n ≫ _ ◁ SSet.yonedaEquiv.symm ((keepSections ι p α hω hβ σ₀).app _ x) ≫
      vertexFamily ω' β' p (σ₀ ⋙ Φ)
  rw [← SSet.yonedaEquiv_symm_comp, MarkedPair.whiskerLeft_restrict_sectionFamily
    (whiskerLeft_keepSections ι p α hω hβ σ₀), ← Category.assoc, keep_toLevel, Category.assoc]

variable [Quasicategory (B ⊗ NFin.{w})] [Mono α]

omit [Quasicategory (B ⊗ NFin.{w})] [Mono α] in
/-- An invertible edge with the class of an edge below gives one exactly over it. -/
theorem exists_invertible_over {X Y : SSet.{w}} (F : X ⟶ Y) [InnerFibration F] [Quasicategory X]
    [Quasicategory Y] {x x' : X _⦋0⦌} (d : Edge x x') (hd : Nonempty d.InvStruct) {b c : Y _⦋0⦌}
    (hb : F.app _ x = b) (hc : F.app _ x' = c) (g f : Edge b c)
    (hg : g.edge = F.app _ d.edge)
    (h : HomotopyCategory.homMk g.toTruncated = HomotopyCategory.homMk f.toTruncated) :
    ∃ e : Edge x x', Nonempty e.InvStruct ∧ F.app _ e.edge = f.edge := by
  subst hb hc
  obtain rfl : g = d.map F := Edge.ext hg
  obtain ⟨e, he, hef⟩ := exists_homMk_eq_and_map_eq F (HomotopyCategory.homMk d.toTruncated) f h
  have : IsIso (HomotopyCategory.homMk d.toTruncated) := isIso_homMk_of_invStruct hd.some
  exact ⟨e, SSet.nonempty_invStruct_of_isIso_homMk e (by rw [he]; infer_instance), hef⟩

/-- Restriction on fibres lifts invertible edges. -/
theorem exists_lift_keepFibre (hp : IsCoCartesianFibration p)
    [InnerFibration (correspondenceFamily.proj ω β p)]
    [InnerFibration (correspondenceFamily.proj ω' β' p)]
    [InnerFibration (keepFibre ι p α hω hβ σ₀)]
    (x : (tupleFibre ω β p σ₀) _⦋0⦌) (y : (tupleFibre ω' β' p (σ₀ ⋙ Φ)) _⦋0⦌)
    (f : Edge ((keepFibre ι p α hω hβ σ₀).app _ x) y) (hf : Nonempty f.InvStruct) :
    ∃ (x' : (tupleFibre ω β p σ₀) _⦋0⦌) (e : Edge x x'), Nonempty e.InvStruct ∧
      (keepFibre ι p α hω hβ σ₀).app _ e.edge = f.edge := by
  have := hp.1
  have : Quasicategory (tupleFibre ω β p σ₀) :=
    quasicategory_fibre (correspondenceFamily.proj ω β p) _
  have : Quasicategory (tupleFibre ω' β' p (σ₀ ⋙ Φ)) :=
    quasicategory_fibre (correspondenceFamily.proj ω' β' p) _
  obtain ⟨-, -, -, hlift⟩ := isIsofibration_keepSections ι p α hω hβ σ₀ hp
  have hn : ∀ {d : SimplexCategoryᵒᵖ} (v : (vertexSections ω β p σ₀).obj d),
      (keepFibre ι p α hω hβ σ₀).app _ ((toFibre ω β p σ₀).app _ v) =
        (toFibre ω' β' p (σ₀ ⋙ Φ)).app _ ((keepSections ι p α hω hβ σ₀).app _ v) := fun v => by
    rw [← NatTrans.comp_app_apply, toFibre_keepFibre, NatTrans.comp_app_apply]
  obtain ⟨v, rfl⟩ := exists_toFibre_eq x
  obtain ⟨u, rfl⟩ := exists_toFibre_eq y
  obtain ⟨γ, hγ, hγf⟩ := exists_toFibre_homMk_eq (f.ofEq (hn v) rfl) ⟨hf.some.ofEq rfl⟩
  obtain ⟨v', δ, hδ, hδγ⟩ := hlift v u γ hγ
  have hv' : (keepSections ι p α hω hβ σ₀).app _ v' = u :=
    (congrArg _ δ.tgt_eq.symm).trans ((δ_naturality_apply _ 0 δ.edge).trans
      ((congrArg _ hδγ).trans γ.tgt_eq))
  obtain ⟨e, he, hef⟩ := exists_invertible_over (keepFibre ι p α hω hβ σ₀)
    (δ.map (toFibre ω β p σ₀)) ⟨hδ.some.map _⟩ (hn v)
    ((hn v').trans (congrArg ((toFibre ω' β' p (σ₀ ⋙ Φ)).app _) hv'))
    (γ.map (toFibre ω' β' p (σ₀ ⋙ Φ))) (f.ofEq (hn v) rfl)
    ((congrArg ((toFibre ω' β' p (σ₀ ⋙ Φ)).app _) hδγ).symm.trans (hn δ.edge).symm) hγf
  exact ⟨_, e, he, hef⟩

include hβ in
/-- **The map to the base change of kept colours is fibred in isofibrations.** -/
theorem isIsofibration_fibreMap_keep (hp : IsCoCartesianFibration p)
    [InnerFibration (correspondenceFamily.proj ω β p)]
    [InnerFibration (correspondenceFamily.proj ω' β' p)]
    [InnerFibration (pullback.lift (correspondenceFamily.keep ι p α hω hβ)
      (correspondenceFamily.proj ω β p) (correspondenceFamily.keep_proj ι p α hω hβ))]
    (s : (nerve O) _⦋0⦌) :
    InfinityCat.IsIsofibration (fibreMap (pullback.lift (correspondenceFamily.keep ι p α hω hβ)
      (correspondenceFamily.proj ω β p) (correspondenceFamily.keep_proj ι p α hω hβ))
      (pullback.lift_snd _ _ _) s) := by
  set L := pullback.lift (correspondenceFamily.keep ι p α hω hβ)
    (correspondenceFamily.proj ω β p) (correspondenceFamily.keep_proj ι p α hω hβ)
  let e := baseChangeFibreIso (ω' := ω') (β' := β') p (Φ := Φ) s
  have : Quasicategory (tupleFibre ω' β' p (s ⋙ Φ)) :=
    quasicategory_fibre (correspondenceFamily.proj ω' β' p) _
  have hM : InnerFibration (fibreMap L (pullback.lift_snd _ _ _) s) := by
    have key : ∀ {q : correspondenceFamily ω β p ⟶ nerve O} (h : L ≫ pullback.snd _ _ = q),
        InnerFibration (fibreMap L h s) := by
      rintro q rfl
      exact innerFibration_fibreMap _ L s
    exact key _
  have hK : InnerFibration (keepFibre ι p α hω hβ s) :=
    ⟨(fibreMap_keep_comp ι p α hω hβ s) ▸
      innerFibrations.comp_mem _ e.hom hM.mem InnerFibration.mem⟩
  refine ⟨inferInstance, quasicategory_of_iso e.symm, hM, fun x y f ⟨I⟩ => ?_⟩
  have hn : (keepFibre ι p α hω hβ s).app _ x =
      e.hom.app _ ((fibreMap L (pullback.lift_snd _ _ _) s).app _ x) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreMap_keep_comp ι p α hω hβ s) _) x).symm
  obtain ⟨x', d, hd, hdf⟩ := exists_lift_keepFibre ι p α hω hβ s hp x (e.hom.app _ y)
    ((f.map e.hom).ofEq hn.symm rfl) ⟨(I.map e.hom).ofEq rfl⟩
  refine ⟨x', d, hd, (mono_iff_injective (e.hom.app _)).1 inferInstance ?_⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreMap_keep_comp ι p α hω hβ s) _)
    d.edge).trans hdf

end LanglandsSpectral
