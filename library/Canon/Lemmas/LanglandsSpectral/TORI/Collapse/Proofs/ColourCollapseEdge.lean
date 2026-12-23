import Canon.LanglandsStatement.LocalSystemFamily
import Canon.Lemmas.DerivedGeometry.DG.ZeroFamily
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.LabelledFreeModules
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.Proofs.CurveTriples
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.ZeroReplacement

/-!
# An edge of representations that is no restriction to colours

Over the operation of Hecke actions in which a colour with two labels acts and another is kept,
the family of representations on a space with a rational point has an edge out of the zero modules
that no edge of the spectral family over that operation restricts to: at the level of the output
its values at two points with one image among the spectral points differ.

## Main results

* `LanglandsSpectral.ColourCollapse.separatingEdge`, with
  `LanglandsSpectral.ColourCollapse.separatingEdge_proj`,
  `LanglandsSpectral.ColourCollapse.separatingEdge_source` and
  `LanglandsSpectral.ColourCollapse.not_exists_keepColours_eq`.
-/

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicGeometry DerivedGeometry InfinityCat
open MonoidalCategory CartesianMonoidalCategory LanglandsStatement
open LanglandsStatement.RepresentationFamilyFixtures LanglandsStatement.CentralTwistFixtures

noncomputable section

namespace LanglandsSpectral.ColourCollapse

/-- The chain of the operation. -/
abbrev actingChain : ComposableArrows HeckeActionOperad.{u + 1} 1 :=
  ComposableArrows.mk₁ ColourLifts.acting

/-- A position stays along the map of a level to itself. -/
theorem positionMap_homOfLE_self {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {n : ℕ} (σ : ComposableArrows O n) {i : Fin (n + 1)} (h : i ≤ i)
    (p : Fin (π.obj (σ.obj i)).card) : positionMap π (σ.map (homOfLE h)) p = some p := by
  rw [show σ.map (homOfLE h) = 𝟙 _ from σ.map_id _, positionMap_id]

/-- Each part of its value at colours has one position, which every map of parts keeps. -/
theorem toFinPtd_actingChain :
    SubOperation.toFinPtd (π := FactorisationOperad.toFinPtd.{u + 1})
        (actingChain.{u} ⋙ HeckeActionOperad.algebraPart) =
      (Functor.const _).obj (FinPtd.of 1) := by
  have hcard : ∀ x : SubOperation FactorisationOperad.toFinPtd.{u + 1}
      (actingChain.{u} ⋙ HeckeActionOperad.algebraPart), x.leaves.card = 1 := by
    rintro ⟨a, l, t, h₁, h₂, r⟩
    rw [Finset.card_eq_one]
    fin_cases l <;> fin_cases t
    · exact ⟨r, Finset.ext fun p => SubOperation.mem_leaves.trans
        ((Eq.congr_left (positionMap_homOfLE_self _ _ p)).trans
          (Option.some_inj.trans Finset.mem_singleton.symm))⟩
    · refine ⟨(1 : Fin 2), Finset.ext fun p => SubOperation.mem_leaves.trans
        (Iff.trans ?_ Finset.mem_singleton.symm)⟩
      exact (show ∀ (r : Fin 1) (p : Fin 2),
        (![none, some 0] : Fin 2 → Option (Fin 1)) p = some r ↔ p = 1 by decide) r p
    · exact absurd h₂ (by decide)
    · exact ⟨r, Finset.ext fun p => SubOperation.mem_leaves.trans
        ((Eq.congr_left (positionMap_homOfLE_self _ _ p)).trans
          (Option.some_inj.trans Finset.mem_singleton.symm))⟩
  refine CategoryTheory.Functor.hext (fun x => congrArg FinPtd.of (hcard x)) fun x y f => ?_
  have key : ∀ {a b : ℕ} (_ : a = 1) (_ : b = 1) (g : Fin a → Option (Fin b)),
      (∀ i, g i ≠ none) → HEq g (some : Fin 1 → Option (Fin 1)) := by
    rintro _ _ rfl rfl g hg
    refine heq_of_eq (funext fun i => ?_)
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hg i)
    rw [hj, Subsingleton.elim j i]
  refine key (hcard x) (hcard y) (SubOperation.leavesMap f) fun i hi => ?_
  have hb := Finset.orderEmbOfFin_mem y.leaves rfl ⟨0, by rw [hcard y]; exact Nat.one_pos⟩
  set b := y.leaves.orderEmbOfFin rfl ⟨0, by rw [hcard y]; exact Nat.one_pos⟩
  suffices h : positionMap FactorisationOperad.toFinPtd
      ((actingChain.{u} ⋙ HeckeActionOperad.algebraPart).map (homOfLE f.level_le))
      (x.leaves.orderEmbOfFin rfl i) = some b by
    rw [SubOperation.leavesMap, h, Option.bind_some, dif_pos hb] at hi
    exact Option.some_ne_none _ hi
  have ha := Finset.orderEmbOfFin_mem x.leaves rfl i
  obtain ⟨a₀, hx⟩ := Finset.card_eq_one.1 (hcard x)
  obtain ⟨p, hp⟩ : ∃ p, positionMap FactorisationOperad.toFinPtd
      ((actingChain.{u} ⋙ HeckeActionOperad.algebraPart).map (homOfLE f.level_le)) p = some b := by
    obtain ⟨a, l, t, h₁, h₂, r⟩ := x
    obtain ⟨a', l', t', h₁', h₂', r'⟩ := y
    fin_cases l <;> fin_cases l'
    · exact ⟨b, positionMap_homOfLE_self _ _ b⟩
    · exact ⟨(1 : Fin 2), congrArg some (Subsingleton.elim (α := Fin 1) _ _)⟩
    · exact absurd f.level_le (show ¬ (1 : Fin 2) ≤ 0 by decide)
    · exact ⟨b, positionMap_homOfLE_self _ _ b⟩
  have hm := SubOperation.mem_leaves_of_map f hp hb
  rw [Finset.mem_singleton.1 ((congrArg (_ ∈ ·) hx).mp ha),
    ← Finset.mem_singleton.1 ((congrArg (_ ∈ ·) hx).mp hm)]
  exact hp

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (pt : spectrum k ⟶ X)

/-- The points of representations over the parts. -/
abbrev ActingPoints (X : Over (Spec (CommRingCat.of k))) : SSet.{u + 1} :=
  partPoints (pullback.fst (representationPoints.toAlgebras X (isomorphicPoints k))
      (toAnimated k) ≫ representationPoints.toOperation X (isomorphicPoints k))
    (actingChain.{u} ⋙ HeckeActionOperad.algebraPart)

/-- The part of the operation with the kept colour as output. -/
def actingPart : SubOperation FactorisationOperad.toFinPtd.{u + 1}
    (actingChain.{u} ⋙ HeckeActionOperad.algebraPart) :=
  ⟨0, 1, 1, (by decide), le_rfl, (0 : Fin 1)⟩

/-- A point of representations with values `f` over that part. -/
def actingPoint (f : (CurveCollapse.Triples pt) _⦋0⦌ → Bool) :
    SSet.stdSimplex.obj ⦋0⦌ ⟶ ActingPoints X :=
  pullback.lift (SSet.yonedaEquiv.symm (ComposableArrows.mk₀ actingPart))
    (pullback.lift (SSet.yonedaEquiv.symm (CurveCollapse.point pt f))
      (SSet.yonedaEquiv.symm (groundPoint k))
      (by
        refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras
          X) (show SSet.yonedaEquiv.symm (CurveCollapse.point pt f) ≫
            (representationPoints X (isomorphicPoints k)).hom = CurveCollapse.base pt from
          SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans
            (congrArg _ (Equiv.apply_symm_apply _ _))))).trans ?_)
        exact (pullback.lift_fst_assoc _ _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans
          (SSet.yonedaEquiv_symm_comp _ _).symm)))
    (by
      refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.symm ?_)
      refine (pullback.lift_fst_assoc _ _ _ _).trans ?_
      have h := ((CurveCollapse.keptPoint pt f ≫= pullback.condition).symm)
      rw [CurveCollapse.keptPoint, pullback.lift_snd_assoc, pullback.lift_fst_assoc] at h
      refine h.trans ((SSet.yonedaEquiv_symm_comp _ _).trans
        (congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ ?_)))
      rfl)

/-- Points with different values differ. -/
theorem actingPoint_injective : Function.Injective (actingPoint pt) := fun f g h => by
  have e : ∀ f, actingPoint pt f ≫ pullback.snd _ _ ≫ pullback.fst _ _ =
      SSet.yonedaEquiv.symm (CurveCollapse.point pt f) := fun f =>
    (pullback.lift_snd_assoc _ _ _ _).trans (pullback.lift_fst _ _ _)
  have h' := (e f).symm.trans ((congrArg (fun P => P ≫ pullback.snd _ _ ≫ pullback.fst _ _) h).trans
    (e g))
  exact CurveCollapse.point_injective pt (SSet.yonedaEquiv.symm.injective h')

/-- Two such points with one image among the spectral points. -/
theorem actingPoint_colourPoints [DecidableEq ((CurveCollapse.Triples pt) _⦋0⦌)] :
    (actingPoint pt (fun _ => false) ≫
        partPoints.toKept HeckeActionOperad.algebraEmbedding actingChain) ≫
        spectralFamily.colourPoints X (isomorphicPoints k) =
      (actingPoint pt (fun z => decide (z = SSet.yonedaEquiv (CurveCollapse.triple pt))) ≫
        partPoints.toKept HeckeActionOperad.algebraEmbedding actingChain) ≫
        spectralFamily.colourPoints X (isomorphicPoints k) := by
  have hfst : ∀ f, (actingPoint pt f ≫
      partPoints.toKept HeckeActionOperad.algebraEmbedding actingChain) ≫ pullback.fst _ _ =
        SSet.yonedaEquiv.symm (ComposableArrows.mk₀ ColourLifts.operation.{u + 1}) := fun f => by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((SSet.yonedaEquiv_symm_comp _ _).trans ?_)
    exact congrArg SSet.yonedaEquiv.symm (ComposableArrows.ext₀ rfl)
  have hsnd : ∀ f, (actingPoint pt f ≫
      partPoints.toKept HeckeActionOperad.algebraEmbedding actingChain) ≫ pullback.snd _ _ =
        actingPoint pt f ≫ pullback.snd _ _ := fun f =>
    (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))
  have hkept : ∀ f, (actingPoint pt f ≫
      partPoints.toKept HeckeActionOperad.algebraEmbedding actingChain) ≫
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
          (pullback.condition.trans (Category.assoc _ _ _).symm) =
            CurveCollapse.keptPoint pt f := fun f => by
    refine pullback.hom_ext ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((hfst f).trans (pullback.lift_fst _ _ _).symm))
    · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hsnd f)).trans
        ((Category.assoc _ _ _).trans ((pullback.lift_snd_assoc _ _ _ _).trans
          ((pullback.lift_fst _ _ _).trans (pullback.lift_snd _ _ _).symm))))
  refine pullback.hom_ext ?_ ?_
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hkept _)).trans ?_)
    exact (CurveCollapse.keptPoint_representationPointsToLocalSystemPoints pt).trans
      ((congrArg (· ≫ _) (hkept _)).symm.trans (Category.assoc _ _ _))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      (Eq.trans ?_ ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).symm.trans
        (Category.assoc _ _ _).symm)))
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hsnd _)).trans
      (Eq.trans ?_ ((congrArg (· ≫ _) (hsnd _)).symm.trans (Category.assoc _ _ _))))
    simp only [actingPoint, pullback.lift_snd]
    exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- Which of the points of the parts is the one with the value changed. -/
def actingChoice : (ActingPoints X) _⦋0⦌ → Bool := by
  classical
  exact fun z => decide (z = SSet.yonedaEquiv
    (actingPoint pt fun z => decide (z = SSet.yonedaEquiv (CurveCollapse.triple pt))))

/-- A map into the start of a cylinder. -/
theorem comp_ι₀ {C E : SSet.{u + 1}} (a : C ⟶ E) :
    a ≫ SSet.ι₀ = lift a (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const])

/-- A map into the end of a cylinder. -/
theorem comp_ι₁ {C E : SSet.{u + 1}} (a : C ⟶ E) :
    a ≫ SSet.ι₁ = lift a (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) :=
  CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [SSet.comp_const])

/-- The level of a part of a chain, as a map to the standard simplex. -/
def partLevel {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}} {n : ℕ}
    (σ : ComposableArrows O n) : nerve (SubOperation π σ) ⟶ (Δ[n] : SSet.{u + 1}) where
  app _ := ↾fun x => SSet.stdSimplex.objMk
    ⟨fun i => (x.obj i).level, fun _ _ h => (x.map (homOfLE h)).level_le⟩
  naturality _ _ _ := rfl

variable (X) in
/-- The level of the part of a point. -/
abbrev pointLevel : ActingPoints X ⟶ (Δ[1] : SSet.{u + 1}) :=
  pullback.fst _ _ ≫ partLevel _

/-- Free modules with two labellings have a position over every position. -/
def coveredLabelled : DGAlgebra k ⊗ pairSet.{u} ⟶ (coveredSimplices k : SSet.{u + 1}) :=
  SSet.Subcomplex.lift labelledSection (by
    rintro d _ ⟨p, rfl⟩
    refine mem_coveredSimplices _ fun a b hab j => ⟨j, ?_⟩
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (labelledSection_proj (k := k) =≫ snd _ _) d) p
    exact Koszul.mem_fibre.2 rfl)

omit [CharZero k] in
/-- They are the free modules with two labellings. -/
theorem coveredLabelled_ι :
    coveredLabelled ≫ (coveredSimplices k).ι = labelledSection (k := k) :=
  SSet.Subcomplex.lift_ι _ _

variable (c : ActingPoints X ⟶ pairSet.{u})

/-- The modules of a choice at the points: zero at level zero, labelled at level one. -/
def labelledValues : ActingPoints X ⟶ moduleFamily k :=
  lift (lift (pullback.snd _ _ ≫ pullback.snd _ _) c ≫ coveredLabelled) (pointLevel X) ≫
    zeroReplacement

omit [CharZero k] in
/-- The free modules labelled by a choice at the points lie over the points. -/
theorem labelled_proj :
    (lift (pullback.snd _ _ ≫ pullback.snd _ _) c ≫ coveredLabelled) ≫
        (coveredSimplices k).ι ≫ moduleFamilyProj k =
      partPoints.base
        (pullback.fst (representationPoints.toAlgebras X (isomorphicPoints k)) (toAnimated k) ≫
          representationPoints.toOperation X (isomorphicPoints k))
        (pullback.snd _ _) (actingChain.{u} ⋙ HeckeActionOperad.algebraPart) := by
  rw [Category.assoc, reassoc_of% coveredLabelled_ι, labelledSection_proj,
    comp_lift, lift_fst, partPoints.base]
  refine congrArg (lift _) ?_
  rw [SSet.comp_const, toFinPtd_actingChain]
  ext d x
  rfl

/-- The modules of a choice form a section. -/
theorem isCorrespondenceSection_labelled :
    IsCorrespondenceSection
      (pullback.fst (representationPoints.toAlgebras X (isomorphicPoints k))
        (toAnimated k) ≫ representationPoints.toOperation X (isomorphicPoints k))
      (pullback.snd _ _) (moduleFamilyProj k) (actingChain.{u} ⋙ HeckeActionOperad.algebraPart)
      (labelledValues c) := by
  refine ⟨?_, fun e he => ?_⟩
  · rw [labelledValues, Category.assoc, zeroReplacement_proj, lift_fst_assoc, labelled_proj]
  set q := (lift (pullback.snd _ _ ≫ pullback.snd _ _) c ≫ coveredLabelled (k := k)).app _ e
  obtain ⟨i, hi⟩ : ∃ i : Fin 2, (pointLevel X).app _ e =
      (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i) : ActingPoints X ⟶ Δ[1]).app _ e := by
    refine ⟨(((pullback.fst _ _ : ActingPoints X ⟶ _).app _ e).obj 0).level,
      SSet.stdSimplex.ext _ _ fun j => ?_⟩
    fin_cases j
    · rfl
    · exact he.symm
  have hv : (labelledValues c).app _ e =
      (zeroReplacement (k := k)).app _ (q, (pointLevel X).app _ e) := rfl
  fin_cases i
  · have h₀ : (labelledValues c).app _ e =
        (zeroTuples k).app _ ((moduleFamilyProj k).app _ q.1) :=
      (hv.trans (congrArg (fun z => (zeroReplacement (k := k)).app _ (q, z)) hi)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₀_zeroReplacement (k := k)) _) q)
    rw [h₀]
    refine isCoCartesianEdge_zeroTuples k _ fun j => ⟨j, ?_⟩
    exact ModuleTuple.fibre_id j
  · have h₁ : (labelledValues c).app _ e = q.1 :=
      (hv.trans (congrArg (fun z => (zeroReplacement (k := k)).app _ (q, z)) hi)).trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app (ι₁_zeroReplacement (k := k)) _) q)
    rw [h₁]
    exact isCoCartesianEdge_labelledSection _

/-- **An edge of representations over the operation.** -/
def separatingEdge : (representationFamily X (isomorphicPoints k)) _⦋1⦌ :=
  ⟨actingChain.{u} ⋙ HeckeActionOperad.algebraPart,
    labelledValues (ofVertices (actingChoice pt)), isCorrespondenceSection_labelled _⟩

/-- It lies over the value of the operation at colours. -/
theorem separatingEdge_proj :
    (representationFamily.proj X (isomorphicPoints k)).app _ (separatingEdge pt) =
      ComposableArrows.mk₁ (HeckeActionOperad.algebraPart.map ColourLifts.acting) :=
  ComposableArrows.ext₁ rfl rfl ((show _ = HeckeActionOperad.algebraPart.map ColourLifts.acting from
    rfl).trans ((Category.id_comp _).trans (Category.comp_id _)).symm)

/-- **It starts at the zero modules.** -/
theorem separatingEdge_source :
    (representationFamily X (isomorphicPoints k)).δ 1 (separatingEdge pt) =
      (DerivedGeometry.zeroFamily (π := FactorisationOperad.toFinPtd.{u + 1})
          (pullback.fst (representationPoints.toAlgebras X (isomorphicPoints k)) (toAnimated k) ≫
            representationPoints.toOperation X (isomorphicPoints k))
          (pullback.snd _ _)).app (op ⦋0⦌)
        (ComposableArrows.mk₀ (HeckeActionOperad.algebraPart.obj ColourLifts.source.{u + 1})) := by
  let ω := pullback.fst (representationPoints.toAlgebras X (isomorphicPoints k)) (toAnimated k) ≫
    representationPoints.toOperation X (isomorphicPoints k)
  let β := pullback.snd (representationPoints.toAlgebras X (isomorphicPoints k)) (toAnimated k)
  let σ : (nerve FactorisationOperad.{u + 1}) _⦋1⦌ :=
    actingChain.{u} ⋙ HeckeActionOperad.algebraPart
  let τ := (SimplexCategory.δ (1 : Fin 2)).toOrderHom
  refine Eq.trans ?_ ((NatTrans.naturality_apply (DerivedGeometry.zeroFamily ω β)
    (SimplexCategory.δ (1 : Fin 2)).op σ).symm.trans
      (congrArg ((DerivedGeometry.zeroFamily ω β).app _) (ComposableArrows.ext₀ rfl)))
  refine CorrespondenceSimplex.ext ω β _ rfl (Eq.trans ?_ (Category.id_comp _).symm)
  change partPoints.restrict ω σ τ ≫ labelledValues _ =
    partPoints.restrict ω σ τ ≫ partPoints.base ω β σ ≫ zeroTuples k
  have hκ : partPoints.restrict ω σ τ ≫ pointLevel X =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    rw [pointLevel, partPoints.restrict, pullback.lift_fst_assoc, Category.assoc]
    ext d x
    refine SSet.stdSimplex.ext _ _ fun i => ?_
    change (τ _ : Fin 2) = 0
    exact (show ∀ a : Fin 1, (SimplexCategory.δ (1 : Fin 2)).toOrderHom a = 0 by decide) _
  rw [labelledValues, comp_lift_assoc, hκ, ← comp_ι₀, Category.assoc, ι₀_zeroReplacement,
    ← labelled_proj (ofVertices (actingChoice pt))]
  simp only [Category.assoc]

/-- **It is no restriction to colours** of an edge of the spectral family over the operation. -/
theorem not_exists_keepColours_eq :
    ¬ ∃ x : (spectralFamily X (isomorphicPoints k)) _⦋1⦌,
      (spectralFamily.proj X (isomorphicPoints k)).app _ x = actingChain ∧
        (spectralFamily.keepColours X (isomorphicPoints k)).app _ x = separatingEdge pt := by
  classical
  rintro ⟨⟨σ, s⟩, hσ, h⟩
  obtain rfl : σ = actingChain := hσ
  let f : (CurveCollapse.Triples pt) _⦋0⦌ → Bool := fun _ => false
  let g : (CurveCollapse.Triples pt) _⦋0⦌ → Bool := fun z =>
    decide (z = SSet.yonedaEquiv (CurveCollapse.triple pt))
  have hv := keep_values_eq HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (spectralFamily.colourPoints X (isomorphicPoints k))
    (spectralFamily.colourPoints_toOperation X (isomorphicPoints k))
    (pullback.lift_snd _ _ _) (d := op ⦋1⦌) ⟨actingChain, s⟩ (actingPoint pt f) (actingPoint pt g)
    ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm) (actingPoint_colourPoints pt)
  have hs := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)
  have hκ : ∀ φ, actingPoint pt φ ≫ pointLevel X =
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) := fun φ => by
    rw [pointLevel, actingPoint, pullback.lift_fst_assoc]
    ext d x
    exact SSet.stdSimplex.ext _ _ fun i => rfl
  have hval : ∀ φ, actingPoint pt φ ≫ labelledValues (ofVertices (actingChoice pt)) =
      lift (actingPoint pt φ ≫ pullback.snd _ _ ≫ pullback.snd _ _)
        (actingPoint pt φ ≫ ofVertices (actingChoice pt)) ≫ labelledSection := fun φ => by
    rw [labelledValues, comp_lift_assoc, hκ, ← comp_ι₁, Category.assoc, ι₁_zeroReplacement]
    simp only [Category.assoc, coveredLabelled_ι, comp_lift_assoc]
  have hv' := congrArg SSet.yonedaEquiv
    ((hval f).symm.trans ((((congrArg (actingPoint pt f ≫ ·) hs.symm).trans hv).trans
      (congrArg (actingPoint pt g ≫ ·) hs)).trans (hval g)))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hv'
  have hb : ((ofVertices (actingChoice pt)).app _ (SSet.yonedaEquiv (actingPoint pt f))).obj 0 =
      ((ofVertices (actingChoice pt)).app _ (SSet.yonedaEquiv (actingPoint pt g))).obj 0 :=
    congrArg Codiscrete.mk (labelledSection_separates hv')
  rw [ofVertices_app, ofVertices_app] at hb
  have hne : actingPoint pt f ≠ actingPoint pt g := fun e => by
    have := congrFun (actingPoint_injective pt e) (SSet.yonedaEquiv (CurveCollapse.triple pt))
    simp [f, g] at this
  simp [actingChoice, g, Codiscrete.ext_iff] at hb
  exact hne (SSet.yonedaEquiv.injective (by simpa [g] using hb))

end LanglandsSpectral.ColourCollapse

end
