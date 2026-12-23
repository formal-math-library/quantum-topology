import Canon.Lemmas.LanglandsTheory.Hecke.Segal.ColourDiscs
import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeMaps

/-!
# The bundles at the cuts of a composite operation

Let chains be given on the parts of a composite operation, compatible over their common parts.  At
every cut of the composite there is a bundle on the curve with a restriction off all labels to
which the bundles of all parts at that cut map compatibly: it is that of the outer part or of the
inner part at the module, or is glued from the outer part off the labels of one colour and the
inner part at it on the disc.

## Main definitions

* `LanglandsTheory.Segal.IsCompositeOperation`, `LanglandsTheory.Segal.Fits`

## Main results

* `LanglandsTheory.Segal.exists_fits`
-/

noncomputable section

universe u w v

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

section Operations

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ : ModuleOperation.{w}}
  {P Q E : GlobalChain.{u, w} X G} {ι : Type v} {B₀ E₀ : ι → ColourChain.{u, w} X G}

/-- The node of the whole under a node of an inner part at a colour. -/
abbrev colourLift (oc : ∀ b, CrossMap ρ (B₀ b).operation) (b : ι)
    (m : ChainNode (B₀ b).chain.operation) : GlobalNode ρ :=
  (oc b).lift ((B₀ b).node m)

/-- An operation is composed from the operations of the parts: the parts map compatibly to their
common parts, every cut comes from one of the parts, they share cuts with the outer part only
through the common parts, and two cuts that differ by one colour come from one part. -/
structure IsCompositeOperation (oP : ρ ⟶ P.operation) (oQ : ρ ⟶ Q.operation)
    (oc : ∀ b, CrossMap ρ (B₀ b).operation) (pE : P ⟶ E) (qE : Q ⟶ E)
    (pc : ∀ b, CrossChain P (E₀ b)) (qc : ∀ b, B₀ b ⟶ E₀ b) : Prop where
  /-- The square to the common part at the module. -/
  square : oP ≫ GlobalChain.Hom.operation pE = oQ ≫ GlobalChain.Hom.operation qE
  /-- The square to the common part at a colour. -/
  colour_square : ∀ b, (pc b).operation.precomp oP =
    (oc b).postcomp (ColourChain.Hom.operation (qc b))
  /-- At a colour the labels are kept. -/
  label_bijective : ∀ b, Function.Bijective
    (FactorisationOperation.labelMap (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b))))
  /-- The colours are of Hecke kind. -/
  isHecke : ∀ b, (FactorisationOperation.colour (E₀ b).chain.operation).isHecke = true
  /-- The labels of the module are kept by the inner part at it. -/
  middle_whole : ((wholeNode E.operation).lift (GlobalChain.Hom.operation qE)).punctured = Set.univ
  /-- The outer part has all labels. -/
  outer_whole : ((wholeNode P.operation).lift oP).punctured = Set.univ
  /-- The outer part has distinct cuts. -/
  outer_injective : ∀ p p' : GlobalNode P.operation, p.punctured = ∅ → p'.punctured = ∅ →
    p.lift oP = p'.lift oP → p = p'
  /-- The inner part at the module has distinct cuts. -/
  inner_injective : ∀ d d' : GlobalNode Q.operation, d.punctured = ∅ → d'.punctured = ∅ →
    d.lift oQ = d'.lift oQ → d = d'
  /-- Cuts shared with the inner part at the module come from the middle. -/
  exists_middle : ∀ (p : GlobalNode P.operation) (d : GlobalNode Q.operation), p.punctured = ∅ →
    d.punctured = ∅ → d.lift oQ = p.lift oP →
      ∃ e : GlobalNode E.operation, e.punctured = ∅ ∧
        e.lift (GlobalChain.Hom.operation qE) = d ∧ e.lift (GlobalChain.Hom.operation pE) = p
  /-- Cuts shared with an inner part at a colour come from the common colour. -/
  exists_colourMiddle : ∀ (b : ι) (m : ChainNode (B₀ b).chain.operation)
    (p : GlobalNode P.operation), m.support = Set.univ → m.punctured = ∅ → p.punctured = ∅ →
      colourLift oc b m = p.lift oP → ∃ n : ChainNode (E₀ b).chain.operation,
        n.support = Set.univ ∧ n.punctured = ∅ ∧
          n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b))) = m ∧
          outerNode (pc b) n = p
  /-- Two inner parts share only cuts of the outer one. -/
  colour_inner : ∀ (b : ι) (m : ChainNode (B₀ b).chain.operation) (d : GlobalNode Q.operation),
    m.support = Set.univ → m.punctured = ∅ → d.punctured = ∅ → colourLift oc b m = d.lift oQ →
      ∃ p : GlobalNode P.operation, p.punctured = ∅ ∧ p.lift oP = colourLift oc b m
  /-- Two colours share only cuts of the outer part. -/
  colour_colour : ∀ (b : ι) (m : ChainNode (B₀ b).chain.operation) (b' : ι)
    (m' : ChainNode (B₀ b').chain.operation), m.support = Set.univ → m.punctured = ∅ →
      m'.support = Set.univ → m'.punctured = ∅ → colourLift oc b m = colourLift oc b' m' →
      (∀ p : GlobalNode P.operation, p.punctured = ∅ → p.lift oP ≠ colourLift oc b m) →
        (Sigma.mk b m : Σ b, ChainNode (B₀ b).chain.operation) = ⟨b', m'⟩
  /-- The common part at a colour has distinct cuts in the inner one. -/
  colour_injective : ∀ (b : ι) (n n' : ChainNode (E₀ b).chain.operation), n.support = Set.univ →
    n.punctured = ∅ → n'.support = Set.univ → n'.punctured = ∅ →
      n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b))) =
        n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b))) → n = n'
  /-- Every cut comes from one of the parts. -/
  cover : ∀ c : GlobalNode ρ, c.punctured = ∅ →
    (∃ d : GlobalNode Q.operation, d.punctured = ∅ ∧ d.lift oQ = c) ∨
      (∃ p : GlobalNode P.operation, p.punctured = ∅ ∧ p.lift oP = c) ∨
      ∃ (b : ι) (m : ChainNode (B₀ b).chain.operation),
        m.support = Set.univ ∧ m.punctured = ∅ ∧ colourLift oc b m = c
  /-- A step by one colour is one of a part. -/
  step : ∀ (c n : GlobalNode ρ) (a : Fin ρ.src.points.index.card), c.punctured = ∅ →
    a ∉ c.inputs → n.inputs = insert a c.inputs →
      n.punctured = {j | ModuleOperation.Reaches ρ a j} →
        (∃ d d' : GlobalNode Q.operation, d ≤ d' ∧ d.punctured = ∅ ∧ d.lift oQ = c ∧
          d'.lift oQ = n) ∨
        (∃ p p' : GlobalNode P.operation, p ≤ p' ∧ p.punctured = ∅ ∧ p.lift oP = c ∧
          p'.lift oP = n) ∨
        ∃ (b : ι) (m m' : ChainNode (B₀ b).chain.operation), m ≤ m' ∧ m.support = Set.univ ∧
          m.punctured = ∅ ∧ m'.support = Set.univ ∧ colourLift oc b m = c ∧
            colourLift oc b m' = n

variable {oP : ρ ⟶ P.operation} {oQ : ρ ⟶ Q.operation} {oc : ∀ b, CrossMap ρ (B₀ b).operation}
  {pE : P ⟶ E} {qE : Q ⟶ E} {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}

/-- A node of the common part at a colour has one lift through both parts. -/
theorem IsCompositeOperation.colourLift_lift (h : IsCompositeOperation oP oQ oc pE qE pc qc)
    (b : ι) (n : ChainNode (E₀ b).chain.operation) :
    colourLift oc b (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b)))) =
      (outerNode (pc b) n).lift oP := by
  rw [outerNode, ← CrossMap.lift_precomp, h.colour_square, CrossMap.lift_postcomp, colourLift,
    ColourChain.node_lift]

end Operations

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {ρ : ModuleOperation.{w}}
  {P Q E : GlobalChain.{u, w} X (hopfGroup k H)} {ι : Type v}
  {B₀ E₀ : ι → ColourChain.{u, w} X (hopfGroup k H)}
  {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
  {oQ : ρ ⟶ Q.operation} {oc : ∀ b, CrossMap ρ (B₀ b).operation} {pE : P ⟶ E} {qE : Q ⟶ E}
  [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))]
  (h : IsCompositeOperation oP oQ oc pE qE pc qc)
  (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))

/-- A bundle on the product of the curve with the test scheme, restricted off all labels, receives
the bundles of the parts at a cut. -/
structure Fits (c : GlobalNode ρ)
    (N : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra))
    (t : MapOver (domainι x (wholeNode ρ)) (topBundle hx) N) : Prop where
  /-- The bundle of the outer part. -/
  outer : ∀ p : GlobalNode P.operation, p.punctured = ∅ → p.lift oP = c →
    ∃ a : MapOver (domainι P.points p) (P.torsor p) N, (topOuter hx p).hom ≫ a.hom = t.hom
  /-- The bundle of the inner part at the module. -/
  inner : ∀ d : GlobalNode Q.operation, d.punctured = ∅ → d.lift oQ = c →
    ∃ a : MapOver (innerι pE qE d) (Q.torsor d) N,
      (topInner hx pE h.middle_whole d).hom ≫ a.hom = t.hom
  /-- The bundle of an inner part at a colour with that of the outer part off its labels. -/
  colour : ∀ (b : ι) (m : ChainNode (B₀ b).chain.operation) (hs : m.support = Set.univ),
    m.punctured = ∅ → colourLift oc b m = c →
      ∃ (a : MapOver (domainι P.points (outerNode (pc b) (puncNode (h.isHecke b))))
          (P.torsor (outerNode (pc b) (puncNode (h.isHecke b)))) N)
        (a' : MapOver (colourι (pc b) (qc b) (h.isHecke b) (h.label_bijective b) m)
          ((B₀ b).chain.torsor m) N),
        (topOuter hx (outerNode (pc b) (puncNode (h.isHecke b)))).hom ≫ a.hom = t.hom ∧
          ((pc b).restriction (puncNode (h.isHecke b))).torsor.hom ≫ a.hom =
            (overlapMap (qc b) (h.isHecke b) (h.label_bijective b) hs).hom ≫ a'.hom ∧
          ∀ (n : ChainNode (E₀ b).chain.operation), n.support = Set.univ → n.punctured = ∅ →
            ∀ (e : n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b))) = m)
              (a₁ : MapOver (domainι P.points (outerNode (pc b) n))
                (P.torsor (outerNode (pc b) n)) N),
              (topOuter hx (outerNode (pc b) n)).hom ≫ a₁.hom = t.hom →
                (ChainPoint.Hom.torsor (ColourChain.Hom.chain (qc b)) n).hom ≫
                  ((B₀ b).chain.restrict e.ge).hom ≫ a'.hom =
                    ((pc b).restriction n).torsor.hom ≫ a₁.hom

omit [IsSmoothProjectiveCurve X.hom] in
/-- A torsor is carried along an isomorphism of bases. -/
theorem exists_pushed {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y W : Over (Spec (CommRingCat.of k))} (e : Y ⟶ W) [IsIso e] (M : SchemeTorsor G Y) :
    ∃ N : SchemeTorsor G W, Nonempty (MapOver e M N) :=
  ⟨M.pullback (inv e),
    ⟨(MapOver.ofPullback M (inv e)).lift (MapOver.idMap M rfl) e (IsIso.hom_inv_id e)⟩⟩

/-- The part of the curve of a cut of the inner part is the whole product. -/
theorem isIso_innerι {d : GlobalNode Q.operation} (hd : d.punctured = ∅) :
    IsIso (innerι pE qE d) := by
  have : IsIso (domainι Q.points d) := GlobalNode.isIso_ι Q.points hd
  have : IsIso (testHom (innerAlgebraMap pE qE)) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map (innerAlgebraMap pE qE).op))
  exact inferInstanceAs (IsIso (_ ≫ _))

omit [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))] in
include h in
/-- The part of the curve off all labels is that of the outer part. -/
theorem isIso_wholeHom : IsIso (wholeHom hx) := by
  refine isIso_domainHom _ fun q hq => ?_
  obtain ⟨j, -, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
  obtain ⟨i, -, rfl⟩ := h.outer_whole.ge (Set.mem_univ j)
  exact ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨i, Set.mem_univ _, rfl⟩,
    by simp [testHom, hx]⟩

variable [IsAlgClosed k]

omit [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))] in
include h in
/-- A map out of a bundle of the outer part is determined off all labels. -/
theorem eq_of_topOuter {p : GlobalNode P.operation} {Y : Over (Spec (CommRingCat.of k))}
    {N : SchemeTorsor (hopfGroup k H) Y} {β : p.domain P.points ⟶ Y}
    {a a' : MapOver β (P.torsor p) N}
    (e : (topOuter hx p).hom ≫ a.hom = (topOuter hx p).hom ≫ a'.hom) : a = a' := by
  have := isIso_wholeHom h hx
  have : IsIso ((P.torsor (wholeNode P.operation)).pullbackFst (wholeHom hx)) :=
    IsPullback.isIso_fst_of_isIso ((P.torsor _).isPullback_pullbackFst _) this
  refine mapOver_eq_of_restrictDomain P.points (le_wholeNode p) (P.restrict (le_wholeNode p))
    ((cancel_epi ((P.torsor (wholeNode P.operation)).pullbackFst (wholeHom hx))).1 ?_)
  exact (Category.assoc _ _ _).symm.trans (e.trans (Category.assoc _ _ _))

/-- At a cut of the outer part its bundle receives those of all parts. -/
theorem exists_fits_of_outer {p : GlobalNode P.operation} (hp : p.punctured = ∅) :
    ∃ N t, Fits h hx (p.lift oP) N t := by
  have : IsIso (domainι P.points p) := GlobalNode.isIso_ι P.points hp
  obtain ⟨N, ⟨a₀⟩⟩ := exists_pushed (domainι P.points p) (P.torsor p)
  refine ⟨N, (topOuter hx p).compOver a₀ (topOuter_base hx p), ⟨fun p' hp' e => ?_,
    fun d hd e => ?_, fun b m hs hm e => ?_⟩⟩
  · obtain rfl := h.outer_injective p' p hp' hp e
    exact ⟨a₀, rfl⟩
  · obtain ⟨em, hem, rfl, rfl⟩ := h.exists_middle p d hp hd e
    have := isIso_liftDomain (GlobalChain.Hom.operation qE) (GlobalChain.Hom.map qE)
      (GlobalChain.Hom.points_eq qE) em
    refine ⟨(middleMap qE pE em).compOver a₀ (middleMap_base' em), ?_⟩
    show _ = (topOuter hx _).hom ≫ a₀.hom
    have hle : em ≤ wholeNode E.operation := le_wholeNode em
    have hn := middleMap_natural (pE := pE) (qE := qE) hle
    rw [topInner_hom]
    show _ ≫ (middleMap qE pE em).hom ≫ a₀.hom = _
    simp only [Category.assoc]
    rw [reassoc_of% hn, middleMap_middleMap_assoc, topOuter_restrict_assoc]
  · obtain ⟨n, hn, hnp, rfl, rfl⟩ := h.exists_colourMiddle b m p hs hm hp e
    have hle : n ≤ puncNode (h.isHecke b) :=
      chainNode_le_of_punctured_eq_univ n hn rfl
    have := isIso_liftDiscHom (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b)))
      (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))
      (ChainPoint.Hom.points_eq (ColourChain.Hom.chain (qc b))) n
    let δ := ChainPoint.liftDiscHom (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b)))
      (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))
      (ChainPoint.Hom.points_eq (ColourChain.Hom.chain (qc b))) n
    have : IsIso (functionsTestHom X δ) := inferInstanceAs (IsIso
      ((algSpec (CommRingCat.of k)).map ((PuncturedDiscData.functionsFunctor.map δ).op)))
    have hbase : (inv (functionsTestHom X δ) ≫ ((pc b).restriction n).base) ≫
        domainι P.points (outerNode (pc b) n) =
        colourι (pc b) (qc b) (h.isHecke b) (h.label_bijective b)
          (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b)))) := by
      rw [Category.assoc]
      refine inv_comp_eq_of_eq _ ?_
      refine discToCurve_eq ?_ ((pc b).restriction n).isDiscToCurve
      have hd := (isDiscToCurve_colourι (pc b) (qc b) (h.isHecke b) (h.label_bijective b)
        (n.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain (qc b))))).functionsTestHom_comp δ
      rwa [show colourAlgebraMap (pc b) (qc b) ≫ δ.map = (pc b).map by
        rw [Category.assoc]
        exact (congrArg ((pc b).map ≫ ·) (IsIso.inv_hom_id _)).trans (Category.comp_id _)] at hd
    have hu : outerNode (pc b) n ≤ outerNode (pc b) (puncNode (h.isHecke b)) :=
      outerNode_mono (pc b) hle rfl
    refine ⟨(P.restrict hu).compOver a₀ (restrictDomain_domainι P.points hu),
      ((inverseMap (ChainPoint.Hom.torsor (ColourChain.Hom.chain (qc b)) n)).comp
        ((pc b).restriction n).torsor).compOver a₀ hbase, ?_, ?_, fun n' hn' hnp' e' a₁ ha₁ => ?_⟩
    · exact topOuter_restrict_assoc hx hu a₀.hom
    · show _ ≫ _ ≫ a₀.hom = (_ ≫ _) ≫ (_ ≫ _) ≫ a₀.hom
      have n₁ := (pc b).naturality hle (n' := puncNode (h.isHecke b)) ⟨⟨0, Nat.succ_pos _⟩, trivial⟩
      have n₂ := ChainPoint.Hom.naturality (ColourChain.Hom.chain (qc b)) hle
      simp only [Category.assoc]
      rw [← reassoc_of% n₁, ← reassoc_of% n₂, comp_inverseMap_assoc]
    · obtain rfl := h.colour_injective b n' n hn' hnp' hn hnp e'
      obtain rfl := eq_of_topOuter h hx (a := a₁) (a' := a₀) ha₁
      show _ ≫ _ ≫ (_ ≫ _) ≫ a₁.hom = _
      rw [show ((B₀ b).chain.restrict e'.ge).hom = 𝟙 _ from (B₀ b).chain.restrict_refl _,
        Category.id_comp, Category.assoc, comp_inverseMap_assoc]

omit [IsAlgClosed k] in
/-- At a cut of the inner part at the module alone its bundle receives those of all parts. -/
theorem exists_fits_of_inner {d : GlobalNode Q.operation} (hd : d.punctured = ∅)
    (hne : ∀ p : GlobalNode P.operation, p.punctured = ∅ → p.lift oP ≠ d.lift oQ) :
    ∃ N t, Fits h hx (d.lift oQ) N t := by
  have := isIso_innerι (pE := pE) (qE := qE) hd
  obtain ⟨N, ⟨a₀⟩⟩ := exists_pushed (innerι pE qE d) (Q.torsor d)
  refine ⟨N, (topInner hx pE h.middle_whole d).compOver a₀ (topInner_base hx pE h.middle_whole d),
    ⟨fun p hp e => absurd e (hne p hp), fun d' hd' e => ?_, fun b m hs hm e => ?_⟩⟩
  · obtain rfl := h.inner_injective d' d hd' hd e
    exact ⟨a₀, rfl⟩
  · obtain ⟨p, hp, hp'⟩ := h.colour_inner b m d hs hm hd e
    exact absurd (hp'.trans e) (hne p hp)

variable [∀ b, IsIso (pc b).map] [Algebra.FiniteType k H]

/-- At a cut of one inner part at a colour alone the glued bundle receives those of all parts. -/
theorem exists_fits_of_colour {b : ι} {m : ChainNode (B₀ b).chain.operation}
    (hs : m.support = Set.univ) (hm : m.punctured = ∅)
    (hne : ∀ p : GlobalNode P.operation, p.punctured = ∅ → p.lift oP ≠ colourLift oc b m) :
    ∃ N t, Fits h hx (colourLift oc b m) N t := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : CompactSpace (X ⊗ testScheme P.algebra).left := by
    have : CompactSpace (testScheme P.algebra).left := inferInstanceAs (CompactSpace (Spec _))
    exact QuasiCompact.compactSpace_of_compactSpace
      (pullback.snd X.hom (testScheme P.algebra).hom)
  obtain ⟨N, a, a', hab⟩ :=
    (hasGlueCharts_colourCut (pc b) (qc b) (h.isHecke b) (h.label_bijective b) hs hm).canGlue
      (isPullback_colourCut (pc b) (qc b) (h.isHecke b) (h.label_bijective b) hs hm)
      ((pc b).restriction (puncNode (h.isHecke b))).torsor
      (overlapMap (qc b) (h.isHecke b) (h.label_bijective b) hs)
  refine ⟨N, (topOuter hx _).compOver a (topOuter_base hx _),
    ⟨fun p hp e => absurd e (hne p hp), fun d hd e => ?_, fun b' m' hs' hm' e => ?_⟩⟩
  · obtain ⟨p, hp, hp'⟩ := h.colour_inner b m d hs hm hd e.symm
    exact absurd hp' (hne p hp)
  · cases h.colour_colour b m b' m' hs hm hs' hm' e.symm hne
    refine ⟨a, a', rfl, hab, fun n _ hn e' => absurd ?_
      (hne (outerNode (pc b) n) ((pc b).lift_punctured_eq_empty hn))⟩
    rw [← h.colourLift_lift, e']

include h in
/-- **At every cut some bundle receives those of all parts.** -/
theorem exists_fits (c : GlobalNode ρ) (hc : c.punctured = ∅) :
    ∃ N t, Fits h hx c N t := by
  by_cases hout : ∃ p : GlobalNode P.operation, p.punctured = ∅ ∧ p.lift oP = c
  · obtain ⟨p, hp, rfl⟩ := hout
    exact exists_fits_of_outer h hx hp
  push Not at hout
  rcases h.cover c hc with ⟨d, hd, rfl⟩ | ⟨p, hp, e⟩ | ⟨b, m, hs, hm, rfl⟩
  · exact exists_fits_of_inner h hx hd hout
  · exact absurd e (hout p hp)
  · exact exists_fits_of_colour h hx hs hm hout

end LanglandsTheory.Segal

end
