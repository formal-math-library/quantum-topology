import Canon.Lemmas.LanglandsTheory.Hecke.Segal.ColourStep

/-!
# The chain of the parts of a composite operation

Bundles at the cuts that fit those of all parts of a composite operation restrict to each other
along every step by one colour, so they make a chain over the composite, and this chain maps to
the outer part.

## Main definitions

* `LanglandsTheory.Segal.partsChain`, `LanglandsTheory.Segal.toOuterChain`

## Main results

* `LanglandsTheory.Segal.restricts_step`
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
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

section Conjugate

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {Y Y' Z Z' : Over (Spec (CommRingCat.of k))} {a : Y' ⟶ Y} {b : Z' ⟶ Z} {f : Y ⟶ Z}
  {f' : Y' ⟶ Z'} [IsIso f'] {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'}
  {Q : SchemeTorsor G Z} {Q' : SchemeTorsor G Z'} (r : MapOver a P' P) (m : MapOver f P Q)
  (m' : MapOver f' P' Q') (w : f' ≫ b = a ≫ f)

/-- A map of bundles conjugated by identifications. -/
def conjugate : MapOver b Q' Q :=
  (inverseMap m').compOver (r.compOver m w.symm) (IsIso.inv_hom_id_assoc f' b)

omit [IsSmoothProjectiveCurve X.hom] in
/-- It commutes with the identifications. -/
theorem comp_conjugate : m'.hom ≫ (conjugate r m m' w).hom = r.hom ≫ m.hom :=
  comp_inverseMap_assoc m' _

omit [IsSmoothProjectiveCurve X.hom] in
/-- It keeps maps from a third bundle that the identifications and the map keep. -/
theorem top_conjugate {V : Over (Spec (CommRingCat.of k))} {S : SchemeTorsor G V}
    {s : S.tot ⟶ P.tot} {s' : S.tot ⟶ P'.tot} {u : S.tot ⟶ Q.tot} {u' : S.tot ⟶ Q'.tot}
    (hr : s' ≫ r.hom = s) (hm : s ≫ m.hom = u) (hm' : s' ≫ m'.hom = u') :
    u' ≫ (conjugate r m m' w).hom = u := by
  rw [← hm', Category.assoc, comp_conjugate, ← Category.assoc, hr, hm]

omit [IsSmoothProjectiveCurve X.hom] in
/-- A map equal to it commutes with the identifications. -/
theorem comp_eq_of_conjugate {q : MapOver b Q' Q} (e : q = conjugate r m m' w) :
    r.hom ≫ m.hom = m'.hom ≫ q.hom :=
  e ▸ (comp_conjugate r m m' w).symm

end Conjugate

/-- A conjugate map of bundles at the nodes keeps the maps from the bundle off all labels. -/
theorem topMap_conjugate {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ρ : ModuleOperation.{w}}
    {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
    {M : SchemeTorsor G ((wholeNode ρ).domain x)}
    {N : GlobalCut ρ → SchemeTorsor G (X ⊗ testScheme R)}
    {t : ∀ c, MapOver (domainι x (wholeNode ρ)) M (N c)} {c c' : GlobalNode ρ}
    {Y Y' : Over (Spec (CommRingCat.of k))} {a : Y' ⟶ Y} {b : c'.domain x ⟶ c.domain x}
    {f : Y ⟶ c.domain x} {f' : Y' ⟶ c'.domain x} [IsIso f'] {P : SchemeTorsor G Y}
    {P' : SchemeTorsor G Y'} (r : MapOver a P' P)
    (m : MapOver f P ((cutBundlesOf N t).nodeTorsor c))
    (m' : MapOver f' P' ((cutBundlesOf N t).nodeTorsor c')) (w : f' ≫ b = a ≫ f)
    {b₀ : (wholeNode ρ).domain x ⟶ Y} {b₀' : (wholeNode ρ).domain x ⟶ Y'}
    {s : MapOver b₀ M P} {s' : MapOver b₀' M P'} (hr : s'.hom ≫ r.hom = s.hom)
    (hm : s.hom ≫ m.hom = ((cutBundlesOf N t).topMap c).hom)
    (hm' : s'.hom ≫ m'.hom = ((cutBundlesOf N t).topMap c').hom) :
    ((cutBundlesOf N t).topMap c').hom ≫ (conjugate r m m' w).hom =
      ((cutBundlesOf N t).topMap c).hom :=
  top_conjugate r m m' w hr hm hm'

/-- A map to a bundle on the product of the curve that extends the identification off all labels
restricts bundles at two nodes. -/
theorem restricts_cutBundlesOf {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {M : SchemeTorsor G ((wholeNode ρ).domain x)}
    {N : GlobalCut ρ → SchemeTorsor G (X ⊗ testScheme R)}
    {t : ∀ c, MapOver (domainι x (wholeNode ρ)) M (N c)} {c c' : GlobalNode ρ} (hle : c ≤ c')
    (r : MapOver (domainι x c') ((cutBundlesOf N t).nodeTorsor c') (N (cutAt c)))
    (hr : ((cutBundlesOf N t).topMap c').hom ≫ r.hom = (t (cutAt c)).hom) :
    (cutBundlesOf N t).Restricts hle :=
  ⟨exists_mapOver_lift (cutBundlesOfMap N t c) r _ (restrictDomain_domainι x hle)
    ((cutBundlesOf N t).topMap c') ((cutBundlesOf N t).topMap c) (restrictDomain_comp x _ _)
    (hr.trans (topMap_cutBundlesOfMap N t c).symm)⟩

/-- The maps of parts of the curve to the lifts commute with restriction. -/
theorem partDomain_restrictDomain {ρ σ : ModuleOperation.{w}} {R R' : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {y : Fin σ.tgt.size → (testScheme R' ⟶ X)}
    (o : ρ ⟶ σ) (φ : R ⟶ R') (hy : ∀ i, y i = testHom φ ≫ x (ModuleOperation.labelMap o i))
    {n n' : GlobalNode σ} (h : n ≤ n') :
    partDomain o φ hy n' ≫ GlobalNode.restrictDomain x (GlobalNode.lift_monotone o h) =
      GlobalNode.restrictDomain y h ≫ partDomain o φ hy n := by
  refine graphsComplement.hom_ext ?_
  simp only [Category.assoc, partDomain_domainι, restrictDomain_domainι]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ X ◁ testHom φ) (restrictDomain_domainι y h))).symm

/-- Restriction in the chain of bundles at the cuts commutes with identifications at the nodes
when it keeps the identifications off all labels. -/
theorem comp_restrict_of_conjugate [IsAlgClosed k] {ρ : ModuleOperation.{w}}
    {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
    {M : SchemeTorsor (hopfGroup k H) ((wholeNode ρ).domain x)}
    {N : GlobalCut ρ → SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
    {t : ∀ c, MapOver (domainι x (wholeNode ρ)) M (N c)} {hstep} {c c' : GlobalNode ρ}
    (hle : c ≤ c') {Y Y' : Over (Spec (CommRingCat.of k))} {a : Y' ⟶ Y} {f : Y ⟶ c.domain x}
    {f' : Y' ⟶ c'.domain x} [IsIso f'] {P : SchemeTorsor (hopfGroup k H) Y}
    {P' : SchemeTorsor (hopfGroup k H) Y'} (r : MapOver a P' P)
    (m : MapOver f P ((cutBundlesOf N t).nodeTorsor c))
    (m' : MapOver f' P' ((cutBundlesOf N t).nodeTorsor c'))
    (w : f' ≫ GlobalNode.restrictDomain x hle = a ≫ f) {b₀ : (wholeNode ρ).domain x ⟶ Y}
    {b₀' : (wholeNode ρ).domain x ⟶ Y'} {s : MapOver b₀ M P} {s' : MapOver b₀' M P'}
    (hr : s'.hom ≫ r.hom = s.hom)
    (hm : s.hom ≫ m.hom = ((cutBundlesOf N t).topMap c).hom)
    (hm' : s'.hom ≫ m'.hom = ((cutBundlesOf N t).topMap c').hom) :
    CommSq r.hom m'.hom m.hom ((cutBundlesOf N t).restrictMap hstep hle).hom :=
  ⟨comp_eq_of_conjugate r m m' w ((cutBundlesOf N t).hom_eq
    ((cutBundlesOf N t).topMap_restrictMap hstep hle) (topMap_conjugate r m m' w hr hm hm'))⟩

/-- A map of chains from maps of bundles at the lifts of nodes in commuting squares with the
restrictions. -/
def homOfSquares {A P : GlobalChain.{u, w} X (hopfGroup k H)} (o : A.operation ⟶ P.operation)
    (φ : A.algebra ⟶ P.algebra)
    (hy : ∀ i, P.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))
    (tor : ∀ n, MapOver (GlobalChain.liftDomain o φ hy n) (P.torsor n) (A.torsor (n.lift o)))
    (nat : ∀ {n n' : GlobalNode P.operation} (h : n ≤ n'), CommSq (P.restrict h).hom (tor n').hom
      (tor n).hom (A.restrict (GlobalNode.lift_monotone o h)).hom) : A ⟶ P where
  operation := o
  map := φ
  points_eq := hy
  torsor := tor
  naturality h := (nat h).w

/-- A map out of the chain of bundles at the cuts from identifications at the lifts of the nodes
of a part in commuting squares with the restrictions. -/
def homOfNodeMaps [IsAlgClosed k] {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} (T : CutBundles X (hopfGroup k H) ρ R x) (hstep)
    {P : GlobalChain.{u, w} X (hopfGroup k H)} (o : ρ ⟶ P.operation) (φ : R ⟶ P.algebra)
    (hy : ∀ i, P.points i = testHom φ ≫ x (ModuleOperation.labelMap o i))
    (tor : ∀ n, MapOver (partDomain o φ hy n) (P.torsor n) (T.nodeTorsor (n.lift o)))
    (nat : ∀ {n n' : GlobalNode P.operation} (h : n ≤ n'), CommSq (P.restrict h).hom (tor n').hom
      (tor n).hom (T.restrictMap hstep (GlobalNode.lift_monotone o h)).hom) :
    T.toChain hstep ⟶ P :=
  homOfSquares (A := T.toChain hstep) o φ hy tor nat

variable [IsAlgClosed k] {ρ : ModuleOperation.{w}} {P Q E : GlobalChain.{u, w} X (hopfGroup k H)}
  {ι : Type v} {B₀ E₀ : ι → ColourChain.{u, w} X (hopfGroup k H)}
  {x : Fin ρ.tgt.size → (testScheme P.algebra ⟶ X)} {oP : ρ ⟶ P.operation}
  {oQ : ρ ⟶ Q.operation} {oc : ∀ b, CrossMap ρ (B₀ b).operation} {pE : P ⟶ E} {qE : Q ⟶ E}
  [IsIso (GlobalChain.Hom.map pE)] [IsIso (GlobalChain.Hom.map qE)]
  {pc : ∀ b, CrossChain P (E₀ b)} {qc : ∀ b, B₀ b ⟶ E₀ b}
  [∀ b, IsIso (ChainPoint.Hom.map (ColourChain.Hom.chain (qc b)))] [∀ b, IsIso (pc b).map]
  (h : IsCompositeOperation oP oQ oc pE qE pc qc)
  (hx : ∀ i, P.points i = x (ModuleOperation.labelMap oP i))
  {N : GlobalCut ρ → SchemeTorsor (hopfGroup k H) (X ⊗ testScheme P.algebra)}
  {t : ∀ c, MapOver (domainι x (wholeNode ρ)) (topBundle hx) (N c)}
  (hN : ∀ c : GlobalCut ρ, Fits h hx c.1 (N c) (t c))

/-- The bundle of the outer part at a node, at its lift. -/
def outerNodeMap (p : GlobalNode P.operation) :
    MapOver (partDomain oP (𝟙 _) (outerPoints hx) p) (P.torsor p)
      ((cutBundlesOf N t).nodeTorsor (p.lift oP)) :=
  (exists_outerNodeMap h hx hN p).choose

omit [IsAlgClosed k] [∀ b, IsIso (pc b).map] in
/-- It keeps the identifications off all labels. -/
theorem topOuter_outerNodeMap (p : GlobalNode P.operation) :
    (topOuter hx p).hom ≫ (outerNodeMap h hx hN p).hom =
      ((cutBundlesOf N t).topMap (p.lift oP)).hom :=
  (exists_outerNodeMap h hx hN p).choose_spec

/-- The bundle of the inner part at the module at a node, at its lift. -/
def innerNodeMap (d : GlobalNode Q.operation) :
    MapOver (partDomain oQ (innerAlgebraMap pE qE) (innerPoints h hx) d) (Q.torsor d)
      ((cutBundlesOf N t).nodeTorsor (d.lift oQ)) :=
  (exists_innerNodeMap h hx hN d).choose

omit [IsAlgClosed k] [∀ b, IsIso (pc b).map] in
/-- It keeps the identifications off all labels. -/
theorem topInner_innerNodeMap (d : GlobalNode Q.operation) :
    (topInner hx pE h.middle_whole d).hom ≫ (innerNodeMap h hx hN d).hom =
      ((cutBundlesOf N t).topMap (d.lift oQ)).hom :=
  (exists_innerNodeMap h hx hN d).choose_spec

include h hN in
omit [IsAlgClosed k] [∀ b, IsIso (pc b).map] in
/-- The restriction of the outer part identifies the bundles at the lifts of its nodes. -/
theorem exists_outerRestrict {p p' : GlobalNode P.operation} (hp : p ≤ p')
    [IsIso (partDomain oP (𝟙 _) (outerPoints hx) p')] :
    (cutBundlesOf N t).Restricts (GlobalNode.lift_monotone oP hp) :=
  ⟨_, topMap_conjugate (P.restrict hp) (outerNodeMap h hx hN p) (outerNodeMap h hx hN p')
    (partDomain_restrictDomain oP (𝟙 _) (outerPoints hx) hp) (topOuter_restrict hx hp)
    (topOuter_outerNodeMap h hx hN p) (topOuter_outerNodeMap h hx hN p')⟩

include h hN in
omit [IsAlgClosed k] [∀ b, IsIso (pc b).map] in
/-- The restriction of the inner part identifies the bundles at the lifts of its nodes. -/
theorem exists_innerRestrict {d d' : GlobalNode Q.operation} (hd : d ≤ d')
    [IsIso (partDomain oQ (innerAlgebraMap pE qE) (innerPoints h hx) d')] :
    (cutBundlesOf N t).Restricts (GlobalNode.lift_monotone oQ hd) :=
  ⟨_, topMap_conjugate (Q.restrict hd) (innerNodeMap h hx hN d) (innerNodeMap h hx hN d')
    (partDomain_restrictDomain oQ (innerAlgebraMap pE qE) (innerPoints h hx) hd)
    (topInner_restrict hx pE h.middle_whole hd)
    (topInner_innerNodeMap h hx hN d) (topInner_innerNodeMap h hx hN d')⟩

include h hN in
/-- A restriction of nodes at one colour identifies the bundles at their lifts. -/
theorem exists_colourLiftRestrict (b : ι) {m m' : ChainNode (B₀ b).chain.operation}
    (hs : m.support = Set.univ) (hs' : m'.support = Set.univ) (hm : m ≤ m')
    (hle : colourLift oc b m ≤ colourLift oc b m') : (cutBundlesOf N t).Restricts hle :=
  (exists_colourRestrict h hx hN b hs hs' hm).elim fun r hr =>
    restricts_cutBundlesOf hle r hr.1

include h hN in
/-- A step by one colour restricts bundles. -/
theorem restricts_step (c n : GlobalNode ρ) (hle : c ≤ n) (a : Fin ρ.src.points.index.card)
    (hc : c.punctured = ∅) (ha : a ∉ c.inputs) (hn : n.inputs = insert a c.inputs)
    (hj : n.punctured = {j | ModuleOperation.Reaches ρ a j}) :
    (cutBundlesOf N t).Restricts hle := by
  rcases h.step c n a hc ha hn hj with ⟨d, d', hd, -, rfl, rfl⟩ | ⟨p, p', hp, -, rfl, rfl⟩ |
    ⟨b, m, m', hm, hs, -, hs', rfl, rfl⟩
  · have := isIso_partDomain oQ (innerAlgebraMap pE qE) (innerPoints h hx) d'
    exact exists_innerRestrict h hx hN hd
  · have := isIso_partDomain oP (𝟙 _) (outerPoints hx) p'
    exact exists_outerRestrict h hx hN hp
  · exact exists_colourLiftRestrict h hx hN b hs hs' hm hle

/-- **The chain of the parts.** -/
abbrev partsChain : GlobalChain.{u, w} X (hopfGroup k H) :=
  (cutBundlesOf N t).toChain (restricts_step h hx hN)

/-- The bundles of the outer part at the lifts of its nodes commute with restriction. -/
theorem naturality_outerNodeMap {p p' : GlobalNode P.operation} (hp : p ≤ p')
    [IsIso (partDomain oP (𝟙 _) (outerPoints hx) p')] :
    CommSq (P.restrict hp).hom (outerNodeMap h hx hN p').hom (outerNodeMap h hx hN p).hom
      ((cutBundlesOf N t).restrictMap (restricts_step h hx hN)
        (GlobalNode.lift_monotone oP hp)).hom :=
  comp_restrict_of_conjugate (GlobalNode.lift_monotone oP hp) (P.restrict hp)
    (outerNodeMap h hx hN p) (outerNodeMap h hx hN p')
    (partDomain_restrictDomain oP (𝟙 _) (outerPoints hx) hp)
    (topOuter_restrict hx hp) (topOuter_outerNodeMap h hx hN p) (topOuter_outerNodeMap h hx hN p')

/-- Its map to the outer part. -/
def toOuterChain : partsChain h hx hN ⟶ P :=
  homOfNodeMaps (cutBundlesOf N t) (restricts_step h hx hN) oP (𝟙 _) (outerPoints hx)
    (outerNodeMap h hx hN) fun {_ p'} hp =>
      have := isIso_partDomain oP (𝟙 _) (outerPoints hx) p'
      naturality_outerNodeMap h hx hN hp

end LanglandsTheory.Segal

end
