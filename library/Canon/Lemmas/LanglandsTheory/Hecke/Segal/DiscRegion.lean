import Canon.LanglandsStatement.CrossChain
import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeDomains

/-!
# The punctured discs of nodes in the parts of the curve

Let a chain on the curve map to one on discs.  The inverse image in the disc around all labels of
the part of the curve of a node with some of them punctured is the disc punctured at these.

## Main results

* `LanglandsTheory.Segal.isPullback_restriction`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Segal

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- For fixed points and algebra the restriction of discs with more punctures lies over the
inclusions in the disc. -/
theorem restrict_comp_toDisc {R : CommAlgCat.{u} k} {s p q : Finset (testScheme R ⟶ X)}
    {hp : p ⊆ s} {hq : q ⊆ s}
    (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩) (hf : f.map = 𝟙 R)
    {i : Spec (discRing (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple) ⟶
      pullback X.hom (testScheme R).hom}
    (hi : IsDiscInclusion (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple i) :
    functionsTestHom X f ≫ PuncturedDiscData.toDisc hi =
      PuncturedDiscData.toDisc (D := (⟨R, s, q, hq⟩ : PuncturedDiscData X)) hi := by
  have hid : Spec.map (PuncturedDiscData.isSubtuple f).discMap = 𝟙 _ := by
    rw [(PuncturedDiscData.isSubtuple f).discMap_id
      (by rw [hf]; exact PuncturedDiscData.testHom_id R), Spec.map_id]
  refine Over.OverMorphism.ext ?_
  show Spec.map (PuncturedDiscData.functionsMap f) ≫ _ = _
  refine (IsAffineOpen.SpecMap_appLE_fromSpec
    (Spec.map (PuncturedDiscData.isSubtuple f).discMap)
    (hi.isAffineOpen_puncturedAt (I := {r // r ∈ s})
      (⟨R, s, p, hp⟩ : PuncturedDiscData X).puncturedLabels)
    (hi.isAffineOpen_puncturedAt (I := {r // r ∈ s})
      (⟨R, s, q, hq⟩ : PuncturedDiscData X).puncturedLabels)
    (PuncturedDiscData.puncturedAt_le f)).trans ?_
  rw [hid]
  exact Category.comp_id _

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (v : CrossChain A B)
  {m e : ChainNode B.chain.operation}

omit [IsAlgClosed k] in
/-- The puncture of the lift of a node gives the points of its punctured labels. -/
theorem mem_pointsAt_punctured_iff (q : testScheme B.chain.algebra ⟶ X) :
    q ∈ ChainNode.pointsAt B.chain.points e.punctured ↔
      ∃ p ∈ (v.operation.lift (B.node e)).puncturedPoints A.points,
        testHom v.map ≫ p = q := by
  have hlab : ∀ j, ∃ i, B.label i = j := by
    obtain ⟨τ, c, hc⟩ := B
    obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := c
    dsimp only at hc
    subst hc
    exact fun j => ⟨j, rfl⟩
  constructor
  · intro hq
    obtain ⟨j, hj, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨i, rfl⟩ := hlab j
    exact ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨_, ⟨i, B.mem_node_punctured.2 hj, rfl⟩, rfl⟩,
      (v.points_eq i).symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (ChainNode.mem_pointsAt _).2 ⟨_, B.mem_node_punctured.1 hi, v.points_eq i⟩

variable (hms : m.support = Set.univ) (hm : m.punctured = ∅) (h : m ≤ e)
  (hle : v.operation.lift (B.node m) ≤ v.operation.lift (B.node e))

include hms hm in
/-- The part of the disc over the curve off the punctured points of a node around all labels is
the disc of that node. -/
theorem isPullback_restriction (hes : e.support = Set.univ) :
    IsPullback (v.restriction e).base (functionsTestHom X (ChainNode.discHom B.chain.disjoint h))
      (GlobalNode.restrictDomain A.points hle) (v.restriction m).base := by
  obtain ⟨s, p, U, hh, hps, hU, hUc⟩ := e
  obtain rfl : s = Set.univ := hes
  obtain ⟨sm, pm, Um, hhm, hpsm, hUm, hUmc⟩ := m
  obtain rfl : sm = Set.univ := hms
  obtain rfl : pm = ∅ := hm
  set d := ChainNode.discHom B.chain.disjoint h
  obtain ⟨i, hi, hb⟩ := exists_eq_toDisc_comp
    (v.restriction ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).isDiscToCurve
  obtain ⟨i', hi', hb'⟩ := exists_eq_toDisc_comp
    (v.restriction ⟨Set.univ, p, U, hh, hps, hU, hUc⟩).isDiscToCurve
  obtain rfl : i = i' := hi.unique hi'
  have hd := restrict_comp_toDisc (X := X) d rfl hi
  have hres : IsOpenImmersion (GlobalNode.restrictDomain A.points hle).left := by
    obtain ⟨_, _, hg⟩ := exists_hasGlueCharts_restrictDomain A.points hle
    exact hg.1
  have : IsOpenImmersion (functionsTestHom X d).left := by
    have : IsOpenImmersion ((functionsTestHom X d).left ≫ (PuncturedDiscData.toDisc hi).left) := by
      rw [← Over.comp_left, hd]
      infer_instance
    exact IsOpenImmersion.of_comp _ (PuncturedDiscData.toDisc hi).left
  refine (isPullback_of_preimage (q := (v.restriction _).base)
    (graphsComplement.hom_ext ?_) fun z y hy => ?_).flip
  · rw [Category.assoc, Category.assoc, restrictDomain_domainι, hb]
    refine Eq.trans ?_ hb'.symm
    rw [← hd]
    simp only [Category.assoc]
  · let φ : {q // q ∈ ChainNode.pointsAt B.chain.points p} →
        {q // q ∈ (ChainNode.disc B.chain.points
          ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).points} :=
      fun q => ⟨q.1, (ChainNode.disc B.chain.points
        ⟨Set.univ, p, U, hh, hps, hU, hUc⟩).punctured_subset q.2⟩
    have hz : (PuncturedDiscData.toDisc hi).left z ∈ i ⁻¹ᵁ graphsComplementOpens
        ((ChainNode.disc B.chain.points ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).tuple ∘ φ) := by
      show i ((PuncturedDiscData.toDisc hi).left z) ∈ graphsComplementOpens
        ((ChainNode.disc B.chain.points ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).tuple ∘ φ)
      rw [mem_graphsComplementOpens]
      rintro ⟨q, hq⟩ hmemq
      obtain ⟨a, ha, rfl⟩ := (mem_pointsAt_punctured_iff v
        (e := ⟨Set.univ, p, U, hh, hps, hU, hUc⟩) q).1 hq
      have hy' : (X ◁ testHom v.map).left (i ((PuncturedDiscData.toDisc hi).left z)) ∈
          graphsComplementOpens (fun r : {r // r ∈ (v.operation.lift (B.node
            ⟨Set.univ, p, U, hh, hps, hU, hUc⟩)).puncturedPoints A.points} => r.1) := by
        have e1 := congrArg (fun t => t.left z) hb
        have e2 := congrArg (fun t => t.left y) (restrictDomain_domainι A.points hle)
        simp only [Over.comp_left, Scheme.Hom.comp_apply] at e1 e2
        rw [show i ((PuncturedDiscData.toDisc hi).left z) =
          (discTupleOverι i).left ((PuncturedDiscData.toDisc hi).left z) from rfl, ← e1, ← hy]
        exact e2 ▸ y.2
      change i ((PuncturedDiscData.toDisc hi).left z) ∈ (X ◁ testHom v.map).left ⁻¹ᵁ
        graphsComplementOpens (fun r : {r // r ∈ (v.operation.lift (B.node
          ⟨Set.univ, p, U, hh, hps, hU, hUc⟩)).puncturedPoints A.points} => r.1) at hy'
      rw [preimage_graphsComplementOpens, mem_graphsComplementOpens] at hy'
      exact hy' ⟨a, ha⟩ hmemq
    rw [hi.preimage_graphsComplementOpens] at hz
    have hr : (PuncturedDiscData.toDisc hi).left z ∈ (PuncturedDiscData.toDisc
        (D := ChainNode.disc B.chain.points ⟨Set.univ, p, U, hh, hps, hU, hUc⟩)
          hi).left.opensRange := by
      rw [PuncturedDiscData.opensRange_toDisc]
      refine Eq.mp (congrArg (fun S => (PuncturedDiscData.toDisc hi).left z ∈ puncturedAt
        (ChainNode.disc B.chain.points ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).tuple S) ?_) hz
      exact Set.ext fun r => ⟨fun ⟨q, e⟩ => ⟨⟨φ q, q.2⟩, e⟩,
        fun ⟨q, e⟩ => ⟨⟨q.1.1, q.2⟩, e⟩⟩
    obtain ⟨z', hz'⟩ := hr
    refine ⟨z', (PuncturedDiscData.toDisc hi).left.isOpenEmbedding.injective ?_⟩
    refine Eq.trans ?_ hz'
    rw [← hd, Over.comp_left, Scheme.Hom.comp_apply]

omit [IsAlgClosed k] in
include hms in
/-- When all labels are punctured at a node, the points off the graphs of the labels of the disc
are those over the part of the curve of the node. -/
theorem mem_graphsComplementOpens_iff (he : e.punctured = Set.univ)
    (z : (X ⊗ testScheme B.chain.algebra).left) :
    z ∈ graphsComplementOpens (m.disc B.chain.points).tuple ↔
      (X ◁ testHom v.map).left z ∈ graphsComplementOpens
        (fun p : {p // p ∈ (v.operation.lift (B.node e)).puncturedPoints A.points} => p.1) := by
  have hq (q) : q ∈ (m.disc B.chain.points).points ↔
      ∃ p ∈ (v.operation.lift (B.node e)).puncturedPoints A.points, testHom v.map ≫ p = q := by
    refine Iff.trans ?_ (mem_pointsAt_punctured_iff v q)
    show q ∈ ChainNode.pointsAt B.chain.points m.support ↔ _
    rw [hms, he]
  change _ ↔ z ∈ (X ◁ testHom v.map).left ⁻¹ᵁ graphsComplementOpens _
  rw [preimage_graphsComplementOpens, mem_graphsComplementOpens, mem_graphsComplementOpens]
  exact ⟨fun hz ⟨p, hp⟩ => hz ⟨_, (hq _).2 ⟨p, hp, rfl⟩⟩, fun hz ⟨q, hmem⟩ => by
    obtain ⟨p, hp, rfl⟩ := (hq q).1 hmem
    exact hz ⟨p, hp⟩⟩

include hms hm in
/-- The part of the curve off all labels and the disc around them are charts for gluing in the
part of a node with no puncture. -/
theorem hasGlueCharts_restriction [IsIso v.map] (he : e.punctured = Set.univ) :
    HasGlueCharts (GlobalNode.restrictDomain A.points hle) (v.restriction m).base := by
  obtain ⟨i, hi, hb⟩ := exists_eq_toDisc_comp (v.restriction m).isDiscToCurve
  have := isIso_toDisc hi (Finset.eq_empty_of_forall_notMem fun q hq => by
    obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact (Set.ext_iff.1 hm j).1 hj)
  have : IsIso ((Over.forget (Spec (CommRingCat.of k))).map (PuncturedDiscData.toDisc hi)) :=
    inferInstanceAs (IsIso (PuncturedDiscData.toDisc hi).left)
  have : IsIso (PuncturedDiscData.toDisc hi) :=
    isIso_of_reflects_iso _ (Over.forget (Spec (CommRingCat.of k)))
  have : IsIso (domainι A.points (v.operation.lift (B.node m))) :=
    GlobalNode.isIso_ι A.points (v.lift_punctured_eq_empty hm)
  have : IsIso (testHom v.map) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map v.map.op))
  have : IsIso (X ◁ testHom v.map) := inferInstance
  let c : (v.operation.lift (B.node m)).domain A.points ⟶ X ⊗ testScheme B.chain.algebra :=
    domainι A.points (v.operation.lift (B.node m)) ≫ inv (X ◁ testHom v.map)
  have : IsIso c := inferInstanceAs (IsIso (_ ≫ _))
  have : IsOpenImmersion c.left := inferInstance
  have hres : IsOpenImmersion (GlobalNode.restrictDomain A.points hle).left := by
    obtain ⟨_, _, hg⟩ := exists_hasGlueCharts_restrictDomain A.points hle
    exact hg.1
  have hc (y) : (X ◁ testHom v.map).left
      ((GlobalNode.restrictDomain A.points hle ≫ c).left y) =
        (domainι A.points (v.operation.lift (B.node e))).left y := by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Category.assoc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id, restrictDomain_domainι]
  let p : (v.operation.lift (B.node e)).domain A.points ⟶
      graphsComplement (m.disc B.chain.points).tuple :=
    Over.homMk (IsOpenImmersion.lift (graphsComplementι (m.disc B.chain.points).tuple).left
      (GlobalNode.restrictDomain A.points hle ≫ c).left (by
        rintro _ ⟨y, rfl⟩
        refine (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2
          ((mem_graphsComplementOpens_iff v hms he _).2 ?_)
        rw [hc]
        exact y.2))
      ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
        (Over.w (GlobalNode.restrictDomain A.points hle ≫ c)))
  refine (hi.hasGlueCharts (exists_regular_equation (R := B.chain.algebra)
    (m.disc B.chain.points).tuple)).of_isPullback (c₀ := c) (pU := p)
    (isPullback_of_preimage (Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)).symm
      fun z y hy => ?_).flip
    (pD := PuncturedDiscData.toDisc hi) (IsPullback.of_horiz_isIso ⟨?_⟩)
  · have hz := (mem_graphsComplementOpens_iff v hms he _).1
      (show c.left z ∈ graphsComplementOpens (m.disc B.chain.points).tuple by
        rw [← hy]; exact y.2)
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id] at hz
    refine ⟨⟨_, hz⟩, (domainι A.points (v.operation.lift (B.node m))).left.isOpenEmbedding.injective
      ?_⟩
    exact congrArg (fun t => t.left ⟨_, hz⟩) (restrictDomain_domainι A.points hle)
  · show _ = (v.restriction m).base ≫ domainι A.points _ ≫ inv (X ◁ testHom v.map)
    rw [← Category.assoc, hb, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end LanglandsTheory.Segal

end
