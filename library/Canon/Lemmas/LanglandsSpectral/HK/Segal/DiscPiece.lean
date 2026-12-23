import Canon.LanglandsStatement.CrossChain
import Canon.LanglandsStatement.DetRatio
import Canon.Lemmas.LanglandsSpectral.HK.DiscGraphs
import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeDomains

/-!
# The disc under a map to a chain on discs is a piece of the curve

Let a chain on the curve map to one on discs along an isomorphism of algebras.  The part of the
curve off the graphs of all labels of the discs and the disc around all of them have gluing charts
in the whole curve, and meet in the punctured disc.

## Main results

* `LanglandsSpectral.functionsTestHom_toDisc`
* `LanglandsSpectral.hasGlueCharts_discPiece`, `LanglandsSpectral.isPullback_discPiece`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement
open BeilinsonDrinfeldGrassmannian (HasGlueCharts isPullback_of_preimage)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- With the points and the algebra unchanged, restriction of punctured discs is the inclusion of
their affine schemes in the disc. -/
theorem functionsTestHom_toDisc {R : CommAlgCat.{u} k} {s p q : Finset (testScheme R ⟶ X)}
    {hp : p ⊆ s} {hq : q ⊆ s}
    (f : (⟨R, s, p, hp⟩ : PuncturedDiscData X) ⟶ ⟨R, s, q, hq⟩) (hf : f.map = 𝟙 R)
    {i : Spec (discRing (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple) ⟶
      pullback X.hom (testScheme R).hom}
    (hi : IsDiscInclusion (⟨R, s, p, hp⟩ : PuncturedDiscData X).tuple i) :
    functionsTestHom X f ≫ PuncturedDiscData.toDisc hi =
      PuncturedDiscData.toDisc (D := (⟨R, s, q, hq⟩ : PuncturedDiscData X)) hi := by
  refine Over.OverMorphism.ext ?_
  show Spec.map (PuncturedDiscData.functionsMap f) ≫ _ = _
  refine (IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map (PuncturedDiscData.isSubtuple f).discMap)
    (hi.isAffineOpen_puncturedAt (I := {r // r ∈ s})
      (⟨R, s, p, hp⟩ : PuncturedDiscData X).puncturedLabels)
    (hi.isAffineOpen_puncturedAt (I := {r // r ∈ s})
      (⟨R, s, q, hq⟩ : PuncturedDiscData X).puncturedLabels)
    (PuncturedDiscData.puncturedAt_le f)).trans ?_
  rw [(PuncturedDiscData.isSubtuple f).discMap_id
    (by rw [hf]; exact PuncturedDiscData.testHom_id R), Spec.map_id]
  exact Category.comp_id _

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {A : GlobalChain.{u, w} X G} {B : ColourChain.{u, w} X G} (v : CrossChain A B)
  {m e : ChainNode B.chain.operation}

omit [IsAlgClosed k] in
/-- The puncture of the lift of a node around all labels with all punctured gives their points. -/
theorem mem_pointsAt_univ_iff (he : e.punctured = Set.univ) (q : testScheme B.chain.algebra ⟶ X) :
    q ∈ ChainNode.pointsAt B.chain.points Set.univ ↔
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
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    obtain ⟨i, rfl⟩ := hlab j
    refine ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨_, ⟨i, ?_, rfl⟩, rfl⟩, (v.points_eq i).symm⟩
    rw [B.mem_node_punctured, he]
    exact Set.mem_univ _
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨_, ⟨i, -, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (ChainNode.mem_pointsAt _).2 ⟨_, Set.mem_univ _, v.points_eq i⟩

variable [IsIso v.map]
  (hms : m.support = Set.univ) (hm : m.punctured = ∅) (he : e.punctured = Set.univ) (h : m ≤ e)
  (hle : v.operation.lift (B.node m) ≤ v.operation.lift (B.node e))

include hms hm he in
/-- The part of the curve off all labels of the discs and the disc around them have gluing
charts in the whole curve. -/
theorem hasGlueCharts_discPiece :
    HasGlueCharts (GlobalNode.restrictDomain A.points hle) (v.restriction m).base := by
  obtain ⟨i, hi, hb⟩ := exists_eq_toDisc_comp (v.restriction m).isDiscToCurve
  have hp : (m.disc B.chain.points).punctured = ∅ := by
    simp only [hm]
    exact Finset.eq_empty_of_forall_notMem fun q hq => by
      obtain ⟨j, hj, -⟩ := (ChainNode.mem_pointsAt _).1 hq
      exact hj
  have := isIso_toDisc hi hp
  have : IsIso ((Over.forget (Spec (CommRingCat.of k))).map (PuncturedDiscData.toDisc hi)) :=
    inferInstanceAs (IsIso (PuncturedDiscData.toDisc hi).left)
  have : IsIso (PuncturedDiscData.toDisc hi) :=
    isIso_of_reflects_iso _ (Over.forget (Spec (CommRingCat.of k)))
  have hc : (v.operation.lift (B.node m)).punctured = ∅ := v.lift_punctured_eq_empty hm
  have : IsIso (domainι A.points (v.operation.lift (B.node m))) :=
    GlobalNode.isIso_ι A.points hc
  have : IsIso (testHom v.map) :=
    inferInstanceAs (IsIso ((algSpec (CommRingCat.of k)).map v.map.op))
  let a : X ⊗ testScheme B.chain.algebra ⟶ X ⊗ testScheme A.algebra := X ◁ testHom v.map
  have : IsIso a := inferInstanceAs (IsIso (X ◁ testHom v.map))
  let c₀ := domainι A.points (v.operation.lift (B.node m)) ≫ inv a
  have : IsIso c₀ := inferInstanceAs (IsIso (_ ≫ _))
  have hres : IsOpenImmersion (GlobalNode.restrictDomain A.points hle).left := by
    obtain ⟨_, _, hg⟩ := exists_hasGlueCharts_restrictDomain A.points hle
    exact hg.1
  have hrc : GlobalNode.restrictDomain A.points hle ≫ c₀ =
      domainι A.points (v.operation.lift (B.node e)) ≫ inv a := by
    rw [← Category.assoc, restrictDomain_domainι]
  have hpts : ∀ q : testScheme B.chain.algebra ⟶ X, q ∈ (m.disc B.chain.points).points ↔
      ∃ p ∈ (v.operation.lift (B.node e)).puncturedPoints A.points, testHom v.map ≫ p = q := by
    intro q
    show q ∈ ChainNode.pointsAt B.chain.points m.support ↔ _
    rw [hms]
    exact mem_pointsAt_univ_iff v he q
  have hmem : ∀ z : (X ⊗ testScheme B.chain.algebra).left,
      z ∈ graphsComplementOpens (m.disc B.chain.points).tuple ↔ a.left z ∈ graphsComplementOpens
        (fun p : {p // p ∈ (v.operation.lift (B.node e)).puncturedPoints A.points} => p.1) := by
    intro z
    change _ ↔ z ∈ (X ◁ testHom v.map).left ⁻¹ᵁ graphsComplementOpens
      (fun p : {p // p ∈ (v.operation.lift (B.node e)).puncturedPoints A.points} => p.1)
    rw [preimage_graphsComplementOpens, mem_graphsComplementOpens, mem_graphsComplementOpens]
    constructor
    · rintro hz ⟨p, hp⟩
      exact hz ⟨testHom v.map ≫ p, (hpts _).2 ⟨p, hp, rfl⟩⟩
    · rintro hz ⟨q, hq⟩
      obtain ⟨p, hp, rfl⟩ := (hpts q).1 hq
      exact hz ⟨p, hp⟩
  have hinv : ∀ y : (X ⊗ testScheme A.algebra).left, a.left ((inv a).left y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsIso.inv_hom_id]
    rfl
  have hrange : Set.range (GlobalNode.restrictDomain A.points hle ≫ c₀).left ⊆
      Set.range (graphsComplementι (m.disc B.chain.points).tuple).left := by
    rintro _ ⟨y, rfl⟩
    refine (Set.ext_iff.1 (Scheme.Opens.range_ι _) _).2 ((hmem _).2 ?_)
    rw [hrc, Over.comp_left, Scheme.Hom.comp_apply, hinv]
    exact y.2
  let pU : (v.operation.lift (B.node e)).domain A.points ⟶
      graphsComplement (m.disc B.chain.points).tuple :=
    Over.homMk (IsOpenImmersion.lift (graphsComplementι (m.disc B.chain.points).tuple).left
      (GlobalNode.restrictDomain A.points hle ≫ c₀).left hrange)
      ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
        (Over.w (GlobalNode.restrictDomain A.points hle ≫ c₀)))
  have hpU : pU ≫ graphsComplementι _ = GlobalNode.restrictDomain A.points hle ≫ c₀ :=
    Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
  have : IsOpenImmersion c₀.left := inferInstance
  refine (hi.hasGlueCharts (exists_regular_equation (R := B.chain.algebra)
    (m.disc B.chain.points).tuple)).of_isPullback (c₀ := c₀) (pU := pU)
    (isPullback_of_preimage hpU.symm fun z y hy => ?_).flip
    (pD := PuncturedDiscData.toDisc hi) (IsPullback.of_horiz_isIso ⟨?_⟩)
  · have hz := (hmem (c₀.left z)).1 (by rw [← hy]; exact y.2)
    rw [Over.comp_left, Scheme.Hom.comp_apply, hinv] at hz
    refine ⟨⟨(domainι A.points (v.operation.lift (B.node m))).left z, hz⟩, ?_⟩
    refine (domainι A.points (v.operation.lift (B.node m))).left.isOpenEmbedding.injective ?_
    exact congrArg (fun t => t.left ⟨_, hz⟩) (restrictDomain_domainι A.points hle)
  · show _ = (v.restriction m).base ≫ domainι A.points _ ≫ inv a
    rw [← Category.assoc, hb, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

omit [IsIso v.map] in
include hms hm he in
/-- They meet in the punctured disc. -/
theorem isPullback_discPiece :
    IsPullback (v.restriction e).base (functionsTestHom X (ChainNode.discHom B.chain.disjoint h))
      (GlobalNode.restrictDomain A.points hle) (v.restriction m).base := by
  obtain ⟨s, p, U, hh, hps, hU, hUc⟩ := e
  obtain rfl : p = Set.univ := he
  obtain rfl : s = Set.univ := Set.univ_subset_iff.1 hps
  obtain ⟨sm, pm, Um, hhm, hpsm, hUm, hUmc⟩ := m
  obtain rfl : sm = Set.univ := hms
  obtain rfl : pm = ∅ := hm
  set d := ChainNode.discHom B.chain.disjoint h
  obtain ⟨i, hi, hb⟩ := exists_eq_toDisc_comp
    (v.restriction ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).isDiscToCurve
  obtain ⟨i', hi', hb'⟩ := exists_eq_toDisc_comp
    (v.restriction ⟨Set.univ, Set.univ, U, hh, hps, hU, hUc⟩).isDiscToCurve
  obtain rfl : i = i' := hi.unique hi'
  have hd := functionsTestHom_toDisc (X := X) d rfl hi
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
  · have hz : (PuncturedDiscData.toDisc hi).left z ∈ i ⁻¹ᵁ graphsComplementOpens
        ((ChainNode.disc B.chain.points ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).tuple ∘
          fun r => r) := by
      show i ((PuncturedDiscData.toDisc hi).left z) ∈ graphsComplementOpens
        ((ChainNode.disc B.chain.points ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).tuple ∘
          fun r => r)
      rw [mem_graphsComplementOpens]
      rintro ⟨q, hq⟩ hmemq
      obtain ⟨a, ha, rfl⟩ := (mem_pointsAt_univ_iff v
        (e := ⟨Set.univ, Set.univ, U, hh, hps, hU, hUc⟩) rfl q).1 hq
      have hy' : (X ◁ testHom v.map).left (i ((PuncturedDiscData.toDisc hi).left z)) ∈
          graphsComplementOpens (fun r : {r // r ∈ (v.operation.lift (B.node
            ⟨Set.univ, Set.univ, U, hh, hps, hU, hUc⟩)).puncturedPoints A.points} => r.1) := by
        have e1 := congrArg (fun t => t.left z) hb
        have e2 := congrArg (fun t => t.left y) (restrictDomain_domainι A.points hle)
        simp only [Over.comp_left, Scheme.Hom.comp_apply] at e1 e2
        rw [show i ((PuncturedDiscData.toDisc hi).left z) =
          (discTupleOverι i).left ((PuncturedDiscData.toDisc hi).left z) from rfl, ← e1, ← hy]
        exact e2 ▸ y.2
      change i ((PuncturedDiscData.toDisc hi).left z) ∈ (X ◁ testHom v.map).left ⁻¹ᵁ
        graphsComplementOpens (fun r : {r // r ∈ (v.operation.lift (B.node
          ⟨Set.univ, Set.univ, U, hh, hps, hU, hUc⟩)).puncturedPoints A.points} => r.1) at hy'
      rw [preimage_graphsComplementOpens, mem_graphsComplementOpens] at hy'
      exact hy' ⟨a, ha⟩ hmemq
    rw [hi.preimage_graphsComplementOpens] at hz
    have hr : (PuncturedDiscData.toDisc hi).left z ∈ (PuncturedDiscData.toDisc
        (D := ChainNode.disc B.chain.points ⟨Set.univ, Set.univ, U, hh, hps, hU, hUc⟩)
          hi).left.opensRange := by
      rw [PuncturedDiscData.opensRange_toDisc]
      refine Eq.mp (congrArg (fun S => (PuncturedDiscData.toDisc hi).left z ∈ puncturedAt
        (ChainNode.disc B.chain.points ⟨Set.univ, ∅, Um, hhm, hpsm, hUm, hUmc⟩).tuple S) ?_) hz
      exact Set.ext fun r => ⟨fun _ => ⟨⟨r, r.2⟩, rfl⟩, fun _ => ⟨r, rfl⟩⟩
    obtain ⟨z', hz'⟩ := hr
    refine ⟨z', (PuncturedDiscData.toDisc hi).left.isOpenEmbedding.injective ?_⟩
    exact (congrArg (fun t => t.left z') hd).trans hz'

end LanglandsSpectral

end
