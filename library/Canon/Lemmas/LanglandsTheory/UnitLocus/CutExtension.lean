import Canon.Lemmas.LanglandsTheory.Hecke.Segal.DiscRegion
import Canon.Lemmas.LanglandsTheory.UnitLocus.NodeExtension
import Canon.Lemmas.LanglandsSpectral.HK.CrossFactor
import Canon.Lemmas.LanglandsStatement.Hecke.PartialGlue

/-!
# Agreeing on the whole curve is a closed condition

Two bundles on the whole curve that are identified off some points agree, that is their
identification extends, exactly when their restrictions to the disc around these points agree,
and this is decided by finitely many parameters.

See more: Beauville–Laszlo, *Un lemme de descente*; Zhu, *An introduction to affine
Grassmannians and the geometric Satake equivalence*, Theorem 1.4.3.

## Main definitions

* `LanglandsTheory.UnitLocus.CutsAgree`: the identification of the bundles of two cuts extends.

## Main results

* `LanglandsTheory.UnitLocus.cutsAgree_iff_nodesAgree`
* `LanglandsTheory.UnitLocus.exists_finset_cutsAgree`: the parameters that decide it.
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands
open LanglandsStatement HopfAlgebra LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.UnitLocus

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The identity of the curve from the part of a node to that of one with no puncture. -/
def cutsHom [IsSeparated X.hom] {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (c₀ : GlobalNode ρ) {c₁ : GlobalNode ρ}
    (hc₁ : c₁.punctured = ∅) : c₀.domain x ⟶ c₁.domain x :=
  GlobalNode.domainHom x c₁ c₀ (𝟙 R) fun p hp => by
    obtain ⟨i, hi, -⟩ := (GlobalNode.mem_puncturedPoints x).1 hp
    exact absurd hi (hc₁ ▸ Set.notMem_empty i)

/-- It lies over the identity of the curve. -/
theorem cutsHom_domainι [IsSeparated X.hom] {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) (c₀ : GlobalNode ρ) {c₁ : GlobalNode ρ}
    (hc₁ : c₁.punctured = ∅) : cutsHom x c₀ hc₁ ≫ domainι x c₁ = domainι x c₀ := by
  rw [cutsHom, GlobalNode.domainHom_ι]
  simp [testHom]

/-- A map between the bundles of one side of two squares of maps of bundles gives one between
those of the other side. -/
theorem exists_mapOver_of_squares {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    {Y Y₀ Y₁ Z Z₀ Z₁ : Over (Spec (CommRingCat.of k))} {P : SchemeTorsor G Y}
    {P₀ : SchemeTorsor G Y₀} {P₁ : SchemeTorsor G Y₁} {Q : SchemeTorsor G Z}
    {Q₀ : SchemeTorsor G Z₀} {Q₁ : SchemeTorsor G Z₁} {b : Y ⟶ Z} {b₀ : Y₀ ⟶ Z₀} {b₁ : Y₁ ⟶ Z₁}
    {j₀ : Y ⟶ Y₀} {j₁ : Y ⟶ Y₁} {z₀ : Z ⟶ Z₀} {z₁ : Z ⟶ Z₁} {d : Y₀ ⟶ Y₁} {c : Z₀ ⟶ Z₁}
    (a : MapOver b P Q) (a₀ : MapOver b₀ P₀ Q₀) (a₁ : MapOver b₁ P₁ Q₁)
    (r₀ : MapOver j₀ P P₀) (r₁ : MapOver j₁ P P₁) (q₀ : MapOver z₀ Q Q₀)
    (q₁ : MapOver z₁ Q Q₁) (h₀ : r₀.hom ≫ a₀.hom = a.hom ≫ q₀.hom)
    (h₁ : r₁.hom ≫ a₁.hom = a.hom ≫ q₁.hom) (hb : d ≫ b₁ = b₀ ≫ c) (hd : j₀ ≫ d = j₁)
    (t : MapOver c Q₀ Q₁) (ht : q₀.hom ≫ t.hom = q₁.hom) :
    ∃ s : MapOver d P₀ P₁, r₀.hom ≫ s.hom = r₁.hom := by
  refine ⟨a₁.lift (a₀.comp t) d hb, a₁.isPullback.hom_ext ?_ ?_⟩
  · rw [Category.assoc, MapOver.lift_hom_fst, h₁]
    show r₀.hom ≫ a₀.hom ≫ t.hom = _
    rw [← Category.assoc, h₀, Category.assoc, ht]
  · rw [Category.assoc, (a₁.lift (a₀.comp t) d hb).isPullback.w, ← Category.assoc,
      r₀.isPullback.w, r₁.isPullback.w, Category.assoc, hd]

/-- The bundles of two cuts agree: their identification at a node to which both restrict extends
to a map of the first to the second over the curve. -/
def CutsAgree [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
    (A : GlobalChain.{u, w} X G) {c₀ c₁ u : GlobalNode A.operation} (h₀ : c₀ ≤ u) (h₁ : c₁ ≤ u)
    (hc₁ : c₁.punctured = ∅) : Prop :=
  ∃ t : MapOver (cutsHom A.points c₀ hc₁) (A.torsor c₀) (A.torsor c₁),
    (A.restrict h₀).hom ≫ t.hom = (A.restrict h₁).hom

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [IsAlgClosed k]
  [IsSmoothProjectiveCurve X.hom]

/-- Where the bundles of two cuts agree, so do those at their nodes of a disc mapped to. -/
theorem nodesAgree_of_cutsAgree {A : GlobalChain.{u, w} X (hopfGroup k H)}
    {B : ColourChain.{u, w} X (hopfGroup k H)} (v : CrossChain A B)
    {m₀ m₁ e : ChainNode B.chain.operation} (hne : e.support.Nonempty) (h₀ : m₀ ≤ e) (h₁ : m₁ ≤ e)
    (hle₀ : v.operation.lift (B.node m₀) ≤ v.operation.lift (B.node e))
    (hle₁ : v.operation.lift (B.node m₁) ≤ v.operation.lift (B.node e))
    (hc₁ : (v.operation.lift (B.node m₁)).punctured = ∅)
    (d : m₁.disc B.chain.points ⟶ m₀.disc B.chain.points) (hd : d.map = 𝟙 _)
    (h : CutsAgree A hle₀ hle₁ hc₁) : NodesAgree B.chain h₀ h₁ d := by
  obtain ⟨t, ht⟩ := h
  refine exists_mapOver_of_squares (v.restriction e).torsor (v.restriction m₀).torsor
    (v.restriction m₁).torsor (B.chain.restrict h₀) (B.chain.restrict h₁) (A.restrict hle₀)
    (A.restrict hle₁) (v.naturality h₀ hne) (v.naturality h₁ hne) ?_ ?_ t ht
  · refine graphsComplement.hom_ext ?_
    rw [Category.assoc, Category.assoc, cutsHom_domainι]
    have h := (v.restriction m₁).isDiscToCurve.functionsTestHom_comp d
    rw [hd, Category.comp_id] at h
    exact discToCurve_eq h (v.restriction m₀).isDiscToCurve
  · exact ChainPoint.functionsTestHom_comp d (ChainNode.discHom B.chain.disjoint h₀) _
      (show d.map ≫ 𝟙 _ = 𝟙 _ by rw [hd, Category.comp_id])

/-- **Cuts agree when they do on the disc**: along a map to a chain on discs by an isomorphism of
algebras the bundles of two cuts agree exactly when those at their nodes of the disc do. -/
theorem cutsAgree_iff_nodesAgree {A : GlobalChain.{u, w} X (hopfGroup k H)}
    {B : ColourChain.{u, w} X (hopfGroup k H)} (v : CrossChain A B) [IsIso v.map]
    {m₀ m₁ e : ChainNode B.chain.operation} (hms₀ : m₀.support = Set.univ)
    (hm₀ : m₀.punctured = ∅) (hes : e.support = Set.univ) (he : e.punctured = Set.univ)
    (hne : e.support.Nonempty) (h₀ : m₀ ≤ e) (h₁ : m₁ ≤ e)
    (hle₀ : v.operation.lift (B.node m₀) ≤ v.operation.lift (B.node e))
    (hle₁ : v.operation.lift (B.node m₁) ≤ v.operation.lift (B.node e))
    (hc₁ : (v.operation.lift (B.node m₁)).punctured = ∅)
    (d : m₁.disc B.chain.points ⟶ m₀.disc B.chain.points) (hd : d.map = 𝟙 _) :
    CutsAgree A hle₀ hle₁ hc₁ ↔ NodesAgree B.chain h₀ h₁ d := by
  have hbase : functionsTestHom X d ≫ (v.restriction m₁).base =
      (v.restriction m₀).base ≫ cutsHom A.points _ hc₁ := by
    refine graphsComplement.hom_ext ?_
    rw [Category.assoc, Category.assoc, cutsHom_domainι]
    have h := (v.restriction m₁).isDiscToCurve.functionsTestHom_comp d
    rw [hd, Category.comp_id] at h
    exact discToCurve_eq h (v.restriction m₀).isDiscToCurve
  refine ⟨nodesAgree_of_cutsAgree v hne h₀ h₁ hle₀ hle₁ hc₁ d hd, ?_⟩
  · rintro ⟨s, hs⟩
    have hjU : GlobalNode.restrictDomain A.points hle₀ ≫ cutsHom A.points _ hc₁ =
        GlobalNode.restrictDomain A.points hle₁ := by
      refine graphsComplement.hom_ext ?_
      rw [Category.assoc, cutsHom_domainι, restrictDomain_domainι, restrictDomain_domainι]
    obtain ⟨t, ht, -⟩ := (Segal.hasGlueCharts_restriction v hms₀ hm₀ hle₀ he).exists_mapOver
      (Segal.isPullback_restriction v hms₀ hm₀ h₀ hle₀ hes) (v.restriction e).torsor
      (B.chain.restrict h₀) (A.restrict hle₀) (v.restriction m₀).torsor
      (v.naturality h₀ hne).symm hjU hbase.symm (A.restrict hle₁)
      (s.comp (v.restriction m₁).torsor) (by
        show _ = (B.chain.restrict h₀).hom ≫ s.hom ≫ (v.restriction m₁).torsor.hom
        exact (v.naturality h₁ hne).symm.trans
          ((congrArg (· ≫ _) hs).symm.trans (Category.assoc _ _ _)))
    exact ⟨t, ht⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- The discs around all labels of nodes with no puncture are the same. -/
theorem exists_discHom {R : CommAlgCat.{u} k} {ρ : FactorisationOperation.{w}}
    (x : FactorisationOperation.Label ρ → (testScheme R ⟶ X)) {n₀ n₁ : ChainNode ρ}
    (hs : n₁.support = Set.univ) (hp : n₁.punctured = ∅) :
    ∃ d : n₁.disc x ⟶ n₀.disc x, d.map = 𝟙 _ := by
  refine ⟨⟨𝟙 _, fun q hq => ?_, fun q hq => ?_⟩, rfl⟩
  · obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨x i, (ChainNode.mem_pointsAt _).2 ⟨i, hs ▸ trivial, rfl⟩, by simp [testHom]⟩
  · obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact absurd hi (hp ▸ Set.notMem_empty i)

variable [Algebra.FiniteType k H]

/-- **Agreement of two cuts is cut out by finitely many parameters**: they vanish after a morphism
of chains exactly when the bundles of the cuts under the given nodes of the part agree. -/
theorem exists_finset_cutsAgree (A : GlobalChain.{u, w} X (hopfGroup k H))
    {τ : ColourOperation.{w}} (o : CrossMap A.operation τ)
    {m₀ m₁ e : ChainNode (ColourOperation.toFactorisation.obj τ)}
    (hms₀ : m₀.support = Set.univ) (hm₀ : m₀.punctured = ∅) (hms₁ : m₁.support = Set.univ)
    (hm₁ : m₁.punctured = ∅) (hes : e.support = Set.univ) (he : e.punctured = Set.univ)
    (hne : e.support.Nonempty) (h₀ : m₀ ≤ e) (h₁ : m₁ ≤ e) :
    ∃ T : Finset A.algebra, ∀ (A' : GlobalChain.{u, w} X (hopfGroup k H)) (g : A ⟶ A')
      (o' : CrossMap A'.operation τ), o'.precomp (GlobalChain.Hom.operation g) = o →
      ∀ {c₀ c₁ u : GlobalNode A'.operation} (h₀' : c₀ ≤ u) (h₁' : c₁ ≤ u)
        (hc₁ : c₁.punctured = ∅), c₀ = o'.lift m₀ → c₁ = o'.lift m₁ → u = o'.lift e →
        (CutsAgree A' h₀' h₁' hc₁ ↔ ∀ r ∈ T, (GlobalChain.Hom.map g).hom r = 0) := by
  let B := CrossChain.restrictChain A o (𝟙 A.algebra)
  let v := CrossChain.toRestrict A o (𝟙 A.algebra)
  obtain ⟨T, hT⟩ := exists_finset_nodesAgree B.chain (n₀ := m₀) (n₁ := m₁) (m := e) h₀ h₁ hm₀
    (hes.trans hms₀.symm) (he.trans hms₀.symm)
  refine ⟨T, fun A' g o' ho c₀ c₁ u h₀' h₁' hc₁ e₀ e₁ eu => ?_⟩
  subst e₀ e₁ eu
  let B' := CrossChain.restrictChain A' o' (𝟙 A'.algebra)
  let v' := CrossChain.toRestrict A' o' (𝟙 A'.algebra)
  have : IsIso v'.map := inferInstanceAs (IsIso (𝟙 A'.algebra))
  obtain ⟨p, ⟨hp₁, hp₂, -⟩, -⟩ := CrossChain.existsUnique_factor (B := B) (C := B') (𝟙 τ) v
    (v'.precomp g) (GlobalChain.Hom.map g)
    ((Category.comp_id (obj := InfinityCat.Operation HeckeActionOperad.toFinPtd.{w}) o).trans
      ho.symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  let f := ColourChain.Hom.chain p
  have hl : ∀ n : ChainNode (ColourOperation.toFactorisation.obj τ),
      ChainNode.lift (ChainPoint.Hom.operation f) n = n := fun n =>
    (ColourChain.node_lift p n).trans (by
      rw [hp₁]
      exact (congrArg (fun q => ChainNode.lift q n)
        (CategoryTheory.Functor.map_id ColourOperation.toFactorisation τ)).trans
          (ChainNode.lift_id n))
  obtain ⟨d, hd⟩ := exists_discHom B'.chain.points (n₀ := m₀) hms₁ hm₁
  have hle₀ : v'.operation.lift (B'.node m₀) ≤ v'.operation.lift (B'.node e) := h₀'
  have hle₁ : v'.operation.lift (B'.node m₁) ≤ v'.operation.lift (B'.node e) := h₁'
  have hp₀ : (v'.operation.lift (B'.node m₁)).punctured = ∅ := hc₁
  refine (cutsAgree_iff_nodesAgree v' (m₀ := m₀) (m₁ := m₁) (e := e) hms₀ hm₀ hes he hne h₀ h₁
    hle₀ hle₁ hp₀ d hd).trans ?_
  rw [hT B'.chain f h₀ h₁ d hd (hl m₀).ge (hl m₁).ge (hl e).ge hm₀ (hes.trans hms₀.symm)
    (he.trans hms₀.symm) (congrArg ChainNode.support (hl m₀)).symm.subset]
  exact forall₂_congr fun r _ => Iff.of_eq (congrArg (fun φ => φ.hom r = 0) hp₂)

end LanglandsTheory.UnitLocus

end
