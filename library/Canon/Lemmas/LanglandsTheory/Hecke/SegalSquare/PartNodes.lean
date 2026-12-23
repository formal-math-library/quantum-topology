import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.LinkedBundles
import Canon.Lemmas.LanglandsSpectral.HK.Segal.NodeDomains

/-!
# A part of a chain of linked bundles

Let a bundle off all labels map to the bundles at all nodes of a part, compatibly with its
restrictions, and let these at its cuts map compatibly to the bundles at the cuts over them.
Then a restriction of the part links the lifts of its nodes, and the chain of linked bundles maps
to the part.

## Main results

* `LanglandsTheory.SegalSquare.CutData.linked_of_part`
* `LanglandsTheory.SegalSquare.CutData.exists_partHom`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.SegalSquare

section Maps

/-- Two composites under one map agree when their steps do. -/
theorem comp_eq_comp_of_top {C : Type*} [Category C] {T P P' N N' : C} {a : T ⟶ P'} {b : T ⟶ P}
    {s : P' ⟶ P} {t : P ⟶ N} {t' : P' ⟶ N'} {r : N' ⟶ N} {m : T ⟶ N} {m' : T ⟶ N'}
    (h₁ : a ≫ s = b) (h₂ : b ≫ t = m) (h₃ : a ≫ t' = m') (h₄ : m' ≫ r = m) :
    a ≫ s ≫ t = a ≫ t' ≫ r := by
  rw [← Category.assoc, h₁, h₂, ← Category.assoc, h₃, h₄]

end Maps

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The part of the curve of a node of a part is that of its lift. -/
theorem exists_partIso {ρ σ : ModuleOperation.{w}} {R R' : CommAlgCat.{u} k}
    {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} {y : Fin σ.tgt.size → (testScheme R' ⟶ X)}
    (o : ρ ⟶ σ) (φ : R ⟶ R') [IsIso φ]
    (hy : ∀ i, y i = testHom φ ≫ x (ModuleOperation.labelMap o i)) (d : GlobalNode σ) :
    ∃ j : d.domain y ⟶ (d.lift o).domain x, IsIso j ∧
      j ≫ domainι x (d.lift o) = domainι y d ≫ X ◁ testHom φ := by
  have h : ∀ p ∈ (d.lift o).puncturedPoints x, testHom φ ≫ p ∈ d.puncturedPoints y := by
    intro p hp
    obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hp
    exact (GlobalNode.mem_puncturedPoints _).2 ⟨i, hi, hy i⟩
  refine ⟨GlobalNode.domainHom x (d.lift o) d φ h, isIso_domainHom _ fun q hq => ?_,
    GlobalNode.domainHom_ι x _ _ φ h⟩
  obtain ⟨i, hi, rfl⟩ := (GlobalNode.mem_puncturedPoints _).1 hq
  exact ⟨_, (GlobalNode.mem_puncturedPoints _).2 ⟨_, ⟨i, hi, rfl⟩, rfl⟩, (hy i).symm⟩

/-- Morphisms to a chain exist node by node when they are determined under maps from one bundle. -/
theorem exists_hom_of_top {C D : GlobalChain.{u, w} X (hopfGroup k H)}
    (o : C.operation ⟶ D.operation) (φ : C.algebra ⟶ D.algebra)
    (hp : ∀ i, D.points i = testHom φ ≫ C.points (ModuleOperation.labelMap o i))
    {Z : Over (Spec (CommRingCat.of k))} {S : SchemeTorsor (hopfGroup k H) Z}
    {g : ∀ n : GlobalNode C.operation, Z ⟶ n.domain C.points}
    (τC : ∀ n, MapOver (g n) S (C.torsor n))
    (hC : ∀ {n n' : GlobalNode C.operation} (h : n ≤ n'),
      Sends (τC n').hom (τC n).hom (C.restrict h).hom)
    {g' : ∀ d : GlobalNode D.operation, Z ⟶ d.domain D.points}
    (τD : ∀ d, MapOver (g' d) S (D.torsor d))
    (hD : ∀ {d d' : GlobalNode D.operation} (h : d ≤ d'),
      Sends (τD d').hom (τD d).hom (D.restrict h).hom)
    (hext : ∀ (d : GlobalNode D.operation) {Y : Over (Spec (CommRingCat.of k))}
      {N : SchemeTorsor (hopfGroup k H) Y} {β : d.domain D.points ⟶ Y}
      (a a' : MapOver β (D.torsor d) N),
      (τD d).hom ≫ a.hom = (τD d).hom ≫ a'.hom → a = a')
    (ex : ∀ d, ∃ t : MapOver (GlobalChain.liftDomain o φ hp d) (D.torsor d)
      (C.torsor (d.lift o)), Sends (τD d).hom (τC (d.lift o)).hom t.hom) :
    ∃ u : GlobalChain.Hom C D, u.operation = o ∧ u.map = φ ∧
      ∀ d, Sends (τD d).hom (τC (d.lift u.operation)).hom (u.torsor d).hom := by
  choose t ht using ex
  refine ⟨⟨o, φ, hp, t, fun {d d'} h => ?_⟩, rfl, rfl, ht⟩
  have e := hext d' ((D.restrict h).compOver (t d) (restrictDomain_liftDomain o φ hp h))
    ((t d').compOver (C.restrict (GlobalNode.lift_monotone o h)) rfl) (by
      rw [compOver_hom, compOver_hom]
      exact comp_eq_comp_of_top (hD h) (ht d) (ht d') (hC (GlobalNode.lift_monotone o h)))
  have e' := congrArg MapOver.hom e
  rw [compOver_hom, compOver_hom] at e'
  exact e'

namespace CutData

variable {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
  {x : Fin ρ.tgt.size → (testScheme R ⟶ X)} (T : CutData X H x)
  {D : GlobalChain.{u, w} X (hopfGroup k H)} (o : ρ ⟶ D.operation) (φ : R ⟶ D.algebra) [IsIso φ]
  (hp : ∀ i, D.points i = testHom φ ≫ x (ModuleOperation.labelMap o i))
  {b : ∀ d : GlobalNode D.operation, (wholeNode ρ).domain x ⟶ d.domain D.points}
  (τ : ∀ d, MapOver (b d) T.top (D.torsor d))
  (hb : ∀ d, b d ≫ domainι D.points d ≫ X ◁ testHom φ = domainι x (wholeNode ρ))
  (hres : ∀ {d d' : GlobalNode D.operation} (h : d ≤ d'),
    Sends (τ d').hom (τ d).hom (D.restrict h).hom)
  (hfit : ∀ (d : GlobalCut D.operation) (c : GlobalCut ρ), c.1 = d.1.lift o →
    ∃ a : MapOver (domainι D.points d.1 ≫ X ◁ testHom φ) (D.torsor d.1) (T.bundle c),
      Sends (τ d.1).hom (T.toBundle c).hom a.hom)

omit [IsIso φ] hb in
include hres hfit in
/-- The bundle at a node of the part maps to that at every cut over a node that restricts to it. -/
theorem exists_cutMap_of_part {d' : GlobalNode D.operation} {d : GlobalCut D.operation}
    (h : d.1 ≤ d') (c : GlobalCut ρ) (hc : c.1 = d.1.lift o) :
    ∃ a : MapOver (domainι D.points d' ≫ X ◁ testHom φ) (D.torsor d') (T.bundle c),
      (τ d').hom ≫ a.hom = (T.toBundle c).hom := by
  obtain ⟨a, ha⟩ := hfit d c hc
  obtain ⟨m, -, hm⟩ := exists_compOver (f' := domainι D.points d' ≫ X ◁ testHom φ)
    (by rw [← Category.assoc, restrictDomain_domainι]) (D.restrict h) a (hres h) ha
  exact ⟨m, hm⟩

omit [IsIso φ] in
include hb hres hfit in
/-- The bundle at a node of the part maps to that at its lift. -/
theorem exists_nodeMap_of_part (d : GlobalNode D.operation) {j : d.domain D.points ⟶
      (d.lift o).domain x} (hj : j ≫ domainι x (d.lift o) = domainι D.points d ≫ X ◁ testHom φ) :
    ∃ m : MapOver j (D.torsor d) (T.nodeTorsor (d.lift o)),
      (τ d).hom ≫ m.hom = (T.topMap (d.lift o)).hom := by
  obtain ⟨a, ha⟩ := T.exists_cutMap_of_part o φ τ hres hfit (d := ⟨cutUnder d, rfl⟩)
    (cutUnder_le d) (cutOf (d.lift o))
    (GlobalNode.ext rfl (Set.image_empty _).symm)
  exact ⟨(T.fromNode (d.lift o)).lift a j hj, comp_lift_hom (T.fromNode (d.lift o)) a hj
    (τ d) (T.topMap (d.lift o))
    (graphsComplement.hom_ext (by rw [Category.assoc, hj, hb, topIncl_domainι]))
    (ha.trans (T.topMap_fromNode (d.lift o)).symm)⟩

include hb hres hfit hp in
/-- **A restriction of nodes of the part links their lifts.** -/
theorem linked_of_part {d' : GlobalNode D.operation} {d : GlobalCut D.operation} (h : d.1 ≤ d')
    {n : GlobalNode ρ} (hn : d'.lift o = n) (c : GlobalCut ρ) (hc : c.1 = d.1.lift o) :
    T.Linked n c := by
  subst hn
  obtain ⟨j, hj', hj⟩ := exists_partIso o φ hp d'
  obtain ⟨m, hm⟩ := T.exists_nodeMap_of_part o φ τ hb hres hfit d' hj
  obtain ⟨a, ha⟩ := T.exists_cutMap_of_part o φ τ hres hfit h c hc
  have w : inv j ≫ domainι D.points d' ≫ X ◁ testHom φ = domainι x (d'.lift o) := by
    rw [IsIso.inv_comp_eq, hj]
  have he : (T.topMap (d'.lift o)).hom ≫ m.inverse.hom = (τ d').hom := by
    have := m.isIso_hom
    rw [← cancel_mono m.hom, Category.assoc, m.inverse_hom_comp, Category.comp_id, hm]
  obtain ⟨r, -, hr⟩ := exists_compOver w m.inverse a he ha
  exact ⟨r, hr⟩

variable (r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
    MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n))
  (hr : IsRestriction T @r)

omit [IsIso φ] in
include hb hres hfit hp in
/-- **The chain of linked bundles maps to the part.** -/
theorem exists_partHom
    (hext : ∀ (d : GlobalNode D.operation) {Y : Over (Spec (CommRingCat.of k))}
      {N : SchemeTorsor (hopfGroup k H) Y} {β : d.domain D.points ⟶ Y}
      (a a' : MapOver β (D.torsor d) N),
      (τ d).hom ≫ a.hom = (τ d).hom ≫ a'.hom → a = a') :
    ∃ u : GlobalChain.Hom (T.chainOf @r hr) D, u.operation = o ∧ u.map = φ ∧
      ∀ d, Sends (τ d).hom (T.topMap (d.lift u.operation)).hom (u.torsor d).hom := by
  have hC : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      Sends (T.topMap n').hom (T.topMap n).hom (r h).hom := fun h => hr.topMap_restrict h
  refine exists_hom_of_top (C := T.chainOf @r hr) o φ hp T.topMap
    (fun h => hC h) τ (fun h => hres h) hext fun d => ?_
  obtain ⟨m, hm⟩ := T.exists_nodeMap_of_part o φ τ hb hres hfit d
    (j := GlobalChain.liftDomain (A := T.chainOf @r hr) o φ hp d) (GlobalNode.domainHom_ι x _ d φ _)
  exact ⟨m, hm⟩

end CutData

end LanglandsTheory.SegalSquare

end
