import Canon.Lemmas.LanglandsStatement.HeckeStackChains

/-!
# Modifications between the bundles at the cuts of a chain

A chain is made from bundles at the cuts that are linked by modifications.  The modification from
which two of them are linked is that of the chain between the two cuts.

## Main definitions

* `LanglandsStatement.HeckeStackChains.Modifies`: a modification links the bundles at two cuts.

## Main results

* `LanglandsStatement.HeckeStackChains.Modifies.linked`
* `LanglandsStatement.HeckeStackChains.Modifies.exists_hom`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke LanglandsTheory.SegalSquare DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.HeckeStackChains

section Points

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type u}
  [Fintype ι] {R : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
  {D : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor G D}
  {P Q S S' : SchemeTorsor G (X ⊗ testScheme R)} {b c : D ⟶ X ⊗ testScheme R}
  [IsSeparated X.hom] {s : MapOver b T P} {t : MapOver c T Q} {v : graphsComplement x ⟶ D}
  {hs : v ≫ b = graphsComplementι x} {ht : v ≫ c = graphsComplementι x}

/-- A morphism from any point to one of common restrictions, with its maps of torsors. -/
theorem exists_hom_commonPoint_of_maps
    (β : S.pullback (graphsComplementι x) ≅ S'.pullback (graphsComplementι x))
    {ν : D ⟶ graphsComplement x} (n : MapOver ν T (S.pullback (graphsComplementι x)))
    (p : MapOver (X ◁ testHom (𝟙 R)) P S) (q : MapOver (X ◁ testHom (𝟙 R)) Q S')
    (hν : ν ≫ graphsComplementι x = b ≫ X ◁ testHom (𝟙 R))
    (hp : s.hom ≫ p.hom = n.hom ≫ S.pullbackFst (graphsComplementι x))
    (hq : t.hom ≫ q.hom = n.hom ≫ β.hom.hom ≫ S'.pullbackFst (graphsComplementι x)) :
    ∃ g : (⟨R, x, S, S', β⟩ : HeckePoint X G ι) ⟶ commonPoint s t v hs ht,
      HeckePoint.Hom.map g = 𝟙 R ∧ (HeckePoint.Hom.source g).hom = p.hom ∧
        (HeckePoint.Hom.target g).hom = q.hom := by
  have hx : ∀ i, x i = testHom (𝟙 R) ≫ x i := fun i => by simp [testHom]
  rw [← commonIso_isoMap β]
  exact ⟨commonPointMap (𝟙 R) hx n p q hν hp hq, rfl, rfl, rfl⟩

end Points

section Linked

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ : ModuleOperation.{u + 1}} {ι : Type u} [Fintype ι] {l : ι → Fin ρ.tgt.size}
  {R : CommAlgCat.{u} k} {x : Fin ρ.tgt.size → (testScheme R ⟶ X)}
  {S Q : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}

section Domain

variable {n : GlobalNode ρ} (hl : Set.range l ⊆ n.punctured)

/-- The part of the curve of a node in that off some of its punctured labels. -/
def nodeToLabels (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) :
    n.domain x ⟶ graphsComplement fun i => x (l i) :=
  graphsComplementRelabel (fun i : ι => (⟨x (l i), (GlobalNode.mem_puncturedPoints x).2
    ⟨l i, hl ⟨i, rfl⟩, rfl⟩⟩ : {p // p ∈ n.puncturedPoints x})) fun p => p.1

/-- It is over the curve. -/
theorem nodeToLabels_ι : nodeToLabels hl x ≫ offLabels l x = domainι x n :=
  graphsComplementRelabel_ι _ _

/-- It is compatible with the inclusions of the part off all labels. -/
theorem topIncl_nodeToLabels : topIncl x n ≫ nodeToLabels hl x = topToStep l x :=
  graphsComplement.hom_ext (by rw [Category.assoc, nodeToLabels_ι, topIncl_domainι, topToStep_ι])

end Domain

variable (T : CutData X H x) (β : S.pullback (offLabels l x) ≅ Q.pullback (offLabels l x))
  {c d : GlobalCut ρ}

/-- The bundles of a modification are those at two cuts, compatibly with the bundle off all
labels. -/
structure Modifies (e : MapOver (𝟙 _) (T.bundle c) S) (e' : MapOver (𝟙 _) (T.bundle d) Q) :
    Prop where
  exists_top : ∃ s : MapOver (topToStep l x) T.top (S.pullback (offLabels l x)),
    (T.toBundle c).hom ≫ e.hom = s.hom ≫ S.pullbackFst (offLabels l x) ∧
      (T.toBundle d).hom ≫ e'.hom = s.hom ≫ β.hom.hom ≫ Q.pullbackFst (offLabels l x)

variable {T β}

/-- A modification between two cuts links the node of the second off its labels to the first. -/
theorem Modifies.linked {n : GlobalNode ρ} (hl : Set.range l ⊆ n.punctured)
    {e : MapOver (𝟙 _) (T.bundle c) S} {e' : MapOver (𝟙 _) (T.bundle (cutOf n)) Q}
    (h : Modifies T β e e') : T.Linked n c := by
  obtain ⟨s, he, he'⟩ := h.exists_top
  let u := (T.fromNode n).compOver e' (Category.comp_id _)
  let u' := (MapOver.ofPullback Q (offLabels l x)).lift u (nodeToLabels hl x) (nodeToLabels_ι hl)
  let t := s.compOver (MapOver.ofIso β) (Category.comp_id _)
  have hu : (T.topMap n).hom ≫ u'.hom = t.hom :=
    comp_lift_hom (MapOver.ofPullback Q (offLabels l x)) u (nodeToLabels_ι hl) (T.topMap n) t
      (topIncl_nodeToLabels hl)
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e'.hom) (T.topMap_fromNode n)).trans
        (he'.trans (Category.assoc _ _ _).symm)))
  let r := (u'.comp (MapOver.ofIso β.symm)).compOver (MapOver.ofPullback S (offLabels l x))
    ((congrArg (· ≫ _) (Category.comp_id _)).trans (nodeToLabels_ι hl))
  have hβ : t.hom ≫ β.inv.hom = s.hom := by
    have h : β.hom.hom ≫ β.inv.hom = 𝟙 _ := by
      rw [← SchemeTorsor.comp_hom, β.hom_inv_id, SchemeTorsor.id_hom]
    exact (Category.assoc _ _ _).trans ((congrArg (s.hom ≫ ·) h).trans (Category.comp_id _))
  refine ⟨e.lift r (domainι x n) (Category.comp_id _), comp_lift_hom e r _ (T.topMap n)
    (T.toBundle c) (topIncl_domainι x n) (Eq.trans ?_ he.symm)⟩
  have hr : (T.topMap n).hom ≫ u'.hom ≫ β.inv.hom = s.hom :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ β.inv.hom) hu).trans hβ)
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ S.pullbackFst (offLabels l x)) hr)

/- Properness is assumed by itself, so that the chain has it as a variable. -/
set_option linter.overlappingInstances false

variable [IsProper X.hom] [IsAlgClosed k]

/-- The maps of the bundles of a modification, where both cuts restrict to one node. -/
theorem Modifies.exists_nodeMap {r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n)}
    (hr : IsRestriction T @r) {N : GlobalNode ρ} (hc : c.1 ≤ N) (hd : d.1 ≤ N)
    (hl : Set.range l ⊆ N.punctured) {e : MapOver (𝟙 _) (T.bundle c) S}
    {e' : MapOver (𝟙 _) (T.bundle d) Q} (h : Modifies T β e e')
    {a : MapOver (domainι x c.1) (T.nodeTorsor c.1) (T.bundle c)}
    (ha : (T.topMap c.1).hom ≫ a.hom = (T.toBundle c).hom)
    {b : MapOver (domainι x d.1) (T.nodeTorsor d.1) (T.bundle d)}
    (hb : (T.topMap d.1).hom ≫ b.hom = (T.toBundle d).hom) :
    ∃ n : MapOver (nodeToLabels hl x) (T.nodeTorsor N) (S.pullback (offLabels l x)),
      (r hc).hom ≫ a.hom ≫ e.hom = n.hom ≫ S.pullbackFst (offLabels l x) ∧
        (r hd).hom ≫ b.hom ≫ e'.hom = n.hom ≫ β.hom.hom ≫ Q.pullbackFst (offLabels l x) := by
  obtain ⟨s, he, he'⟩ := h.exists_top
  have h₁ : (T.topMap N).hom ≫ (r hc).hom ≫ a.hom ≫ e.hom =
      s.hom ≫ S.pullbackFst (offLabels l x) := by
    rw [← Category.assoc, hr.topMap_restrict hc, ← Category.assoc, ha, he]
  have h₂ : (T.topMap N).hom ≫ (r hd).hom ≫ b.hom ≫ e'.hom =
      s.hom ≫ β.hom.hom ≫ Q.pullbackFst (offLabels l x) := by
    rw [← Category.assoc, hr.topMap_restrict hd, ← Category.assoc, hb, he']
  let m := (r hc).compOver (a.compOver e (Category.comp_id _)) (restrictDomain_domainι x hc)
  let m' := (r hd).compOver (b.compOver e' (Category.comp_id _)) (restrictDomain_domainι x hd)
  let n := (MapOver.ofPullback S (offLabels l x)).lift m (nodeToLabels hl x) (nodeToLabels_ι hl)
  have hn : (T.topMap N).hom ≫ n.hom = s.hom :=
    comp_lift_hom (MapOver.ofPullback S (offLabels l x)) m (nodeToLabels_ι hl) (T.topMap N) s
      (topIncl_nodeToLabels hl) h₁
  refine ⟨n, (MapOver.lift_hom_fst (MapOver.ofPullback S (offLabels l x)) m (nodeToLabels hl x)
    (nodeToLabels_ι hl)).symm, congrArg MapOver.hom (T.mapOver_ext_topMap (m := m')
      (m' := n.compOver ((MapOver.ofIso β).compOver (MapOver.ofPullback Q (offLabels l x))
        (Category.id_comp _)) (nodeToLabels_ι hl)) (h₂.trans ?_))⟩
  exact (congrArg (· ≫ _) hn).symm.trans (Category.assoc _ _ _)

/-- **The point of a modification maps to that of the chain** of the linked bundles. -/
theorem Modifies.exists_hom {r : ∀ {n n' : GlobalNode ρ} (h : n ≤ n'),
      MapOver (GlobalNode.restrictDomain x h) (T.nodeTorsor n') (T.nodeTorsor n)}
    (hr : IsRestriction T @r) {N : GlobalNode ρ} (hc : c.1 ≤ N) (hd : d.1 ≤ N)
    (hl : Set.range l ⊆ N.punctured) (hN : N.punctured ⊆ Set.range l)
    {e : MapOver (𝟙 _) (T.bundle c) S} {e' : MapOver (𝟙 _) (T.bundle d) Q}
    (h : Modifies T β e e') {a : MapOver (domainι x c.1) (T.nodeTorsor c.1) (T.bundle c)}
    (ha : (T.topMap c.1).hom ≫ a.hom = (T.toBundle c).hom)
    {b : MapOver (domainι x d.1) (T.nodeTorsor d.1) (T.bundle d)}
    (hb : (T.topMap d.1).hom ≫ b.hom = (T.toBundle d).hom) :
    ∃ g : (⟨R, fun i => x (l i), S, Q, β⟩ : HeckePoint X (hopfGroup k H) ι) ⟶
        chainPoint (A := T.chainOf @r hr) (d := c) (c := d) hc hd hN,
      HeckePoint.Hom.map g = 𝟙 R ∧
        (HeckePoint.Hom.source g).hom =
          (T.nodeTorsor c.1).pullbackFst (c.1.wholeCurve x c.2) ≫ a.hom ≫ e.hom ∧
        (HeckePoint.Hom.target g).hom =
          (T.nodeTorsor d.1).pullbackFst (d.1.wholeCurve x d.2) ≫ b.hom ≫ e'.hom := by
  obtain ⟨n, hp, hq⟩ := h.exists_nodeMap hr hc hd hl ha hb
  exact exists_hom_commonPoint_of_maps β n
    (fromWholeCut (A := T.chainOf @r hr) (d := c) (a.compOver e (Category.comp_id _)))
    (fromWholeCut (A := T.chainOf @r hr) (d := d) (b.compOver e' (Category.comp_id _)))
    ((nodeToLabels_ι hl).trans (by simp [testHom]; rfl))
    ((nodeToCut_fromWholeCut (A := T.chainOf @r hr) (d := c) hc _).trans hp)
    ((nodeToCut_fromWholeCut (A := T.chainOf @r hr) (d := d) hd _).trans hq)

end Linked

end LanglandsStatement.HeckeStackChains

end
