import Canon.Lemmas.LanglandsStatement.HeckeStackChains

/-!
# Morphisms of chains from maps of the bundles at the cuts

A map of the bundles on the curve at a cut gives one of the bundles at every node to which the cut
restricts.  Maps at all cuts that give the same map off all labels are those of a morphism of
chains; so a morphism of chains with two modifications is a pair of morphisms of the modifications
that agree on the bundle in between.

## Main definitions

* `LanglandsStatement.HeckeStackChains.Fits`: a map at a cut gives a map at a node.

## Main results

* `LanglandsStatement.HeckeStackChains.exists_chainHom_of_fits`
* `LanglandsStatement.HeckeStackChains.exists_chainHom_of_two`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke LanglandsTheory.SegalSquare DerivedGeometry
  SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace LanglandsStatement.HeckeStackChains

section PointHoms

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type u}
  [Fintype ι] {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
  {x' : ι → (testScheme R' ⟶ X)} {D D' : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor G D}
  {T' : SchemeTorsor G D'} {P Q : SchemeTorsor G (X ⊗ testScheme R)}
  {P' Q' : SchemeTorsor G (X ⊗ testScheme R')} {b c : D ⟶ X ⊗ testScheme R}
  {b' c' : D' ⟶ X ⊗ testScheme R'} [IsSeparated X.hom] {s : MapOver b T P} {t : MapOver c T Q}
  {v : graphsComplement x ⟶ D} {hs : v ≫ b = graphsComplementι x}
  {ht : v ≫ c = graphsComplementι x} {s' : MapOver b' T' P'} {t' : MapOver c' T' Q'}
  {v' : graphsComplement x' ⟶ D'} {hs' : v' ≫ b' = graphsComplementι x'}
  {ht' : v' ≫ c' = graphsComplementι x'}

/-- The maps of the torsors of a morphism of points of common restrictions. -/
theorem exists_maps_of_pointHom [Mono b] [IsIso v']
    (m : commonPoint s t v hs ht ⟶ commonPoint s' t' v' hs' ht') :
    ∃ (φ : R ⟶ R') (p : MapOver (X ◁ testHom φ) P' P) (q : MapOver (X ◁ testHom φ) Q' Q),
      HeckePoint.Hom.map m = φ ∧ (HeckePoint.Hom.source m).hom = p.hom ∧
        (HeckePoint.Hom.target m).hom = q.hom ∧
        ∀ {ν : D' ⟶ D} (n : MapOver ν T' T), ν ≫ b = b' ≫ X ◁ testHom φ →
          s'.hom ≫ p.hom = n.hom ≫ s.hom → t'.hom ≫ q.hom = n.hom ≫ t.hom :=
  ⟨HeckePoint.Hom.map m, HeckePoint.Hom.source m, HeckePoint.Hom.target m, rfl, rfl, rfl,
    fun n hν hp => target_comm_of_source m n hν hp⟩

end PointHoms

section Morphisms

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)}

/-- Restriction to a node followed by the map to the whole curve. -/
theorem restrict_nodeToCut {c : GlobalCut A.operation} {N M : GlobalNode A.operation}
    (hc : c.1 ≤ N) (h : N ≤ M) :
    (A.restrict h).hom ≫ (nodeToCut hc).hom = (nodeToCut (hc.trans h)).hom := by
  refine congrArg MapOver.hom (MapOver.hom_ext_of_comp
    (MapOver.ofPullback (A.torsor c.1) (c.1.wholeCurve A.points c.2))
    (m := (A.restrict h).compOver (nodeToCut hc) (restrictDomain_nodeι A.points h))
    (m' := nodeToCut (hc.trans h)) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nodeToCut_fst hc)).trans
    ((A.restrict_trans hc h).trans (nodeToCut_fst (hc.trans h)).symm))

variable (o : A.operation ⟶ B.operation) {φ : A.algebra ⟶ B.algebra}
  (hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i))

/-- A map of the bundles on the curve at a cut is compatible with one of the bundles at a node. -/
structure Fits {c : GlobalCut B.operation} {N : GlobalNode B.operation} (h : c.1 ≤ N)
    (s : MapOver (X ◁ testHom φ) (cutWhole B c) (cutWhole A (c.lift o)))
    (n : MapOver (GlobalChain.liftDomain o φ hp N) (B.torsor N) (A.torsor (N.lift o))) :
    Prop where
  comm : (nodeToCut h).hom ≫ s.hom =
    n.hom ≫ (nodeToCut (d := c.lift o) (GlobalNode.lift_monotone o h)).hom

/-- The map of the curves off the labels of a node is over that of the curves. -/
theorem liftDomain_base (N : GlobalNode B.operation) :
    GlobalChain.liftDomain o φ hp N ≫ nodeι A.points (N.lift o) =
      nodeι B.points N ≫ X ◁ testHom φ :=
  GlobalNode.domainHom_ι _ _ _ _ _

variable {o hp}

/-- Every map at a cut is compatible with one at a node. -/
theorem exists_fits {c : GlobalCut B.operation} {N : GlobalNode B.operation} (h : c.1 ≤ N)
    (s : MapOver (X ◁ testHom φ) (cutWhole B c) (cutWhole A (c.lift o))) :
    ∃ n, Fits o hp h s n := by
  let t := nodeToCut (d := c.lift o) (GlobalNode.lift_monotone o h)
  let r := (nodeToCut h).compOver s rfl
  have hr : r.hom = (nodeToCut h).hom ≫ s.hom := rfl
  exact ⟨t.lift r (GlobalChain.liftDomain o φ hp N) (liftDomain_base o hp N),
    ⟨hr.symm.trans (MapOver.lift_hom_fst t r _ (liftDomain_base o hp N)).symm⟩⟩

/-- Maps at two cuts that are compatible with one at a node are compatible with the same map at
every node to which it restricts. -/
theorem Fits.of_le {d c : GlobalCut B.operation} {N M : GlobalNode B.operation} {hd : d.1 ≤ N}
    {hc : c.1 ≤ N} {s : MapOver (X ◁ testHom φ) (cutWhole B d) (cutWhole A (d.lift o))}
    {t : MapOver (X ◁ testHom φ) (cutWhole B c) (cutWhole A (c.lift o))}
    {n : MapOver (GlobalChain.liftDomain o φ hp N) (B.torsor N) (A.torsor (N.lift o))}
    {m : MapOver (GlobalChain.liftDomain o φ hp M) (B.torsor M) (A.torsor (M.lift o))}
    (hs : Fits o hp hd s n) (ht : Fits o hp hc t n) (h : N ≤ M)
    (hm : Fits o hp (hd.trans h) s m) : Fits o hp (hc.trans h) t m := by
  have key : (B.restrict h).hom ≫ n.hom =
      m.hom ≫ (A.restrict (GlobalNode.lift_monotone o h)).hom := by
    refine congrArg MapOver.hom (MapOver.hom_ext_of_comp
      (nodeToCut (d := d.lift o) (GlobalNode.lift_monotone o hd))
      (m := (B.restrict h).compOver n (LanglandsSpectral.restrictDomain_liftDomain o φ hp h))
      (m' := m.compOver (A.restrict (GlobalNode.lift_monotone o h)) rfl) ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs.comm.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ s.hom) (restrict_nodeToCut hd h)).trans
        (hm.comm.trans ((congrArg (m.hom ≫ ·) (restrict_nodeToCut _ _).symm).trans
          (Category.assoc _ _ _).symm)))))
  constructor
  rw [← restrict_nodeToCut hc h, Category.assoc, ht.comm, ← Category.assoc, key, Category.assoc]
  exact congrArg (m.hom ≫ ·) (restrict_nodeToCut _ _)

/-- **A morphism of points of the Hecke stack** of two chains gives maps at the two cuts that are
compatible with one map at the node. -/
theorem exists_fits_of_pointHom {ι : Type u} [Fintype ι] {d c : GlobalCut B.operation}
    {N : GlobalNode B.operation} {l : ι → Fin B.operation.tgt.size}
    {l' : ι → Fin A.operation.tgt.size} {hd : d.1 ≤ N} {hc : c.1 ≤ N}
    {hl : N.punctured ⊆ Set.range l} (hl' : Set.range l ⊆ N.punctured)
    {hlA : (N.lift o).punctured ⊆ Set.range l'}
    (m : chainPoint (d := d.lift o) (c := c.lift o) (N := N.lift o) (GlobalNode.lift_monotone o hd)
      (GlobalNode.lift_monotone o hc) hlA ⟶ chainPoint hd hc hl) :
    ∃ (φ : A.algebra ⟶ B.algebra)
      (p : MapOver (X ◁ testHom φ) (cutWhole B d) (cutWhole A (d.lift o)))
      (q : MapOver (X ◁ testHom φ) (cutWhole B c) (cutWhole A (c.lift o))),
      HeckePoint.Hom.map m = φ ∧ (HeckePoint.Hom.source m).hom = p.hom ∧
        (HeckePoint.Hom.target m).hom = q.hom ∧
        ∀ hp : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i),
          ∃ n, Fits o hp hd p n ∧ Fits o hp hc q n := by
  have := isIso_complementToNode B.points hl hl'
  obtain ⟨φ, p, q, hm, ep, eq, h⟩ := exists_maps_of_pointHom m
  refine ⟨φ, p, q, hm, ep, eq, fun hp => ?_⟩
  obtain ⟨n, hn⟩ := exists_fits (hp := hp) hd p
  exact ⟨n, hn, ⟨h n (liftDomain_base o hp N) hn.comm⟩⟩

variable [IsAlgClosed k]

/-- **A morphism of chains from maps at the cuts** that are compatible with one off all labels. -/
theorem exists_chainHom_of_fits
    {top : MapOver (GlobalChain.liftDomain o φ hp (wholeNode B.operation))
      (B.torsor (wholeNode B.operation)) (A.torsor ((wholeNode B.operation).lift o))}
    (h : ∀ c : GlobalCut B.operation, ∃ s, Fits o hp (le_wholeNode c.1) s top) :
    ∃ f : GlobalChain.Hom A B, f.operation = o ∧ f.map = φ ∧
      ∀ (c : GlobalCut B.operation) (s : MapOver (X ◁ testHom φ) (cutWhole B c)
        (cutWhole A (c.lift o))), Fits o hp (le_wholeNode c.1) s top →
          ∀ h : (c.lift o).1 ≤ c.1.lift f.operation, (cutTorsor f h).hom = s.hom := by
  have ex : ∀ (c : GlobalCut B.operation) (s : MapOver (X ◁ testHom φ) (cutWhole B c)
      (cutWhole A (c.lift o))), Fits o hp (le_wholeNode c.1) s top →
      ∃ t : MapOver (GlobalChain.liftDomain o φ hp c.1) (B.torsor c.1) (A.torsor (c.1.lift o)),
        (B.restrict (le_wholeNode c.1)).hom ≫ t.hom =
          top.hom ≫ (A.restrict (GlobalNode.lift_monotone o (le_wholeNode c.1))).hom ∧
        (B.torsor c.1).pullbackFst (c.1.wholeCurve B.points c.2) ≫ t.hom =
          s.hom ≫ (A.torsor (c.lift o).1).pullbackFst
            ((c.lift o).1.wholeCurve A.points (c.lift o).2) := fun c s hs => by
    obtain ⟨t, ht⟩ := exists_torsor_of_whole o hp c s
    exact ⟨t, restrict_comp_of_nodeToCut (e := c.lift o) (le_wholeNode c.1)
      (GlobalNode.lift_monotone o (le_wholeNode c.1)) ht hs.comm, ht⟩
  choose s hs using h
  choose t ht ht' using fun c => ex c (s c) (hs c)
  obtain ⟨f, rfl, rfl, hf⟩ := exists_chainHom_of_cuts o φ hp top t ht
  refine ⟨f, rfl, rfl, fun c s' hs' h => cutTorsor_hom_eq f _ ?_⟩
  obtain ⟨t', e, e'⟩ := ex c s' hs'
  obtain rfl : t c = t' := mapOver_eq_of_restrictDomain B.points (le_wholeNode c.1)
    (B.restrict (le_wholeNode c.1)) ((ht c).trans e.symm)
  rw [hf c (D := c.lift f.operation) le_rfl le_rfl]
  exact (congrArg (_ ≫ ·) (GlobalChain.comp_restrict_self (t c).hom le_rfl)).trans e'

/-- **A morphism of chains from two of their modifications** that agree on the bundle in between,
when there are no further cuts. -/
theorem exists_chainHom_of_two {ι ι' : Type u} [Fintype ι] [Fintype ι']
    (o : A.operation ⟶ B.operation) {d e f : GlobalCut B.operation} {N N' : GlobalNode B.operation}
    (hcuts : ∀ c : GlobalCut B.operation, c = d ∨ c = e ∨ c = f)
    {l : ι → Fin B.operation.tgt.size} {l' : ι' → Fin B.operation.tgt.size}
    {a : ι → Fin A.operation.tgt.size} {a' : ι' → Fin A.operation.tgt.size}
    {D E F : GlobalCut A.operation} {M M' : GlobalNode A.operation}
    (hD : D = d.lift o) (hE : E = e.lift o) (hF : F = f.lift o) (hM : M = N.lift o)
    (hM' : M' = N'.lift o) {hd : d.1 ≤ N} {he : e.1 ≤ N} {he' : e.1 ≤ N'} {hf : f.1 ≤ N'}
    {hl : N.punctured ⊆ Set.range l} (hl₀ : Set.range l ⊆ N.punctured)
    {hl' : N'.punctured ⊆ Set.range l'} (hl₀' : Set.range l' ⊆ N'.punctured)
    {hDM : D.1 ≤ M} {hEM : E.1 ≤ M} {hEM' : E.1 ≤ M'} {hFM : F.1 ≤ M'}
    {ha : M.punctured ⊆ Set.range a} {ha' : M'.punctured ⊆ Set.range a'}
    (m : chainPoint hDM hEM ha ⟶ chainPoint hd he hl)
    (m' : chainPoint hEM' hFM ha' ⟶ chainPoint he' hf hl')
    (hm : (heckeModified X (hopfGroup k H) ι).map m = (heckeSource X (hopfGroup k H) ι').map m')
    (hp : ∀ i, B.points i =
      testHom (HeckePoint.Hom.map m) ≫ A.points (ModuleOperation.labelMap o i)) :
    ∃ g : GlobalChain.Hom A B, g.operation = o ∧
      ∀ (ed : D.1 ≤ d.1.lift g.operation) (ee : E.1 ≤ e.1.lift g.operation)
        (ef : F.1 ≤ f.1.lift g.operation) (eN : M ≤ N.lift g.operation)
        (eN' : M' ≤ N'.lift g.operation)
        (el : ∀ i, a i = ModuleOperation.labelMap g.operation (l i))
        (el' : ∀ i, a' i = ModuleOperation.labelMap g.operation (l' i)),
        chainPointMap g hDM hEM ha hd he hl ed ee eN el = m ∧
          chainPointMap g hEM' hFM ha' he' hf hl' ee ef eN' el' = m' := by
  subst hD hE hF hM hM'
  obtain ⟨φ, p, q, hφ, ep, eq, hn⟩ := exists_fits_of_pointHom hl₀ m
  obtain ⟨φ', q', r, hφ', eq', er, hn'⟩ := exists_fits_of_pointHom hl₀' m'
  obtain rfl : φ = φ' := hφ.symm.trans ((congrArg BunPoint.Hom.map hm).trans hφ')
  obtain rfl : q = q' := MapOver.ext (eq.symm.trans
    ((congrArg (fun x => (BunPoint.Hom.torsor x).hom) hm).trans eq'))
  have hp' : ∀ i, B.points i = testHom φ ≫ A.points (ModuleOperation.labelMap o i) := fun i =>
    (hp i).trans (congrArg (fun z => testHom z ≫ A.points (ModuleOperation.labelMap o i)) hφ)
  obtain ⟨n, hpn, hqn⟩ := hn hp'
  obtain ⟨n', hqn', hrn⟩ := hn' hp'
  obtain ⟨top, htop⟩ := exists_fits (hp := hp') (le_wholeNode e.1) q
  have h₁ := hqn.of_le hpn (le_wholeNode N) htop
  have h₂ := hqn'.of_le hrn (le_wholeNode N') htop
  obtain ⟨g, ho, hg, hgc⟩ := exists_chainHom_of_fits (top := top) fun c => by
    rcases hcuts c with rfl | rfl | rfl
    exacts [⟨p, h₁⟩, ⟨q, htop⟩, ⟨r, h₂⟩]
  exact ⟨g, ho, fun ed ee ef _ _ _ _ =>
    ⟨HeckePoint.Hom.ext (hg.trans hφ.symm) ((hgc d p h₁ ed).trans ep.symm)
      ((hgc e q htop ee).trans eq.symm),
    HeckePoint.Hom.ext (hg.trans hφ'.symm) ((hgc e q htop ee).trans eq'.symm)
      ((hgc f r h₂ ef).trans er.symm)⟩⟩

end Morphisms

end LanglandsStatement.HeckeStackChains

end
