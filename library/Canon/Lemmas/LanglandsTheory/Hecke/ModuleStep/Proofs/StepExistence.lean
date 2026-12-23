import Canon.Lemmas.LanglandsTheory.Hecke.ModuleStep.Proofs.StepUnique

/-!
# Modifications from chains below a node

Suppose that a bundle on the curve with a map from the bundle of a part at a node, off its
punctured points, is the bundle at the start of a chain over the whole.  Then every modification of
the bundle at the start of a chain over the part is the modification of a point over that chain.

## Main results

* `LanglandsTheory.Hecke.exists_stepModification_of_chains`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

section Classes

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {R : Type u} [CommRing R] [Algebra k R]
  {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {P : SchemeTorsor G (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}

/-- Inverse images along identifications of algebras can be read backwards. -/
theorem isPush_eqToHom_symm {A B : CommAlgCat.{u} k} (e : A = B) {M : Modification A x P}
    {M' : Modification B x P} (h : Modification.IsPush (eqToHom e.symm).hom M' M) :
    Modification.IsPush (eqToHom e).hom M M' := by
  subst e
  simp only [eqToHom_refl, CommAlgCat.hom_id] at h ⊢
  exact h.symm

end Classes

section Bottom

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {V W U U' : GlobalChain.{u, u + 1} X G}
  {I : Type u} [Fintype I] {g : GlobalChain.Hom V U} (f : GlobalChain.Hom W U)
  (j : GlobalChain.Hom U U') {f' : GlobalChain.Hom W U'} [IsIso f'.map]
  {g' : GlobalChain.Hom V U'} {d : GlobalCut W.operation} {c : GlobalCut V.operation}
  {N : GlobalNode U.operation} {N' : GlobalNode U'.operation} {h₁ : c.1 ≤ N.lift g.operation}
  (h₂ : d.1 ≤ N.lift f.operation)
  {h₁' : c.1 ≤ N'.lift g'.operation} {h₂' : d.1 ≤ N'.lift f'.operation}
  {φ' : (V.cutBundle c.1 c.2).algebra ⟶ (W.cutBundle d.1 d.2).algebra}
  {hφ' : φ' ≫ f'.map = g'.map} {x : I → (testScheme (V.cutBundle c.1 c.2).algebra ⟶ X)}
  {hN' : ∀ i ∈ N'.punctured, ∃ i₀ : I, testHom (inv f'.map) ≫ U'.points i = paramTuple x φ'.hom i₀}
  {φ : (V.cutBundle c.1 c.2).algebra ⟶ U.algebra}
  (hN : ∀ i ∈ N.punctured, ∃ i₀ : I, testHom (𝟙 U.algebra) ≫ U.points i = paramTuple x φ.hom i₀)
  {hb : offToDomain N U.points (𝟙 U.algebra) φ x hN ≫ sourceBase g c N = offToBase x φ.hom}
  {hι : offToDomain N U.points (𝟙 U.algebra) φ x hN ≫ domainι U.points N =
    graphsComplementι (paramTuple x φ.hom)}

/-- **A bundle glued to the part at a node is the bundle of the first modification** of a chain
over the whole whose bundle at the start it is. -/
theorem isPush_bottomModification_of_bunHom (κ : U.algebra ⟶ W.algebra)
    (hκ : j.map ≫ inv f'.map = κ) (hφ : φ ≫ κ = φ') (hNN : N ≤ N'.lift j.operation)
    (hf : GlobalChain.Hom.comp f j = f') (hg : GlobalChain.Hom.comp g j = g')
    {S : SchemeTorsor G (X ⊗ testScheme U.algebra)}
    (s : MapOver (domainι U.points N) (U.torsor N) S)
    (μ : MapOver (X ◁ testHom κ) (W.cutBundle d.1 d.2).torsor S)
    (hμ : (sourceMap f d N h₂).hom ≫ μ.hom = s.hom) :
    Modification.IsPush κ.hom
      (ofBundleMaps (C := (⟨U.algebra, S⟩ : BunPoint X G)) x φ s (sourceMap g c N h₁)
        (offToDomain N U.points (𝟙 U.algebra) φ x hN) hι hb)
      (bottomModification f' g' d c N' h₁' h₂' φ' hφ' x hN') := by
  have hg₀ : c.1 ≤ N'.lift (GlobalChain.Hom.comp g j).operation := by rw [hg]; exact h₁'
  have hf₀ : d.1 ≤ N'.lift (GlobalChain.Hom.comp f j).operation := by rw [hf]; exact h₂'
  let m : (⟨U.algebra, S⟩ : BunPoint X G) ⟶ W.cutBundle d.1 d.2 := ⟨κ, μ⟩
  refine isPush_ofBundleMaps x m (nodeMap j N N' hNN) (congrArg CommAlgCat.Hom.hom hφ)
    (graphsComplement.hom_ext ?_) ?_ ?_
  · simp only [Category.assoc, restrictDomain_domainι, GlobalChain.liftDomain,
      GlobalNode.domainHom_ι]
    rw [← Category.assoc, offToDomain_ι, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
      ← PuncturedDiscData.testHom_comp, hι, complementMap_ι, algHomEquivSpec_eq_testHom, hκ]
  · change (sourceMap f' d N' h₂').hom ≫ μ.hom = _
    rw [← sourceMap_congr hf d N' hf₀ h₂', ← nodeMap_sourceMap f j d N N' hNN h₂ hf₀,
      Category.assoc, hμ]
  · exact (nodeMap_sourceMap g j c N N' hNN h₁ hg₀).trans (sourceMap_congr hg c N' hg₀ h₁')

end Bottom

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ρ ρ' : ModuleOperation.{u + 1}} {o : ρ ⟶ ρ'} {N : GlobalNode ρ'}

omit [IsAlgClosed k] in
/-- The start of a chain over the part lies under the node along any morphism. -/
theorem cutStart_le_lift {v b : (curveFibre X (hopfGroup k H) ρ').obj} (m : v ⟶ b)
    (hN : N.inputs = ∅) :
    (cutAt v (GlobalCut.start ρ')).1 ≤ (nodeAt b N).lift (GlobalChain.Hom.operation m.1) :=
  le_of_le_of_eq (start_le_lift_node _ hN) (nodeAt_lift m N)

omit [IsAlgClosed k] in
/-- The node over the start along a map of chains over the map to the part. -/
theorem wholeStart_le_lift {a : (curveFibre X (hopfGroup k H) ρ).obj}
    {b : (curveFibre X (hopfGroup k H) ρ').obj} (f : GlobalChain.Hom a.1 b.1)
    (hf : f.operation = eqToHom (operation_eq a) ≫ o ≫ eqToHom (operation_eq b).symm)
    (hN' : (GlobalCut.start ρ).1 ≤ N.lift o) :
    (cutAt a (GlobalCut.start ρ)).1 ≤ (nodeAt b N).lift f.operation := by
  refine le_of_le_of_eq (GlobalNode.lift_monotone _ hN') ?_
  refine (GlobalNode.lift_comp _ o N).symm.trans (Eq.trans ?_ (GlobalNode.lift_comp _ _ N))
  refine congrArg (fun g => GlobalNode.lift g N) (Eq.trans ?_ (congrArg (· ≫ eqToHom _) hf).symm)
  exact (eqToHom_conj_comp_eqToHom o _ _ _ _).symm

omit [IsAlgClosed k] in
/-- A map to the part from a chain over the whole factors through the transport. -/
theorem exists_hom_to_transport {a : (curveFibre X (hopfGroup k H) ρ).obj}
    {b : (curveFibre X (hopfGroup k H) ρ').obj} (f : GlobalChain.Hom a.1 b.1)
    (hf : f.operation = eqToHom (operation_eq a) ≫ o ≫ eqToHom (operation_eq b).symm)
    (ha : a.1.algebra = b.1.algebra) (hfmap : f.map = eqToHom ha) :
    ∃ ψ : b ⟶ (curveTransport X (hopfGroup k H) o).obj a,
      GlobalChain.Hom.map ψ.1 = eqToHom (ha.symm.trans (transportObj_snd
        (curveBase X (hopfGroup k H)) curveBase_exists_lift o a)) ∧
      GlobalChain.Hom.comp f ψ.1 =
        transportHom (curveBase X (hopfGroup k H)) curveBase_exists_lift o a := by
  let w : (curveBase X (hopfGroup k H)).obj b.1 ⟶
      (curveBase X (hopfGroup k H)).obj ((curveTransport X (hopfGroup k H) o).obj a).1 :=
    Prod.mkHom (eqToHom ((operation_eq b).trans
        (operation_eq ((curveTransport X (hopfGroup k H) o).obj a)).symm))
      (eqToHom (ha.symm.trans (transportObj_snd (curveBase X (hopfGroup k H))
        curveBase_exists_lift o a)))
  obtain ⟨ψ₀, ⟨hψ₀, hfψ⟩, -⟩ := curveBase_existsUnique_factor f
      (transportHom (curveBase X (hopfGroup k H)) curveBase_exists_lift o a) w (by
    rw [map_transportHom]
    refine Prod.ext ?_ ?_
    · exact (congrArg (· ≫ w.1) hf).trans (by simp [w])
    · refine (congrArg (· ≫ w.2) hfmap).trans (Eq.trans ?_ (eqToHom_trans ha (ha.symm.trans
        (transportObj_snd (curveBase X (hopfGroup k H)) curveBase_exists_lift o a))))
      rfl)
  exact ⟨⟨ψ₀, IsHomLift.of_fac' _ _ _ b.2 ((curveTransport X (hopfGroup k H) o).obj a).2
    ((congrArg Prod.fst hψ₀).trans (by simp [w]))⟩, congrArg Prod.snd hψ₀, hfψ⟩

variable {v : (curveFibre X (hopfGroup k H) ρ').obj}

omit [IsAlgClosed k] in
/-- **A bundle glued to the part at the node is the modification of a point** when it is the bundle
at the start of the chain of that point. -/
theorem isPush_stepModification_of_chain (hN : N.inputs = ∅)
    (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)
    (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
    {b : (curveFibre X (hopfGroup k H) ρ').obj} (m₀ : v ⟶ b)
    (ψ : b ⟶ (curveTransport X (hopfGroup k H) o).obj (stepChain y))
    (hy : m₀ ≫ ψ = stepTarget y) (f : GlobalChain.Hom (stepChain y).1 b.1)
    (hf : f.operation = eqToHom (operation_eq (stepChain y)) ≫ o ≫ eqToHom (operation_eq b).symm)
    (hfψ : GlobalChain.Hom.comp f ψ.1 = stepSource y)
    (ha : (stepChain y).1.algebra = b.1.algebra)
    (hψ : GlobalChain.Hom.map ψ.1 = eqToHom (ha.symm.trans (transportObj_snd
      (curveBase X (hopfGroup k H)) curveBase_exists_lift o (stepChain y))))
    (hmem : ∀ i ∈ (nodeAt b N).punctured, ∃ j : StepLabel N v,
      testHom (𝟙 b.1.algebra) ≫ b.1.points i =
        paramTuple (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom j)
    (hι : offToDomain (nodeAt b N) b.1.points (𝟙 b.1.algebra) (GlobalChain.Hom.map m₀.1)
        (stepPoints N v) hmem ≫ domainι b.1.points (nodeAt b N) =
      graphsComplementι (paramTuple (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom))
    (hbase : offToDomain (nodeAt b N) b.1.points (𝟙 b.1.algebra) (GlobalChain.Hom.map m₀.1)
        (stepPoints N v) hmem ≫ sourceBase m₀.1 (cutAt v (GlobalCut.start ρ')) (nodeAt b N) =
      offToBase (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom)
    {S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme b.1.algebra)}
    (s : MapOver (domainι b.1.points (nodeAt b N)) (b.1.torsor (nodeAt b N)) S)
    (μ : MapOver (X ◁ testHom (eqToHom ha.symm))
      ((stepChain y).1.cutBundle (cutAt (stepChain y) (GlobalCut.start ρ)).1
        (cutAt (stepChain y) (GlobalCut.start ρ)).2).torsor S)
    (hμ : (sourceMap f (cutAt (stepChain y) (GlobalCut.start ρ)) (nodeAt b N)
      (wholeStart_le_lift f hf hN')).hom ≫ μ.hom = s.hom) :
    Modification.IsPush (eqToHom ha.symm).hom
      (ofBundleMaps (E := stepBundle v) (C := (⟨b.1.algebra, S⟩ : BunPoint X (hopfGroup k H))) (stepPoints N v)
        (GlobalChain.Hom.map m₀.1) s
        (sourceMap m₀.1 (cutAt v (GlobalCut.start ρ')) (nodeAt b N) (cutStart_le_lift m₀ hN))
        (offToDomain (nodeAt b N) b.1.points (𝟙 b.1.algebra) (GlobalChain.Hom.map m₀.1)
          (stepPoints N v) hmem) hι hbase)
      (stepModification hN hN' y) := by
  have h₁ : GlobalChain.Hom.map ψ.1 ≫ inv (stepSource y).map = eqToHom ha.symm := by
    rw [IsIso.comp_inv_eq, map_stepSource, eqToHom_trans]
    exact hψ
  have h₂ : GlobalChain.Hom.comp m₀.1 ψ.1 = (stepTarget y).1 := congrArg Subtype.val hy
  have h₃ : GlobalChain.Hom.map m₀.1 ≫ eqToHom ha.symm = stepParam y := by
    refine (congrArg (_ ≫ ·) h₁.symm).trans ((Category.assoc _ _ _).symm.trans ?_)
    exact congrArg (· ≫ _) (congrArg GlobalChain.Hom.map h₂)
  exact isPush_bottomModification_of_bunHom f ψ.1 (wholeStart_le_lift f hf hN') hmem
    (eqToHom ha.symm) h₁ h₃ (nodeAt_lift ψ N).le hfψ h₂ s μ hμ

variable (hN : N.inputs = ∅) (hN' : (GlobalCut.start ρ).1 ≤ N.lift o)
  (hchain : ∀ (b : (curveFibre X (hopfGroup k H) ρ').obj), IsReduced b.1.algebra →
    ∀ (S : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme b.1.algebra))
    (s : MapOver (domainι b.1.points (nodeAt b N)) (b.1.torsor (nodeAt b N)) S),
    ∃ (a : (curveFibre X (hopfGroup k H) ρ).obj) (ha : a.1.algebra = b.1.algebra)
      (f : GlobalChain.Hom a.1 b.1)
      (hf : f.operation = eqToHom (operation_eq a) ≫ o ≫ eqToHom (operation_eq b).symm)
      (μ : MapOver (X ◁ testHom (eqToHom ha.symm))
        (a.1.cutBundle (cutAt a (GlobalCut.start ρ)).1 (cutAt a (GlobalCut.start ρ)).2).torsor S),
      f.map = eqToHom ha ∧
        (sourceMap f (cutAt a (GlobalCut.start ρ)) (nodeAt b N)
          (wholeStart_le_lift f hf hN')).hom ≫ μ.hom = s.hom)

omit [IsAlgClosed k] in
include hchain in
/-- Every modification over the algebra of an image of the chain is that of a point. -/
theorem exists_stepModification_at {b : (curveFibre X (hopfGroup k H) ρ').obj} (m₀ : v ⟶ b)
    (hb : IsReduced b.1.algebra)
    (M : Modification b.1.algebra (stepPoints N v) (stepBundle v).torsor)
    (hM : M.map = (GlobalChain.Hom.map m₀.1).hom) :
    ∃ (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
      (e : (stepChain y).1.algebra = b.1.algebra),
      Modification.IsPush (eqToHom e).hom (stepModification hN hN' y) M := by
  obtain ⟨φ, S, off⟩ := M
  dsimp only at hM
  subst hM
  have hmem : ∀ i ∈ (nodeAt b N).punctured, ∃ j : StepLabel N v,
      testHom (𝟙 b.1.algebra) ≫ b.1.points i =
        paramTuple (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom j := fun i hi => by
    refine ⟨⟨⟨ModuleOperation.labelMap (GlobalChain.Hom.operation m₀.1) i,
      nodeAt_lift m₀ N ▸ ⟨i, hi, rfl⟩⟩⟩, ?_⟩
    rw [m₀.1.points_eq i, ← Category.assoc, ← PuncturedDiscData.testHom_comp, Category.comp_id]
    exact congrArg (· ≫ _) (algHomEquivSpec_eq_testHom (GlobalChain.Hom.map m₀.1)).symm
  have hall : ∀ j : StepLabel N v, ∃ i ∈ (nodeAt b N).punctured,
      testHom (𝟙 b.1.algebra) ≫ b.1.points i =
        paramTuple (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom j := by
    rintro ⟨⟨l, hl⟩⟩
    obtain ⟨i, hi, rfl⟩ : l ∈ ((nodeAt b N).lift (GlobalChain.Hom.operation m₀.1)).punctured :=
      nodeAt_lift m₀ N ▸ hl
    refine ⟨i, hi, ?_⟩
    rw [m₀.1.points_eq i, ← Category.assoc, ← PuncturedDiscData.testHom_comp, Category.comp_id]
    exact congrArg (· ≫ _) (algHomEquivSpec_eq_testHom (GlobalChain.Hom.map m₀.1)).symm
  let a₀ := offToDomain (nodeAt b N) b.1.points (𝟙 b.1.algebra) (GlobalChain.Hom.map m₀.1)
    (stepPoints N v) hmem
  have : IsIso a₀ := isIso_offToDomain _ _ _ _ _ _ hall
  have hι : a₀ ≫ domainι b.1.points (nodeAt b N) = graphsComplementι
      (paramTuple (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom) := by
    rw [offToDomain_ι]
    simp [testHom]
    exact (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)
  have hbase : a₀ ≫ sourceBase m₀.1 (cutAt v (GlobalCut.start ρ')) (nodeAt b N) =
      offToBase (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom := by
    rw [sourceBase, ← Category.assoc, hι, offToBase, algHomEquivSpec_eq_testHom]
  let T₀ := (sourceMap m₀.1 (cutAt v (GlobalCut.start ρ')) (nodeAt b N)
    (cutStart_le_lift m₀ hN)).lift (MapOver.ofPullback (stepBundle v).torsor
      (offToBase (stepPoints N v) (GlobalChain.Hom.map m₀.1).hom)) a₀ hbase
  let s : MapOver (domainι b.1.points (nodeAt b N)) (b.1.torsor (nodeAt b N)) S :=
    (invOver T₀).compOver off (by rw [IsIso.inv_comp_eq, hι])
  have hT : T₀.hom ≫ s.hom = off.hom := by
    change T₀.hom ≫ (invOver T₀).hom ≫ off.hom = off.hom
    rw [← Category.assoc, hom_comp_invOver, Category.id_comp]
  obtain ⟨a, ha, f, hf, μ, hfmap, hμ⟩ := hchain b hb S s
  obtain ⟨ψ, hψ, hfψ⟩ := exists_hom_to_transport f hf ha hfmap
  refine ⟨⟨a, m₀ ≫ ψ⟩, ha, isPush_eqToHom_symm ha ?_⟩
  have hoff : (ofBundleMaps (E := stepBundle v) (C := (⟨b.1.algebra, S⟩ : BunPoint X (hopfGroup k H)))
      (stepPoints N v) (GlobalChain.Hom.map m₀.1) s
      (sourceMap m₀.1 (cutAt v (GlobalCut.start ρ')) (nodeAt b N) (cutStart_le_lift m₀ hN))
      a₀ hι hbase) = ⟨(GlobalChain.Hom.map m₀.1).hom, S, off⟩ :=
    congrArg (Modification.mk (GlobalChain.Hom.map m₀.1).hom S) (MapOver.ext hT)
  rw [← hoff]
  exact isPush_stepModification_of_chain hN hN' ⟨a, m₀ ≫ ψ⟩ m₀ ψ rfl f hf hfψ ha hψ hmem hι
    hbase s μ hμ

omit [IsAlgClosed k] in
include hchain in
/-- **Every modification of the bundle of a chain over the part is that of a point.** -/
theorem exists_stepModification_of_chains (A : CommAlgCat.{u} k) (hA : IsReduced A)
    (M : Modification A (stepPoints N v) (stepBundle v).torsor) :
    ∃ (y : (sliceTotal (curveTransport X (hopfGroup k H) o) v).obj)
      (e : (stepChain y).1.algebra = A),
      Modification.IsPush (eqToHom e).hom (stepModification hN hN' y) M := by
  obtain ⟨b, m₀, hm₀⟩ := (curveFibre X (hopfGroup k H) ρ').exists_lift v
    (CommAlgCat.ofHom M.map : (curveFibre X (hopfGroup k H) ρ').p.obj v ⟶ A)
  have hb : b.1.algebra = A := @IsHomLift.codomain_eq _ _ _ _
    (curveFibre X (hopfGroup k H) ρ').p _ _ _ _ _ m₀ hm₀
  subst hb
  refine exists_stepModification_at hN hN' hchain m₀ hA M ?_
  have h := @IsHomLift.fac' _ _ _ _ (curveFibre X (hopfGroup k H) ρ').p _ _ _ _ _ m₀ hm₀
  have h' : GlobalChain.Hom.map m₀.1 = CommAlgCat.ofHom M.map :=
    h.trans ((Category.id_comp _).trans (Category.comp_id _))
  rw [h']
  rfl

end LanglandsTheory.Hecke

end
