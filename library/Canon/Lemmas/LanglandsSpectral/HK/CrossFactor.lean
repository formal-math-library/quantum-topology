import Canon.Lemmas.LanglandsSpectral.HK.CrossRestriction

/-!
# Restrictions to discs factor uniquely

For a smooth projective curve a map from a chain on the curve to a chain on discs factors uniquely
every other one whose operation and algebra factor through its own.  So the restriction to the
discs of an acting colour is essentially unique.

## Main results

* `LanglandsSpectral.CrossChain.existsUnique_factor`
-/

noncomputable section

universe u w

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsSpectral.CrossChain

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

/-- A node of the curve restricts to an equal one by the identity of the curve. -/
theorem restrictDomain_ι_of_le {ρ : ModuleOperation.{w}} {R : CommAlgCat.{u} k}
    (x : Fin ρ.tgt.size → (testScheme R ⟶ X)) {n n' : GlobalNode ρ} (h : n ≤ n') :
    GlobalNode.restrictDomain x h ≫ graphsComplementι _ = graphsComplementι _ := by
  rw [GlobalNode.restrictDomain, GlobalNode.domainHom_ι]
  simp [testHom]

/-- Maps to the discs of chains on discs over the same map of parts agree on the curve. -/
theorem base_comp_eq {A : GlobalChain.{u, w} X G} {B C : ChainPoint.{u, w} X G}
    {φ : A.algebra ⟶ B.algebra} {φ' : A.algebra ⟶ C.algebra} (o : B.operation ⟶ C.operation)
    (ψ : B.algebra ⟶ C.algebra)
    (hp : ∀ i, C.points i = testHom ψ ≫ B.points (FactorisationOperation.labelMap o i))
    (hψ : φ ≫ ψ = φ') (n : ChainNode C.operation) {p q : GlobalNode A.operation} (hle : q ≤ p)
    (r : DiscRestriction (B.torsor (n.lift o)) (A.torsor p) (graphsComplementι _) φ)
    (r' : DiscRestriction (C.torsor n) (A.torsor q) (graphsComplementι _) φ') :
    functionsTestHom X (ChainPoint.liftDiscHom o ψ hp n) ≫ r.base ≫
      GlobalNode.restrictDomain A.points hle = r'.base := by
  refine graphsComplement.hom_ext ?_
  rw [Category.assoc, Category.assoc, restrictDomain_ι_of_le]
  subst hψ
  exact discToCurve_eq (D := n.disc C.points)
    (r.isDiscToCurve.functionsTestHom_comp (ChainPoint.liftDiscHom o ψ hp n)) r'.isDiscToCurve

variable {A : GlobalChain.{u, w} X G}

/-- The maps of bundles through those to the curve exist and are natural. -/
theorem exists_torsors {B C : ChainPoint.{u, w} X G} {φ : A.algebra ⟶ B.algebra}
    {φ' : A.algebra ⟶ C.algebra} (o : B.operation ⟶ C.operation) (ψ : B.algebra ⟶ C.algebra)
    (hp : ∀ i, C.points i = testHom ψ ≫ B.points (FactorisationOperation.labelMap o i))
    (hψ : φ ≫ ψ = φ') (ν : ChainNode B.operation → GlobalNode A.operation)
    (ν' : ChainNode C.operation → GlobalNode A.operation)
    (hle : ∀ n, ν' n ≤ ν (n.lift o))
    (r : ∀ n, DiscRestriction (B.torsor n) (A.torsor (ν n)) (graphsComplementι _) φ)
    (r' : ∀ n, DiscRestriction (C.torsor n) (A.torsor (ν' n)) (graphsComplementι _) φ')
    (hν : ∀ {n n' : ChainNode B.operation}, n ≤ n' → n'.support.Nonempty → ν n ≤ ν n')
    (hν' : ∀ {n n' : ChainNode C.operation}, n ≤ n' → n'.support.Nonempty → ν' n ≤ ν' n')
    (hr : ∀ {n n' : ChainNode B.operation} (h : n ≤ n') (hn : n'.support.Nonempty),
      (B.restrict h).hom ≫ (r n).torsor.hom = (r n').torsor.hom ≫ (A.restrict (hν h hn)).hom)
    (hr' : ∀ {n n' : ChainNode C.operation} (h : n ≤ n') (hn : n'.support.Nonempty),
      (C.restrict h).hom ≫ (r' n).torsor.hom = (r' n').torsor.hom ≫ (A.restrict (hν' h hn)).hom) :
    ∃ t : ∀ n : ChainNode C.operation,
        MapOver (functionsTestHom X (ChainPoint.liftDiscHom o ψ hp n)) (C.torsor n)
          (B.torsor (n.lift o)),
      (∀ {n n' : ChainNode C.operation} (h : n ≤ n'),
          (C.restrict h).hom ≫ (t n).hom =
            (t n').hom ≫ (B.restrict (ChainNode.lift_monotone o h)).hom) ∧
        (∀ n, (t n).hom ≫ (r (n.lift o)).torsor.hom ≫ (A.restrict (hle n)).hom =
          (r' n).torsor.hom) := by
  let e := fun n : ChainNode C.operation => (r (n.lift o)).torsor.comp (A.restrict (hle n))
  have hw := fun n => base_comp_eq o ψ hp hψ n (hle n) (r (n.lift o)) (r' n)
  let t := fun n => (e n).lift (r' n).torsor
    (functionsTestHom X (ChainPoint.liftDiscHom o ψ hp n)) (hw n)
  have ht : ∀ n, (t n).hom ≫ (r (n.lift o)).torsor.hom ≫ (A.restrict (hle n)).hom =
      (r' n).torsor.hom := fun n => MapOver.lift_hom_fst (e n) _ _ _
  refine ⟨t, fun {n n'} h => ?_, ht⟩
  by_cases hn : n'.support.Nonempty
  · have hn' : (n'.lift o).support.Nonempty := hn.image _
    apply (e n).isPullback.hom_ext
    · change ((C.restrict h).hom ≫ (t n).hom) ≫ (r _).torsor.hom ≫ (A.restrict _).hom =
        ((t n').hom ≫ (B.restrict _).hom) ≫ (r _).torsor.hom ≫ (A.restrict _).hom
      rw [Category.assoc, ht n, hr' h hn, ← ht n', Category.assoc, Category.assoc,
        Category.assoc, ← Category.assoc (B.restrict _).hom, hr _ hn', Category.assoc,
        A.restrict_trans, A.restrict_trans]
    · rw [Category.assoc, (t n).isPullback.w, ← Category.assoc, (C.restrict h).isPullback.w,
        Category.assoc, Category.assoc, (B.restrict _).isPullback.w, ← Category.assoc (t n').hom,
        (t n').isPullback.w, Category.assoc]
      refine congrArg (_ ≫ ·) ?_
      refine (ChainPoint.functionsTestHom_comp (ChainPoint.liftDiscHom o ψ hp n)
        (ChainNode.discHom C.disjoint h)
        (ChainPoint.liftDiscHom o ψ hp n ≫ ChainNode.discHom C.disjoint h) rfl).trans
          (ChainPoint.functionsTestHom_comp (ChainNode.discHom B.disjoint _) _ _ ?_).symm
      exact (Category.id_comp ψ).trans (Category.comp_id ψ).symm
  · have := isEmpty_disc C.points n' hn
    exact hom_ext_of_isEmpty (C.torsor n').proj _ _

variable {B C : ColourChain.{u, w} X G} (g : B.operation ⟶ C.operation)

/-- The map of operations of chains under a map of colour operations. -/
def chainOperation : B.chain.operation ⟶ C.chain.operation :=
  eqToHom B.operation_eq ≫ ColourOperation.toFactorisation.map g ≫ eqToHom C.operation_eq.symm

/-- Its lift of nodes is that of the map of colour operations. -/
theorem node_lift_chainOperation (n : ChainNode C.chain.operation) :
    B.node (n.lift (chainOperation g)) =
      (C.node n).lift (ColourOperation.toFactorisation.map g) := by
  obtain ⟨τ, b, e⟩ := B
  obtain ⟨τ', b', e'⟩ := C
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := b
  obtain ⟨op', R', x', hx', t', r', r₁', r₂'⟩ := b'
  dsimp only at e e'
  subst e e'
  simp only [chainOperation, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Its labels are those of the map of colour operations. -/
theorem label_chainOperation (i : FactorisationOperation.Label C.chain.operation) :
    ∃ j, C.label j = i ∧ FactorisationOperation.labelMap (chainOperation g) i =
      B.label (FactorisationOperation.labelMap (ColourOperation.toFactorisation.map g) j) := by
  obtain ⟨τ, b, e⟩ := B
  obtain ⟨τ', b', e'⟩ := C
  obtain ⟨op, R, x, hx, t, r, r₁, r₂⟩ := b
  obtain ⟨op', R', x', hx', t', r', r₁', r₂'⟩ := b'
  dsimp only at e e'
  subst e e'
  refine ⟨i, rfl, ?_⟩
  simp only [chainOperation, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Equal maps to discs have equal maps to the curve. -/
theorem restriction_congr {f f' : CrossChain A B} (e : f = f') (n : ChainNode B.chain.operation)
    (h : f'.operation.lift (B.node n) ≤ f.operation.lift (B.node n)) :
    (f.restriction n).torsor.hom ≫ (A.restrict h).hom = (f'.restriction n).torsor.hom := by
  subst e
  exact LanglandsStatement.GlobalChain.comp_restrict_self _ h

/-- **A map to discs factors uniquely** every other one over a map of parts and of algebras. -/
theorem existsUnique_factor
    (x : CrossChain A B) (y : CrossChain A C)
    (ψ : B.chain.algebra ⟶ C.chain.algebra) (hg : x.operation.postcomp g = y.operation)
    (hψ : x.map ≫ ψ = y.map) :
    ∃! m : B ⟶ C, ColourChain.Hom.operation m = g ∧
      ChainPoint.Hom.map (ColourChain.Hom.chain m) = ψ ∧ x.postcomp m = y := by
  have hp : ∀ i, C.chain.points i = testHom ψ ≫
      B.chain.points (FactorisationOperation.labelMap (chainOperation g) i) := fun i => by
    obtain ⟨j, rfl, e⟩ := label_chainOperation g i
    rw [y.points_eq, e, x.points_eq, ← hψ, ← hg, PuncturedDiscData.testHom_comp, Category.assoc,
      x.operation.labelMap_postcomp]
  have hle : ∀ n : ChainNode C.chain.operation, y.operation.lift (C.node n) ≤
      x.operation.lift (B.node (n.lift (chainOperation g))) := fun n => by
    rw [node_lift_chainOperation, ← hg, x.operation.lift_postcomp]
  obtain ⟨t, hnat, ht⟩ := exists_torsors (chainOperation g) ψ hp hψ
    (fun n => x.operation.lift (B.node n)) (fun n => y.operation.lift (C.node n)) hle
    x.restriction y.restriction
    (fun h hn => x.operation.lift_mono (B.node_mono h) (B.node_support_nonempty hn))
    (fun h hn => y.operation.lift_mono (C.node_mono h) (C.node_support_nonempty hn))
    x.naturality y.naturality
  let m : B ⟶ C :=
    ⟨g, ⟨chainOperation g, ψ, hp, t, hnat⟩, by simp [chainOperation]⟩
  refine ⟨m, ⟨rfl, rfl, LanglandsStatement.CrossChain.ext' hg hψ (fun n => ?_) fun n => ?_⟩, ?_⟩
  · have h₁ : IsDiscToCurve (n.disc C.chain.points) (x.map ≫ ψ)
        (((x.postcomp m).restriction n).base ≫ graphsComplementι _) :=
      ((x.postcomp m).restriction n).isDiscToCurve
    rw [hψ] at h₁
    exact discToCurve_eq h₁ (y.restriction n).isDiscToCurve
  · refine (LanglandsStatement.GlobalChain.comp_restrict _ _ _).trans ?_
    exact (Category.assoc _ _ _).trans (ht n)
  · rintro ⟨g', ⟨o', ψ', hp', t', hn'⟩, he'⟩ ⟨h₁, h₂, h₃⟩
    dsimp only at h₁ h₂
    subst h₁ h₂
    have ho : o' = chainOperation g' := by
      rw [chainOperation, ← he']
      simp
    subst ho
    refine ColourChain.Hom.ext' rfl (LanglandsStatement.ChainPoint.Hom.ext' rfl rfl fun n => ?_)
    refine (LanglandsStatement.ChainPoint.comp_restrict_self _ _).trans ?_
    apply ((x.restriction (n.lift (chainOperation g'))).torsor.comp
      (A.restrict (hle n))).isPullback.hom_ext
    · refine Eq.trans ?_ (ht n).symm
      refine Eq.trans ?_ (restriction_congr h₃ n (h₃ ▸ le_rfl))
      exact ((LanglandsStatement.GlobalChain.comp_restrict _ _ _).trans
        (Category.assoc _ _ _)).symm
    · exact (t' n).isPullback.w.trans (t n).isPullback.w.symm

end LanglandsSpectral.CrossChain
