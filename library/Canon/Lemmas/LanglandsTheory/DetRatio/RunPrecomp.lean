import Canon.Lemmas.LanglandsTheory.DetRatio.RunLatticeHoms
import Canon.Lemmas.LanglandsTheory.DetRatio.RunRatioExists
import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioBaseChange

/-!
# Ratios along runs commute with maps of chains on the curve

A map of chains on the curve keeps the discs, and the disc squares of a run over the two chains
map to each other by the identities on the discs.  So maps of values carried by the morphism of
bundles on the curve have one ratio along the run.

## Main results

* `LanglandsTheory.isReadingMap_precomp`, `LanglandsTheory.isReadingMap_precompFst`
* `LanglandsTheory.IsRunRatio.eq_of_precomp`, `LanglandsTheory.IsRunRatio.eq_of_carries_precomp`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)}
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n n' n₀ : ChainNode B.chain.operation}

variable (B L) in
/-- The identity of the disc of some labels. -/
def discId : runDisc B.chain L ⟶ runDisc B.chain L :=
  𝟙 _

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
variable (B L) in
/-- The identity of the disc of some labels induces the identity of its functions. -/
theorem functionsTestHom_discId :
    functionsTestHom X (discId B L) = 𝟙 _ := by
  rw [functionsTestHom, discId, CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id]

/-- The identity of the bundle on the disc of a node. -/
abbrev discIdMap (n : ChainNode B.chain.operation) :
    MapOver (functionsTestHom X (discId B L)) (B.chain.torsor (n.around L))
      (B.chain.torsor (n.around L)) :=
  MapOver.idMap _ (functionsTestHom_discId B L)

omit [IsAlgClosed k] in
/-- Inverse images along it are the sections. -/
theorem pullback_discIdMap (t : B.chain.SectionsOn L n) :
    DiscSections.pullback (discId B L) (discIdMap n) t = t :=
  DiscSections.pullback_id (f := 𝟙 (runDisc B.chain L)) (discIdMap n) rfl t

variable (f : CrossChain A B) (g : A' ⟶ A) {hL : L.Nonempty}

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The maps of algebras commute. -/
theorem precomp_map :
    (f.precomp g).map ≫ (discId B L).map = GlobalChain.Hom.map g ≫ f.map :=
  Category.comp_id _

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The nodes on the curve over a node on the discs. -/
theorem precomp_lift (m : ChainNode B.chain.operation) :
    (f.precomp g).operation.lift (B.node m) ≤
      (f.operation.lift (B.node m)).lift (GlobalChain.Hom.operation g) :=
  (f.operation.lift_precomp (GlobalChain.Hom.operation g) (B.node m)).le

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The restriction of the composite is that followed by the map of chains. -/
theorem precomp_restriction (m : ChainNode B.chain.operation) :
    (discIdMap (L := L) m).hom ≫ ((f.precomp g).restriction (m.around L)).torsor.hom =
      (f.restriction (m.around L)).torsor.hom ≫ (GlobalChain.Hom.torsor g _).hom ≫
        (A'.restrict (precomp_lift f g (m.around L))).hom :=
  (Category.id_comp _).trans (Category.assoc _ _ _)

/-- The side over the composite maps to that over the map. -/
def precompSideHom (h : ChainNode.AgreesOff n n₀ L) :
    DiscSquare.Side.Hom (runSquareHom (f.precomp g) f (discId B L) n₀ n₀)
      (runSide (f.precomp g) hL h) (runSide f hL h) :=
  runSideHom (f.precomp g) f g (discId B L) (precomp_map f g) h h
    (precomp_lift f g (n.around L)) (discIdMap n) (precomp_restriction f g n)

/-- It keeps the sections at the node. -/
theorem discSections_precompSideHom (h : ChainNode.AgreesOff n n₀ L)
    (t : B.chain.SectionsOn L n) :
    discSections (precompSideHom f g (hL := hL) h) (runBaseSection (f.precomp g) hL h t) =
      runBaseSection f hL h t :=
  (discSections_runGlobal (f.precomp g) f g (discId B L) (precomp_map f g) h h
    (precomp_lift f g (n.around L)) (discIdMap n) (precomp_restriction f g n) t).trans
    (congrArg (runBaseSection f hL h) (pullback_discIdMap t))

/-- The reading at the top open of a class is the class of a section. -/
theorem runReading_top (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀ L)
    (hn : ChainNode.AgreesOff n n' L) (e : ℕ) (z : B.chain.SectionsOn L n') :
    runReading f hL h h' hn e (runBase B) (Submodule.Quotient.mk z) = runClass f hL h h' e z :=
  classRes_self (W := runBase B) le_top (runClassLinear f hL h h' e z)

/-- The reading of the first node at the top open of a class is the class of a section. -/
theorem runReadingFst_top (h : ChainNode.AgreesOff n n₀ L) (hn : ChainNode.AgreesOff n n' L)
    (e : ℕ) (z : B.chain.SectionsOn L n) :
    runReadingFst f hL h hn e (runBase B) (Submodule.Quotient.mk z) = runClass f hL h h e z :=
  classRes_self (W := runBase B) le_top (runClassLinear f hL h h e z)

/-- The identity of a quotient follows the map of the second side. -/
theorem isReadingMap_precomp (h : ChainNode.AgreesOff n n₀ L)
    (h' : ChainNode.AgreesOff n' n₀ L) (hn : ChainNode.AgreesOff n n' L) (e : ℕ) :
    IsReadingMap (precompSideHom f g (hL := hL) h') (runReading (f.precomp g) hL h h' hn e)
      (runReading f hL h h' hn e) (LinearMap.id (R := B.chain.algebra)) := fun t x ht => by
  obtain ⟨z, rfl⟩ := surjective_runGlobal (f.precomp g) (hL := hL) h' x
  have e' : t = Submodule.Quotient.mk z :=
    (isClassReading_runReading (f.precomp g) hL h h' hn).bijective.1
      (ht.trans (runReading_top (f.precomp g) h h' hn e z).symm)
  subst e'
  exact (runReading_top f h h' hn e z).trans
    (congrArg (classMk _ _ _ _ e _) (discSections_precompSideHom f g h' z).symm)

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- The identity of a quotient follows the map of the first side. -/
theorem isReadingMap_precompFst (hH : IsReductive k H) (h : ChainNode.AgreesOff n n₀ L)
    (hn : ChainNode.AgreesOff n n' L) {e : ℕ}
    (hfst : (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e).map
        (LinearMap.fst _ (B.chain.SectionsOn L n) (B.chain.SectionsOn L n')) =
      B.chain.graphsSumIdeal L ^ e • ⊤) :
    IsReadingMap (precompSideHom f g (hL := hL) h) (runReadingFst (f.precomp g) hL h hn e)
      (runReadingFst f hL h hn e) (LinearMap.id (R := B.chain.algebra)) := fun t x ht => by
  obtain ⟨z, rfl⟩ := surjective_runGlobal (f.precomp g) (hL := hL) h x
  have e' : t = Submodule.Quotient.mk z :=
    (isClassReading_runReadingFst (f.precomp g) hL h hn hH hfst).bijective.1
      (ht.trans (runReadingFst_top (f.precomp g) h hn e z).symm)
  subst e'
  exact (runReadingFst_top f h hn e z).trans
    (congrArg (classMk _ _ _ _ e _) (discSections_precompSideHom f g h z).symm)

variable {Lb : StackLine (bunStack X (hopfGroup k H))} {U₀ U₁ : X.left.affineOpens}
  {hcov : U₀.1 ⊔ U₁.1 = ⊤} {ev : DetEval Lb U₀ U₁} {D : RootSet B.chain.operation}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The identity of the disc covers its points. -/
theorem discId_cover (p : testScheme B.chain.algebra ⟶ X) (hp : p ∈ (runDisc B.chain L).points) :
    testHom (discId B L).map ≫ p ∈ (runDisc B.chain L).points := by
  rw [show (discId B L).map = 𝟙 _ from rfl, PuncturedDiscData.testHom_id, Category.id_comp]
  exact hp

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The maps of two sides respect the lattices. -/
theorem isLatticeHom_precompSideHom (h : ChainNode.AgreesOff n n₀ L)
    (h' : ChainNode.AgreesOff n' n₀ L) {e M M' : ℕ}
    (hl : (runSide (f.precomp g) hL h).IsLattice (runSide (f.precomp g) hL h')
      (adjointComodule k H) e M)
    (hl' : (runSide f hL h).IsLattice (runSide f hL h') (adjointComodule k H) e M') :
    IsLatticeHom (precompSideHom f g (hL := hL) h) (precompSideHom f g (hL := hL) h')
      (adjointComodule k H) hl hl' :=
  isLatticeHom_runSideHom (f.precomp g) f g (discId B L) (precomp_map f g) h h
    (precomp_lift f g (n.around L)) (discIdMap n) (precomp_restriction f g n) h' h'
    (precomp_lift f g (n'.around L)) (discIdMap n') (precomp_restriction f g n')
    (precomp_lift f g (n₀.offPoints L)) discId_cover hl hl'

omit [IsAlgClosed k] [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The first node of a run agrees with itself off its labels. -/
private theorem selfOff (D : RootSet B.chain.operation) :
    ChainNode.AgreesOff D.before D.before D.labels :=
  agreesOff_refl _ _

omit [IsAlgClosed k] [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The last node of a run agrees with the first off its labels. -/
private theorem backOff (D : RootSet B.chain.operation) :
    ChainNode.AgreesOff D.after D.before D.labels :=
  agreesOff_symm D.agreesOff_before_after

omit [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Maps of values carried on the curve are carried by the maps of sides.** -/
theorem carries_precompSideHom {a : (f.precomp g).LineRatio Lb D.before D.after rfl rfl}
    {b : f.LineRatio Lb D.before D.after rfl rfl}
    {a' : Lb.module (baseCutPoint (f.precomp g) D.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint (f.precomp g) D.after rfl)}
    {b' : Lb.module (baseCutPoint f D.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f D.after rfl)}
    (ha : Lb.Carries (toBaseCut (f.precomp g) D.before rfl)
      (toBaseCut (f.precomp g) D.after rfl) a a')
    (hb : Lb.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) b b')
    (hab : Lb.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) a b) :
    Lb.Carries (sideMap (precompSideHom f g (hL := D.labels_nonempty) (selfOff D)))
      (sideMap (precompSideHom f g (hL := D.labels_nonempty) (backOff D))) a' b' :=
  carries_baseCutHom (f.precomp g) f g (discId B D.labels).map (precomp_map f g)
    (precomp_lift f g D.before) (precomp_lift f g D.after) ha hb hab

set_option maxHeartbeats 800000 in -- squares of both maps to the discs
/-- At one exponent the square ratios of carried maps agree. -/
theorem stageRatio_eq_of_precomp (hH : IsReductive k H) {e r M M' : ℕ}
    (hs : IsStage B.chain.algebra (B.chain.graphsSumIdeal D.labels)
      (B.chain.agreeing D.agreesOff_before_after)
      (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e) r)
    (hfst : (powerStage (B.chain.graphsSumIdeal D.labels)
        (B.chain.agreeing D.agreesOff_before_after) e).map (LinearMap.fst _ _ _) =
      B.chain.graphsSumIdeal D.labels ^ e • ⊤)
    (hl : (runSide (f.precomp g) D.labels_nonempty (selfOff D)).IsLattice
      (runSide (f.precomp g) D.labels_nonempty (backOff D)) (adjointComodule k H) e M)
    (hl' : (runSide f D.labels_nonempty (selfOff D)).IsLattice
      (runSide f D.labels_nonempty (backOff D))
      (adjointComodule k H) e M')
    {a' : Lb.module (sideObj (runSide (f.precomp g) D.labels_nonempty (selfOff D)))
      →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide (f.precomp g) D.labels_nonempty (backOff D)))}
    {b' : Lb.module (sideObj (runSide f D.labels_nonempty (selfOff D))) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f D.labels_nonempty (backOff D)))}
    (hab : Lb.Carries (sideMap (precompSideHom f g (hL := D.labels_nonempty) (selfOff D)))
      (sideMap (precompSideHom f g (hL := D.labels_nonempty) (backOff D))) a' b') {φ φ'}
    (hφ : IsSquareRatio hcov ev
      (isLattice_self (runSide (f.precomp g) D.labels_nonempty (selfOff D))
        (adjointComodule k H) e) hl
      (runReadingFst (f.precomp g) D.labels_nonempty (selfOff D) D.agreesOff_before_after e)
      (runReading (f.precomp g) D.labels_nonempty (selfOff D) (backOff D)
        D.agreesOff_before_after e) r a' φ)
    (hφ' : IsSquareRatio hcov ev
      (isLattice_self (runSide f D.labels_nonempty (selfOff D)) (adjointComodule k H) e) hl'
      (runReadingFst f D.labels_nonempty (selfOff D) D.agreesOff_before_after e)
      (runReading f D.labels_nonempty (selfOff D) (backOff D) D.agreesOff_before_after e) r b' φ') :
    φ = φ' := by
  have := hs.2.1.1
  have := hs.2.1.2.1
  have := hs.2.2.1.1
  have := hs.2.2.1.2.1
  refine LinearMap.ext fun z => ?_
  have key := hφ.semilinearMap_eq (ν := (discId B D.labels).map) hcov ev
    (π := LinearMap.id) (π₁ := LinearMap.id)
    (isLatticeHom_precompSideHom f g (hL := D.labels_nonempty) (selfOff D) (selfOff D) _ _)
    (isLatticeHom_precompSideHom f g (hL := D.labels_nonempty) (selfOff D) (backOff D) hl hl')
    hs.2.1.2.2 hs.2.2.1.2.2 hs.2.1.2.2 hs.2.2.1.2.2
    (isClassReading_runReadingFst (f.precomp g) D.labels_nonempty (selfOff D) _ hH hfst)
    (isClassReading_runReading (f.precomp g) D.labels_nonempty (selfOff D) (backOff D) _)
    (isClassReading_runReadingFst f D.labels_nonempty (selfOff D) _ hH hfst)
    (isClassReading_runReading f D.labels_nonempty (selfOff D) (backOff D) _)
    (isReadingMap_precompFst f g hH (selfOff D) D.agreesOff_before_after hfst)
    (isReadingMap_precomp f g (selfOff D) (backOff D) D.agreesOff_before_after e)
    (top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩)
    (top_unique fun x _ => Submodule.subset_span ⟨x, rfl⟩) hab hφ' z
  exact (semilinearMap_of_id (fun _ => rfl) (fun _ => rfl) (φ z)).symm.trans
    (key.symm.trans (congrArg φ' (semilinearMap_of_id (fun _ => rfl) (fun _ => rfl) z)))

set_option maxHeartbeats 800000 in -- squares of both maps to the discs
/-- **Maps of values carried along a map of chains on the curve have one ratio.** -/
theorem IsRunRatio.eq_of_precomp (hH : IsReductive k H)
    {a' : Lb.module (sideObj (runSide (f.precomp g) D.labels_nonempty (selfOff D)))
      →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide (f.precomp g) D.labels_nonempty (backOff D)))}
    {b' : Lb.module (sideObj (runSide f D.labels_nonempty (selfOff D))) →ₗ[B.chain.algebra]
      Lb.module (sideObj (runSide f D.labels_nonempty (backOff D)))}
    (hab : Lb.Carries (sideMap (precompSideHom f g (hL := D.labels_nonempty) (selfOff D)))
      (sideMap (precompSideHom f g (hL := D.labels_nonempty) (backOff D))) a' b')
    {ω ω' : B.chain.RunDet D} (hω : IsRunRatio hcov ev (f.precomp g) D a' ω)
    (hω' : IsRunRatio hcov ev f D b' ω') : ω = ω' := by
  refine hω.elim fun e₁ he₁ => hω'.elim fun e₂ he₂ =>
    (exists_runExponent f D hH).elim fun e₃ he₃ =>
    (exists_runExponent (f.precomp g) D hH).elim fun e₄ he₄ => ?_
  refine (he₃ (e₁ + e₂ + e₃ + e₄) (by omega)).1.elim fun r hs => ?_
  refine (he₃ (e₁ + e₂ + e₃ + e₄) (by omega)).2.1.elim fun M' hl' => ?_
  refine (he₄ (e₁ + e₂ + e₃ + e₄) (by omega)).2.1.elim fun M hl => ?_
  exact eq_of_family_apply_eq hH (s := ⟨(_, r), hs⟩) (stageRatio_eq_of_precomp f g hH hs
      (he₃ (e₁ + e₂ + e₃ + e₄) (by omega)).2.2 hl hl' hab
      (he₁ _ (by omega) r M hs hl) (he₂ _ (by omega) r M' hs hl'))

/-- **The law of maps of chains on the curve for ratios of runs**: base changes of maps of values
carried along a map of chains on the curve have one ratio. -/
theorem IsRunRatio.eq_of_carries_precomp (hH : IsReductive k H)
    {a : (f.precomp g).LineRatio Lb D.before D.after rfl rfl}
    {a' : f.LineRatio Lb D.before D.after rfl rfl}
    {b : Lb.module (baseCutPoint (f.precomp g) D.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint (f.precomp g) D.after rfl)}
    {b' : Lb.module (baseCutPoint f D.before rfl) →ₗ[B.chain.algebra]
      Lb.module (baseCutPoint f D.after rfl)}
    (ha : Lb.Carries (toBaseCut (f.precomp g) D.before rfl)
      (toBaseCut (f.precomp g) D.after rfl) a b)
    (ha' : Lb.Carries (toBaseCut f D.before rfl) (toBaseCut f D.after rfl) a' b')
    {ω ω' : B.chain.RunDet D} (hω : IsRunRatio hcov ev (f.precomp g) D b ω)
    (hω' : IsRunRatio hcov ev f D b' ω')
    (hab : Lb.Carries (f.precompCutMap g D.before rfl) (f.precompCutMap g D.after rfl) a a') :
    ω = ω' :=
  IsRunRatio.eq_of_precomp f g hH (carries_precompSideHom f g ha ha' hab) hω hω'

end LanglandsTheory

end
