import Canon.Lemmas.LanglandsTheory.DetRatio.DiscRepeatedAlong
import Canon.Lemmas.LanglandsTheory.DetRatio.IdealChange
import Canon.Lemmas.LanglandsTheory.DetRatio.RunSquareMaps

/-!
# The disc square of a run with the pulled back ideal

Along a map of the discs of two runs that covers all points, the pulled back ideal of the graphs
above is that of the graphs below with repetitions, so the disc below is a disc along it.  The
square of the run with this ideal has the multiples by the powers of the image of the ideal above
and the stages of agreeing pairs for these powers as lattices.

## Main definitions

* `LanglandsTheory.pushedIdeal`, `LanglandsTheory.pushedSquare`, `LanglandsTheory.pushedSide`
* `LanglandsTheory.functionsRingHom`: the map of functions of a map of discs.

## Main results

* `LanglandsTheory.isDiscAlong_pushedIdeal`
* `LanglandsTheory.runGlobal_mem_pushed_smul_iff`, `LanglandsTheory.runGlobal_mem_pushed_image_iff`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

/-- Images of powers of an ideal along a commuting square of maps of rings. -/
theorem map_map_pow {R₀ R₁ S₀ S₁ : Type*} [CommRing R₀] [CommRing R₁] [CommRing S₀] [CommRing S₁]
    (p : R₀ →+* R₁) (g : R₁ →+* S₁) (f : R₀ →+* S₀) (q : S₀ →+* S₁) (h : ∀ r, g (p r) = q (f r))
    (J : Ideal R₀) (e : ℕ) : ((J ^ e).map p).map g = ((J.map f) ^ e).map q := by
  rw [← Ideal.map_pow, Ideal.map_map, Ideal.map_map,
    show g.comp p = q.comp f from RingHom.ext h]

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {B B' : ColourChain.{u, w} X (hopfGroup k H)}
  {L : Set (FactorisationOperation.Label B.chain.operation)}
  {L' : Set (FactorisationOperation.Label B'.chain.operation)}
  (d : runDisc B.chain L ⟶ runDisc B'.chain L')

/-- The map of functions of a map of discs. -/
abbrev functionsRingHom : (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u) →+*
    (PuncturedDiscData.functionsFunctor.obj (B'.chain.discOn L') : Type u) :=
  (PuncturedDiscData.functionsFunctor.map d).hom.toRingHom

/-- The pulled back ideal of the graphs. -/
abbrev pushedIdeal : (X ⊗ testScheme B'.chain.algebra).left.IdealSheafData :=
  (graphsIdeal (runDisc B.chain L).tuple).comap (X ◁ testHom d.map).left

variable (hcov : ∀ p ∈ (runDisc B.chain L).points,
  testHom d.map ≫ p ∈ (runDisc B'.chain L').points)

omit [IsAlgClosed k] in
/-- It is the ideal of the graphs of the pulled back points. -/
theorem pushedIdeal_eq :
    pushedIdeal d = graphsIdeal fun p => testHom d.map ≫ (runDisc B.chain L).tuple p := by
  rw [pushedIdeal, show (X ◁ testHom d.map).left = testMap (X := X) (testHom d.map) from rfl,
    comap_graphsIdeal]

include hcov in
/-- **The disc below is a disc along it.** -/
theorem isDiscAlong_pushedIdeal : IsDiscAlong (runDiscι B' L') (pushedIdeal d) := by
  rw [pushedIdeal_eq]
  exact isDiscAlong_toDisc_pulled (isDiscInclusion_runInclusion B' L')
    (runDisc_punctured B'.chain L') (fun p => ⟨⟨_, hcov p.1 p.2⟩, rfl⟩)
    (PuncturedDiscData.isSubtuple d)

include hcov in
omit [IsAlgClosed k] in
/-- It has the support of the graphs below. -/
theorem compl_support_pushedIdeal :
    (pushedIdeal d).support.compl = (graphsIdeal (runDisc B'.chain L').tuple).support.compl := by
  refine congrArg TopologicalSpace.Closeds.compl (TopologicalSpace.Closeds.ext ?_)
  rw [pushedIdeal_eq, support_graphsIdeal, support_graphsIdeal]
  refine Set.Subset.antisymm (Set.iUnion_subset fun p => ?_) (Set.iUnion_subset fun q => ?_)
  · exact Set.subset_iUnion_of_subset ⟨_, hcov p.1 p.2⟩ subset_rfl
  · obtain ⟨p, hp, e⟩ := d.exists_eq q.1 q.2
    refine Set.subset_iUnion_of_subset ⟨p, hp⟩ (le_of_eq ?_)
    exact congrArg (fun r : testScheme B'.chain.algebra ⟶ X => Set.range
      (pullback.lift r.left (𝟙 (testScheme B'.chain.algebra).left) (by simp) :
        (testScheme B'.chain.algebra).left ⟶
          pullback X.hom (testScheme B'.chain.algebra).hom)) e.symm

variable [Algebra.FiniteType k H] {A A' : GlobalChain.{u, w} X (hopfGroup k H)}
  (f : CrossChain A B) (f' : CrossChain A' B') (n₀ : ChainNode B.chain.operation)
  {n n' n₀' : ChainNode B'.chain.operation}

variable (n₀') in
/-- **The square of the run below with the pulled back ideal.** -/
abbrev pushedSquare : DiscSquare H (X ⊗ testScheme B'.chain.algebra) :=
  withIdeal (runDiscSquare f' L' n₀') (isDiscAlong_pushedIdeal d hcov)
    (compl_support_pushedIdeal d hcov)

/-- The side of a node in it. -/
abbrev pushedSide (hL' : L'.Nonempty) (h : ChainNode.AgreesOff n n₀' L') :
    (pushedSquare d hcov f' n₀').Side :=
  sideWithIdeal _ (isDiscAlong_pushedIdeal d hcov) (compl_support_pushedIdeal d hcov)
    (runSide f' hL' h)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- Global functions go along the map of discs. -/
theorem appTop_functionsTestHom (r : (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) :
    Type u)) :
    (functionsTestHom X d).left.appTop (DiscSections.globalHom (runDisc B.chain L) r) =
      DiscSections.globalHom (runDisc B'.chain L') (functionsRingHom d r) :=
  (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom (functionsRingHom d)))) r).symm

include f f' n₀ in
omit [Algebra.FiniteType k H] in
/-- The powers of the pulled back ideal on the disc are those of the image of the ideal above. -/
theorem ideal_comap_pushed_pow (e : ℕ) :
    ((pushedIdeal d ^ e).comap (runDiscι B' L').left).ideal
        ⟨(⊤ : (runDiscSquare f' L' n₀').D.left.Opens), isAffineOpen_top _⟩ =
      ((B.chain.graphsSumIdeal L).map (functionsRingHom d) ^ e).map (runFunctions f' L' n₀') := by
  rw [pushedIdeal, ← Scheme.IdealSheafData.comap_pow, ← Scheme.IdealSheafData.comap_comp,
    ← discBase_comm (runSquareHom f f' d n₀ n₀'), Scheme.IdealSheafData.comap_comp,
    Scheme.IdealSheafData.ideal_comap_top_of_isAffine]
  exact (congrArg (Ideal.map _) (ideal_comap_runDiscSquare_pow f (n₀ := n₀) e)).trans
    (map_map_pow _ _ _ _ (appTop_functionsTestHom d) _ e)

variable {hL' : L'.Nonempty} (h : ChainNode.AgreesOff n n₀' L')
  (h' : ChainNode.AgreesOff n' n₀' L')

include f n₀ in
/-- A multiple by a power of the pulled back ideal on a side. -/
theorem runGlobal_mem_pushed_smul_iff (e : ℕ) (s : B'.chain.SectionsOn L' n) :
    runGlobal f' hL' h s ∈ ((pushedIdeal d ^ e).comap (runDiscι B' L').left).ideal
            ⟨(⊤ : (runDiscSquare f' L' n₀').D.left.Opens), isAffineOpen_top _⟩ •
        (⊤ : Submodule Γ((runDiscSquare f' L' n₀').D.left,
            (⊤ : (runDiscSquare f' L' n₀').D.left.Opens))
          Γ((runSide f' hL' h).Q.associatedBundle (adjointComodule k H),
            (⊤ : (runDiscSquare f' L' n₀').D.left.Opens))) ↔
      s ∈ (B.chain.graphsSumIdeal L).map (functionsRingHom d) ^ e • (⊤ : Submodule
        (PuncturedDiscData.functionsFunctor.obj (B'.chain.discOn L') : Type u)
        (B'.chain.SectionsOn L' n)) := by
  rw [ideal_comap_pushed_pow d f f' n₀ e]
  exact mem_map_smul_top_iff (runFunctions f' L' n₀') (surjective_runFunctions f')
    (runGlobal f' hL' h) ⟨injective_runGlobal f' h, surjective_runGlobal f' h⟩
    (runGlobal_add f' h) (runGlobal_smul f' h) _ s

include f n₀ in
/-- **The lattice of two sides for the pulled back ideal is the stage of their nodes for the
image of the ideal above.** -/
theorem runGlobal_mem_pushed_image_iff (hn : ChainNode.AgreesOff n n' L') (e : ℕ)
    (t : B'.chain.SectionsOn L' n') :
    runGlobal f' hL' h' t ∈ (pushedSide d hcov f' hL' h).image (pushedSide d hcov f' hL' h')
        (adjointComodule k H) e
        ⟨(⊤ : (runDiscSquare f' L' n₀').D.left.Opens), isAffineOpen_top _⟩ ↔
      t ∈ (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
        (B'.chain.agreeing hn) e).map (LinearMap.snd _ _ _) := by
  refine mem_discImage.trans ⟨?_, ?_⟩
  · rintro ⟨x, hs, hst⟩
    obtain ⟨s, rfl⟩ := surjective_runGlobal f' (hL := hL') h x
    exact ⟨(s, t), ⟨(runGlobal_mem_partners_iff f' h h' hn s t).1 hst,
      (runGlobal_mem_pushed_smul_iff d f f' n₀ h e s).1 hs⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hst, hs⟩, rfl⟩
    exact ⟨runGlobal f' hL' h s, (runGlobal_mem_pushed_smul_iff d f f' n₀ h e s).2 hs,
      (runGlobal_mem_partners_iff f' h h' hn s t).2 hst⟩

include f n₀ in
/-- Two sides make a lattice for the pulled back ideal at an exponent at which all multiples
have partners and whose stage contains the multiples by a power of the ideal of the graphs. -/
theorem isLattice_pushedSide (hn : ChainNode.AgreesOff n n' L') {e : ℕ}
    (hfst : (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
        (B'.chain.agreeing hn) e).map (LinearMap.fst _ _ _) =
      (B.chain.graphsSumIdeal L).map (functionsRingHom d) ^ e • ⊤)
    {e'' : ℕ} (hpow : (B'.chain.graphsSumIdeal L') ^ e'' • (⊤ : Submodule
        (PuncturedDiscData.functionsFunctor.obj (B'.chain.discOn L') : Type u)
        (B'.chain.SectionsOn L' n')) ≤
      (powerStage ((B.chain.graphsSumIdeal L).map (functionsRingHom d))
        (B'.chain.agreeing hn) e).map (LinearMap.snd _ _ _)) :
    (pushedSide d hcov f' hL' h).IsLattice (pushedSide d hcov f' hL' h') (adjointComodule k H) e
      e'' := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := surjective_runGlobal f' (hL := hL') h x
    obtain ⟨⟨y', z⟩, hp, rfl⟩ := hfst.ge ((runGlobal_mem_pushed_smul_iff d f f' n₀ h e y).1 hx)
    exact ⟨runGlobal f' hL' h' z, (runGlobal_mem_partners_iff f' h h' hn y' z).2 hp.1⟩
  · obtain ⟨z, rfl⟩ := surjective_runGlobal f' (hL := hL') h' x
    refine (runGlobal_mem_pushed_image_iff d hcov f f' n₀ h h' hn e z).2 (hpow
      ((runGlobal_mem_smul_iff f' (hL := hL') h' e'' z).1 ?_))
    refine Submodule.smul_mono_left ?_ hx
    exact Scheme.IdealSheafData.comap_mono _
      (pow_le_pow_left' (comap_graphsIdeal_le d) e'') _

end LanglandsTheory

end
