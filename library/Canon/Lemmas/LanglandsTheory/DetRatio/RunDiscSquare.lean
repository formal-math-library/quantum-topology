import Canon.Lemmas.LanglandsTheory.DetRatio.RunDiscs
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.Lattice
import Canon.Lemmas.LanglandsSpectral.HK.DetTorsion.PairComplex
import Canon.Lemmas.LanglandsSpectral.HK.DiscStages

/-!
# The disc square of a run

The discs of a set of labels of a run form a disc square with one side for each node agreeing with
a node of reference off the labels; the lattices of two sides are the stages of their nodes.

## Main definitions

* `LanglandsTheory.runDiscSquare`, `LanglandsTheory.runSide`, `LanglandsTheory.toBaseCut`,
  `LanglandsTheory.runClass`

## Main results

* `LanglandsTheory.runGlobal_mem_partners_iff`, `LanglandsTheory.exists_isLattice_runSide`,
  `LanglandsTheory.runClass_eq_zero`
-/

noncomputable section

universe u w

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands HopfAlgebra LanglandsStatement
open LanglandsStatement.RankedDet LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

section Nodes

variable {ρ : FactorisationOperation.{w}} {n n' n'' : ChainNode ρ}
  {L : Set (FactorisationOperation.Label ρ)}

/-- A node agrees with itself off any labels. -/
theorem agreesOff_refl (n : ChainNode ρ) (L : Set (FactorisationOperation.Label ρ)) :
    ChainNode.AgreesOff n n L := fun _ ha => absurd Iff.rfl ha

/-- Agreeing off some labels is symmetric. -/
theorem agreesOff_symm (h : ChainNode.AgreesOff n n' L) : ChainNode.AgreesOff n' n L :=
  fun a ha => h a fun e => ha e.symm

/-- Nodes that agree off some labels restrict to each other with all of these punctured. -/
theorem offPoints_le (h : ChainNode.AgreesOff n n' L) : n.offPoints L ≤ n'.offPoints L :=
  ⟨subset_rfl, fun _ hi _ => hi, h⟩

end Nodes

/-- Under a bijection semilinear over a surjection of rings, multiples by an ideal are those by its
image. -/
theorem mem_map_smul_top_iff {S T M N : Type*} [CommRing S] [CommRing T] [AddCommGroup M]
    [Module S M] [AddCommGroup N] [Module T N] (φ : S →+* T) (hφ : Function.Surjective φ)
    (g : M → N) (hg : Function.Bijective g) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ a x, g (a • x) = φ a • g x) (J : Ideal S) (x : M) :
    g x ∈ J.map φ • (⊤ : Submodule T N) ↔ x ∈ J • (⊤ : Submodule S M) := by
  constructor
  · intro hx
    suffices ∀ y ∈ J.map φ • (⊤ : Submodule T N), ∀ z, g z = y → z ∈ J • (⊤ : Submodule S M) from
      this _ hx x rfl
    intro y hy
    induction hy using Submodule.smul_induction_on' with
    | smul r hr y _ =>
      intro z hz
      obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective φ hφ).1 hr
      obtain ⟨y, rfl⟩ := hg.2 y
      obtain rfl : z = a • y := hg.1 (hz.trans (hsmul a y).symm)
      exact Submodule.smul_mem_smul ha Submodule.mem_top
    | add y _ y' _ hy hy' =>
      intro z hz
      obtain ⟨w, rfl⟩ := hg.2 y
      obtain ⟨w', rfl⟩ := hg.2 y'
      obtain rfl : z = w + w' := hg.1 (hz.trans (hadd w w').symm)
      exact add_mem (hy w rfl) (hy' w' rfl)
  · intro hx
    induction hx using Submodule.smul_induction_on' with
    | smul a ha y _ =>
      rw [hsmul]
      exact Submodule.smul_mem_smul (Ideal.mem_map_of_mem φ ha) Submodule.mem_top
    | add y _ y' _ hy hy' =>
      rw [hadd]
      exact add_mem hy hy'

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)

/-- The bundle under a node as a point over the algebra of the discs. -/
abbrev baseCutPoint (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    (bunStack X (hopfGroup k H)).obj :=
  (⟨B.chain.algebra, baseCut f n hn⟩ : BunPoint X (hopfGroup k H))

/-- The morphism to it from the bundle under the node. -/
def toBaseCut (n : ChainNode B.chain.operation) (hn : n.punctured = ∅) :
    f.cutPoint n hn ⟶ baseCutPoint f n hn :=
  { map := f.map
    torsor := MapOver.ofPullback _ _ }

variable {L : Set (FactorisationOperation.Label B.chain.operation)}
  {n n' n₀ : ChainNode B.chain.operation}

variable (B) in
/-- Restriction to the punctured disc around the labels, as a map over its inclusion. -/
abbrev runRestrict (h : n.around L ≤ n'.offPoints L) :
    MapOver (runPunctureHom B L) (B.chain.torsor (n'.offPoints L))
      (B.chain.torsor (n.around L)) :=
  B.chain.restrict h

variable (L n₀) in
/-- **The disc square of the labels**, with a node of reference. -/
@[reducible] def runDiscSquare : DiscSquare H (X ⊗ testScheme B.chain.algebra) where
  D := testScheme (PuncturedDiscData.functionsFunctor.obj (runDisc B.chain L))
  Y₀ := runComplement B L
  D₀ := testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll (runDisc B.chain L)))
  j := runDiscι B L
  ι := graphsComplementι (runDisc B.chain L).tuple
  κ := runPunctureHom B L
  j₀ := runPuncturedι B L
  I := graphsIdeal (runDisc B.chain L).tuple
  P₀ := offCurve f n₀ L
  Q₀ := B.chain.torsor (n₀.offPoints L)
  m₀ := puncturedToOff f n₀ L
  isDiscAlong := isDiscAlong_runDiscι B L
  isAffine := inferInstanceAs (IsAffine (Spec _))
  isOpenImmersion_ι := inferInstance
  isOpenImmersion_κ := inferInstance
  opensRange_ι := opensRange_runComplement B L
  opensRange_κ := opensRange_runPunctureHom B L
  comm := runSquare B L

variable (hL : L.Nonempty)

/-- **The side of a node** that agrees with the reference off the labels. -/
@[reducible] def runSide (h : ChainNode.AgreesOff n n₀ L) : (runDiscSquare f L n₀).Side where
  P := baseCut f (n.around L) rfl
  Q := B.chain.torsor (n.around L)
  m := discToCut f n L
  e := offToCut f L h.around_le hL
  d := runRestrict B h.around_le
  comm := puncturedToOff_offToCut f L h.around_le hL

variable {hL} (h : ChainNode.AgreesOff n n₀ L) (h' : ChainNode.AgreesOff n' n₀ L)

omit [IsAlgClosed k] in
/-- Restriction to the punctured disc does not depend on the node taken there. -/
theorem pullback_eq_pullback_iff (hn : ChainNode.AgreesOff n n' L) (s : B.chain.SectionsOn L n)
    (t : B.chain.SectionsOn L n') :
    DiscSections.pullback (ChainNode.discHom B.chain.disjoint h.around_le)
          (B.chain.restrict h.around_le) s =
        DiscSections.pullback (ChainNode.discHom B.chain.disjoint h'.around_le)
          (B.chain.restrict h'.around_le) t ↔
      DiscSections.pullback (ChainNode.discHom B.chain.disjoint hn.around_le)
          (B.chain.restrict hn.around_le) s =
        DiscSections.pullback (ChainNode.discHom B.chain.disjoint (n'.around_le_offPoints L))
          (B.chain.restrict (n'.around_le_offPoints L)) t := by
  let i := ChainNode.discHom B.chain.disjoint (offPoints_le h')
  let i' := ChainNode.discHom B.chain.disjoint (offPoints_le (agreesOff_symm h'))
  let i₀ := ChainNode.discHom B.chain.disjoint (le_refl (n'.offPoints L))
  have comp₁ : ∀ x, DiscSections.pullback i (B.chain.restrict (offPoints_le h'))
      (DiscSections.pullback (ChainNode.discHom B.chain.disjoint hn.around_le)
        (B.chain.restrict hn.around_le) x) =
      DiscSections.pullback (ChainNode.discHom B.chain.disjoint h.around_le)
        (B.chain.restrict h.around_le) x := fun x =>
    DiscSections.pullback_pullback _ _ _ (B.chain.restrict_trans _ _) x
  have comp₂ : ∀ x, DiscSections.pullback i (B.chain.restrict (offPoints_le h'))
      (DiscSections.pullback (ChainNode.discHom B.chain.disjoint (n'.around_le_offPoints L))
        (B.chain.restrict (n'.around_le_offPoints L)) x) =
      DiscSections.pullback (ChainNode.discHom B.chain.disjoint h'.around_le)
        (B.chain.restrict h'.around_le) x := fun x =>
    DiscSections.pullback_pullback _ _ _ (B.chain.restrict_trans _ _) x
  have hinj : ∀ x, DiscSections.pullback i' (B.chain.restrict (offPoints_le (agreesOff_symm h')))
      (DiscSections.pullback i (B.chain.restrict (offPoints_le h')) x) = x := fun x =>
    (DiscSections.pullback_pullback _ _ (B.chain.restrict (le_refl (n'.offPoints L)))
      (B.chain.restrict_trans _ _) x).trans
      (DiscSections.pullback_id (f := i₀) (B.chain.restrict (le_refl (n'.offPoints L)))
        (B.chain.restrict_refl _) x)
  refine ⟨fun e => ?_, fun e => (comp₁ s).symm.trans ((congrArg _ e).trans (comp₂ t))⟩
  refine (hinj _).symm.trans ((congrArg (DiscSections.pullback i'
    (B.chain.restrict (offPoints_le (agreesOff_symm h')))) ?_).trans (hinj _))
  exact (comp₁ s).trans (e.trans (comp₂ t).symm)

omit [IsAlgClosed k] in
/-- The partners of two nodes, seen with a node of reference, are their agreeing pairs. -/
theorem toGlobal_mem_partners_iff' (hn : ChainNode.AgreesOff n n' L)
    (s : B.chain.SectionsOn L n) (t : B.chain.SectionsOn L n') :
    (toGlobal s, toGlobal t) ∈ partners (runRestrict B h.around_le) (runRestrict B h'.around_le)
        (adjointComodule k H) ⊤ ↔
      (s, t) ∈ B.chain.agreeing hn := by
  rw [mem_partners]
  have e₀ := pullback_eq_comparisonHom (f := ChainNode.discHom B.chain.disjoint h.around_le)
    (B.chain.restrict h.around_le) s
  have e₁ := pullback_eq_comparisonHom (f := ChainNode.discHom B.chain.disjoint h'.around_le)
    (B.chain.restrict h'.around_le) t
  refine Iff.trans ⟨fun e => ?_, fun e => ?_⟩ (pullback_eq_pullback_iff h h' hn s t)
  · exact e₀.trans (e.trans e₁.symm)
  · exact e₀.symm.trans ((congrArg toGlobal e).trans e₁)

/-- A section at a node as a global section of the side of the node. -/
def runGlobal (hL : L.Nonempty) (h : ChainNode.AgreesOff n n₀ L) (s : B.chain.SectionsOn L n) :
    Γ((runSide f hL h).Q.associatedBundle (adjointComodule k H),
      (⊤ : (runDiscSquare f L n₀).D.left.Opens)) :=
  toGlobal s

/-- The global section of a sum. -/
theorem runGlobal_add (s t : B.chain.SectionsOn L n) :
    runGlobal f hL h (s + t) = runGlobal f hL h s + runGlobal f hL h t :=
  rfl

/-- A section is determined by its global section. -/
theorem injective_runGlobal : Function.Injective (runGlobal f hL h) := by
  intro x y e
  delta runGlobal at e
  exact e

/-- Every global section of a side is one of a section at its node. -/
theorem surjective_runGlobal : Function.Surjective (runGlobal f hL h) := fun x => ⟨x, rfl⟩

/-- **The partners of two sides are the agreeing pairs of their nodes.** -/
theorem runGlobal_mem_partners_iff (hn : ChainNode.AgreesOff n n' L)
    (s : B.chain.SectionsOn L n) (t : B.chain.SectionsOn L n') :
    (runGlobal f hL h s, runGlobal f hL h' t) ∈ partners (runSide f hL h).d (runSide f hL h').d
        (adjointComodule k H) (⊤ : (runDiscSquare f L n₀).D.left.Opens) ↔
      (s, t) ∈ B.chain.agreeing hn :=
  (mem_partners _).trans ((mem_partners _).symm.trans (toGlobal_mem_partners_iff' h h' hn s t))

variable (L n₀) in
/-- The functions on the disc as global functions on the disc of the square. -/
def runFunctions : (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u) →+*
    Γ((runDiscSquare f L n₀).D.left, (⊤ : (runDiscSquare f L n₀).D.left.Opens)) :=
  DiscSections.globalHom (runDisc B.chain L)

omit [Algebra.FiniteType k H] in
/-- Every global function is a function on the disc. -/
theorem surjective_runFunctions : Function.Surjective (runFunctions f L n₀) :=
  fun c => ⟨globalInv _ c, globalHom_globalInv c⟩

/-- The global section of a multiple. -/
theorem runGlobal_smul (a : (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u))
    (x : B.chain.SectionsOn L n) :
    runGlobal f hL h (a • x) = runFunctions f L n₀ a • runGlobal f hL h x :=
  toGlobal_smul (B.chain.torsor (n.around L)) a x

omit [Algebra.FiniteType k H] in
/-- The powers of the ideal on the disc are those of the ideal of the graphs. -/
theorem ideal_comap_runDiscSquare_pow (e : ℕ) :
    (((runDiscSquare f L n₀).I ^ e).comap (runDiscSquare f L n₀).j.left).ideal
        ⟨(⊤ : (runDiscSquare f L n₀).D.left.Opens), isAffineOpen_top _⟩ =
      (B.chain.graphsSumIdeal L ^ e).map (runFunctions f L n₀) :=
  ideal_comap_toDisc_pow (isDiscInclusion_runInclusion B L) e

/-- A multiple by a power of the ideal on a side. -/
theorem runGlobal_mem_smul_iff (e : ℕ) (s : B.chain.SectionsOn L n) :
    runGlobal f hL h s ∈ (((runDiscSquare f L n₀).I ^ e).comap
          (runDiscSquare f L n₀).j.left).ideal
            ⟨(⊤ : (runDiscSquare f L n₀).D.left.Opens), isAffineOpen_top _⟩ •
        (⊤ : Submodule Γ((runDiscSquare f L n₀).D.left, (⊤ : (runDiscSquare f L n₀).D.left.Opens))
          Γ((runSide f hL h).Q.associatedBundle (adjointComodule k H),
            (⊤ : (runDiscSquare f L n₀).D.left.Opens))) ↔
      s ∈ B.chain.graphsSumIdeal L ^ e • (⊤ : Submodule
        (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
        (B.chain.SectionsOn L n)) := by
  rw [ideal_comap_runDiscSquare_pow]
  exact mem_map_smul_top_iff (runFunctions f L n₀) (surjective_runFunctions f)
    (runGlobal f hL h) ⟨injective_runGlobal f h, surjective_runGlobal f h⟩ (runGlobal_add f h)
    (runGlobal_smul f h) _ s

/-- **The lattice of two sides is the stage of their nodes.** -/
theorem runGlobal_mem_image_iff (hn : ChainNode.AgreesOff n n' L) (e : ℕ)
    (t : B.chain.SectionsOn L n') :
    runGlobal f hL h' t ∈ (runSide f hL h).image (runSide f hL h') (adjointComodule k H) e
        ⟨(⊤ : (runDiscSquare f L n₀).D.left.Opens), isAffineOpen_top _⟩ ↔
      t ∈ (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e).map
        (LinearMap.snd _ _ _) := by
  refine mem_discImage.trans ⟨?_, ?_⟩
  · rintro ⟨x, hs, hst⟩
    obtain ⟨s, rfl⟩ := surjective_runGlobal f h x
    exact ⟨(s, t), ⟨(runGlobal_mem_partners_iff f h h' hn s t).1 hst,
      (runGlobal_mem_smul_iff f h e s).1 hs⟩, rfl⟩
  · rintro ⟨⟨s, t⟩, ⟨hst, hs⟩, rfl⟩
    exact ⟨runGlobal f hL h s, (runGlobal_mem_smul_iff f h e s).2 hs,
      (runGlobal_mem_partners_iff f h h' hn s t).2 hst⟩

section Lattice

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)]

/-- **For large exponents two sides make a lattice, whose stage is one of their nodes.** -/
theorem exists_isLattice_runSide (hH : IsReductive k H) (hn : ChainNode.AgreesOff n n' L) :
    ∃ e₀, ∀ e, e₀ ≤ e →
      IsStage B.chain.algebra (B.chain.graphsSumIdeal L) (B.chain.agreeing hn)
          (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e)
          (Module.finrank k (adjointComodule k H) * (e * (B.chain.discOn L).points.card)) ∧
        ∃ e', (runSide f hL h).IsLattice (runSide f hL h') (adjointComodule k H) e e' := by
  obtain ⟨e₀, he₀⟩ := exists_isStage_agreeing hH B.chain hn
  refine ⟨e₀, fun e he => ?_⟩
  obtain ⟨hst, hfst⟩ := he₀ e he
  have h₁ : ∀ y : B.chain.SectionsOn L n,
      y ∈ B.chain.graphsSumIdeal L ^ e • (⊤ : Submodule
        (PuncturedDiscData.functionsFunctor.obj (B.chain.discOn L) : Type u)
        (B.chain.SectionsOn L n)) →
      ∃ z, (y, z) ∈ B.chain.agreeing hn := fun y hy => by
    obtain ⟨⟨y', z⟩, hp, rfl⟩ := hfst.ge hy
    exact ⟨z, hp.1⟩
  obtain ⟨e', -, he'⟩ := hst.2.2.2
  refine ⟨hst, e', ⟨fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨y, rfl⟩ := surjective_runGlobal f h x
    obtain ⟨z, hz⟩ := h₁ y ((runGlobal_mem_smul_iff f h e y).1 hx)
    exact ⟨runGlobal f hL h' z, (runGlobal_mem_partners_iff f h h' hn y z).2 hz⟩
  · obtain ⟨z, rfl⟩ := surjective_runGlobal f h' x
    exact (runGlobal_mem_image_iff f h h' hn e z).2
      (he' ((runGlobal_mem_smul_iff f h' e' z).1 hx))

end Lattice

section Classes

variable (B) in
/-- The whole of the base. -/
abbrev runBase : (testScheme B.chain.algebra).left.affineOpens :=
  ⟨⊤, isAffineOpen_top _⟩

/-- A section as one on the disc over the whole base. -/
def runBaseSection (hL : L.Nonempty) (h : ChainNode.AgreesOff n n₀ L)
    (t : B.chain.SectionsOn L n) : Γ((runSide f hL h).Q.associatedBundle (adjointComodule k H),
      (discBase (runDiscSquare f L n₀) (runBase B)).1) :=
  runGlobal f hL h t

/-- The class of a section on the disc modulo the lattice. -/
def runClass (hL : L.Nonempty) (h : ChainNode.AgreesOff n n₀ L)
    (h' : ChainNode.AgreesOff n' n₀ L) (e : ℕ) (t : B.chain.SectionsOn L n') :
    ClassModule (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
      (runBase B) :=
  classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
    (runBase B) (runBaseSection f hL h' t)

/-- Every class is that of a section on the disc. -/
theorem surjective_runClass (e : ℕ) : Function.Surjective (runClass f hL h h' e) := by
  intro y
  obtain ⟨x, rfl⟩ := classMk_surjective y
  obtain ⟨t, ht⟩ := surjective_runGlobal f h' x
  exact ⟨t, congrArg (classMk _ _ _ _ _ _) ht⟩

/-- The class of a sum. -/
theorem runClass_add (e : ℕ) (s t : B.chain.SectionsOn L n') :
    runClass f hL h h' e (s + t) = runClass f hL h h' e s + runClass f hL h h' e t :=
  (classMk (runDiscSquare f L n₀) (runSide f hL h) (runSide f hL h') (adjointComodule k H) e
    (runBase B)).map_add (runBaseSection f hL h' s) (runBaseSection f hL h' t)

/-- **The class vanishes on the stage alone.** -/
theorem runClass_eq_zero (hn : ChainNode.AgreesOff n n' L) (e : ℕ)
    (t : B.chain.SectionsOn L n') :
    runClass f hL h h' e t = 0 ↔
      t ∈ (powerStage (B.chain.graphsSumIdeal L) (B.chain.agreeing hn) e).map
        (LinearMap.snd _ _ _) := by
  refine Iff.trans ?_ (runGlobal_mem_image_iff f (hL := hL) h h' hn e t)
  exact classMk_eq_zero

omit [Algebra.FiniteType k H] in
variable (B L) in
/-- The disc maps to the base by the parameters. -/
theorem runDiscι_snd :
    (runDiscι B L).left ≫ pullback.snd X.hom (testScheme B.chain.algebra).hom =
      Spec.map (CommRingCat.ofHom (runDisc B.chain L).baseHom) := by
  rw [runDiscι, Over.comp_left, toDisc_left_eq,
    show (discTupleOverι (runInclusion B L)).left = runInclusion B L from rfl, Category.assoc,
    baseHom_eq (isDiscInclusion_runInclusion B L), CommRingCat.ofHom_comp, Spec.map_comp,
    SpecMap_discParamMap]
  rfl

omit [Algebra.FiniteType k H] in
variable (B L) in
/-- The functions of the base act on the disc through the parameters. -/
theorem appLE_runParam (a : B.chain.algebra) :
    ((runDiscι B L).left ≫ pullback.snd X.hom (testScheme B.chain.algebra).hom).appLE ⊤ ⊤ le_top
        ((Scheme.ΓSpecIso (CommRingCat.of B.chain.algebra)).inv a) =
      DiscSections.globalHom (runDisc B.chain L) ((runDisc B.chain L).baseHom a) := by
  rw [runDiscι_snd]
  refine Eq.trans ?_ (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (runDisc B.chain L).baseHom))) a).symm
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  rfl

end Classes

end LanglandsTheory

end
