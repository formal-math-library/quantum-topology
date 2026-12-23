import Canon.Lemmas.LanglandsTheory.Hecke.ColourSlice.Frame
import Canon.Lemmas.LanglandsTheory.Hecke.TorsorLattice
import Canon.Lemmas.LanglandsTheory.PointsDescend.FullNodes

/-!
# The lattices of a framed chain on discs

The bundle of a framed chain at a cut is a lattice in the torsor of the frame over the algebra of
the chain, naturally in morphisms.  One ideal on the disc of the parameters for each set of the
tuple makes two cuts agree off the labels where they differ exactly when powers of it move their
lattices into each other.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 3.1.

## Main definitions

* `LanglandsTheory.Hecke.Frame.cutLattice`: the lattice at a cut.
* `LanglandsTheory.Hecke.FrameBase.puncturesIdeal`: the ideal of a set of the tuple.

## Main results

* `LanglandsTheory.Hecke.Frame.pushLattice_cutLattice`
* `LanglandsTheory.Hecke.Frame.exists_pow_smul_cutLattice_le`
* `LanglandsTheory.Hecke.FrameBase.exists_partial_map`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry HopfAlgebra ClassicalLanglands LanglandsStatement
  LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor
open LanglandsTheory.PointsDescend
open FactorisationOperation (Label colour)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {I : Type u} [Fintype I]

namespace FrameBase

variable (b : FrameBase X H I)

/-- The tuple over an algebra under the parameters. -/
abbrev tupleAt {R : CommAlgCat.{u} k} (φ : b.disc.algebra ⟶ R) : I → (testScheme R ⟶ X) :=
  paramTuple (R := b.disc.algebra) (A := R) b.tuple φ.hom

/-- The torsor of the parameters as an affine torsor. -/
abbrev affine : AffineTorsor k H (discRing b.tuple) :=
  b.restriction.torsor

variable {D : PuncturedDiscData X} {f : b.disc ⟶ D}

/-- A disc without punctures whose points are those of the tuple over its algebra. -/
structure IsCutDisc (f : b.disc ⟶ D) : Prop where
  nonpunctured : D.punctured = ∅
  mem : ∀ i, b.tupleAt f.map i ∈ D.points
  covers : ∀ q ∈ D.points, ∃ i, b.tupleAt f.map i = q

variable {b}

/-- The chart of the disc. -/
abbrev IsCutDisc.chart (h : b.IsCutDisc f) :
    (Spec (.of (discRing (b.tupleAt f.map)))).asOver (Spec (.of k)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj D) :=
  discChart (D := D) (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers

/-- The chart of the disc with all points punctured. -/
abbrev IsCutDisc.topChart (h : b.IsCutDisc f) :
    (Spec (.of (puncturedRing (b.tupleAt f.map)))).asOver (Spec (.of k)) ⟶
      testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll D)) :=
  puncturedChart (D := D) (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers

/-- The charts lie over that of the parameters. -/
theorem IsCutDisc.frameBase_chart (h : b.IsCutDisc f) (fK : b.disc ⟶ punctureAll D)
    (hfK : fK.map = f.map) :
    algHomEquivSpec (frameBase (x := b.tuple) f.map.hom) ≫
        discChart (z := b.tuple) b.punctured_eq b.mem b.covers =
      h.topChart ≫ functionsTestHom X fK := by
  rw [frameBase, algHomEquivSpec_comp, Category.assoc,
    discChart_natural b.punctured_eq b.mem b.covers h.nonpunctured h.mem h.covers f (fun _ => rfl),
    ← Category.assoc, discChart_map h.nonpunctured h.mem h.covers (toPunctureAll D) rfl,
    Category.assoc]
  exact congrArg (h.topChart ≫ ·) (ChainPoint.functionsTestHom_comp _ _ _
    ((Category.comp_id f.map).trans hfK.symm))

variable (b)

/-- **An ideal for part of the tuple.** -/
theorem exists_puncturesIdeal (S : Set I) : ∃ J : Ideal (discRing b.tuple), J.FG ∧
    ∀ {D : PuncturedDiscData X} {f : b.disc ⟶ D} (h : b.IsCutDisc f)
      (p : Finset (testScheme D.algebra ⟶ X)) (hp : p ⊆ D.points),
      (∀ q, q ∈ p ↔ ∃ i ∈ S, b.tupleAt f.map i = q) →
      ∀ (v : D ⟶ puncture D p hp), v.map = 𝟙 D.algebra →
        (J.map (toDisc (x := b.tuple) f.map.hom)).FG ∧
        (J.map (toDisc (x := b.tuple) f.map.hom)).map
          (discToPartial (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers v) = ⊤ ∧
        ∀ t ∈ J.map (toDisc (x := b.tuple) f.map.hom), ∀ a : discFunctions (puncture D p hp),
          ∃ (N : ℕ) (s : discRing (b.tupleAt f.map)),
            discToPartial (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers v t ^ N * a =
              discToPartial (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers v s := by
  classical
  let p₀ := (S.toFinite.image b.tuple).toFinset
  have hp₀ : p₀ ⊆ b.disc.points := fun q hq => by
    obtain ⟨i, -, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
    exact b.mem i
  let v₀ : b.disc ⟶ puncture b.disc p₀ hp₀ :=
    { map := 𝟙 _
      exists_eq := fun q hq => ⟨q, hq,
        (congrArg (· ≫ q) (PuncturedDiscData.testHom_id _)).trans (Category.id_comp q)⟩
      mem_punctured := fun q hq => absurd hq (b.punctured_eq ▸ Finset.notMem_empty q) }
  obtain ⟨J, hJ, hJ'⟩ := exists_chartPuncturingIdeal b.punctured_eq b.mem b.covers v₀ rfl
  refine ⟨J, hJ, fun {D} {f} h p hp hS v hv => ?_⟩
  have hpp : ∀ q' ∈ p, ∃ q ∈ p₀, testHom f.map ≫ q = q' := fun q' hq' => by
    obtain ⟨i, hi, rfl⟩ := (hS q').1 hq'
    exact ⟨b.tuple i, (Set.Finite.mem_toFinset _).2 ⟨i, hi, rfl⟩, rfl⟩
  let fp : puncture b.disc p₀ hp₀ ⟶ puncture D p hp :=
    { map := f.map
      exists_eq := f.exists_eq
      mem_punctured := fun q hq => Or.inl (by
        obtain ⟨i, hi, rfl⟩ := (Set.Finite.mem_toFinset _).1 hq
        exact (hS _).2 ⟨i, hi, rfl⟩) }
  exact hJ' D f h.nonpunctured (b.tupleAt f.map) h.mem h.covers (fun _ => rfl) p hp hpp fp rfl v hv

/-- The ideal of a part of the tuple. -/
def puncturesIdeal (S : Set I) : Ideal (discRing b.tuple) :=
  (b.exists_puncturesIdeal S).choose

variable {b} {n : ℕ} {e : Fin n → Fin n → H} (h : b.IsCutDisc f) {fK : b.disc ⟶ punctureAll D}
  {hfK : fK.map = f.map}
  {PK : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (punctureAll D)))}
  {top : MapOver (functionsTestHom X fK) PK b.bundle}
  {Q Q' : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
  {p : Finset (testScheme D.algebra ⟶ X)} {hp : p ⊆ D.points}
  {QB : SchemeTorsor (hopfGroup k H)
    (testScheme (PuncturedDiscData.functionsFunctor.obj (puncture D p hp)))}
  {ι : D ⟶ punctureAll D} {v : D ⟶ puncture D p hp} {w : puncture D p hp ⟶ punctureAll D}
  {q : MapOver (functionsTestHom X ι) PK Q} {q' : MapOver (functionsTestHom X ι) PK Q'}
  {S : Set I} (hS : ∀ q, q ∈ p ↔ ∃ i ∈ S, b.tupleAt f.map i = q)
  (m : MapOver (functionsTestHom X v) QB Q) (qB : MapOver (functionsTestHom X w) PK QB)
  (hm : qB.hom ≫ m.hom = q.hom) (hv : v.map = 𝟙 D.algebra) (hw : w.map = 𝟙 D.algebra)
  {Λ Λ' : Submodule (discRing (b.tupleAt f.map)) (DiskRows n b.affine f.map.hom)}

include hS hm hv hw in
/-- **Bundles that agree on a partly punctured disc have lattices in each other up to powers of
the ideal.** -/
theorem exists_pow_smul_le_of_partial (hc : FDComod.IsComatrix (k := k) e)
    (m' : MapOver (functionsTestHom X v) QB Q') (hm' : qB.hom ≫ m'.hom = q'.hom)
    (hΛ : IsTorsorLattice b.restriction (h.frameBase_chart fK hfK) top e q h.chart Λ)
    (hΛ' : IsTorsorLattice b.restriction (h.frameBase_chart fK hfK) top e q' h.chart Λ') :
    ∃ N, (b.puncturesIdeal S).map (toDisc (x := b.tuple) f.map.hom) ^ N • Λ' ≤ Λ := by
  let Δ := discToPartial (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers v
  let E := partialToPunctured (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers w
  let _ : Algebra (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp)) :=
    Δ.toRingHom.toAlgebra
  let _ : Algebra (discFunctions (puncture D p hp)) (puncturedRing (b.tupleAt f.map)) :=
    E.toRingHom.toAlgebra
  have : IsScalarTower k (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp)) :=
    .of_algebraMap_eq fun r => (Δ.commutes r).symm
  have : IsScalarTower k (discFunctions (puncture D p hp)) (puncturedRing (b.tupleAt f.map)) :=
    .of_algebraMap_eq fun r => (E.commutes r).symm
  have : IsScalarTower (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp))
      (puncturedRing (b.tupleAt f.map)) :=
    .of_algebraMap_eq fun r => (partialToPunctured_discToPartial _ _ _ v w hv hw r).symm
  obtain ⟨hJ, -, hpow⟩ := (b.exists_puncturesIdeal S).choose_spec.2 h p hp hS v hv
  have hιB : algHomEquivSpec (IsScalarTower.toAlgHom k (discRing (b.tupleAt f.map))
      (discFunctions (puncture D p hp))) ≫ h.chart =
      discPoint (puncture D p hp) ≫ functionsTestHom X v :=
    discToPartial_chart _ _ _ v
  have hκ : algHomEquivSpec (IsScalarTower.toAlgHom k (discFunctions (puncture D p hp))
      (puncturedRing (b.tupleAt f.map))) ≫ discPoint (puncture D p hp) =
      h.topChart ≫ functionsTestHom X w :=
    partialToPunctured_chart _ _ _ w
  have hpow' : ∀ t ∈ (b.puncturesIdeal S).map (toDisc (x := b.tuple) f.map.hom),
      ∀ s : discFunctions (puncture D p hp), ∃ (N : ℕ) (a : discRing (b.tupleAt f.map)),
        algebraMap (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp)) t ^ N * s =
          algebraMap (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp)) a := hpow
  exact IsTorsorLattice.exists_pow_smul_le (r₀ := b.restriction)
    (δ := functionsTestHom X fK) (hδ := h.frameBase_chart fK hfK) (e := top) (c := e)
    (Λ := Λ) (Λ' := Λ') m qB hm hιB hκ
    (J := (b.puncturesIdeal S).map (toDisc (x := b.tuple) f.map.hom)) hc hJ hpow' m' hm' hΛ hΛ'

include hS hm hv hw in
/-- **A bundle whose lattice a power of the ideal moves into that of another agrees with it on
the partly punctured disc.** -/
theorem exists_partial_map (hc : FDComod.IsComatrix (k := k) e)
    (htop : Algebra.adjoin k (Set.range fun p : Fin n × Fin n ↦ e p.1 p.2) = ⊤)
    (hΛ : IsTorsorLattice b.restriction (h.frameBase_chart fK hfK) top e q h.chart Λ)
    (hΛ' : IsTorsorLattice b.restriction (h.frameBase_chart fK hfK) top e q' h.chart Λ') {N : ℕ}
    (hle : (b.puncturesIdeal S).map (toDisc (x := b.tuple) f.map.hom) ^ N • Λ' ≤ Λ) :
    ∃ m' : MapOver (functionsTestHom X v) QB Q', qB.hom ≫ m'.hom = q'.hom := by
  let Δ := discToPartial (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers v
  let E := partialToPunctured (z := b.tupleAt f.map) h.nonpunctured h.mem h.covers w
  let _ : Algebra (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp)) :=
    Δ.toRingHom.toAlgebra
  let _ : Algebra (discFunctions (puncture D p hp)) (puncturedRing (b.tupleAt f.map)) :=
    E.toRingHom.toAlgebra
  have : IsScalarTower k (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp)) :=
    .of_algebraMap_eq fun r => (Δ.commutes r).symm
  have : IsScalarTower k (discFunctions (puncture D p hp)) (puncturedRing (b.tupleAt f.map)) :=
    .of_algebraMap_eq fun r => (E.commutes r).symm
  have : IsScalarTower (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp))
      (puncturedRing (b.tupleAt f.map)) :=
    .of_algebraMap_eq fun r => (partialToPunctured_discToPartial _ _ _ v w hv hw r).symm
  obtain ⟨-, hJ, -⟩ := (b.exists_puncturesIdeal S).choose_spec.2 h p hp hS v hv
  have hιB : algHomEquivSpec (IsScalarTower.toAlgHom k (discRing (b.tupleAt f.map))
      (discFunctions (puncture D p hp))) ≫ h.chart =
      discPoint (puncture D p hp) ≫ functionsTestHom X v :=
    discToPartial_chart _ _ _ v
  have hκ : algHomEquivSpec (IsScalarTower.toAlgHom k (discFunctions (puncture D p hp))
      (puncturedRing (b.tupleAt f.map))) ≫ discPoint (puncture D p hp) =
      h.topChart ≫ functionsTestHom X w :=
    partialToPunctured_chart _ _ _ w
  have hinj : Function.Injective
      (algebraMap (discFunctions (puncture D p hp)) (puncturedRing (b.tupleAt f.map))) :=
    injective_partialToPunctured _ _ _ v w hv hw
  have hJ' : ((b.puncturesIdeal S).map (toDisc (x := b.tuple) f.map.hom)).map
      (algebraMap (discRing (b.tupleAt f.map)) (discFunctions (puncture D p hp))) = ⊤ := hJ
  exact IsTorsorLattice.exists_restrict (r₀ := b.restriction)
    (δ := functionsTestHom X fK) (hδ := h.frameBase_chart fK hfK) (e := top) (c := e)
    (Λ := Λ) (Λ' := Λ') m qB hm hιB hκ hc htop hinj hJ' hΛ hΛ' hle

variable {ρ : FactorisationOperation.{w}} (hH : (colour ρ).isHecke = true) {R : CommAlgCat.{u} k}
  {y : Label ρ → (testScheme R ⟶ X)} {φ : b.disc.algebra ⟶ R} {σ : Label ρ → I}
  (hσ : Function.Surjective σ) (hy : ∀ j, y j = testHom φ ≫ b.tuple (σ j))

include hσ in
/-- **The discs of cuts.** -/
theorem isCutDisc (U : InputSet ρ) :
    b.IsCutDisc (b.toDiscAt φ σ hy (fullNode hH U ∅)) where
  nonpunctured := Finset.eq_empty_of_forall_notMem fun _ hq =>
    ((ChainNode.mem_pointsAt _).1 hq).elim fun _ h => h.1
  mem i := by
    obtain ⟨j, rfl⟩ := hσ i
    exact (ChainNode.mem_pointsAt _).2 ⟨j, Set.mem_univ j, hy j⟩
  covers q hq := by
    obtain ⟨j, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨σ j, (hy j).symm⟩

include hy in
/-- The points with labels in a set. -/
theorem mem_pointsAt_iff (P : Set (Label ρ)) (q : testScheme R ⟶ X) :
    q ∈ ChainNode.pointsAt y P ↔ ∃ i ∈ σ '' P, b.tupleAt φ i = q := by
  rw [ChainNode.mem_pointsAt]
  exact ⟨fun ⟨j, hj, e⟩ => ⟨σ j, ⟨j, hj, rfl⟩, (hy j).symm.trans e⟩,
    fun ⟨_, ⟨j, hj, rfl⟩, e⟩ => ⟨j, hj, (hy j).trans e⟩⟩

end FrameBase

namespace Frame

variable {b : FrameBase X H I} {A B : ChainPoint.{u, w} X (hopfGroup k H)} {n : ℕ}
  (e : Fin n → Fin n → H)

/-- The discs of the cuts of a framed chain. -/
theorem isCutDisc (f : Frame b A) (U : InputSet A.operation) :
    b.IsCutDisc (b.toDiscAt f.map f.label f.points_eq (fullNode f.isHecke U ∅)) :=
  FrameBase.isCutDisc f.isHecke f.surjective_label f.points_eq U

/-- The charts lie over the frame. -/
theorem topChart_comp (f : Frame b A) (U : InputSet A.operation) :
    algHomEquivSpec (frameBase (x := b.tuple) f.map.hom) ≫
        discChart (z := b.tuple) b.punctured_eq b.mem b.covers =
      (f.isCutDisc U).topChart ≫
        functionsTestHom X (b.toDiscAt f.map f.label f.points_eq (topNode f.isHecke)) :=
  (f.isCutDisc U).frameBase_chart (b.toDiscAt f.map f.label f.points_eq (topNode f.isHecke)) rfl

/-- The bundle at a cut has a lattice. -/
theorem exists_cutLattice (f : Frame b A) (U : InputSet A.operation) :
    ∃ Λ, IsTorsorLattice b.restriction (f.topChart_comp U) f.top e
      (A.restrict (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅)) (f.isCutDisc U).chart Λ :=
  exists_isTorsorLattice _ _ _ _ _ (discChart_map (D := (fullNode f.isHecke U ∅).disc A.points)
    (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem (f.isCutDisc U).covers _ rfl)

/-- **The lattice of the bundle at a cut.** -/
def cutLattice (f : Frame b A) (U : InputSet A.operation) :
    Submodule (discRing (b.tupleAt f.map)) (DiskRows n b.affine f.map.hom) :=
  (f.exists_cutLattice e U).choose

theorem isTorsorLattice_cutLattice (f : Frame b A) (U : InputSet A.operation) :
    IsTorsorLattice b.restriction (f.topChart_comp U) f.top e
      (A.restrict (le_topNode f.isHecke (fullNode f.isHecke U ∅) ∅)) (f.isCutDisc U).chart
      (f.cutLattice e U) :=
  (f.exists_cutLattice e U).choose_spec

/-- **The lattices at cuts are natural.** -/
theorem pushLattice_cutLattice (hc : FDComod.IsComatrix (k := k) e) (f : Frame b A) (F : A ⟶ B)
    (hl : Function.Surjective (FactorisationOperation.labelMap F.operation))
    (hB : (colour B.operation).isHecke = true) (U : InputSet A.operation)
    (U' : InputSet B.operation)
    (hle : fullNode f.isHecke U ∅ ≤ (fullNode hB U' ∅).lift F.operation) :
    pushLattice b.affine (g := F.map.hom) (f := f.map.hom) (f' := (f.push F hl hB).map.hom) rfl
        (f.cutLattice e U) = (f.push F hl hB).cutLattice e U' := by
  let c' := fullNode hB U' ∅
  let d : (fullNode f.isHecke U ∅).disc A.points ⟶ c'.disc B.points :=
    ChainNode.discHom A.disjoint hle ≫
      ChainPoint.liftDiscHom F.operation F.map F.points_eq c'
  let a : MapOver (functionsTestHom X d) (B.torsor c') (A.torsor (fullNode f.isHecke U ∅)) :=
    (F.torsor c').compOver (A.restrict hle)
      (ChainPoint.functionsTestHom_comp (ChainNode.discHom A.disjoint hle)
        (ChainPoint.liftDiscHom F.operation F.map F.points_eq c') d rfl)
  have hy : ∀ i, b.tupleAt (f.push F hl hB).map i =
      algHomEquivSpec d.map.hom ≫ b.tupleAt f.map i := fun i =>
    (paramTuple_comp (x := b.tuple) (g := F.map.hom) (f := f.map.hom)
      (f' := (f.push F hl hB).map.hom) rfl i).trans
      (congrArg (fun m : A.algebra ⟶ B.algebra => algHomEquivSpec m.hom ≫ b.tupleAt f.map i)
        (Category.id_comp F.map).symm)
  refine (f.isTorsorLattice_cutLattice e U).push (y := functionsTestHom X d)
    (yK := functionsTestHom X (topDiscHom F hl hB f.isHecke)) rfl hc ?_ ?_ a
    (topMap F hl hB f.isHecke) rfl ?_ ((f.push F hl hB).isTorsorLattice_cutLattice e U')
  · exact discChart_natural (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem (f.isCutDisc U).covers
      ((f.push F hl hB).isCutDisc U').nonpunctured ((f.push F hl hB).isCutDisc U').mem
      ((f.push F hl hB).isCutDisc U').covers d hy
  · exact puncturedChart_natural (f.isCutDisc U).nonpunctured (f.isCutDisc U).mem
      (f.isCutDisc U).covers ((f.push F hl hB).isCutDisc U').nonpunctured
      ((f.push F hl hB).isCutDisc U').mem ((f.push F hl hB).isCutDisc U').covers d hy
      (topDiscHom F hl hB f.isHecke) rfl
  · show (B.restrict _).hom ≫ (F.torsor c').hom ≫ (A.restrict hle).hom =
      ((F.torsor (topNode hB)).hom ≫ (A.restrict (topNode_le_lift F hl hB f.isHecke)).hom) ≫
        (A.restrict _).hom
    rw [← Category.assoc, F.naturality, Category.assoc, Category.assoc, A.restrict_trans,
      A.restrict_trans]

/-- **Cuts differ by powers of the ideals of the labels where they differ.** -/
theorem exists_pow_smul_cutLattice_le (hc : FDComod.IsComatrix (k := k) e) (f : Frame b A)
    (U U' : InputSet A.operation) {P : Set (Label A.operation)}
    (hP : changedLabels (fullNode f.isHecke U ∅) (fullNode f.isHecke U' ∅) ⊆ P) :
    ∃ N, (b.puncturesIdeal (f.label '' P)).map (toDisc (x := b.tuple) f.map.hom) ^ N •
      f.cutLattice e U' ≤ f.cutLattice e U := by
  let M := fullNode f.isHecke U P
  have h₁ : fullNode f.isHecke U ∅ ≤ M :=
    aroundAll_mono (fullNode f.isHecke U ∅) (Set.empty_subset P)
  have h₂ : fullNode f.isHecke U' ∅ ≤ M :=
    aroundAll_empty_le (fullNode f.isHecke U' ∅) (n' := fullNode f.isHecke U P)
      (fun j ⟨a, ha, hj⟩ => hP ⟨a, fun h => ha h.symm, hj⟩)
  have h₃ : M ≤ topNode f.isHecke := le_topNode f.isHecke (fullNode f.isHecke U ∅) P
  exact FrameBase.exists_pow_smul_le_of_partial (f.isCutDisc U) (hfK := rfl)
    (p := ChainNode.pointsAt A.points P) (hp := (M.disc A.points).punctured_subset)
    (FrameBase.mem_pointsAt_iff f.points_eq P)
    (A.restrict h₁) (A.restrict h₃) (A.restrict_trans h₁ h₃) rfl rfl hc
    (A.restrict h₂) (A.restrict_trans h₂ h₃)
    (f.isTorsorLattice_cutLattice e U) (f.isTorsorLattice_cutLattice e U')

end Frame

end LanglandsTheory.Hecke
