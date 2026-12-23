import Canon.Lemmas.LanglandsTheory.CartanPosition.Functions
import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.CartanPosition.Torsor
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsTheory.LoopFamilies.Frames
import Canon.Lemmas.LanglandsTheory.Spherical.RootMaps
import Canon.Lemmas.LanglandsTheory.Translations.LoopMoves
import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldRoots
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.InputRoots
import Mathlib.GroupTheory.DoubleCoset

/-!
# Loops of chains at a rational point

Over the ground field, a chain of modifications with one label at a rational point of a curve has
bundles on the disc and on the punctured disc of that point.  A loop between two of its bundles is
the element of the group of loops that takes a section of the first to one of the second.  These
loops form a double coset of the group over the disc, they multiply along three bundles, and they
decide to which chains of one modification a chain has a morphism.

## Main definitions and results

* `LanglandsTheory.RationalPoint.HasLoop`: the loops between two bundles, one double coset by
  `HasLoop.iff_doubleCoset`; they multiply by `exists_hasLoop_mul`.
* `LanglandsTheory.RationalPoint.exists_rootedChain`: all families of loops occur.
* `LanglandsTheory.RationalPoint.exists_rootedHom_iff`: morphisms to chains of one modification.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsStatement.FactorisationOperation LanglandsTheory.ChainMoves
open scoped MonObj PowerSeries LaurentSeries

namespace LanglandsTheory.RationalPoint

section Sections

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, w} X G}
  {n m N : ChainNode C.operation} {hn : n ≤ N} {hm : m ≤ N}
  {s : Disc C n ⟶ (C.torsor n).tot} {hs : s ≫ (C.torsor n).proj = 𝟙 _}
  {t : Disc C m ⟶ (C.torsor m).tot} {ht : t ≫ (C.torsor m).proj = 𝟙 _}
  {b : Disc C N ⟶ G}

/-- **The moves between all sections of two bundles are one double coset.** -/
theorem exists_isMove_iff (h : IsMove hn hm hs ht b) (b' : Disc C N ⟶ G) :
    (∃ (s' : Disc C n ⟶ (C.torsor n).tot) (hs' : s' ≫ (C.torsor n).proj = 𝟙 _)
      (t' : Disc C m ⟶ (C.torsor m).tot) (ht' : t' ≫ (C.torsor m).proj = 𝟙 _),
        IsMove hn hm hs' ht' b') ↔
      ∃ (a₀ : Disc C n ⟶ G) (a₁ : Disc C m ⟶ G),
        b' = (discMap hn ≫ a₀) * b * (discMap hm ≫ a₁) := by
  constructor
  · rintro ⟨s', hs', t', ht', h'⟩
    obtain ⟨a₀, rfl, -⟩ := existsUnique_lift_act (C.torsor n) s s' (hs.trans hs'.symm)
    obtain ⟨a₁, rfl, -⟩ := existsUnique_lift_act (C.torsor m) t t' (ht.trans ht'.symm)
    refine ⟨a₀⁻¹, a₁, ?_⟩
    rw [GrpObj.comp_inv]
    exact h'.unique ((h.act_left a₀).act_right a₁)
  · rintro ⟨a₀, a₁, rfl⟩
    have h' := (h.act_left a₀⁻¹).act_right a₁
    rw [GrpObj.comp_inv, inv_inv] at h'
    exact ⟨_, _, _, _, h'⟩

end Sections

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

section Discs

/-- The structure map of an algebra. -/
abbrev structureMap (R : CommAlgCat.{u} k) : CommAlgCat.of k k ⟶ R :=
  CommAlgCat.ofHom (Algebra.ofId k R)

/-- The ground field has one map to an algebra. -/
theorem eq_structureMap {R : CommAlgCat.{u} k} (f : CommAlgCat.of k k ⟶ R) : f = structureMap R :=
  CommAlgCat.hom_ext (Subsingleton.elim _ _)

/-- The inverse of the structure map of an algebra that is the ground field. -/
abbrev toField {R : CommAlgCat.{u} k} (hR : Function.Bijective (algebraMap k R)) :
    R ⟶ CommAlgCat.of k k :=
  CommAlgCat.ofHom (AlgEquiv.ofBijective (Algebra.ofId k R) hR).symm.toAlgHom

theorem toField_structureMap {R : CommAlgCat.{u} k} (hR : Function.Bijective (algebraMap k R)) :
    toField hR ≫ structureMap R = 𝟙 R :=
  CommAlgCat.hom_ext (AlgHom.ext (AlgEquiv.ofBijective (Algebra.ofId k R) hR).apply_symm_apply)

variable (y : testScheme (CommAlgCat.of k k) ⟶ X)

/-- The disc around a rational point. -/
abbrev disc : PuncturedDiscData X :=
  ⟨CommAlgCat.of k k, {y}, ∅, Finset.empty_subset _⟩

/-- The disc around a rational point without the point. -/
abbrev offDisc : PuncturedDiscData X :=
  ⟨CommAlgCat.of k k, {y}, {y}, subset_rfl⟩

/-- Its inclusion. -/
def puncture : disc y ⟶ offDisc y :=
  ⟨𝟙 _, fun q hq => ⟨q, hq, by simp [testHom]⟩, fun q hq => absurd hq (Finset.notMem_empty q)⟩

/-- **A coordinate at a rational point**: the functions on the two discs are the power series and
the Laurent series. -/
theorem exists_coordinate [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] :
    ∃ (φ : (PuncturedDiscData.functionsFunctor.obj (disc y) : Type u) ≃ₐ[k] k⟦X⟧)
      (ψ : (PuncturedDiscData.functionsFunctor.obj (offDisc y) : Type u) ≃ₐ[k] k⸨X⸩),
        ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map (puncture y)).hom r) =
          LaurentSeries.ofPowerSeriesAlgHom k k (φ r) := by
  obtain ⟨φ, ψ, h, -⟩ := exists_algEquiv_functions (X := X) (R := CommAlgCat.of k k)
    Function.bijective_id (disc y).punctured_subset (offDisc y).punctured_subset rfl rfl rfl
  exact ⟨φ, ψ, h _ rfl⟩

end Discs

variable {y : testScheme (CommAlgCat.of k k) ⟶ X}

section Chains

variable [IsProper X.hom] {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {A : ChainPoint.{u, w} X G}

variable (y) in
/-- The algebra of the chain is the ground field and all its points are `y`. -/
def IsAt (A : ChainPoint.{u, w} X G) : Prop :=
  Function.Bijective (algebraMap k A.algebra) ∧
    ∀ i, A.points i = testHom (structureMap A.algebra) ≫ y

/-- A point of the chain goes to the rational point. -/
theorem IsAt.comp_toField (hA : IsAt y A) (i : Label A.operation) :
    testHom (toField hA.1) ≫ A.points i = y := by
  rw [hA.2 i, ← Category.assoc, ← PuncturedDiscData.testHom_comp,
    eq_structureMap (structureMap A.algebra ≫ toField hA.1), ← eq_structureMap (𝟙 _),
    PuncturedDiscData.testHom_id, Category.id_comp]

/-- Over the ground field every morphism of chains lies over the identity of the algebra. -/
theorem isHomLift_toAlgebra {B : ChainPoint.{u, w} X G} (f : A ⟶ B) {R : CommAlgCat.{u} k}
    (hR : Function.Bijective (algebraMap k R)) (hA : A.algebra = R) (hB : B.algebra = R) :
    ChainPoint.toAlgebra.IsHomLift (𝟙 R) f := by
  refine IsHomLift.of_fac' ChainPoint.toAlgebra _ _ hA hB
    (CommAlgCat.hom_ext (AlgHom.ext fun z => ?_))
  subst hA
  obtain ⟨c, rfl⟩ := hR.2 z
  exact (AlgHom.commutes _ c).trans (AlgHom.commutes _ c).symm

/-- The disc of a node without punctures is that of the point. -/
def discIso (hA : IsAt y A) {n : ChainNode A.operation} (h : n.support.Nonempty)
    (h' : n.punctured = ∅) : disc y ≅ n.disc A.points where
  hom := ⟨structureMap _, fun q hq => by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨y, Finset.mem_singleton_self y, (hA.2 i).symm⟩,
    fun q hq => absurd hq (Finset.notMem_empty q)⟩
  inv := ⟨toField hA.1, fun q hq => by
    obtain ⟨i, hi⟩ := h
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩,
      (hA.comp_toField i).trans (Finset.mem_singleton.1 hq).symm⟩, fun q hq => by
    obtain ⟨i, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact absurd hi (h' ▸ Set.notMem_empty i)⟩
  hom_inv_id := PuncturedDiscData.Hom.ext ((eq_structureMap _).trans (eq_structureMap _).symm)
  inv_hom_id := PuncturedDiscData.Hom.ext (toField_structureMap hA.1)

/-- The disc of a node with all labels punctured is that without the point. -/
def offIso (hA : IsAt y A) {n : ChainNode A.operation} (h : n.support.Nonempty)
    (h' : n.support ⊆ n.punctured) : offDisc y ≅ n.disc A.points where
  hom := ⟨structureMap _, fun q hq => by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨y, Finset.mem_singleton_self y, (hA.2 i).symm⟩, fun q hq => by
    obtain ⟨i, hi⟩ := h
    exact Or.inl ((ChainNode.mem_pointsAt _).2 ⟨i, h' hi,
      (hA.2 i).trans (congrArg (_ ≫ ·) (Finset.mem_singleton.1 hq).symm)⟩)⟩
  inv := ⟨toField hA.1, fun q hq => by
    obtain ⟨i, hi⟩ := h
    exact ⟨_, (ChainNode.mem_pointsAt _).2 ⟨i, hi, rfl⟩,
      (hA.comp_toField i).trans (Finset.mem_singleton.1 hq).symm⟩, fun q hq => by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact Or.inl (Finset.mem_singleton.2 (hA.comp_toField i))⟩
  hom_inv_id := PuncturedDiscData.Hom.ext ((eq_structureMap _).trans (eq_structureMap _).symm)
  inv_hom_id := PuncturedDiscData.Hom.ext (toField_structureMap hA.1)

end Chains

section Loops

variable [IsProper X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}
  {φ : (PuncturedDiscData.functionsFunctor.obj (disc y) : Type u) ≃ₐ[k] k⟦X⟧}
  {ψ : (PuncturedDiscData.functionsFunctor.obj (offDisc y) : Type u) ≃ₐ[k] k⸨X⸩}

/-- The node looks around all labels and punctures none. -/
def IsWhole {ρ : FactorisationOperation.{w}} (n : ChainNode ρ) : Prop :=
  n.support = Set.univ ∧ n.punctured = ∅

/-- It restricts to the punctured disc. -/
theorem IsWhole.le_offNode {ρ : FactorisationOperation.{w}} {n : ChainNode ρ} (h : IsWhole n)
    (h' : (colour ρ).isHecke = true) : n ≤ Translations.offNode h' :=
  ⟨h.1 ▸ Set.subset_univ _, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩

variable (ψ) in
/-- Off the point the move between some sections of the bundles at `n` and `m` is `g`. -/
def HasLoop (A : ChainPoint.{u, w} X (hopfGroup k H)) (n m : ChainNode A.operation)
    (g : LoopGroup k H k) : Prop :=
  ∃ (hn : n ≤ Translations.offNode n.isHecke) (hm : m ≤ Translations.offNode n.isHecke)
    (e : offDisc y ⟶ (Translations.offNode n.isHecke).disc A.points)
    (s : Disc A n ⟶ (A.torsor n).tot) (hs : s ≫ (A.torsor n).proj = 𝟙 _)
    (t : Disc A m ⟶ (A.torsor m).tot) (ht : t ≫ (A.torsor m).proj = 𝟙 _),
    IsMove hn hm hs ht (functionsTestHom X e ≫ (testPointsEquiv ψ).symm g)

/-- The maps of test schemes of inverse maps of discs are inverse. -/
theorem functionsTestHom_iso {D D' : PuncturedDiscData X} (e : D ≅ D') :
    functionsTestHom X e.inv ≫ functionsTestHom X e.hom = 𝟙 _ ∧
      functionsTestHom X e.hom ≫ functionsTestHom X e.inv = 𝟙 _ := by
  constructor <;>
    rw [← PuncturedDiscData.testHom_comp, ← Functor.map_comp] <;> simp [testHom]

/-- Every point off the point of a chain is one on the punctured disc. -/
theorem exists_eq_comp (ψ : (PuncturedDiscData.functionsFunctor.obj (offDisc y) : Type u)
      ≃ₐ[k] k⸨X⸩) (hA : IsAt y A) (h : (colour A.operation).isHecke = true) :
    ∃ e : offDisc y ⟶ (Translations.offNode h).disc A.points,
      ∀ b : Disc A (Translations.offNode h) ⟶ hopfGroup k H, ∃ g : LoopGroup k H k,
        functionsTestHom X e ≫ (testPointsEquiv ψ).symm g = b := by
  let e := offIso hA (n := Translations.offNode h) ⟨0, trivial⟩ subset_rfl
  refine ⟨e.hom, fun b => ⟨testPointsEquiv ψ (functionsTestHom X e.inv ≫ b), ?_⟩⟩
  rw [MulEquiv.symm_apply_apply, ← Category.assoc, (functionsTestHom_iso e).2, Category.id_comp]

/-- The bundles on the disc have sections. -/
theorem exists_section [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (φ : (PuncturedDiscData.functionsFunctor.obj (disc y) : Type u) ≃ₐ[k] k⟦X⟧) (hA : IsAt y A)
    {n : ChainNode A.operation} (hn : IsWhole n) :
    ∃ s : Disc A n ⟶ (A.torsor n).tot, s ≫ (A.torsor n).proj = 𝟙 _ :=
  exists_torsor_section ((CommAlgCat.algEquivOfIso (PuncturedDiscData.functionsFunctor.mapIso
    (discIso hA ⟨0, hn.1.symm ▸ trivial⟩ hn.2))).symm.trans φ) (A.torsor n)

/-- **Loops multiply along three bundles.** -/
theorem exists_hasLoop_mul [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H]
    (φ : (PuncturedDiscData.functionsFunctor.obj (disc y) : Type u) ≃ₐ[k] k⟦X⟧)
    (ψ : (PuncturedDiscData.functionsFunctor.obj (offDisc y) : Type u) ≃ₐ[k] k⸨X⸩)
    (hA : IsAt y A) {n m l : ChainNode A.operation} (hn : IsWhole n) (hm : IsWhole m)
    (hl : IsWhole l) :
    ∃ g g', HasLoop ψ A n m g ∧ HasLoop ψ A m l g' ∧ HasLoop ψ A n l (g * g') := by
  obtain ⟨s, hs⟩ := exists_section φ hA hn
  obtain ⟨t, ht⟩ := exists_section φ hA hm
  obtain ⟨r, hr⟩ := exists_section φ hA hl
  obtain ⟨e, he⟩ := exists_eq_comp ψ hA n.isHecke
  obtain ⟨b, hb, -⟩ := existsUnique_isMove (hn.le_offNode n.isHecke) (hm.le_offNode n.isHecke) hs ht
  obtain ⟨c, hc, -⟩ := existsUnique_isMove (hm.le_offNode n.isHecke) (hl.le_offNode n.isHecke) ht hr
  obtain ⟨g, rfl⟩ := he b
  obtain ⟨g', rfl⟩ := he c
  refine ⟨g, g', ⟨_, _, e, s, hs, t, ht, hb⟩, ⟨_, _, e, t, ht, r, hr, hc⟩,
    ⟨hn.le_offNode _, hl.le_offNode _, e, s, hs, r, hr, ?_⟩⟩
  rw [map_mul, MonObj.comp_mul]
  exact hb.trans hc

/-- The loops that extend over the disc. -/
abbrev arcs (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] : Subgroup (LoopGroup k H k) :=
  (ArcGroup.toLoopGroup k H k).range

/-- **The loops between two bundles are one double coset** of the loops over the disc. -/
theorem HasLoop.iff_doubleCoset
    (hφ : ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map (puncture y)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k k (φ r))
    (hA : IsAt y A) {n m : ChainNode A.operation} (hn : IsWhole n) (hm : IsWhole m)
    {g : LoopGroup k H k} (h : HasLoop ψ A n m g) (g' : LoopGroup k H k) :
    HasLoop ψ A n m g' ↔ DoubleCoset.setoid (arcs k H : Set (LoopGroup k H k)) (arcs k H) g g' := by
  obtain ⟨ln, lm, e, s, hs, t, ht, h⟩ := h
  let N := Translations.offNode n.isHecke
  let E := functionsTestHom X e
  let P := functionsTestHom X (puncture y)
  let i : disc y ≅ n.disc A.points := discIso hA ⟨0, hn.1.symm ▸ trivial⟩ hn.2
  let j : disc y ≅ m.disc A.points := discIso hA ⟨0, hm.1.symm ▸ trivial⟩ hm.2
  let o : offDisc y ≅ N.disc A.points := offIso hA (n := N) ⟨0, trivial⟩ subset_rfl
  have he : ∀ e' : offDisc y ⟶ N.disc A.points, functionsTestHom X e' = E := fun e' =>
    ChainPoint.functionsTestHom_congr ((eq_structureMap _).trans (eq_structureMap _).symm)
  have arc : ∀ a : testScheme (PuncturedDiscData.functionsFunctor.obj (disc y)) ⟶ hopfGroup k H,
      testPointsEquiv ψ (P ≫ a) = ArcGroup.toLoopGroup k H k (testPointsEquiv φ a) :=
    testPointsEquiv_comp hφ
  have hP : ∀ {l : ChainNode A.operation} (hl : l ≤ N) (i : disc y ⟶ l.disc A.points),
      discMap hl ≫ functionsTestHom X i = E ≫ P := fun hl i =>
    (ChainPoint.functionsTestHom_comp i (ChainNode.discHom A.disjoint hl) (puncture y ≫ e)
      ((eq_structureMap _).trans (eq_structureMap _).symm)).trans
      (ChainPoint.functionsTestHom_comp (puncture y) e _ rfl).symm
  have hE : functionsTestHom X o.inv ≫ E = 𝟙 _ :=
    (congrArg (functionsTestHom X o.inv ≫ ·) (he o.hom).symm).trans (functionsTestHom_iso o).1
  refine (show HasLoop ψ A n m g' ↔ _ from
    ⟨fun ⟨_, _, e', s', hs', t', ht', h'⟩ => ⟨s', hs', t', ht', he e' ▸ h'⟩,
      fun ⟨s', hs', t', ht', h'⟩ => ⟨ln, lm, e, s', hs', t', ht', h'⟩⟩).trans
    ((exists_isMove_iff h (E ≫ (testPointsEquiv ψ).symm g')).trans
      (Iff.trans ⟨?_, ?_⟩ DoubleCoset.rel_iff.symm))
  · rintro ⟨a₀, a₁, h'⟩
    obtain ⟨a₀, rfl⟩ : ∃ a, functionsTestHom X i.hom ≫ a = a₀ := ⟨functionsTestHom X i.inv ≫ a₀, by
      rw [← Category.assoc, (functionsTestHom_iso i).2, Category.id_comp]⟩
    obtain ⟨a₁, rfl⟩ : ∃ a, functionsTestHom X j.hom ≫ a = a₁ := ⟨functionsTestHom X j.inv ≫ a₁, by
      rw [← Category.assoc, (functionsTestHom_iso j).2, Category.id_comp]⟩
    refine ⟨_, ⟨testPointsEquiv φ a₀, rfl⟩, _, ⟨testPointsEquiv φ a₁, rfl⟩, ?_⟩
    rw [← Category.assoc, ← Category.assoc, hP, hP, Category.assoc, Category.assoc,
      ← MonObj.comp_mul, ← MonObj.comp_mul] at h'
    have h'' := congrArg (functionsTestHom X o.inv ≫ ·) h'
    rw [← Category.assoc, ← Category.assoc, hE, Category.id_comp, Category.id_comp,
      MulEquiv.symm_apply_eq, map_mul, map_mul, MulEquiv.apply_symm_apply, arc, arc] at h''
    exact h''
  · rintro ⟨_, ⟨a₀, rfl⟩, _, ⟨a₁, rfl⟩, rfl⟩
    refine ⟨functionsTestHom X i.hom ≫ (testPointsEquiv φ).symm a₀,
      functionsTestHom X j.hom ≫ (testPointsEquiv φ).symm a₁, ?_⟩
    rw [← Category.assoc, ← Category.assoc, hP, hP, Category.assoc, Category.assoc,
      ← MonObj.comp_mul, ← MonObj.comp_mul]
    refine congrArg (E ≫ ·) ?_
    rw [MulEquiv.symm_apply_eq, map_mul, map_mul, MulEquiv.apply_symm_apply, arc, arc,
      MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]

/-- **Morphisms keep loops.** -/
theorem HasLoop.of_hom [Subsingleton (Label A.operation)] (f : ChainPoint.Hom A B)
    {n m : ChainNode B.operation} (hn : IsWhole n) (hm : IsWhole m) {g : LoopGroup k H k}
    (h : HasLoop ψ A (n.lift f.operation) (m.lift f.operation) g) : HasLoop ψ B n m g := by
  obtain ⟨ln, lm, e, s, hs, t, ht, h⟩ := h
  let N := Translations.offNode n.isHecke
  have hN : Translations.offNode (n.lift f.operation).isHecke ≤ N.lift f.operation :=
    Translations.offNode_le _ subset_rfl
  have h' := IsMove.push f (hn := hn.le_offNode _) (hm := hm.le_offNode _) hs (h.restrict hN)
  let e' := ChainNode.discHom A.disjoint hN
  let e'' := ChainPoint.liftDiscHom f.operation f.map f.points_eq N
  refine ⟨hn.le_offNode _, hm.le_offNode _, (e ≫ e') ≫ e'', pushSection f hs,
    pushSection_proj f hs, pushSection f ht, pushSection_proj f ht, ?_⟩
  rw [← ChainPoint.functionsTestHom_comp (e ≫ e') e'' _ rfl,
    ← ChainPoint.functionsTestHom_comp e e' _ rfl, Category.assoc, Category.assoc]
  exact h'

/-- **Chains with a common loop have a morphism** when the bundles are all those of the second. -/
theorem HasLoop.exists_hom [Subsingleton (Label A.operation)] (hA : IsAt y A) (hB : IsAt y B)
    (o : A.operation ⟶ B.operation) {n m : ChainNode B.operation}
    (hcover : ∀ l, n ≤ l ∨ m ≤ l)
    (hboth : ∀ l, n ≤ l → m ≤ l → Translations.offNode n.isHecke ≤ l) {g : LoopGroup k H k}
    (h : HasLoop ψ A (n.lift o) (m.lift o) g) (h' : HasLoop ψ B n m g) :
    ∃ f : ChainPoint.Hom A B, f.operation = o := by
  obtain ⟨ln, lm, e, s, hs, t, ht, h⟩ := h
  obtain ⟨ln', lm', e', s', hs', t', ht', h'⟩ := h'
  let N := Translations.offNode n.isHecke
  have hN : Translations.offNode (n.lift o).isHecke ≤ N.lift o :=
    Translations.offNode_le _ subset_rfl
  have hp : ∀ i, B.points i =
      testHom (toField hA.1 ≫ structureMap B.algebra) ≫ A.points (labelMap o i) := fun i => by
    rw [PuncturedDiscData.testHom_comp, Category.assoc, hA.comp_toField, hB.2]
  let a := ChainNode.discHom A.disjoint hN
  let d := ChainPoint.liftDiscHom o _ hp N
  have he : functionsTestHom X d ≫ functionsTestHom X a ≫ functionsTestHom X e =
      functionsTestHom X e' := by
    rw [ChainPoint.functionsTestHom_comp e a (e ≫ a) rfl,
      ChainPoint.functionsTestHom_comp (e ≫ a) d ((e ≫ a) ≫ d) rfl]
    exact ChainPoint.functionsTestHom_congr ((eq_structureMap _).trans (eq_structureMap _).symm)
  have h'' : IsMove ln' lm' hs' ht' (functionsTestHom X d ≫ functionsTestHom X a ≫
      functionsTestHom X e ≫ (testPointsEquiv ψ).symm g) := by
    rw [← Category.assoc (functionsTestHom X a), ← Category.assoc (functionsTestHom X d), he]
    exact h'
  obtain ⟨f, -, hf, -⟩ := LoopFamilies.exists_chainHom_of_moves hp hcover hboth rfl rfl rfl
    (ChainPoint.liftDiscHom o _ hp n) rfl d rfl (h.restrict hN) h''
  exact ⟨f, hf⟩

variable {ρ : FactorisationOperation.{w}} (hρ : (colour ρ).isHecke = true) (R : CommAlgCat.{u} k)

variable (y) in
/-- The punctured disc of the chains over `R` at the point. -/
abbrev toOffDisc : offDisc y ⟶
    (Translations.offNode hρ).disc fun _ => testHom (structureMap R) ≫ y where
  map := structureMap R
  exists_eq q hq := by
    obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact ⟨y, Finset.mem_singleton_self y, rfl⟩
  mem_punctured q hq := Or.inl ((ChainNode.mem_pointsAt _).2
    ⟨0, trivial, congrArg (_ ≫ ·) (Finset.mem_singleton.1 hq).symm⟩)

variable (ψ) [Subsingleton (Label ρ)] [Flat (hopfGroup k H).hom]
  [LocallyOfFinitePresentation (hopfGroup k H).hom]
  (l : Set (Fin ρ.src.index.card) → LoopGroup k H k)

/-- **The chain with given loops**: trivial bundles at the rational point, glued by a loop for each
set of steps. -/
abbrev loopChain : ChainPoint.{u, w} X (hopfGroup k H) :=
  Translations.loopsChain hρ (testHom (structureMap R) ≫ y) fun U =>
    functionsTestHom X (toOffDisc y hρ R) ≫ (testPointsEquiv ψ).symm (l U)

/-- Its loops are the quotients of the given ones. -/
theorem hasLoop_loopChain {n m : ChainNode ρ} (hn : IsWhole n) (hm : IsWhole m) :
    HasLoop ψ (loopChain ψ hρ R l) n m ((l n.inputs)⁻¹ * l m.inputs) := by
  have hs (n : ChainNode ρ) : Translations.unitSectionAt (G := hopfGroup k H)
      (x := testHom (structureMap R) ≫ y) n ≫ ((loopChain ψ hρ R l).torsor n).proj = 𝟙 _ :=
    lift_fst _ _
  refine ⟨hn.le_offNode _, hm.le_offNode _, toOffDisc y hρ R, _, hs n, _, hs m, ?_⟩
  have h := Translations.isMove_loopsChain (hρ := hρ) (g := fun U =>
    functionsTestHom X (toOffDisc y hρ R) ≫ (testPointsEquiv ψ).symm (l U))
      (hn.le_offNode hρ) (hm.le_offNode hρ) (hs n) (hs m)
  have hf (U) : Translations.frameAt (fun U => functionsTestHom X (toOffDisc y hρ R) ≫
      (testPointsEquiv ψ).symm (l U)) U (Translations.offNode hρ) =
        functionsTestHom X (toOffDisc y hρ R) ≫ (testPointsEquiv ψ).symm (l U) :=
    (dif_pos subset_rfl).trans ((congrArg (· ≫ _)
      (ChainPoint.Sanity.functionsTestHom_eq_id _ rfl)).trans (Category.id_comp _))
  rw [hf, hf, ← GrpObj.comp_inv, ← MonObj.comp_mul, ← map_inv, ← map_mul] at h
  exact h

end Loops

/-- An algebra that is the ground field is a field. -/
theorem isField_of_bijective {R : CommAlgCat.{u} k} (hR : Function.Bijective (algebraMap k R)) :
    IsField R :=
  (RingEquiv.ofBijective _ hR).toMulEquiv.symm.isField (Field.toIsField k)

section Roots

variable [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {ρ ρ' : FactorisationOperation.{u + 1}}
  {φ : (PuncturedDiscData.functionsFunctor.obj (disc y) : Type u) ≃ₐ[k] k⟦X⟧}
  {ψ : (PuncturedDiscData.functionsFunctor.obj (offDisc y) : Type u) ≃ₐ[k] k⸨X⸩}

variable (ψ) in
/-- The loops of a chain with roots over the operation `ρ`. -/
def HasRootedLoop (A : RootedChainPoint.{u, u + 1} k H X) (n m : ChainNode ρ)
    (g : LoopGroup k H k) : Prop :=
  ∃ h : A.chain.operation = ρ, HasLoop ψ A.chain (h ▸ n) (h ▸ m) g

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {A B : RootedChainPoint.{u, u + 1} k H X}

/-- **Morphisms of chains over the ground field lift to roots.** -/
theorem exists_rootedHom (hH : IsReductive k H) (hA : IsAt y A.chain) (hB : IsAt y B.chain)
    (f : ChainPoint.Hom A.chain B.chain) : ∃ m : A ⟶ B, RootedChainPoint.Hom.chain m = f := by
  refine SatakeTheory.exists_rootedHom_of_inputs hH f fun {D E} h _ => ?_
  let _ : Field A.chain.algebra := (isField_of_bijective hA.1).toField
  let _ : Field B.chain.algebra := (isField_of_bijective hB.1).toField
  have := A.invertible D
  have := B.invertible E
  obtain ⟨e⟩ : Nonempty (A.root D ≃ₗ[A.chain.algebra] A.chain.algebra) :=
    Module.Invertible.free_iff_linearEquiv.1 inferInstance
  obtain ⟨e'⟩ : Nonempty (B.root E ≃ₗ[B.chain.algebra] B.chain.algebra) :=
    Module.Invertible.free_iff_linearEquiv.1 inferInstance
  obtain ⟨c, r, -, -, hr⟩ := exists_scaled_rootMap f h e e' (exists_runPushMap hH f h)
  obtain ⟨c, rfl⟩ := hB.1.2 c
  obtain ⟨d, rfl⟩ := IsAlgClosed.exists_eq_mul_self c
  exact ⟨algebraMap k _ d • r, isRootSquare_smul f h _ _ r (by simpa only [map_mul] using hr)⟩

omit [ConnectedSpace (PrimeSpectrum H)] in
/-- **Loops multiply along three bundles.** -/
theorem exists_hasRootedLoop_mul
    (φ : (PuncturedDiscData.functionsFunctor.obj (disc y) : Type u) ≃ₐ[k] k⟦X⟧)
    (ψ : (PuncturedDiscData.functionsFunctor.obj (offDisc y) : Type u) ≃ₐ[k] k⸨X⸩)
    (hA : IsAt y A.chain) (h : A.chain.operation = ρ) {n m l : ChainNode ρ} (hn : IsWhole n)
    (hm : IsWhole m) (hl : IsWhole l) :
    ∃ g g', HasRootedLoop ψ A n m g ∧ HasRootedLoop ψ A m l g' ∧
      HasRootedLoop ψ A n l (g * g') := by
  subst h
  obtain ⟨g, g', h₁, h₂, h₃⟩ := exists_hasLoop_mul φ ψ hA hn hm hl
  exact ⟨g, g', ⟨rfl, h₁⟩, ⟨rfl, h₂⟩, rfl, h₃⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **The loops between two bundles are one double coset.** -/
theorem HasRootedLoop.iff_doubleCoset
    (hφ : ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map (puncture y)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k k (φ r))
    (hA : IsAt y A.chain) {n m : ChainNode ρ} (hn : IsWhole n) (hm : IsWhole m)
    {g : LoopGroup k H k} (h : HasRootedLoop ψ A n m g) (g' : LoopGroup k H k) :
    HasRootedLoop ψ A n m g' ↔
      DoubleCoset.setoid (arcs k H : Set (LoopGroup k H k)) (arcs k H) g g' := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨fun ⟨_, h'⟩ => (h.iff_doubleCoset hφ hA hn hm g').1 h',
    fun h' => ⟨rfl, (h.iff_doubleCoset hφ hA hn hm g').2 h'⟩⟩

variable (ψ) in
/-- **Every family of loops is that of a chain with roots** over successive steps. -/
theorem exists_rootedChain (hH : IsReductive k H) (hρ : (colour ρ).isHecke = true)
    [Subsingleton (Label ρ)]
    (hord : ∀ a ∈ heckeInputs ρ, ∀ b ∈ heckeInputs ρ, a ≠ b → Precedes ρ a b ∨ Precedes ρ b a)
    {R : CommAlgCat.{u} k} (hR : Function.Bijective (algebraMap k R))
    (l : Set (Fin ρ.src.index.card) → LoopGroup k H k) :
    ∃ A : RootedChainPoint.{u, u + 1} k H X, A.chain.operation = ρ ∧ A.chain.algebra = R ∧
      IsAt y A.chain ∧ ∀ {n m : ChainNode ρ}, IsWhole n → IsWhole m →
        HasRootedLoop ψ A n m ((l n.inputs)⁻¹ * l m.inputs) := by
  have := LanglandsTheory.DiscSections.flat_hopfGroup k H
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup k H
  obtain ⟨A, hA⟩ := UnitAssociative.exists_rootedChainPoint_of_field hH (loopChain ψ hρ R l)
    (isField_of_bijective hR) fun {D₁ D₂ _} h h' => by
      obtain ⟨a, ha⟩ := D₁.nonempty
      obtain ⟨b, hb⟩ := D₂.nonempty
      rcases hord a (D₁.subset_heckeInputs ha) b (D₂.subset_heckeInputs hb) fun e =>
        Set.disjoint_left.1 h.disjoint ha (e ▸ hb) with hab | hba
      · exact absurd hab (h'.not_precedes hb ha)
      · exact absurd hba (h.not_precedes ha hb)
  have h (B : ChainPoint.{u, u + 1} X (hopfGroup k H)) (e : B = loopChain ψ hρ R l) :
      ∃ h : B.operation = ρ, B.algebra = R ∧ IsAt y B ∧ ∀ {n m : ChainNode ρ},
        IsWhole n → IsWhole m → HasLoop ψ B (h ▸ n) (h ▸ m) ((l n.inputs)⁻¹ * l m.inputs) := by
    subst e
    exact ⟨rfl, rfl, ⟨hR, fun _ => rfl⟩, hasLoop_loopChain ψ hρ R l⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h _ hA
  exact ⟨A, h₁, h₂, h₃, fun hn hm => ⟨h₁, h₄ hn hm⟩⟩

/-- **Morphisms to a chain of one modification** exist exactly when a loop of it is one of the
source between the nodes to which its ends lift. -/
theorem exists_rootedHom_iff (hH : IsReductive k H)
    (hφ : ∀ r, ψ ((PuncturedDiscData.functionsFunctor.map (puncture y)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k k (φ r))
    (hA : IsAt y A.chain) (hB : IsAt y B.chain) [Subsingleton (Label ρ)] (o : ρ ⟶ ρ')
    (hρ : A.chain.operation = ρ) {n m : ChainNode ρ'} (hn : IsWhole n) (hm : IsWhole m)
    (hn' : IsWhole (n.lift o)) (hm' : IsWhole (m.lift o)) (hcover : ∀ l, n ≤ l ∨ m ≤ l)
    (hboth : ∀ l, n ≤ l → m ≤ l → Translations.offNode n.isHecke ≤ l)
    {g : LoopGroup k H k} (h : HasRootedLoop ψ B n m g) :
    (∃ f : A ⟶ B, ChainPoint.toOperation.IsHomLift o (RootedChainPoint.Hom.chain f)) ↔
      HasRootedLoop ψ A (n.lift o) (m.lift o) g := by
  obtain ⟨hρ', h⟩ := h
  subst hρ hρ'
  constructor
  · rintro ⟨f, hf⟩
    obtain rfl : o = ChainPoint.Hom.operation f.chain :=
      @IsHomLift.eq_of_isHomLift _ _ _ _ ChainPoint.toOperation A.chain B.chain o f.chain hf
    obtain ⟨g', -, h', -, -⟩ := exists_hasLoop_mul φ ψ hA hn' hm' hm'
    exact ⟨rfl, (h'.iff_doubleCoset hφ hA hn' hm' g).2
      ((HasLoop.iff_doubleCoset hφ hB hn hm (h'.of_hom f.chain hn hm) g).1 h)⟩
  · rintro ⟨_, h'⟩
    obtain ⟨f, rfl⟩ := h'.exists_hom hA hB o hcover hboth h
    obtain ⟨m, rfl⟩ := exists_rootedHom hH hA hB f
    exact ⟨m, IsHomLift.map ChainPoint.toOperation (RootedChainPoint.Hom.chain m)⟩

end Roots

end LanglandsTheory.RationalPoint
