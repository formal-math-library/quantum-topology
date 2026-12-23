/-
The maps of product cobordisms whose marking region has a wall with doors.
-/
import Canon.Lemmas.GaugeAnalysis.WebDoors.Lift
import Canon.Lemmas.GaugeAnalysis.WebDoors.Remark
import Canon.Lemmas.GaugeAnalysis.WebTemporalGauge.Identity

/-!
# Cobordisms with doors

The product cobordism of a closed bifold with good data without perturbation is marked on a region
with a wall.  Its instantons of index zero are constant in time, and their markings go through the
doors.  So with one door each generator goes to itself, and with two doors it goes to zero, as it
is joined to itself by two instantons.

## Main definitions

* `GaugeAnalysis.WebDoors.regionCylinder`: the product cobordism, marked on another region.
* `GaugeAnalysis.WebDoors.Wall.cobordism`: the cobordism with doors.

## Main results

* `GaugeAnalysis.WebDoors.Wall.inducesMap_of_door`: one door induces the identity.
* `GaugeAnalysis.WebDoors.Wall.inducesMap_of_doors`: two doors induce zero.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb GaugeAnalysis.BifoldConnection GaugeAnalysis.Marking
open GaugeAnalysis.WebProductCylinder GaugeAnalysis.WebTemporalGauge
open FurtherProofs.Orbifold.Official (hasIndex_const_nil)

noncomputable section

namespace GaugeAnalysis.WebDoors

/-- Two instantons give one point of the moduli space exactly when they are isomorphic. -/
theorem moduliSpace_eq_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {S U w S' U' w' : Set M} {a : FloerData I S U w} {b : FloerData I S' U' w'}
    {S₄ U₄ w₄ : Set (ℝ × M)}
    {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
    {x : a.CriticalClass} {y : b.CriticalClass} (T T' : X.ZeroInstanton x y) :
    (Quot.mk _ T : X.ModuliSpace x y) = Quot.mk _ T' ↔ ∃ τ, T.1.1.IsIso T'.1.1 τ :=
  Equivalence.quot_mk_eq_iff (r := fun T T' : X.ZeroInstanton x y => ∃ τ, T.1.1.IsIso T'.1.1 τ)
    ⟨fun _ => ⟨_, isIso_refl _⟩, fun ⟨_, h⟩ => ⟨_, isIso_symm h⟩,
      fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, isIso_trans h h'⟩⟩ T T'

section Definition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {S U w : Set M}

/-- The product cobordism of data, marked on another region between the times zero and one. -/
def regionCylinder (a : FloerData I S U w) {V : Set (ℝ × M)}
    (hV : ∀ t ∉ Icc (0 : ℝ) 1, {m | (t, m) ∈ V} = U) :
    CylinderCobordism a.metric a.perturbation a.metric a.perturbation
      (univ ×ˢ S) V (univ ×ˢ w : Set (ℝ × M)) :=
  remark (productCylinder a)
    (fun t ht => ⟨hV t fun h => not_lt.2 h.1 ht, Set.ext fun _ => and_iff_right trivial⟩)
    fun t ht => ⟨hV t fun h => not_lt.2 h.2 ht, Set.ext fun _ => and_iff_right trivial⟩

namespace Wall

variable {A : BifoldAtlas 3 I M S} (W : Wall A U) {J : Set ℝ}

/-- The slices of the region with doors at the times without. -/
theorem slice_doorRegion (hJ : J ⊆ Icc 0 1) (t : ℝ) (ht : t ∉ Icc (0 : ℝ) 1) :
    {m | (t, m) ∈ W.doorRegion J} = W.region :=
  Set.ext fun _ => or_iff_left fun h => ht (hJ h.1)

/-- The cylinder over the old region lies in that over the region. -/
theorem prod_subset (w : Set M) : (univ ×ˢ (U \ (S ∪ w)) : Set (ℝ × M)) ⊆
    (univ ×ˢ W.region) \ (univ ×ˢ S ∪ univ ×ˢ w) :=
  fun _ hq => ⟨⟨trivial, Or.inl hq.2.1⟩, fun h => hq.2.2 (h.imp And.right And.right)⟩

/-- The data of the end: no perturbation. -/
def data (hA : A.IsOriented ∧ ∀ i, Convex ℝ (A.domain i)) (g : BifoldMetric A)
    (hg : IsGoodUpTo g (noPerturbation A W.region w) 2) : FloerData I S W.region w :=
  ⟨A, hA.1, hA.2, g, noPerturbation A W.region w, hg⟩

variable {hA : A.IsOriented ∧ ∀ i, Convex ℝ (A.domain i)} {g : BifoldMetric A}
  (hg : IsGoodUpTo g (noPerturbation A W.region w) 2) (hJ : J ⊆ Icc 0 1)

/-- The product cobordism, marked on the region with doors. -/
abbrev cobordism :
    CylinderCobordism (W.data hA g hg).metric (W.data hA g hg).perturbation (W.data hA g hg).metric
      (W.data hA g hg).perturbation (univ ×ˢ S) (W.doorRegion J) (univ ×ˢ w) :=
  regionCylinder (W.data hA g hg) (W.slice_doorRegion hJ)

variable {hg hJ}

/-- The marking of an instanton restricts to the region without doors. -/
theorem exists_inner (hU : IsOpen U) {T : (W.cobordism (hA := hA) hg hJ).Triple}
    (hT : (W.cobordism hg hJ).IsInstanton T) :
    ∃ (L : SpinLift T.1.bundle ((univ ×ˢ W.region) \ (univ ×ˢ S ∪ univ ×ˢ w)))
      (_ : L.IsMarking (univ ×ˢ W.region) (univ ×ˢ w)), HasEndPieces T L ∧
        T.1.spin.IsCompatible L ((univ ×ˢ W.region) \ (univ ×ˢ S ∪ univ ×ˢ w)) fun _ _ => 1 := by
  have ho : IsOpen W.region := hU.union (isOpen_image W.patch (W.patch.isOpen_dom.inter
    (isOpen_ne_fun (PiLp.continuous_apply 2 _ 0) continuous_const)) (sep_subset _ _))
  obtain ⟨L, hL, h1, h2, h3⟩ := exists_innerMarking T.1.isMarking (isOpen_univ.prod ho)
    fun q hq => Or.inl hq.2
  refine ⟨L, hL, ⟨fun p hp => h1 _ (hT.2.2.1.2.1 p hp) fun z hz => ⟨trivial, ?_⟩,
    fun p hp => h1 _ (hT.2.2.2.1.2.1 p hp) fun z hz => ⟨trivial, ?_⟩, h2⟩, h3⟩
  · exact ((T.2.1.spin.isOpen_piece p hp).2 _ hz.2).2.1
  · exact ((T.2.2.spin.isOpen_piece p hp).2 _ hz.2).2.1

end Wall

end Definition

namespace Wall

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M]
  {S U w : Set M} {A : BifoldAtlas 3 I M S} {W : Wall A U} {J J' : Set ℝ}
  {hA : A.IsOriented ∧ ∀ i, Convex ℝ (A.domain i)} {g : BifoldMetric A}
  {hg : IsGoodUpTo g (noPerturbation A W.region w) 2} {hJ : J ⊆ Icc 0 1}

/-- **The cobordism is good** up to index one. -/
theorem isGoodUpTo_cobordism (hU : IsOpen U) :
    (W.cobordism (hA := hA) hg hJ).IsGoodUpTo 1 := by
  intro T hT d hd hi
  obtain ⟨L, hL, hp, -⟩ := W.exists_inner hU hT
  exact isGoodUpTo_productCylinder (a := W.data hA g hg) rfl _
    (isInstanton_remark (hl := (productCylinder (W.data hA g hg)).marking_left)
      (hr := (productCylinder (W.data hA g hg)).marking_right) hL hT hp) d hd
    (hasIndex_remark hL hi hp)

/-- Over the old region an instanton of index zero is constant in time. -/
theorem exists_isIsoOver_marked (hU : IsOpen U) {T : (W.cobordism (hA := hA) hg hJ).Triple}
    (hT : (W.cobordism hg hJ).IsInstanton T) (hi : (W.cobordism hg hJ).HasIndex T 0) :
    (∃ τ, T.2.1.IsIso T.2.2 τ) ∧
      ∃ τ, IsIsoOver (univ ×ˢ (U \ (S ∪ w))) (marked T.2.1) T.1 τ := by
  obtain ⟨L, hL, hp, h⟩ := W.exists_inner hU hT
  have hg0 : IsGoodUpTo g (noPerturbation A W.region w) 0 := isGoodUpTo_mono (by norm_num) hg
  obtain ⟨h1, τ, h2, h3, h4⟩ := isIso_of_hasIndex_zero (hA := hA.1) (hD := hA.2) hg0
    (isInstanton_remark (hl := (productCylinder (W.data hA g hg)).marking_left)
      (hr := (productCylinder (W.data hA g hg)).marking_right) hL hT hp) (hasIndex_remark hL hi hp)
  have hs := W.prod_subset (w := w)
  exact ⟨h1, τ, h2, h3, isCompatible_congr (isCompatible_trans (isBundleIso_refl _) hs
    (isCompatible_mono hs h4) (isCompatible_mono hs (isCompatible_one_symm h)))
      fun i x _ => one_mul _⟩

/-- Instantons of index zero with isomorphic limits are isomorphic over the old region. -/
theorem exists_isIsoOver (hU : IsOpen U) {T T' : (W.cobordism (hA := hA) hg hJ).Triple}
    (hT : (W.cobordism hg hJ).IsInstanton T) (hi : (W.cobordism hg hJ).HasIndex T 0)
    (hT' : (W.cobordism hg hJ).IsInstanton T') (hi' : (W.cobordism hg hJ).HasIndex T' 0)
    (h : ∃ σ, T.2.1.IsIso T'.2.1 σ) :
    ∃ τ, IsIsoOver (univ ×ˢ (U \ (S ∪ w))) T.1 T'.1 τ := by
  obtain ⟨-, τ, hτ⟩ := W.exists_isIsoOver_marked hU hT hi
  obtain ⟨-, τ', hτ'⟩ := W.exists_isIsoOver_marked hU hT' hi'
  obtain ⟨σ, hσ⟩ := h
  have hs := W.prod_subset (w := w)
  obtain ⟨h1, h2, h3⟩ := isIso_marked hσ
  exact ⟨_, (hτ.symm.trans hs ⟨h1, h2, isCompatible_mono hs h3⟩).trans hs hτ'⟩

/-- **Critical points give instantons**, constant in time, one for each lift over the passage. -/
theorem exists_instanton (hw : w ⊆ U) {c : MarkedConnection A W.region w}
    (h : c.form ∈ criticalForms g (noPerturbation A W.region w) c.spin)
    (K : SpinLift (marked c).bundle (W.hall J)) :
    ∃ (L : SpinLift (marked c).bundle (W.doorRegion J \ (univ ×ˢ S ∪ univ ×ˢ w)))
      (hL : L.IsMarking (W.doorRegion J) (univ ×ˢ w)),
      (W.cobordism (hA := hA) hg hJ).IsInstanton (remarked (marked c) hL, c, c) ∧
        (W.cobordism (hA := hA) hg hJ).HasIndex (remarked (marked c) hL, c, c) 0 ∧
          (∀ T, L.IsCompatible (marked c).spin T fun _ _ => 1) ∧
            L.IsCompatible K (W.hall J) fun _ _ => 1 := by
  obtain ⟨L, hL, h1, h2, h3⟩ := W.exists_doorMarking hw c K
  have hV : ∀ i, ∀ x ∈ A.domain i, ∀ μ,
      (noPerturbation A W.region w).gradient g c.spin c.form i x μ = 0 := fun i x _ μ => by
    rw [FlatModel.gradient_nil_eq]
    rfl
  have hT : (productCylinder (W.data hA g hg)).IsInstanton (marked c, c, c) :=
    isInstanton_marked_of_critical hA.1 h hV
  have hi : (productCylinder (W.data hA g hg)).HasIndex (marked c, c, c) 0 :=
    (hasIndex_marked_iff hA.1 h 0).2 (hasIndex_const_nil g hA.1 hA.2 c.isConnection
      (Supplements.isGoodOver hg c h).1)
  have hp : HasEndPieces (X := productCylinder (W.data hA g hg)) (marked c, c, c) L :=
    ⟨fun p hp => h1 (hT.2.2.1.2.1 p hp), fun p hp => h1 (hT.2.2.2.1.2.1 p hp), h2⟩
  have h4 := isInstanton_remark (hl := (W.cobordism (hA := hA) hg hJ).marking_left)
    (hr := (W.cobordism (hA := hA) hg hJ).marking_right) hL hT hp
  have h5 := hasIndex_remark (hl := (W.cobordism (hA := hA) hg hJ).marking_left)
    (hr := (W.cobordism (hA := hA) hg hJ).marking_right) hL hi hp
  exact ⟨L, hL, h4, h5, isCompatible_of_pieces_subset h1 h2, h3⟩

variable (hw : w ⊆ U) (hU : IsOpen U) (hU' : IsOpen (U \ (S ∪ w)))
include hw hU hU'

/-- **One door** gives the identity of chains: each generator goes to itself. -/
theorem chainMap_of_door (hd : IsDoor J) :
    (W.cobordism (hA := hA) hg hJ).chainMap = LinearMap.id := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  induction x using Quot.ind with
  | mk c =>
    obtain ⟨L, hL, h1, h2, -, -⟩ := W.exists_instanton (hA := hA) (hg := hg) (hJ := hJ) hw c.2
      (signLift W.tube _ (V := fun _ => W.passage J) (f := fun _ => 1)
        (fun _ => ⟨W.isOpen_passage hd.1, sep_subset _ _⟩) (fun _ _ => Or.inl rfl)
        continuousOn_const (congrArg _ (union_self _)))
    refine (W.cobordism hg hJ).chainMap_single_eq_single ⟨_, h1, h2, rfl, rfl⟩ (fun T T' => ?_)
      fun z hz => ⟨fun T => hz ?_⟩
    · obtain ⟨T, hT, hi, e, -⟩ := T
      obtain ⟨T', hT', hi', e', -⟩ := T'
      obtain ⟨τ, h3, h4, h5⟩ := W.exists_isIsoOver hU hT hi hT' hi'
        ((criticalClass_eq_iff _ _ _).1 (e.trans e'.symm))
      exact ⟨τ, h3, h4, W.isCompatible_door hw hU' hd h3 h5⟩
    · obtain ⟨T, hT, hi, e, e'⟩ := T
      obtain ⟨hτ, -⟩ := W.exists_isIsoOver_marked hU hT hi
      exact e'.symm.trans (((criticalClass_eq_iff _ _ _).2 hτ).symm.trans e)

/-- **Two doors** give zero: each generator is joined to itself by two instantons. -/
theorem chainMap_of_doors {hJ : J ∪ J' ⊆ Icc 0 1} (hd : IsDoor J) (hd' : IsDoor J')
    (h : Disjoint J J') : (W.cobordism (hA := hA) hg hJ).chainMap = 0 := by
  refine (W.cobordism hg hJ).chainMap_eq_zero_of_forall_count fun x y => ?_
  rcases isEmpty_or_nonempty ((W.cobordism (hA := hA) hg hJ).ZeroInstanton x y) with h0 | ⟨T⟩
  · rw [(W.cobordism hg hJ).card_moduliSpace_eq_zero h0, Nat.cast_zero]
  obtain ⟨⟨b, c, c'⟩, h1, h2, rfl, rfl⟩ := T
  obtain ⟨hτ, -⟩ := W.exists_isIsoOver_marked hU h1 h2
  have e := (criticalClass_eq_iff (W.data hA g hg) ⟨c, h1.1⟩ ⟨c', h1.2.1⟩).2 hτ
  obtain ⟨K, K', hK⟩ := W.exists_twoLifts (marked c).bundle hd hd' h
  obtain ⟨L, hL, h3, h4, h5, h6⟩ :=
    W.exists_instanton (hA := hA) (hg := hg) (hJ := hJ) hw h1.1 K
  obtain ⟨L', hL', h3', h4', h5', h6'⟩ :=
    W.exists_instanton (hA := hA) (hg := hg) (hJ := hJ) hw h1.1 K'
  have hs : W.hall (J ∪ J') ⊆ W.doorRegion (J ∪ J') \ (univ ×ˢ S ∪ univ ×ˢ w) :=
    subset_union_right.trans (W.doorRegion_diff hw _).superset
  -- the two instantons are not isomorphic
  have hne : ∀ τ, (marked c).bundle.IsBundleIso (marked c).bundle τ →
      ¬ L.IsCompatible L' (W.hall (J ∪ J')) τ := fun τ hτ hL => hK τ hτ <|
    isCompatible_congr (isCompatible_trans (isBundleIso_refl _) hs
      (isCompatible_trans hτ hs (isCompatible_one_symm h6) hL) h6') fun i x _ => by simp
  rw [show Nat.card ((W.cobordism (hA := hA) hg hJ).ModuliSpace (Quot.mk _ ⟨c, h1.1⟩)
    (Quot.mk _ ⟨c', h1.2.1⟩)) = 2 from Nat.card_eq_two_iff.2 ⟨Quot.mk _ ⟨_, h3, h4, rfl, e⟩,
      Quot.mk _ ⟨_, h3', h4', rfl, e⟩, fun h => ?_, eq_univ_of_forall fun q => ?_⟩]
  · rfl
  · obtain ⟨τ, h7, -, h8⟩ := (moduliSpace_eq_iff _ _).1 h
    exact hne τ h7 (isCompatible_mono hs h8)
  -- every other one is isomorphic to one of them
  · induction q using Quot.ind with
    | mk T =>
      obtain ⟨T, hT, hi, e', -⟩ := T
      have hσ := (criticalClass_eq_iff (W.data hA g hg) ⟨T.2.1, hT.1⟩ ⟨c, h1.1⟩).1 e'
      have hτ := W.exists_isIsoOver hU hT hi h3 h4 hσ
      obtain ⟨τ, h7, h8, h9⟩ := hτ
      exact (W.isCompatible_or_of_twoDoors hw hU' hd hd' h h7 h9 (isCompatible_one_trans
        (W.prod_subset w) (h5 _) (isCompatible_one_symm (h5' _))) (hne _ (isBundleIso_refl _))).imp
        (fun k => (moduliSpace_eq_iff _ _).2 ⟨τ, h7, h8, k⟩)
        fun k => (moduliSpace_eq_iff _ _).2 ⟨τ, h7, h8, k⟩

/-- **One door induces the identity** of the homology. -/
theorem inducesMap_of_door (hd : IsDoor J) :
    (W.cobordism (hA := hA) hg hJ).InducesMap LinearMap.id := by
  have h := chainMap_of_door (hA := hA) (hg := hg) (hJ := hJ) hw hU hU' hd
  refine (CylinderCobordism.inducesMap_iff_of_comm (isGoodUpTo_cobordism hU) (by rw [h]; rfl)).2
    fun z y hy => ?_
  rw [h] at hy
  exact congrArg Submodule.Quotient.mk (Subtype.ext hy)

/-- **Two doors induce zero.** -/
theorem inducesMap_of_doors {hJ : J ∪ J' ⊆ Icc 0 1} (hd : IsDoor J) (hd' : IsDoor J')
    (h : Disjoint J J') : (W.cobordism (hA := hA) hg hJ).InducesMap 0 := by
  have h := chainMap_of_doors (hA := hA) (hg := hg) (hJ := hJ) hw hU hU' hd hd' h
  refine (CylinderCobordism.inducesMap_iff_of_comm (isGoodUpTo_cobordism hU) (by simp [h])).2
    fun z y hy => ?_
  rw [h] at hy
  exact (congrArg Submodule.Quotient.mk (Subtype.ext hy : (0 : (W.data hA g hg).cycles) = y))

end Wall

end GaugeAnalysis.WebDoors

end
