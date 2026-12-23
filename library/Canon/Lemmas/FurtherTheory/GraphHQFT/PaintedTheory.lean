/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Theory
import Canon.Lemmas.FurtherTheory.GraphHQFT.Transfer
import Canon.Lemmas.FurtherTheory.GraphHQFT.Weight
import Canon.Lemmas.HQFT.Cover.Gluing
import Canon.Lemmas.Topology.ContinuousMapDiscrete

/-!
# The graph HQFT that sums over paintings

A painting gives one of finitely many colours to every component of a manifold.  With weights of
coupons for every colour, the sum over all paintings is a graph HQFT: the sum of those that multiply
the weights of one colour.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.paintedMap`: the map of a cobordism.
* `FurtherTheory.GraphHQFT.ofWeights`: the graph HQFT.
-/

open Set Function CategoryTheory MonoidalCategory TensorCat HQFT
open scoped Manifold ContDiff TensorProduct

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  (E : Type) [TopologicalSpace E]

/-- The ways to paint the components of a surface without marked points.  A surface with marked
points has none. -/
abbrev ColouredSurface.Painting (M : ColouredSurface S φ) : Type :=
  {_a : C(M.M, E) // M.marks = ∅}

variable {E}

/-- The painting of a part of a surface. -/
def ColouredSurface.IsoOnto.paint {M N : ColouredSurface S φ} {U : Set N.M} (f : M.IsoOnto N U)
    (a : N.Painting E) : M.Painting E :=
  ⟨a.1.comp ⟨f.toFun, f.isLocalDiffeomorph.contMDiff.continuous⟩,
    eq_empty_of_forall_notMem fun m hm => (a.2 ▸ (f.mem_marks m).2 hm : f.toFun m ∈ (∅ : Set N.M))⟩

theorem ColouredSurface.DisjointUnion.bijective_paint {M N L : ColouredSurface S φ}
    (D : M.DisjointUnion N L) :
    Bijective fun a : L.Painting E => (D.i.paint a, D.j.paint a) := by
  have hi := D.i.isLocalDiffeomorph.contMDiff.continuous.isClosedEmbedding D.i.injective
  have hj := D.j.isLocalDiffeomorph.contMDiff.continuous.isClosedEmbedding D.j.injective
  have hu : range D.i.toFun ∪ range D.j.toFun = univ := D.isCompl_range.sup_eq_top
  refine ⟨fun a b h => Subtype.ext (ContinuousMap.ext fun m => ?_), fun ⟨a, b⟩ => ?_⟩
  · obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ : m ∈ range D.i.toFun ∪ range D.j.toFun := hu ▸ mem_univ m
    · exact congrArg (fun c => c.1.1 m) h
    · exact congrArg (fun c => c.2.1 m) h
  · obtain ⟨c, hc, hc'⟩ := HQFT.Model.exists_continuousMap_sumElim hi hj hu a.1 b.1
      fun m n h => (disjoint_left.1 D.isCompl_range.disjoint ⟨m, rfl⟩ ⟨n, h.symm⟩).elim
    refine ⟨⟨c, eq_empty_of_forall_notMem fun m hm => ?_⟩, Prod.ext
      (Subtype.ext (ContinuousMap.ext hc)) (Subtype.ext (ContinuousMap.ext hc'))⟩
    obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ : m ∈ range D.i.toFun ∪ range D.j.toFun := hu ▸ mem_univ m
    · exact (a.2 ▸ (D.i.mem_marks m).1 hm : m ∈ (∅ : Set M.M))
    · exact (b.2 ▸ (D.j.mem_marks m).1 hm : m ∈ (∅ : Set N.M))

instance (M : ColouredSurface S φ) [DiscreteTopology E] [Finite E] : Finite (M.Painting E) :=
  have : LocallyConnectedSpace M.M :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) M.M
  have := ContinuousMap.finite_of_compactSpace M.M E
  inferInstance

variable [RightRigidCategory C]

variable (E) in
/-- The ways to paint the components of a manifold whose graph has no arcs. -/
abbrev ColouredXGraph.Painting (P : ColouredXGraph S φ) : Type :=
  {_b : C(P.space.W, E) // P.graph.arcs = 0}

instance (P : ColouredXGraph S φ) [DiscreteTopology E] [Finite E] : Finite (P.Painting E) :=
  have : LocallyConnectedSpace P.space.W :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (2 + 1)) P.space.W
  have := ContinuousMap.finite_of_compactSpace P.space.W E
  inferInstance

theorem ColouredSurface.EndIso.continuous {M : ColouredSurface S φ} {P : ColouredXGraph S φ}
    {o : Bool} (f : M.EndIso P o) : Continuous f.toFun := by
  cases o
  exacts [P.space.isClosedEmbedding₀.continuous.comp f.toDiffeomorph.continuous,
    P.space.isClosedEmbedding₁.continuous.comp f.toDiffeomorph.continuous]

/-- The painting of an end. -/
def ColouredSurface.EndIso.paint {M : ColouredSurface S φ} {P : ColouredXGraph S φ} {o : Bool}
    (f : M.EndIso P o) (b : P.Painting E) : M.Painting E :=
  ⟨b.1.comp ⟨f.toFun, f.continuous⟩, eq_empty_of_forall_notMem fun m hm =>
    ((f.tip ⟨m, hm⟩).1.cast b.2).elim0⟩

theorem zero_mem_box : (0 : ℝ × ℝ × ℝ) ∈ box :=
  ⟨by simp, by simp, by simp⟩

/-- A painting is constant on a coupon. -/
theorem ColouredXGraph.Painting.coupon_eq [DiscreteTopology E] {P : ColouredXGraph S φ}
    (b : P.Painting E) (c : Fin P.graph.coupons) {p : ℝ × ℝ × ℝ} (hp : p ∈ box) :
    b.1 (P.graph.coupon c p) = b.1 (P.graph.coupon c 0) :=
  ((convex_Icc (0 : ℝ) 1).prod ((convex_Icc (0 : ℝ) 1).prod
    (convex_Icc (-1 : ℝ) 1))).isPreconnected.constant
      (b.1.continuous.comp_continuousOn (P.graph.continuousOn_thick (.inr c))) hp zero_mem_box

/-- The product of the weights of the coupons, where a coupon has the weight of its colour. -/
def Weight.painted (w : E → Weight S φ) (P : ColouredXGraph S φ) (b : P.Painting E) : k :=
  ∏ c, (w (b.1 (P.graph.coupon c 0))).toFun P c

namespace ColouredXGraph.Part

variable {P P' Q : ColouredXGraph S φ} {g g' : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {j' : P'.space.W → Q.space.W} (F : P.Part Q g j) (F' : P'.Part Q g' j')

/-- The painting of a part. -/
def paint (b : Q.Painting E) : P.Painting E :=
  ⟨b.1.comp ⟨j, F.isClosedEmbedding.continuous⟩, Nat.eq_zero_of_not_pos fun h =>
    ((F.arc ⟨0, h⟩).cast b.2).elim0⟩

/-- The coupons of a part keep their weights. -/
theorem toFun_paint (w : E → Weight S φ) (b : Q.Painting E) (c : Fin P.graph.coupons) :
    (w (b.1 (Q.graph.coupon (F.coupon c) 0))).toFun Q (F.coupon c) =
      (w ((F.paint b).1 (P.graph.coupon c 0))).toFun P c :=
  (congrArg (fun z => (w (b.1 z)).toFun Q (F.coupon c)) (F.isPart.2.1 c zero_mem_box)).trans
    ((w _).map_part F c)

variable (hu : range j ∪ range j' = univ)

include hu in
/-- A painting is determined by those of parts that cover the manifold. -/
theorem eq_of_paint {b b' : Q.Painting E} (h : F.paint b = F.paint b')
    (h' : F'.paint b = F'.paint b') : b = b' := by
  refine Subtype.ext (ContinuousMap.ext fun z => ?_)
  obtain ⟨m, rfl⟩ | ⟨m, rfl⟩ : z ∈ range j ∪ range j' := hu ▸ mem_univ z
  exacts [congrArg (fun a => a.1 m) h, congrArg (fun a => a.1 m) h']

include hu in
/-- Paintings of two parts that agree where these meet are put together. -/
theorem exists_paint (ha : Surjective (Sum.elim F.arc F'.arc)) (b : P.Painting E)
    (b' : P'.Painting E) (hb : ∀ m m', j m = j' m' → b.1 m = b'.1 m') :
    ∃ q : Q.Painting E, F.paint q = b ∧ F'.paint q = b' := by
  obtain ⟨q, hq, hq'⟩ := HQFT.Model.exists_continuousMap_sumElim F.isClosedEmbedding
    F'.isClosedEmbedding hu b.1 b'.1 hb
  refine ⟨⟨q, Nat.eq_zero_of_not_pos fun h => ?_⟩, Subtype.ext (ContinuousMap.ext hq),
    Subtype.ext (ContinuousMap.ext hq')⟩
  obtain ⟨r | r, -⟩ := ha ⟨0, h⟩
  exacts [(r.cast b.2).elim0, (r.cast b'.2).elim0]

end ColouredXGraph.Part

/-- The sum over the ways to paint a cobordism. -/
def ColouredCobordism.paintedMap (w : E → Weight S φ) {M N : ColouredSurface S φ}
    (W : ColouredCobordism M N) : (M.Painting E →₀ k) →ₗ[k] (N.Painting E →₀ k) :=
  transfer W.source.paint W.target.paint (Weight.painted w W.toColouredXGraph)

namespace ColouredCobordism

variable [DiscreteTopology E] {w : E → Weight S φ} {L M N L' M' L'' M'' : ColouredSurface S φ}

theorem paintedMap_eq_of_sameMorphism {P Q : ColouredCobordism M N} (h : P.SameMorphism Q) :
    P.paintedMap w = Q.paintedMap w := by
  induction h with
  | rel P Q h =>
    obtain ⟨f, h⟩ | ⟨Γ, J, _, s, t, rfl, h⟩ | ⟨κ, D, s, t, _, _, rfl, h⟩ := h
    · have ha : P.graph.arcs = Q.graph.arcs := by
        rw [← Fintype.card_fin P.graph.arcs, Fintype.card_congr f.arc, Fintype.card_fin]
      let F := f.toDiffeomorph
      let e : P.Painting E ≃ Q.Painting E :=
        { toFun b := ⟨b.1.comp ⟨F.symm, F.symm.continuous⟩, ha.symm.trans b.2⟩
          invFun b := ⟨b.1.comp ⟨F, F.continuous⟩, ha.trans b.2⟩
          left_inv b := Subtype.ext (ContinuousMap.ext fun z =>
            congrArg b.1 (F.symm_apply_apply z))
          right_inv b := Subtype.ext (ContinuousMap.ext fun z =>
            congrArg b.1 (F.apply_symm_apply z)) }
      refine transfer_congr e (fun b => Subtype.ext (ContinuousMap.ext fun m => ?_))
        (fun b => Subtype.ext (ContinuousMap.ext fun m => ?_)) fun b => ?_
      · exact congrArg b.1 (F.symm_apply_eq.2 (h.1.1 m))
      · exact congrArg b.1 (F.symm_apply_eq.2 (h.2.1 m))
      · refine (Fintype.prod_equiv f.coupon _ _ fun c => ?_).symm
        obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := (f.image_face (.inr c)).ge
          (mem_image_of_mem _ (show ((0, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 by simp))
        have hc : b.1 (F.symm (Q.graph.coupon (f.coupon c) 0)) = b.1 (P.graph.coupon c 0) :=
          (congrArg b.1 (F.symm_apply_eq.2 h.symm)).trans
            (b.coupon_eq c (p := (p.1, p.2, 0)) ⟨hp.1, hp.2, by simp⟩)
        refine ((w _).map_iso f c).symm.trans ?_
        exact congrArg (fun i => (w i).toFun Q.toColouredXGraph (f.coupon c)) hc.symm
    · have h₀ : IsEmpty (P.Painting E) := ⟨fun b => ((J.arc J.below.1).cast b.2).elim0⟩
      have h₁ : IsEmpty ((P.toColouredXGraph.stabilise J ‹_›).Painting E) :=
        ⟨fun b => (Fin.cast b.2 J.below.1).elim0⟩
      exact transfer_congr (.equivOfIsEmpty _ _) isEmptyElim isEmptyElim isEmptyElim
    · refine transfer_congr (.refl (P.Painting E))
        (fun b => Subtype.ext (ContinuousMap.ext fun m => ?_))
        (fun b => Subtype.ext (ContinuousMap.ext fun m => ?_)) fun b => ?_
      · exact congrArg b.1 (h.1.1 m)
      · exact congrArg b.1 (h.2.1 m)
      · exact Finset.prod_congr rfl fun c _ => (w _).map_conjugateOn _ κ D c
  | refl => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

/-- The map of a cylinder is the identity. -/
theorem paintedMap_cylinder [Finite E] {W : ColouredCobordism M M} (h : W.Cylinder) :
    W.paintedMap w = .id := by
  have hc : ∀ (b : C(W.space.W, E)) m t, b (h.toDiffeomorph (m, t)) = b (h.toDiffeomorph (m, 0)) :=
    fun b m t => isPreconnected_univ.constant (f := fun t => b (h.toDiffeomorph (m, t)))
      (b.continuous.comp (h.toDiffeomorph.continuous.comp (by fun_prop))).continuousOn
      trivial trivial
  have ht : W.target.paint = W.source.paint (E := E) := funext fun b =>
    Subtype.ext (ContinuousMap.ext fun m => (congrArg b.1 (h.target_eq m)).trans
      ((hc b.1 m 1).trans (congrArg b.1 (h.source_eq m)).symm))
  have hw : Weight.painted w W.toColouredXGraph = fun _ => 1 := funext fun b => by
    have : IsEmpty (Fin W.graph.coupons) := h.coupons_eq ▸ inferInstance
    exact Finset.prod_of_isEmpty _
  rw [paintedMap, ht, hw]
  refine transfer_self ⟨fun b b' hb => Subtype.ext (ContinuousMap.ext fun z => ?_), fun a => ?_⟩
  · obtain ⟨⟨m, t⟩, rfl⟩ : ∃ q, h.toDiffeomorph q = z := ⟨_, h.toDiffeomorph.apply_symm_apply z⟩
    rw [hc b.1, hc b'.1, ← h.source_eq]
    exact congrArg (fun a => a.1 m) hb
  · have hM : IsEmpty M.marks := isEmpty_coe_sort.2 a.2
    refine ⟨⟨a.1.comp ⟨fun z => (h.toDiffeomorph.symm z).1,
      continuous_fst.comp h.toDiffeomorph.symm.continuous⟩, ?_⟩,
      Subtype.ext (ContinuousMap.ext fun m => congrArg a.1 ?_)⟩
    · rw [← Fintype.card_fin W.graph.arcs, Fintype.card_eq_zero_iff]
      exact h.arc.symm.isEmpty
    · refine (congrArg (fun z => (h.toDiffeomorph.symm z).1) (h.source_eq m)).trans ?_
      exact congrArg Prod.fst (h.toDiffeomorph.symm_apply_apply (m, 0))

/-- The map of a composite is the composite of the maps. -/
theorem paintedMap_composite [Finite E] {P : ColouredCobordism L M} {R : ColouredCobordism M N}
    {Q : ColouredCobordism L N} (h : P.Composite R Q) :
    Q.paintedMap w = R.paintedMap w ∘ₗ P.paintedMap w := by
  have hs : ∀ m, h.j₀ (P.target.toFun m) = h.j₁ (R.source.toFun m) := fun m =>
    (h.glue (P.target.toDiffeomorph m)).trans (congrArg (fun m => h.j₁ (R.source.toFun m))
      (P.target.toDiffeomorph.symm_apply_apply m))
  refine transfer_comp (fun b => (h.part₀.paint b, h.part₁.paint b))
    (fun b b' e => h.part₀.eq_of_paint h.part₁ h.range_union (congrArg Prod.fst e)
      (congrArg Prod.snd e)) (fun b b' => ⟨?_, fun e => ?_⟩)
    (fun b => Subtype.ext (ContinuousMap.ext fun m => congrArg b.1 (h.source_eq.1 m)))
    (fun b => Subtype.ext (ContinuousMap.ext fun m => congrArg b.1 (h.target_eq.1 m))) fun b => ?_
  · rintro ⟨q, e⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 e
    exact Subtype.ext (ContinuousMap.ext fun m => congrArg q.1 (hs m))
  · obtain ⟨q, rfl, rfl⟩ := h.part₀.exists_paint h.part₁ h.range_union h.bijective_arc.surjective
      b b' fun a a' ha => by
        obtain ⟨m, hm⟩ : h.j₀ a ∈ range (h.j₀ ∘ P.bare.incl₁) :=
          h.range_inter ▸ ⟨⟨a, rfl⟩, ⟨a', ha.symm⟩⟩
        obtain ⟨m, rfl⟩ : ∃ m', P.target.toDiffeomorph m' = m :=
          ⟨_, P.target.toDiffeomorph.apply_symm_apply m⟩
        obtain rfl : P.target.toFun m = a := h.isClosedEmbedding₀.injective hm
        obtain rfl : R.source.toFun m = a' := h.isClosedEmbedding₁.injective ((hs m).symm.trans ha)
        exact congrArg (fun c => c.1 m) e
    exact ⟨q, rfl⟩
  · classical
    have : Fintype M.marks := M.finite_marks.fintype
    refine (h.bijective_coupon.prod_comp fun c =>
      (w (b.1 (Q.graph.coupon c 0))).toFun Q.toColouredXGraph c).symm.trans ?_
    simp [Weight.painted, h.part₀.toFun_paint, h.part₁.toFun_paint, (w _).map_gluing h]

/-- The map of a disjoint union is the tensor product of the maps. -/
theorem paintedMap_union [Finite E] {D₀ : L.DisjointUnion L' L''} {D₁ : M.DisjointUnion M' M''}
    {P : ColouredCobordism L M} {P' : ColouredCobordism L' M'} {Q : ColouredCobordism L'' M''}
    (h : DisjointUnion D₀ D₁ P P' Q) :
    (Finsupp.domLCongr (.ofBijective _ (D₁.bijective_paint (E := E))) ≪≫ₗ
        (finsuppTensorFinsupp' k _ _).symm).toLinearMap ∘ₗ Q.paintedMap w =
      TensorProduct.map (P.paintedMap w) (P'.paintedMap w) ∘ₗ
        (Finsupp.domLCongr (.ofBijective _ (D₀.bijective_paint (E := E))) ≪≫ₗ
          (finsuppTensorFinsupp' k _ _).symm).toLinearMap := by
  have hu : range h.i ∪ range h.j = univ := h.isCompl_range.sup_eq_top
  have hb : Bijective fun b : Q.Painting E => (h.part₀.paint b, h.part₁.paint b) :=
    ⟨fun b b' e => h.part₀.eq_of_paint h.part₁ hu (congrArg Prod.fst e) (congrArg Prod.snd e),
      fun ⟨b, b'⟩ => by
        obtain ⟨q, rfl, rfl⟩ := h.part₀.exists_paint h.part₁ hu h.bijective_arc.surjective b b'
          fun m m' e => (disjoint_left.1 h.isCompl_range.disjoint ⟨m, rfl⟩ ⟨m', e.symm⟩).elim
        exact ⟨q, rfl⟩⟩
  refine transfer_prod _ _ (.ofBijective _ hb) (fun q => Prod.ext ?_ ?_) (fun q => Prod.ext ?_ ?_)
    fun b => ?_
  · exact Subtype.ext (ContinuousMap.ext fun m => congrArg q.1 (h.source_i.1 m))
  · exact Subtype.ext (ContinuousMap.ext fun m => congrArg q.1 (h.source_j.1 m))
  · exact Subtype.ext (ContinuousMap.ext fun m => congrArg q.1 (h.target_i.1 m))
  · exact Subtype.ext (ContinuousMap.ext fun m => congrArg q.1 (h.target_j.1 m))
  · refine (h.bijective_coupon.prod_comp fun c =>
      (w (b.1 (Q.graph.coupon c 0))).toFun Q.toColouredXGraph c).symm.trans ?_
    simp [Weight.painted, h.part₀.toFun_paint, h.part₁.toFun_paint]

end ColouredCobordism

/-! ### The theory -/

namespace ColouredSurface

variable {L M N LM MN LMN : ColouredSurface S φ}

omit [RightRigidCategory C]

/-- The space of a disjoint union is the tensor product. -/
def DisjointUnion.paintedIso (D : M.DisjointUnion N L) :
    (L.Painting E →₀ k) ≃ₗ[k] (M.Painting E →₀ k) ⊗[k] (N.Painting E →₀ k) :=
  Finsupp.domLCongr (.ofBijective _ D.bijective_paint) ≪≫ₗ (finsuppTensorFinsupp' k _ _).symm

theorem DisjointUnion.paintedIso_single (D : M.DisjointUnion N L) (a : L.Painting E) (r : k) :
    D.paintedIso (Finsupp.single a r) =
      Finsupp.single (D.i.paint a) 1 ⊗ₜ Finsupp.single (D.j.paint a) r := by
  rw [paintedIso, LinearEquiv.trans_apply, Finsupp.domLCongr_single,
    finsuppTensorFinsupp'_symm_single_eq_single_one_tmul]
  rfl

/-- There is one way to paint the empty surface. -/
theorem nonempty_unique_painting (M : ColouredSurface S φ) [IsEmpty M.M] :
    Nonempty (Unique (M.Painting E)) :=
  ⟨⟨⟨⟨isEmptyElim, continuous_iff_continuousAt.2 isEmptyElim⟩, eq_empty_of_isEmpty _⟩⟩,
    fun _ => Subtype.ext (ContinuousMap.ext isEmptyElim)⟩

variable (k E) in
/-- The space of the empty surface is the field. -/
def paintedUnit (M : ColouredSurface S φ) (h : IsEmpty M.M) : (M.Painting E →₀ k) ≃ₗ[k] k :=
  letI := (nonempty_unique_painting (E := E) M).some
  Finsupp.uniqueLinearEquiv k k default

theorem paintedUnit_single (M : ColouredSurface S φ) (h : IsEmpty M.M) (a : M.Painting E) (r : k) :
    M.paintedUnit k E h (Finsupp.single a r) = r := by
  let := (nonempty_unique_painting (E := E) M).some
  rw [paintedUnit, Finsupp.uniqueLinearEquiv_apply, Subsingleton.elim a default,
    Finsupp.single_eq_same]

end ColouredSurface

variable {T : PointedEilenbergMacLaneOne G X x} [DiscreteTopology E]

/-- **The graph HQFT of a family of weights.**  The space of a surface without marked points has a
basis of the ways to paint its components, and that of a surface with marked points is zero.  A
cobordism whose graph has arcs gives zero, and any other one the sum over the ways to paint it,
where each coupon has the weight of its colour. -/
def ofWeights [Finite E] (w : E → Weight S T.fundamentalGroupEquiv) :
    FurtherTheory.GraphHQFT S T where
  space M := ModuleCat.of k (M.Painting E →₀ k)
  map W := W.paintedMap w
  map_same := ColouredCobordism.paintedMap_eq_of_sameMorphism
  map_cylinder := ColouredCobordism.paintedMap_cylinder
  map_composite := ColouredCobordism.paintedMap_composite
  unionIso D := D.paintedIso
  map_union := ColouredCobordism.paintedMap_union
  unionIso_symm D := by
    refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun a r => ?_)
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, D.paintedIso_single,
      D.symm.paintedIso_single, TensorProduct.comm_tmul]
    rw [← Finsupp.smul_single_one _ r, ← Finsupp.smul_single_one _ r, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    rfl
  unionIso_assoc D₁ D₂ E₁ E₂ _ _ _ h₁ h₂ h₃ := by
    refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun a r => ?_)
    have e₁ : D₁.i.paint (D₂.i.paint a) = E₂.i.paint a :=
      Subtype.ext (ContinuousMap.ext fun m => congrArg (fun f => a.1 (f.toFun m)) h₁)
    have e₂ : D₁.j.paint (D₂.i.paint a) = E₁.i.paint (E₂.j.paint a) :=
      Subtype.ext (ContinuousMap.ext fun m => congrArg (fun f => a.1 (f.toFun m)) h₂)
    have e₃ : D₂.j.paint a = E₁.j.paint (E₂.j.paint a) :=
      Subtype.ext (ContinuousMap.ext fun m => congrArg (fun f => a.1 (f.toFun m)) h₃)
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply,
      ColouredSurface.DisjointUnion.paintedIso_single, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.assoc_tmul, e₁, e₂, e₃]
  unitIso M hM := M.paintedUnit k E hM
  unionIso_unit {M N} D hN hM h := by
    refine LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun a r => ?_)
    have e : D.i.paint a = a :=
      Subtype.ext (ContinuousMap.ext fun m => congrArg (fun f => a.1 (f.toFun m)) h)
    simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply, D.paintedIso_single,
      TensorProduct.congr_tmul, LinearEquiv.refl_apply, N.paintedUnit_single,
      TensorProduct.rid_tmul, Finsupp.smul_single, smul_eq_mul, mul_one, e]

end FurtherTheory.GraphHQFT

end
