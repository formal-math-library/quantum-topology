/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColouredFilling
import Canon.Lemmas.FurtherTheory.GraphHQFT.ConsistsOf
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingOfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.Empty
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Unique.FillingWitness

/-!
# Composites and disjoint unions of coloured graphs exist

An upright coloured graph that fills a surface has a composite with every cobordism from this
surface, and two such graphs have a disjoint union.

## Main results

* `FurtherTheory.GraphHQFT.ColouredFilling.exists_glued`: the composites.
* `FurtherTheory.GraphHQFT.ColouredFilling.exists_joined`: the disjoint unions.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT FieldTheoryResults.HQFTUnique
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredMappedGraph

/-- Every stratum of a graph that is put together from two comes from exactly one of them. -/
theorem isCompl_range {P : Bool → MappedGraph X x} {Q : MappedGraph X x}
    {j : ∀ b, (P b).space.W → Q.space.W}
    (F : ∀ b, (P b).Embedding Q (j b))
    (hF : Function.Bijective fun e : Σ b, (P b).graph.Stratum => (F e.1).stratum e.2) :
    IsCompl (range (F true).arc) (range (F false).arc) ∧
      IsCompl (range (F true).coupon) (range (F false).coupon) := by
  have key : ∀ {α : Bool → Type} {β : Type} (f : ∀ b, α b → β) (g : ∀ b, α b → (P b).graph.Stratum)
      (l : β → Q.graph.Stratum), Function.Injective l → (∀ b a, (F b).stratum (g b a) = l (f b a)) →
      (∀ r b e, (F b).stratum e = l r → ∃ a, g b a = e) →
      IsCompl (range (f true)) (range (f false)) := by
    intro α β f g l hl hg hr
    refine ⟨disjoint_left.2 ?_, codisjoint_iff.2 (eq_univ_of_forall fun r => ?_)⟩
    · rintro _ ⟨a, rfl⟩ ⟨a', ha⟩
      have := hF.1 (a₁ := ⟨true, g _ a⟩) (a₂ := ⟨false, g _ a'⟩)
        ((hg _ a).trans ((congrArg l ha).symm.trans (hg _ a').symm))
      exact Bool.noConfusion (congrArg Sigma.fst this)
    · obtain ⟨⟨b, e⟩, he⟩ := hF.2 (l r)
      obtain ⟨a, rfl⟩ := hr r b e he
      have ha := hl ((hg b a).symm.trans he)
      cases b
      exacts [.inr ⟨a, ha⟩, .inl ⟨a, ha⟩]
  refine ⟨key (fun b => (F b).arc) (fun _ => Sum.inl) Sum.inl Sum.inl_injective (fun _ _ => rfl) ?_,
    key (fun b => (F b).coupon) (fun _ => Sum.inr) Sum.inr Sum.inr_injective (fun _ _ => rfl) ?_⟩
  · rintro r b (a | c) he
    exacts [⟨a, rfl⟩, (Sum.inr_ne_inl he).elim]
  · rintro r b (a | c) he
    exacts [(Sum.inl_ne_inr he).elim, ⟨c, rfl⟩]

section Pair

variable (P : Bool → ColouredMappedGraph S φ) (h : ∀ b, (P b).graph.IsUpright)
  {W : HQFT.Cobordism.{0} 2} (j : ∀ b, (P b).space.W → W.W)
  (hj : ∀ b, ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ (j b))
  (hp : ∀ b, (P b).space.orientation.IsPreserving W.orientation (j b))
  (he : ∀ b, IsClosedEmbedding (j b)) (hu : range (j true) ∪ range (j false) = univ)
  (hdisj : Pairwise fun b b' =>
    Disjoint (j b '' (𝓡∂ (2 + 1)).interior (P b).space.W) (range (j b')))
  (hm : ∀ (p : ↥(P true).graph.supportᶜ) (q : ↥(P false).graph.supportᶜ),
    j true p = j false q → (P true).map p = (P false).map q)
  (hb : boundaryPoints W ⊆ ⋃ b, j b '' boundaryPoints (P b).space)

include he hu hm in
/-- The maps of the two graphs form one on the complement of the images. -/
theorem exists_pairMap : ∃ g : C(↥(⋃ b, j b '' (P b).graph.support)ᶜ, X),
    ∀ b w h h', g ⟨j b w, h'⟩ = (P b).map ⟨w, h⟩ := by
  let Ω : Set W.W := (⋃ b, j b '' (P b).graph.support)ᶜ
  have hΩ : ∀ b w, j b w ∈ Ω → w ∈ (P b).graph.supportᶜ := fun b w hw h =>
    hw (mem_iUnion.2 ⟨b, w, h, rfl⟩)
  obtain ⟨g, h₁, h₂⟩ := exists_continuousMap_on_of_cover (he true) (he false) hu Ω
    ((P true).map.comp ⟨fun p => ⟨p.1, hΩ _ p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    ((P false).map.comp ⟨fun p => ⟨p.1, hΩ _ p.1 p.2⟩, continuous_subtype_val.subtype_mk _⟩)
    fun p q e => hm _ _ e
  refine ⟨g, fun b => ?_⟩
  cases b
  exacts [fun w _ h' => h₂ ⟨w, h'⟩, fun w _ h' => h₁ ⟨w, h'⟩]

include h hj hp he hu hdisj hm hb in
/-- Two upright coloured graphs form one in a manifold that is covered by theirs, if the images of
the manifolds meet only in the boundaries. -/
theorem exists_embedding : ∃ (Γ : RibbonGraph W) (_ : Γ.IsUpright) (p : Set W.W) (h₁ : _) (h₂ : _)
    (m : C(↥Γ.supportᶜ, X)) (h₃ : _)
    (u : Colouring S φ (MappedGraph.ofMap (x := x) Γ p h₁ h₂ m h₃).toGGraph)
    (F : (P true).Embedding { MappedGraph.ofMap Γ p h₁ h₂ m h₃ with colouring := u } (j true))
    (F' : (P false).Embedding { MappedGraph.ofMap Γ p h₁ h₂ m h₃ with colouring := u } (j false)),
      IsCompl (range F.arc) (range F'.arc) ∧ IsCompl (range F.coupon) (range F'.coupon) ∧
        ∃ p' ⊆ j true '' boundaryPoints (P true).space ∪ j false '' boundaryPoints (P false).space,
          p = j true '' (P true).points ∪ j false '' (P false).points ∪ p' := by
  obtain ⟨g, hg⟩ := exists_pairMap P j he hu hm
  have hb' : ∀ p ∈ boundaryPoints W, ∀ h, g ⟨p, h⟩ = x := fun p hp h => by
    obtain ⟨b, q, hq, rfl⟩ := mem_iUnion.1 (hb hp)
    have hq' := (P b).graph.boundaryPoint_notMem hq
    exact (hg b q hq' h).trans ((P b).map_basepoint ⟨q, hq'⟩ (.inl hq))
  have hi : ∀ b, Function.Injective (j b) := fun b => (he b).injective
  let Q := MappedGraph.union (fun b => (P b).toMappedGraph) h j hj hp hi hdisj g hg hb'
  have hF := MappedGraph.bijective_unionEmbedding (fun b => (P b).toMappedGraph) h j hj hp hi hdisj
    g hg hb'
  obtain ⟨p', hp', hp''⟩ := MappedGraph.exists_union_points_eq (fun b => (P b).toMappedGraph) h j hj
    hp hi hdisj g hg hb'
  obtain ⟨u, hu'⟩ := MappedGraph.exists_colouring Q P j _ hF
  obtain ⟨E, hE⟩ := hu' true
  obtain ⟨E', hE'⟩ := hu' false
  have hc := isCompl_range _ hF
  refine ⟨Q.graph, isUpright_unionGraph (fun b => (P b).graph) h j hj hp hi hdisj, Q.points,
    Q.point_mem, Q.existsUnique_point, Q.map, Q.map_basepoint, u, E, E', hE ▸ hE' ▸ hc.1,
    hE ▸ hE' ▸ hc.2, p', hp'.trans iSup_bool_eq.le, hp''.trans (congrArg (· ∪ p') iSup_bool_eq)⟩

end Pair

end ColouredMappedGraph

/-- A cobordism without graph is upright. -/
theorem isUpright_ofXCobordism (W : XCobordism.{0} X x 2) :
    (ColouredXGraph.ofXCobordism S φ W).graph.IsUpright :=
  ⟨fun r => r.elim0, fun c => c.elim0⟩

namespace ColouredXGraph

/-- A base point of the boundary of one of two glued cobordisms that does not lie on the boundary of
the whole lies in the glued surface. -/
theorem mem_of_notMem_boundary {V V' W : XCobordism.{0} X x 2}
    {f : V.xBase₁.XHomeomorph V'.xBase₀} (g : XCobordism.Gluing V V' W f) {w : W.W}
    (hw : w ∈ g.j₀ '' boundaryPoints V.toCobordism ∪ g.j₁ '' boundaryPoints V'.toCobordism)
    (hb : w ∉ (𝓡∂ (2 + 1)).boundary W.W) : w ∈ g.j₀ '' (V.incl₁ '' V.base₁.basepoints) := by
  rw [← W.range_union] at hb
  have h₀ : ∀ w ∈ g.j₀ '' boundaryPoints V.toCobordism, w ∉ range W.incl₀ ∪ range W.incl₁ →
      w ∈ g.j₀ '' (V.incl₁ '' V.base₁.basepoints) := by
    rintro _ ⟨_, ⟨m, hm, rfl⟩ | hm, rfl⟩ hb
    exacts [(hb (.inl ⟨_, (g.incl₀_comp m).symm⟩)).elim, ⟨_, hm, rfl⟩]
  rcases hw with hw | ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, rfl⟩
  · exact h₀ w hw hb
  · refine h₀ _ ((boundaryPoints_inter_subset g).2 ⟨⟨_, .inl ⟨m, hm, rfl⟩, rfl⟩, ?_⟩) hb
    obtain ⟨m, rfl⟩ := f.toDiffeomorph.surjective m
    exact ⟨_, g.glue m⟩
  · exact (hb (.inr ⟨_, (g.incl₁_comp m).symm⟩)).elim

end ColouredXGraph

namespace ColouredFilling

open ColouredXGraph

/-- **A graph that fills a surface has a composite** with every cobordism from this surface. -/
theorem exists_glued (W : XCobordism.{0} X x 2) (P : ColouredFilling S φ W.xBase₀) :
    ∃ Q : ColouredFilling S φ W.xBase₁, Nonempty (Glued W P Q) := by
  obtain ⟨p₀, hp₀⟩ := P.exists_extends
  obtain ⟨Z, ⟨g⟩⟩ := exists_gluing P.toXGraph.bare (W.map (ContinuousMap.const X PUnit.unit) rfl)
    P.seam
  let P₂ : Bool → ColouredMappedGraph S φ := fun b =>
    cond b (P.withMap p₀) (.ofXCobordism S φ W)
  have h : ∀ b, (P₂ b).graph.IsUpright := fun b => by
    cases b
    exacts [isUpright_ofXCobordism (S := S) (φ := φ) W, P.isFilling.2]
  let j : ∀ b, (P₂ b).space.W → Z.toCobordism.W := fun b => match b with
    | true => g.j₀
    | false => g.j₁
  have hg := disjoint_interior_of_gluing g
  have hdisj : Pairwise fun b b' =>
      Disjoint (j b '' (𝓡∂ (2 + 1)).interior (P₂ b).space.W) (range (j b')) := by
    rintro (_ | _) (_ | _) hb
    exacts [(hb rfl).elim, hg.2, hg.1, (hb rfl).elim]
  obtain ⟨Γ, hΓ, p, h₁, h₂, m, h₃, u, F, F', ha, hc, p', hp', hp⟩ :=
    ColouredMappedGraph.exists_embedding P₂ h j
    (fun b => by cases b; exacts [g.contMDiff₁, g.contMDiff₀])
    (fun b => by cases b; exacts [g.isPreserving₁, g.isPreserving₀])
    (fun b => by cases b; exacts [g.isClosedEmbedding₁, g.isClosedEmbedding₀])
    g.range_union hdisj (fun p q hpq => by
      obtain ⟨m, hm, hm'⟩ := exists_eq_of_gluing g hpq
      calc p₀.1.1 p = p₀.1.1 (GGraph.surfaceIncl₁ P.isFilling.2.support_subset
              (P.target.toDiffeomorph (P.target.toDiffeomorph.symm m))) :=
            congrArg p₀.1.1 (Subtype.ext (hm.symm.trans (congrArg P.space.incl₁
              (P.target.toDiffeomorph.apply_symm_apply m).symm)))
        _ = W.charMap (W.incl₀ (P.target.toDiffeomorph.symm m)) := hp₀ _
        _ = W.charMap q.1 := congrArg W.charMap hm')
    (fun p hp => (boundaryPoints_subset_of_gluing g hp).elim (fun h => mem_iUnion.2 ⟨true, h⟩)
      fun h => mem_iUnion.2 ⟨false, h⟩)
  let Q : ColouredMappedGraph S φ := { MappedGraph.ofMap Γ p h₁ h₂ m h₃ with colouring := u }
  have hQ : Q.IsFilling := ⟨@Function.isEmpty _ _ P.isFilling.1 g.base₀.toDiffeomorph.symm, hΓ⟩
  have hW := (isUpright_ofXCobordism (S := S) (φ := φ) W).support_subset
  let R : ColouredFilling S φ W.xBase₁ :=
    { toColouredXGraph := Q.toColouredXGraph
      isFilling := hQ
      target :=
        { toDiffeomorph := g.base₁.toDiffeomorph
          isPreserving := g.base₁.isPreserving
          image_basepoints := g.base₁.image_basepoints
          charClass_comp := congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext
            fun m => F'.map_eq ⟨_, GGraph.incl₁_mem hW m⟩
              ⟨_, GGraph.incl₁_mem hQ.2.support_subset _⟩ (g.incl₁_comp m).symm)) } }
  have ha' : Function.Surjective F.arc := fun r =>
    (ha.codisjoint.eq_top.ge (mem_univ r)).resolve_right fun ⟨i, _⟩ => i.elim0
  have hc' : Function.Surjective F.coupon := fun c =>
    (hc.codisjoint.eq_top.ge (mem_univ c)).resolve_right fun ⟨i, _⟩ => i.elim0
  refine ⟨R, ⟨{
    gluing := g
    target_eq := fun _ => rfl
    map₀ := p₀
    extends₀ := hp₀
    map := Q.rep
    map_eq := fun w h => F'.map_eq ⟨w, fun hw => (RibbonGraph.support_empty _).subset hw⟩ ⟨_, h⟩ rfl
    embedding := F
    bijective_arc := ⟨F.injective_arc, ha'⟩
    bijective_coupon := ⟨F.injective_coupon, hc'⟩
    points_eq := ⟨p', fun q hq => mem_of_notMem_boundary g (hp' hq) fun hb =>
      disjoint_left.1 (h₁ q (hp ▸ .inr hq)).2.1 mem_connectedComponent hb, hp.trans ?_⟩ }⟩⟩
  exact congrArg (· ∪ p') ((congrArg (_ ∪ ·) (image_empty g.j₁)).trans (union_empty _))

/-- **Two graphs that fill surfaces have a disjoint union.** -/
theorem exists_joined {N N' N'' : XManifold.{0} X x 2} (U : N.DisjointUnion N' N'')
    (P : ColouredFilling S φ N) (P' : ColouredFilling S φ N') :
    ∃ Q : ColouredFilling S φ N'', Nonempty (Joined U P P' Q) := by
  obtain ⟨p₀, hp₀⟩ := P.exists_extends
  obtain ⟨p₁, hp₁⟩ := P'.exists_extends
  let Z := sumCobordism P.toXGraph.bare P'.toXGraph.bare
  let D := sumCobordismUnion P.toXGraph.bare P'.toXGraph.bare
  let P₂ : Bool → ColouredMappedGraph S φ := fun b => cond b (P.withMap p₀) (P'.withMap p₁)
  let j : ∀ b, (P₂ b).space.W → Z.toCobordism.W := fun b => match b with
    | true => Sum.inl
    | false => Sum.inr
  obtain ⟨Γ, hΓ, p, h₁, h₂, m, h₃, u, F, F', ha, hc, p', hp', hp⟩ :=
    ColouredMappedGraph.exists_embedding P₂
    (fun b => by cases b; exacts [P'.isFilling.2, P.isFilling.2]) j
    (fun b => by
      cases b
      exacts [D.isLocalDiffeomorph_j.contMDiff, D.isLocalDiffeomorph_i.contMDiff])
    (fun b => by cases b; exacts [D.isPreserving_j, D.isPreserving_i])
    (fun b => by cases b; exacts [IsClosedEmbedding.inr, IsClosedEmbedding.inl])
    range_inl_union_range_inr (fun b b' h => by
      have hc := isCompl_range_inl_range_inr (α := P.space.W) (β := P'.space.W)
      cases b <;> cases b'
      exacts [absurd rfl h, hc.disjoint.symm.mono_left (image_subset_range _ _),
        hc.disjoint.mono_left (image_subset_range _ _), absurd rfl h])
    (fun p q h => (Sum.inl_ne_inr h).elim)
    (fun p hp => (boundaryPoints_subset_of_disjointUnion D hp).elim
      (fun h => mem_iUnion.2 ⟨true, h⟩) fun h => mem_iUnion.2 ⟨false, h⟩)
  let Q : ColouredMappedGraph S φ := { MappedGraph.ofMap Γ p h₁ h₂ m h₃ with colouring := u }
  have hQ : Q.IsFilling := ⟨@instIsEmptySum _ _ P.isFilling.1 P'.isFilling.1, hΓ⟩
  obtain rfl : p' = ∅ := eq_empty_of_forall_notMem fun q hq =>
    disjoint_left.1 (h₁ q (hp ▸ .inr hq)).2.1 mem_connectedComponent (by
      rw [← Z.range_union]
      rcases hp' hq with ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, rfl⟩ |
        ⟨_, ⟨m, hm, rfl⟩ | ⟨m, hm, rfl⟩, rfl⟩
      exacts [.inl ⟨.inl m, rfl⟩, .inr ⟨.inl m, rfl⟩, .inl ⟨.inr m, rfl⟩, .inr ⟨.inr m, rfl⟩])
  let c : C(X, PUnit.{1}) := ContinuousMap.const X PUnit.unit
  let U₀ : (N.map c rfl).DisjointUnion (N'.map c rfl) (N''.map c rfl) :=
    { U with charMap_i := fun _ => rfl, charMap_j := fun _ => rfl }
  obtain ⟨e, hi, hj⟩ := exists_xHomeomorph_of_unions U₀ D.base₁ P.seam.symm P'.seam.symm
  have he : ∀ n, Q.map ⟨Q.space.incl₁ (e.toDiffeomorph n), GGraph.incl₁_mem hQ.2.support_subset _⟩ =
      N''.charMap n := fun n => by
    rcases U.isCompl_range.sup_eq_top.ge (mem_univ n) with ⟨n, rfl⟩ | ⟨n, rfl⟩
    · exact (F.map_eq _ _ ((congrArg Q.space.incl₁ (hi n)).trans (D.incl₁_i _).symm)).trans
        ((hp₀ n).trans (U.charMap_i n).symm)
    · exact (F'.map_eq _ _ ((congrArg Q.space.incl₁ (hj n)).trans (D.incl₁_j _).symm)).trans
        ((hp₁ n).trans (U.charMap_j n).symm)
  let R : ColouredFilling S φ N'' :=
    { toColouredXGraph := Q.toColouredXGraph
      isFilling := hQ
      target :=
        { toDiffeomorph := e.toDiffeomorph
          isPreserving := e.isPreserving
          image_basepoints := e.image_basepoints
          charClass_comp := congrArg BasedMap.HomotopyClass.mk
            (Subtype.ext (ContinuousMap.ext he)) } }
  exact ⟨R, ⟨{
    union := D
    target_i := hi
    target_j := hj
    map₀ := p₀
    extends₀ := hp₀
    map₁ := p₁
    extends₁ := hp₁
    map := Q.rep
    embedding₀ := F
    embedding₁ := F'
    isCompl_arc := ha
    isCompl_coupon := hc
    points_eq := hp.trans (union_empty _) }⟩⟩

end ColouredFilling

end FurtherTheory.GraphHQFT
