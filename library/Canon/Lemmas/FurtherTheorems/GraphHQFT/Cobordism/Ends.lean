/-
The ends of coloured cobordisms.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedCoupon
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Cobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Surface.Posts

/-!
# The ends of coloured cobordisms

The chosen track of a marked point of a surface gives exactly one track in a cobordism from or to
this surface.  It leads to the end of an arc at the marked point, and its degree is that of the
point.
-/

open Set Topology CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open FurtherTheory.GraphHQFT hiding tensorObj
open scoped Manifold unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

namespace LabelledSurface.EndIso

variable {M : LabelledSurface S φ} {P : GGraph X x} {u : Colouring S φ P}
  {B : XManifold.{0} PUnit.{1} PUnit.unit 2} {i : B.M → P.space.W}
  {f : {m // i m ∉ P.graph.support} → X} {o : Bool} (E : M.EndIso u B i f o)

/-- The marked points are the only points of the surface on the graph. -/
theorem notMem_support (hi : Function.Injective i)
    (hb : range i ⊆ (𝓡∂ (2 + 1)).boundary P.space.W) (m : M.Off) :
    i (E.toDiffeomorph m.1) ∈ P.graph.supportᶜ := by
  intro h
  obtain ⟨r, hr⟩ := P.graph.exists_tip_eq h (hb ⟨_, rfl⟩)
  obtain ⟨a, ha⟩ := E.tip.surjective ⟨r, _, hr.symm⟩
  have h : P.graph.tip (E.tip a).1 = i (E.toDiffeomorph m.1) := by rw [ha, hr]
  exact m.2 a (E.toDiffeomorph.injective (hi ((E.tile_eq a _ ⟨by norm_num, by norm_num⟩).trans h)))

/-- The surface off the marked points, in the manifold off the graph. -/
def off (hc : Continuous i) (hi : Function.Injective i)
    (hb : range i ⊆ (𝓡∂ (2 + 1)).boundary P.space.W) : C(M.Off, ↥P.graph.supportᶜ) :=
  ⟨fun m => ⟨_, E.notMem_support hi hb m⟩,
    (hc.comp (E.toDiffeomorph.continuous.comp continuous_subtype_val)).subtype_mk _⟩

theorem copyPoint_eq (a : Fin M.marks) :
    (P.graph.copyPoint (.inl (E.tip a).1.1) (RibbonGraph.endPlace (E.tip a).1.2) : P.space.W) =
      i (E.toDiffeomorph (M.pushed a).1) :=
  (E.tile_eq a (1 / 2, 1) ⟨by norm_num, by norm_num⟩).symm

/-- A track that is given by the chosen track of a marked point leads to the end at this point. -/
theorem eq_tip {a : Fin M.marks} {r : Fin P.graph.arcs × Bool} {p : P.Point} {γ : P.TipTrack p r}
    (h : Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ) : r = (E.tip a).1 := by
  obtain ⟨δ, δ', -, -, H⟩ := h
  have h := (H 1).trans ((congrArg (fun m : M.Off => i (E.toDiffeomorph m.1)) δ.target).trans
    (E.copyPoint_eq a).symm)
  rw [δ'.target] at h
  have hb : ∀ e, ((1 / 2, level e, 1) : ℝ × ℝ × ℝ) ∈ FieldTheoryResults.SurgeryHQFT.box := fun e =>
    ⟨by norm_num, RibbonGraph.level_mem e, by norm_num⟩
  obtain ⟨r, e⟩ := r
  obtain ⟨⟨⟨r', e'⟩, hr⟩, hE⟩ : ∃ t, E.tip a = t := ⟨_, rfl⟩
  rw [hE] at h ⊢
  obtain rfl : r = r' := by
    by_contra hr
    exact (P.graph.arc_disjoint _ _ hr).ne_of_mem ⟨_, hb e, rfl⟩ ⟨_, hb e', rfl⟩ h
  have h : level e = level e' :=
    congrArg (fun p => p.2.1) (P.graph.injOn_thick (.inl r) (hb e) (hb e') h)
  refine Prod.ext rfl ?_
  cases e <;> cases e' <;> simp [level] at h ⊢

variable (hc : Continuous i) (hi : Function.Injective i)
  (hb : range i ⊆ (𝓡∂ (2 + 1)).boundary P.space.W) {a : Fin M.marks}

include hc hi hb in
/-- The chosen track of a marked point gives a track off the graph. -/
theorem exists_carries (hB : i '' B.basepoints ⊆ boundaryPoints P.space) (a : Fin M.marks) :
    ∃ (p : P.Point) (γ : P.TipTrack p (E.tip a).1),
      Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ := by
  obtain ⟨δ, hδ⟩ := Path.Homotopic.Quotient.mk_surjective (M.track a).2
  exact ⟨⟨E.off hc hi hb (M.track a).1.1,
      .inl (hB ⟨_, E.image_basepoints ▸ ⟨_, (M.track a).1.2, rfl⟩, rfl⟩)⟩,
    .mk ((δ.map (E.off hc hi hb).continuous).cast rfl (Subtype.ext (E.copyPoint_eq a))),
    δ, _, hδ, rfl, fun _ => rfl⟩

include hc hi hb in
/-- It gives only one. -/
theorem eq_of_carries {r r' : Fin P.graph.arcs × Bool} {p p' : P.Point} {γ : P.TipTrack p r}
    {γ' : P.TipTrack p' r'} (h : Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ)
    (h' : Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ') :
    (⟨p, r, γ⟩ : (p : P.Point) × (r : Fin P.graph.arcs × Bool) × P.TipTrack p r) =
      ⟨p', r', γ'⟩ := by
  obtain rfl : r = r' := (E.eq_tip h).trans (E.eq_tip h').symm
  obtain ⟨(δ : Path (M.track a).1.1 (M.pushed a)), ε, hδ, rfl, H⟩ := h
  obtain ⟨(δ' : Path (M.track a).1.1 (M.pushed a)), ε', hδ', rfl, H'⟩ := h'
  have H : ∀ s : I, ε s = E.off hc hi hb (δ s) := fun s => Subtype.ext (H s)
  have H' : ∀ s : I, ε' s = E.off hc hi hb (δ' s) := fun s => Subtype.ext (H' s)
  obtain rfl : p = p' := Subtype.ext (by
    rw [← ε.source, ← ε'.source, H, H', δ.source, δ'.source])
  have h := (Path.Homotopic.Quotient.eq.1 (hδ.trans hδ'.symm)).map (E.off hc hi hb)
  have key : ∀ {y z y' z' : ↥P.graph.supportᶜ} {α α' : Path y z} {β β' : Path y' z'}
      (_ : α.Homotopic α') (_ : ∀ s, β s = α s) (_ : ∀ s, β' s = α' s), β.Homotopic β' := by
    intro y z y' z' α α' β β' h hβ hβ'
    obtain rfl : y = y' := by simpa using (hβ 0).symm
    obtain rfl : z = z' := by simpa using (hβ 1).symm
    rwa [Path.ext (funext hβ), Path.ext (funext hβ')]
  rw [Path.Homotopic.Quotient.eq.2 (key h H H')]

include hc hi hb in
/-- The arc has the degree of the marked point. -/
theorem degree_eq (g : P.mapClass.Rep) (hg : ∀ m, g.1.1 ⟨i m.1, m.2⟩ = f m)
    {r : Fin P.graph.arcs × Bool} {p : P.Point} {γ : P.TipTrack p r}
    (h : Carries (i ∘ E.toDiffeomorph) (M.track a).2 γ) :
    GGraph.degree φ γ.track = TiledSurface.degree φ (M.track a).2 := by
  obtain rfl := E.eq_tip h
  exact TiledSurface.degree_track φ g (hc.comp E.toDiffeomorph.continuous)
    (E.notMem_support hi hb) (fun m => (hg ⟨_, E.notMem_support hi hb m⟩).trans (E.map_eq m _))
    (E.tile_eq a) h

include E in
/-- The marked points with one sign are the points in which arcs start, or end. -/
theorem card_sign (e : Bool) : Nat.card {a // M.sign a = e} =
    Nat.card {r : Fin P.graph.arcs × Bool // P.graph.tip r ∈ range i ∧ r.2 = (e == o)} := by
  refine Nat.card_congr ((Equiv.subtypeEquiv (q := fun r => r.1.2 = (e == o)) E.tip
    fun a => ?_).trans (Equiv.subtypeSubtypeEquivSubtypeInter (fun r => P.graph.tip r ∈ range i)
      fun r => r.2 = (e == o)))
  rw [E.tip_snd]
  cases M.sign a <;> cases e <;> cases o <;> simp

end LabelledSurface.EndIso

namespace GraphCobordism

variable {M N : LabelledSurface S φ} (W : GraphCobordism M N)

/-- The chosen track of a marked point of the incoming surface gives exactly one track. -/
theorem existsUnique_source_track (a : Fin M.marks) :
    ∃! t : (p : W.Point) × (r : Fin W.graph.arcs × Bool) × W.TipTrack p r,
      Carries (W.space.incl₀ ∘ W.source.toDiffeomorph) (M.track a).2 t.2.2 := by
  have hb := subset_union_left.trans W.space.range_union.subset
  obtain ⟨p, γ, h⟩ := W.source.exists_carries W.space.isClosedEmbedding₀.continuous
    W.space.isClosedEmbedding₀.injective hb subset_union_left a
  exact ⟨⟨p, _, γ⟩, h, fun t ht => W.source.eq_of_carries W.space.isClosedEmbedding₀.continuous
    W.space.isClosedEmbedding₀.injective hb ht h⟩

/-- The chosen track of a marked point of the outgoing surface gives exactly one track. -/
theorem existsUnique_target_track (a : Fin N.marks) :
    ∃! t : (p : W.Point) × (r : Fin W.graph.arcs × Bool) × W.TipTrack p r,
      Carries (W.space.incl₁ ∘ W.target.toDiffeomorph) (N.track a).2 t.2.2 := by
  have hb := subset_union_right.trans W.space.range_union.subset
  obtain ⟨p, γ, h⟩ := W.target.exists_carries W.space.isClosedEmbedding₁.continuous
    W.space.isClosedEmbedding₁.injective hb subset_union_right a
  exact ⟨⟨p, _, γ⟩, h, fun t ht => W.target.eq_of_carries W.space.isClosedEmbedding₁.continuous
    W.space.isClosedEmbedding₁.injective hb ht h⟩

variable {W}

/-- An arc that ends in a marked point of the incoming surface has its degree. -/
theorem degree_source {a : Fin M.marks} {r : Fin W.graph.arcs × Bool} {p : W.Point}
    {γ : W.TipTrack p r} (h : Carries (W.space.incl₀ ∘ W.source.toDiffeomorph) (M.track a).2 γ) :
    GGraph.degree φ γ.track = TiledSurface.degree φ (M.track a).2 := by
  obtain ⟨g, hg, -⟩ := W.nonempty_extension
  have hi := W.space.isClosedEmbedding₀
  exact W.source.degree_eq hi.continuous hi.injective
    (subset_union_left.trans W.space.range_union.subset) g hg h

/-- An arc that ends in a marked point of the outgoing surface has its degree. -/
theorem degree_target {a : Fin N.marks} {r : Fin W.graph.arcs × Bool} {p : W.Point}
    {γ : W.TipTrack p r} (h : Carries (W.space.incl₁ ∘ W.target.toDiffeomorph) (N.track a).2 γ) :
    GGraph.degree φ γ.track = TiledSurface.degree φ (N.track a).2 := by
  obtain ⟨g, -, hg⟩ := W.nonempty_extension
  have hi := W.space.isClosedEmbedding₁
  exact W.target.degree_eq hi.continuous hi.injective
    (subset_union_right.trans W.space.range_union.subset) g hg h

variable (W)

/-- The marked points of both surfaces are the free ends of the arcs. -/
def freeEnds : Fin M.marks ⊕ Fin N.marks → Fin W.graph.arcs × Bool :=
  Sum.elim (fun a => (W.source.tip a).1) fun a => (W.target.tip a).1

theorem injective_freeEnds : Function.Injective W.freeEnds := by
  refine (Subtype.val_injective.comp W.source.tip.injective).sumElim
    (Subtype.val_injective.comp W.target.tip.injective) fun a b h => ?_
  have h₁ := (W.target.tip b).2
  exact W.space.disjoint_range.ne_of_mem (W.source.tip a).2 h₁ (congrArg W.graph.tip h)

theorem range_freeEnds : range W.freeEnds = {r | ∀ c top, r ∉ W.graph.legs c top} := by
  refine Subset.antisymm ?_ fun r hr => ?_
  · rintro _ ⟨a | a, rfl⟩
    · exact RibbonGraph.tip_mem_boundary_iff.1
        (W.space.range_union.subset (.inl (W.source.tip a).2))
    · exact RibbonGraph.tip_mem_boundary_iff.1
        (W.space.range_union.subset (.inr (W.target.tip a).2))
  · rcases W.space.range_union.ge (RibbonGraph.tip_mem_boundary_iff.2 hr) with h | h
    · exact ⟨.inl (W.source.tip.symm ⟨r, h⟩), by simp [freeEnds]⟩
    · exact ⟨.inr (W.target.tip.symm ⟨r, h⟩), by simp [freeEnds]⟩

/-- The marked points of both surfaces are as many as the free ends of the arcs. -/
theorem card_freeEnds :
    Nat.card {r : Fin W.graph.arcs × Bool // ∀ c top, r ∉ W.graph.legs c top} =
      M.marks + N.marks := by
  refine (Nat.card_congr ((Equiv.ofInjective _ W.injective_freeEnds).trans
    (Equiv.setCongr W.range_freeEnds))).symm.trans ?_
  simp

/-- Without coupons every arc runs from a marked point to another one. -/
theorem card_sign_add (h : W.graph.coupons = 0) (e : Bool) :
    Nat.card {a // M.sign a = e} + Nat.card {b // N.sign b = !e} = W.graph.arcs := by
  have hf : Function.Surjective W.freeEnds := range_eq_univ.1 (W.range_freeEnds.trans
    (eq_univ_of_forall fun r c => (h ▸ c).elim0))
  have h₁ : Nat.card {t // (W.freeEnds t).2 = !e} = W.graph.arcs := by
    refine (Nat.card_congr ((Equiv.subtypeEquiv (q := fun r => r.2 = !e)
      (.ofBijective _ ⟨W.injective_freeEnds, hf⟩) fun _ => .rfl).trans ?_)).trans (Nat.card_fin _)
    exact
      { toFun := fun r => r.1.1
        invFun := fun r => ⟨(r, !e), rfl⟩
        left_inv := fun r => Subtype.ext (Prod.ext rfl r.2.symm)
        right_inv := fun _ => rfl }
  rw [← h₁, Nat.card_congr Equiv.subtypeSum, Nat.card_sum]
  congr 1 <;> refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ?_)
  · have h := W.source.tip_snd a
    simp only [freeEnds, Sum.elim_inl, h]
    cases M.sign a <;> cases e <;> simp
  · have h := W.target.tip_snd a
    simp only [freeEnds, Sum.elim_inr, h]
    cases N.sign a <;> cases e <;> simp

/-- The colours of the two ends of an arc are isomorphic, up to the action of an element. -/
theorem exists_nonempty_iso {a : Fin M.marks} {b : Fin N.marks}
    (h : (W.source.tip a).1.1 = (W.target.tip b).1.1) :
    ∃ g, Nonempty (M.colour a ≅ (S.action.F g).obj (N.colour b)) := by
  obtain ⟨⟨p, ⟨r, e⟩, γ⟩, hγ, -⟩ := W.existsUnique_source_track a
  obtain ⟨⟨q, ⟨r', e'⟩, γ'⟩, hγ', -⟩ := W.existsUnique_target_track b
  obtain rfl : r = r' := by
    have h₁ := congrArg Prod.fst (W.source.eq_tip hγ)
    have h₂ := congrArg Prod.fst (W.target.eq_tip hγ')
    exact h₁.trans (h.trans h₂.symm)
  have hβ : Path.Homotopic.Quotient.trans (γ.track.trans γ'.track.symm) γ'.track = γ.track := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  exact ⟨_, ⟨(W.source.colourIso γ hγ).symm ≪≫ W.colouring.iso _ γ'.track γ.track hβ _ rfl ≪≫
    (S.action.F _).mapIso (W.target.colourIso γ' hγ')⟩⟩

end GraphCobordism

end FurtherTheorems.GraphHQFT

end
