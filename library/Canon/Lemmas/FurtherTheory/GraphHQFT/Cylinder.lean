/-
Cylinders over coloured G-surfaces.
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Cylinder
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tracks
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Cylinder
import Canon.Lemmas.HQFT.StateSum.Cylinder.Compare

/-!
# Cylinders over coloured `G`-surfaces

The graph in a cylinder consists of the segments over the marked points, and there are no base
points inside.  Detours and tracks are compared with their projections to the surface.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder`: a coloured cobordism is a cylinder but
  for isomorphisms of the colours.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Cylinder.weak`: cylinders are weak cylinders.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder.mem_support_iff`: the points of the graph.
* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder.source_tip`, `target_tip`: the ends of the
  arcs.
* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder.mapClass_eq_comap`: the class of maps.
* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder.projectsTrack_trans`,
  `projectsTrack_of_mapsTrack`: projections of tracks.
* `FurtherTheory.GraphHQFT.ColouredCobordism.WeakCylinder.isPreserving`: diffeomorphisms that keep
  the incoming surface preserve the orientation.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT
open RibbonGraphB (level)
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {M N : ColouredSurface S φ}

/-- The base points of the boundary are those of both ends. -/
theorem boundaryPoints_eq (P : ColouredCobordism M N) : boundaryPoints P.space =
    P.source.toFun '' M.basepoints ∪ P.target.toFun '' N.basepoints := by
  have h₀ := P.source.image_basepoints
  have h₁ := P.target.image_basepoints
  change endIncl P.space false '' (endSurface P.space false).basepoints ∪
    endIncl P.space true '' (endSurface P.space true).basepoints = _
  rw [← h₀, ← h₁, ← image_comp, ← image_comp]
  rfl

/-- The coloured `G`-cobordism `W` is a **weak cylinder** over the coloured `G`-surface `M`: it is a
cylinder, but the colours of tracks are only isomorphic to those of their projections. -/
structure WeakCylinder (W : ColouredCobordism M M) where
  /-- The product structure. -/
  toDiffeomorph : (M.M × I) ≃ₘ⟮(𝓡 2).prod (𝓡∂ 1), 𝓡∂ (2 + 1)⟯ W.space.W
  source_eq : ∀ m, W.source.toFun m = toDiffeomorph (m, 0)
  target_eq : ∀ m, W.target.toFun m = toDiffeomorph (m, 1)
  coupons_eq : W.graph.coupons = 0
  /-- The arc over a marked point. -/
  arc : M.marks ≃ Fin W.graph.arcs
  arc_eq : ∀ a (t : I), W.graph.rise (.inl (arc a)) (1 / 2, t) 0 =
    toDiffeomorph (a, if M.sign a then t else σ t)
  framing_eq : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡 2)
    (fun z => (toDiffeomorph.symm (W.graph.rise (.inl (arc a)) (1 / 2, t) z)).1) 0 1 =
      c • (M.direction a).someVector
  mapClass_eq : ∃ (g : M.mapClass.Rep) (h : W.mapClass.Rep), ∀ (m : ↥M.marksᶜ) t
    (w : ↥W.graph.supportᶜ), (w : W.space.W) = toDiffeomorph (m.1, t) → h.1.1 w = g.1.1 m
  /-- The isomorphism of the colour of a track and that of its projection. -/
  colourIso {p : M.Point} {q : W.Point} {r : Fin W.graph.arcs} {a : M.marks}
    (τ : W.Track q (.inl r)) (γ : M.Track p a) (h : ProjectsTrack toDiffeomorph τ γ)
    (hr : r = arc a) : W.colouring.colour τ ≅ M.colour γ
  colourIso_detour {p : M.Point} {q q' : W.Point} {r : Fin W.graph.arcs} {a : M.marks}
    (β' : W.Detour q q') (β : M.Loop p) (hβ : ProjectsDetour toDiffeomorph β' β)
    (τ : W.Track q' (.inl r)) (γ : M.Track p a) (h : ProjectsTrack toDiffeomorph τ γ)
    (τ' : W.Track q (.inl r)) (γ' : M.Track p a) (h' : ProjectsTrack toDiffeomorph τ' γ')
    (hτ : β'.trans τ = τ') (hγ : γ.comp β = γ') (hr : r = arc a) (b : G)
    (hb' : GGraph.elem φ β' = b) (hb : MarkedSurface.elem φ β = b) :
    colourIso τ' γ' h' hr ≪≫ M.iso β γ γ' hγ b hb =
      W.colouring.iso β' τ τ' hτ b hb' ≪≫ (S.action.F b).mapIso (colourIso τ γ h hr)
  source_colourIso {p : M.Point} {q : W.Point} {a : M.marks} (γ : M.Track p a)
    (τ : W.Track q (.inl (W.source.tip a).1)) (h : MarkedSurface.MapsTrack W.source.toFun γ τ)
    (h' hr) : colourIso τ γ h' hr = (W.source.colourIso γ τ h).symm
  target_colourIso {p : M.Point} {q : W.Point} {a : M.marks} (γ : M.Track p a)
    (τ : W.Track q (.inl (W.target.tip a).1)) (h : MarkedSurface.MapsTrack W.target.toFun γ τ)
    (h' hr) : colourIso τ γ h' hr = (W.target.colourIso γ τ h).symm

variable {W W' : ColouredCobordism M M}

/-- A cylinder is a weak cylinder. -/
def Cylinder.weak (K : W.Cylinder) : W.WeakCylinder where
  toDiffeomorph := K.toDiffeomorph
  source_eq := K.source_eq
  target_eq := K.target_eq
  coupons_eq := K.coupons_eq
  arc := K.arc
  arc_eq := K.arc_eq
  framing_eq := K.framing_eq
  mapClass_eq := K.mapClass_eq
  colourIso τ γ h hr := eqToIso (by
    subst hr
    exact K.colour_eq τ γ h)
  colourIso_detour β' β hβ τ γ h τ' γ' h' hτ hγ hr b hb' hb := by
    subst hr
    exact eqToIso_trans_of_heq _ _
      (K.iso_eq β' β hβ τ γ h τ' γ' h' hτ hγ b hb' hb).symm
  source_colourIso γ τ h h' hr := by
    obtain ⟨e, he⟩ := K.source_colourIso γ τ h
    rw [he]
    rfl
  target_colourIso γ τ h h' hr := by
    obtain ⟨e, he⟩ := K.target_colourIso γ τ h
    rw [he]
    rfl

namespace WeakCylinder

variable (K : W.WeakCylinder)

/-- The graph in a cylinder consists of the segments over the marked points. -/
theorem mem_support_iff {m : M.M} {t : I} :
    K.toDiffeomorph (m, t) ∈ W.graph.support ↔ m ∈ M.marks := by
  have : IsEmpty (Fin W.graph.coupons) := K.coupons_eq ▸ Fin.isEmpty
  simp only [RibbonGraph.support, iUnion_of_empty, empty_union, mem_iUnion]
  constructor
  · rintro ⟨r, ⟨s, t', z⟩, ⟨rfl : s = 1 / 2, ht, rfl : z = 0⟩, h⟩
    obtain ⟨a, rfl⟩ := K.arc.surjective r
    have h' := K.toDiffeomorph.injective (h.symm.trans (K.arc_eq a ⟨t', ht⟩))
    obtain rfl : m = a := congrArg Prod.fst h'
    exact a.2
  · intro hm
    refine ⟨K.arc ⟨m, hm⟩, (1 / 2, (if M.sign ⟨m, hm⟩ then t else σ t : I), 0),
      ⟨rfl, Subtype.mem _, rfl⟩, (K.arc_eq ⟨m, hm⟩ _).trans ?_⟩
    cases M.sign ⟨m, hm⟩ <;> simp

/-- The arc over a marked point of sign `+` runs towards the incoming surface. -/
theorem source_tip (a : M.marks) : W.source.tip a = (K.arc a, !M.sign a) := by
  refine W.graph.end_injective ((W.source.toFun_mark a).symm.trans ((K.source_eq a).trans ?_))
  refine Eq.trans ?_ (K.arc_eq a ⟨level (!M.sign a), RibbonGraph.level_mem _⟩).symm
  cases M.sign a <;> simp [level]

/-- The other end of the arc over a marked point is at the same marked point of the outgoing
surface. -/
theorem target_tip (a : M.marks) : W.target.tip a = (K.arc a, M.sign a) := by
  refine W.graph.end_injective ((W.target.toFun_mark a).symm.trans ((K.target_eq a).trans ?_))
  refine Eq.trans ?_ (K.arc_eq a ⟨level (M.sign a), RibbonGraph.level_mem _⟩).symm
  cases M.sign a <;> simp [level]

include K in
/-- All base points of a cylinder are on its boundary. -/
theorem points_eq : W.points = ∅ := by
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨⟨m, t⟩, rfl⟩ := K.toDiffeomorph.surjective p
  have hc : IsPreconnected (range fun s : I => K.toDiffeomorph (m, s)) :=
    isPreconnected_range (K.toDiffeomorph.continuous.comp (by fun_prop))
  have h := W.source.mem_boundary m
  rw [K.source_eq] at h
  exact disjoint_left.1 (W.point_mem _ hp).2.1
    (hc.subset_connectedComponent ⟨t, rfl⟩ ⟨0, rfl⟩) h

/-- The projection of a cylinder to the surface, off the graph. -/
def proj : C(↥W.graph.supportᶜ, ↥M.marksᶜ) :=
  ⟨fun w => ⟨(K.toDiffeomorph.symm w).1, fun h => w.2 <|
    K.toDiffeomorph.apply_symm_apply w ▸ K.mem_support_iff.2 h⟩,
    (continuous_fst.comp (K.toDiffeomorph.symm.continuous.comp
      continuous_subtype_val)).subtype_mk _⟩

/-- The base points of a cylinder project to those of the surface. -/
theorem proj_mem : MapsTo K.proj (Subtype.val ⁻¹' (boundaryPoints W.space ∪ W.points))
    (Subtype.val ⁻¹' M.basepoints) := fun w hw => by
  rw [mem_preimage, K.points_eq, union_empty, W.boundaryPoints_eq] at hw
  change (K.toDiffeomorph.symm w).1 ∈ M.basepoints
  rcases hw with ⟨m, hm, h⟩ | ⟨m, hm, h⟩
  · rwa [← h, K.source_eq, K.toDiffeomorph.symm_apply_apply]
  · rwa [← h, K.target_eq, K.toDiffeomorph.symm_apply_apply]

/-- The class of maps on a cylinder is that of the projection to the surface. -/
theorem mapClass_eq_comap : W.mapClass = M.mapClass.comap K.proj K.proj_mem := by
  obtain ⟨g, h, H⟩ := K.mapClass_eq
  refine h.2.symm.trans (Eq.trans ?_ (congrArg _ g.2))
  exact congrArg BasedMap.HomotopyClass.mk (Subtype.ext (ContinuousMap.ext fun w =>
    H (K.proj w) _ w (K.toDiffeomorph.apply_symm_apply w).symm))

/-- The element of a detour in a cylinder is that of its projection. -/
theorem elem_eq {p : M.Point} {q q' : W.Point} {β' : W.Detour q q'} {β : M.Loop p}
    (h : ProjectsDetour K.toDiffeomorph β' β) :
    GGraph.elem φ β' = MarkedSurface.elem φ β := by
  obtain ⟨δ', δ, rfl, rfl, hδ⟩ := h
  obtain ⟨⟨g, hg⟩, ⟨f, hf⟩, H⟩ := K.mapClass_eq
  unfold GGraph.elem MarkedSurface.elem
  rw [← hg, ← hf]
  refine congrArg (fun γ => φ (.op (FundamentalGroup.fromPath γ))) ?_
  exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
    H (δ t) (K.toDiffeomorph.symm (δ' t)).2 _ (by rw [← hδ]; simp)))

/-- A path between base points projects to a loop. -/
theorem proj_eq_of_path {p : M.Point} {q q' : W.Point} (h : K.proj q'.1 = p.1)
    (δ : Path q.1 q'.1) : K.proj q.1 = p.1 := by
  have e := MarkedSurface.point_eq_of_path (p := ⟨K.proj q.1, K.proj_mem q.2⟩)
    (p' := ⟨K.proj q'.1, K.proj_mem q'.2⟩) (.mk (δ.map K.proj.continuous))
  exact (congrArg Subtype.val e).trans h

/-- A track of an arc begins over the base point of its projection. -/
theorem proj_eq_of_projectsTrack {p : M.Point} {q : W.Point} {r : Fin W.graph.arcs} {a : M.marks}
    {τ : W.Track q (.inl r)} {γ : M.Track p a} (h : ProjectsTrack K.toDiffeomorph τ γ) :
    K.proj q.1 = p.1 := by
  obtain ⟨δ', δ, t, -, -, -, h, -⟩ := h
  have h₀ := h 0 t.2.1
  rw [δ'.source, δ.1.source] at h₀
  exact Subtype.ext h₀

/-- The projection of a detour, followed by a track of an arc, is the product of the projections. -/
theorem projectsTrack_trans {p : M.Point} {q q' : W.Point} {r : Fin W.graph.arcs} {a : M.marks}
    {β' : W.Detour q q'} {β : M.Loop p} (hβ : ProjectsDetour K.toDiffeomorph β' β)
    {τ : W.Track q' (.inl r)} {γ : M.Track p a} (h : ProjectsTrack K.toDiffeomorph τ γ) :
    ProjectsTrack K.toDiffeomorph (q := q) (β'.trans τ) (γ.comp β) := by
  obtain ⟨b', b, rfl, rfl, hb⟩ := hβ
  obtain ⟨δ', δ, t, ht, rfl, rfl, h₁, h₂⟩ := h
  have ht' : (t : ℝ) < 1 := ht
  let b₀ : Path (p.1 : M.M) p.1 := b.map continuous_subtype_val
  have hm : ((1 + t : ℝ) / 2) ∈ I := ⟨by linarith [t.2.1], by linarith⟩
  have he : (b'.trans δ') ⟨_, hm⟩ = δ' t := by
    rw [trans_apply_of_le b' δ' (by change (1 / 2 : ℝ) ≤ (1 + t) / 2; linarith [t.2.1])]
    exact congrArg δ' (Subtype.ext (by change 2 * ((1 + t : ℝ) / 2) - 1 = t; ring))
  refine ⟨b'.trans δ', δ.comp b, ⟨_, hm⟩,
    Subtype.coe_lt_coe.1 (by change (1 + t : ℝ) / 2 < 1; linarith), rfl, rfl, fun s hs => ?_,
    fun s hs => ?_⟩
  · have hs : (s : ℝ) ≤ (1 + t) / 2 := hs
    change (K.toDiffeomorph.symm ((b'.trans δ') s)).1 = (b₀.trans δ.1) s
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h₀
    · exact hb _
    · exact h₁ _ (Subtype.coe_le_coe.1 (by change 2 * (s : ℝ) - 1 ≤ t; linarith))
  · have hs : (1 + t : ℝ) / 2 ≤ s := hs
    have hs' : (1 / 2 : ℝ) ≤ s := by linarith [t.2.1]
    change _ ∧ (_ → K.toDiffeomorph ((b₀.trans δ.1) s, _) ∈ _)
    rw [he, trans_apply_of_le b' δ' hs', trans_apply_of_le b₀ δ.1 hs']
    refine (h₂ _ (Subtype.coe_le_coe.1 (by change (t : ℝ) ≤ 2 * s - 1; linarith))).imp_right
      fun h₃ h₄ => h₃ (Subtype.coe_lt_coe.1 ?_)
    have h₄ : (s : ℝ) < 1 := h₄
    change 2 * (s : ℝ) - 1 < 1
    linarith

/-- A track of a marked point is the projection of the track of the arc that it determines at any
level, in particular at both ends. -/
theorem projectsTrack_of_mapsTrack {i : M.M → W.space.W} {l : I}
    (hi : ∀ m, i m = K.toDiffeomorph (m, l)) {p : M.Point} {q : W.Point} {r : Fin W.graph.arcs}
    {a : M.marks} {γ : M.Track p a} {τ : W.Track q (.inl r)} (h : MarkedSurface.MapsTrack i γ τ) :
    ProjectsTrack K.toDiffeomorph τ γ := by
  obtain ⟨δ, δ', t, ht, hδ, hδ', h₁, h₂⟩ := h
  have h₃ : ∀ s ≤ t, K.toDiffeomorph.symm (δ' s) = (δ.1 s, l) := fun s hs => by
    rw [h₁ s hs, hi, K.toDiffeomorph.symm_apply_apply]
  refine ⟨δ', δ, t, ht, hδ', hδ, fun s hs => congrArg Prod.fst (h₃ s hs), fun s hs =>
    (h₂ s hs).imp_right fun h h' => ?_⟩
  rw [h₃ t le_rfl, ← hi]
  exact h h'

include K in
/-- A diffeomorphism of a cylinder that keeps the incoming surface preserves the orientation. -/
theorem isPreserving (f : W.space.W ≃ₘ⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W'.space.W)
    (h : ∀ m, f (W.source.toFun m) = W'.source.toFun m) :
    W.space.orientation.IsPreserving W'.space.orientation f := by
  refine (ManifoldOrientation.isPreserving_iff_preservesAt _ _).2 fun q => ?_
  obtain ⟨⟨m, t⟩, rfl⟩ := K.toDiffeomorph.surjective q
  have hc : IsPreconnected (range fun s : I => K.toDiffeomorph (m, s)) :=
    isPreconnected_range (K.toDiffeomorph.continuous.comp (by fun_prop))
  refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) hc (fun p _ => f.isLocalDiffeomorph p) (x₀ := K.toDiffeomorph (m, 0))
      ⟨0, rfl⟩ ?_ ⟨t, rfl⟩
  let r := W.source.toDiffeomorph
  let r' := W'.source.toDiffeomorph
  have hr : W.space.base₀.orientation.IsPreserving W'.space.base₀.orientation (r.symm.trans r') :=
    W'.source.isPreserving.comp (W.source.isPreserving.symm (by simp) _)
      (r'.mdifferentiable (by simp)) (r.symm.mdifferentiable (by simp))
  have h₁ := Cobordism.sign_mul_det_mfderiv_pos_incl₀ W.space W'.space f (r.symm.trans r') hr
    (fun n => ?_) (r m)
  · rw [← K.source_eq]
    exact (ManifoldOrientation.preservesAt_toOrientation_iff _ _ _).2 h₁
  · have h₂ := h (r.symm n)
    exact (congrArg (fun n => f (W.space.incl₀ n)) (r.apply_symm_apply n)).symm.trans h₂

end WeakCylinder

end FurtherTheory.GraphHQFT.ColouredCobordism
