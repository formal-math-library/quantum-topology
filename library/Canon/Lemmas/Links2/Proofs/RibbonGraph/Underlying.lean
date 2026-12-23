/-
The abstract ribbon graph of a graph given by curves and squares.
-/
import Canon.Bridge.Proofs.CGP.DrawingEmbedding
import Canon.Bridge.Proofs.CGP.Graph.Figure
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Bridge.Proofs.Skein.Ribbon.Upright
import Canon.Lemmas.RibbonGraph.EvalLaws.FigureCorrespondence
import Canon.Lemmas.RibbonGraph.EvalLaws.Relabel
import Canon.Published2.ColouredRibbonGraph.Underlying

/-!
# The abstract ribbon graph of an embedded one

A closed ribbon graph given by framed curves and squares has an abstract ribbon graph
`RibbonSkein.OtherBridge.graphOf` with a colouring `RibbonSkein.OtherBridge.colouringOf`, which
record the attachments and the colours of its strands and squares.  The official ribbon graphs that
are pictures of it are embeddings of this coloured abstract ribbon graph, in the sense of
`Published2.ColouredRibbonGraph.IsEmbeddingOf`, and of no other one up to isomorphism.

## Main results

* `Published2.Links.RibbonGraph.isEmbeddingOf_iff`: a picture of a graph is an embedding of the
  coloured abstract graphs that are isomorphic to the one of the graph.
* `Published2.Links.RibbonGraph.exists_isEmbeddingOf_colouringOf`: every official ribbon graph is an
  embedding of the coloured abstract graph of a graph given by curves and squares.
-/

universe v u

open Canon CategoryTheory MonoidalCategory Set RibbonSkein.OtherBridge
open scoped Manifold ContDiff

namespace Published2.Links.RibbonGraph

/-- A connected set that finitely many disjoint closed sets cover lies in one of them. -/
private theorem exists_subset_of_subset_iUnion {ι X : Type*} [Finite ι] [TopologicalSpace X]
    {K : Set X} (hK : IsPreconnected K) (hne : K.Nonempty) {F : ι → Set X}
    (hF : ∀ i, IsClosed (F i)) (hd : ∀ i j p, p ∈ F i → p ∈ F j → i = j) (h : K ⊆ ⋃ i, F i) :
    ∃ i, K ⊆ F i := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h hx)
  refine ⟨i, ?_⟩
  have hv : IsClosed (⋃ j : {j // j ≠ i}, F j) := isClosed_iUnion_of_finite fun j => hF j
  have hcover : K ⊆ F i ∪ ⋃ j : {j // j ≠ i}, F j := fun p hp => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (h hp)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  have hdisj : K ∩ (F i ∩ ⋃ j : {j // j ≠ i}, F j) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    rintro p ⟨-, hp1, hp2⟩
    obtain ⟨⟨j, hj⟩, hpj⟩ := mem_iUnion.1 hp2
    exact hj (hd _ _ _ hpj hp1)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ (hF i) hv hcover hdisj with h1 | h1
  · exact h1
  · obtain ⟨⟨j, hj⟩, hxj⟩ := mem_iUnion.1 (h1 hx)
    exact absurd (hd _ _ _ hxj hi) hj

section Drawings

open RibbonGraphB RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B A' B' : Boundary C} {D' : Diagram A' B'} {D : Diagram A B}
  {θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {U : Set (ℝ × ℝ × ℝ)}
  {e : Fin D'.graph.coupons ≃ Fin D.graph.coupons}

/-- A map that takes one diagram onto another takes every ribbon onto one ribbon. -/
private theorem exists_ribbonEquiv (h : IsMoved D' D θ U e) :
    ∃ f : Fin D'.graph.ribbons ≃ Fin D.graph.ribbons, ∀ r' s' r s, D'.IsParam r' s' →
      D.IsParam r s → D.strand r s = θ (D'.strand r' s') → r = f r' := by
  have hU : ∀ r', ∀ s' ∈ Icc (0 : ℝ) 1, D'.strand r' s' ∈ U := fun r' s' hs' =>
    h.support_subset (Or.inl (mem_iUnion.2 ⟨r', mem_image_of_mem _ hs'⟩))
  have hc : ∀ r', ContinuousOn (fun s' => θ (D'.strand r' s')) (Icc 0 1) := fun r' =>
    h.contDiffOn.continuousOn.comp (D'.strand_contDiff r').continuous.continuousOn (hU r')
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hf : ∀ r', ∃ r, (fun s' => θ (D'.strand r' s')) '' Icc 0 1 ⊆ D.strand r '' Icc 0 1 :=
    fun r' => exists_subset_of_subset_iUnion (isPreconnected_Icc.image _ (hc r'))
      ⟨_, mem_image_of_mem _ h0⟩
      (fun r => (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed)
      (fun r r₁ p hp hp' => D.eq_of_mem_image_strand hp hp') (by
        rintro _ ⟨s', hs', rfl⟩
        obtain ⟨r, s, hs, he, -⟩ := h.strand r' s' hs'
        exact mem_iUnion.2 ⟨r, s, hs, he⟩)
  have hinj : ∀ r₁ r₂ p, p ∈ (fun s' => θ (D'.strand r₁ s')) '' Icc 0 1 →
      p ∈ (fun s' => θ (D'.strand r₂ s')) '' Icc 0 1 → r₁ = r₂ := by
    rintro r₁ r₂ _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, he⟩
    exact D'.eq_of_mem_image_strand ⟨s₁, hs₁, rfl⟩
      ⟨s₂, hs₂, h.injOn (hU _ _ hs₂) (hU _ _ hs₁) he⟩
  have hg : ∀ r, ∃ r', D.strand r '' Icc 0 1 ⊆ (fun s' => θ (D'.strand r' s')) '' Icc 0 1 :=
    fun r => exists_subset_of_subset_iUnion
      (isPreconnected_Icc.image _ (D.strand_contDiff r).continuous.continuousOn)
      ⟨_, mem_image_of_mem _ h0⟩ (fun r' => (isCompact_Icc.image_of_continuousOn (hc r')).isClosed)
      hinj (by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨r', s', hs', he⟩ := h.strand_surj r s hs
        exact mem_iUnion.2 ⟨r', s', hs', he⟩)
  choose f hf using hf
  choose g hg using hg
  refine ⟨⟨f, g, fun r' => ?_, fun r => ?_⟩, fun r' s' r s hs' hs he => ?_⟩
  · have h1 := mem_image_of_mem (fun s' => θ (D'.strand r' s')) h0
    exact hinj _ _ _ (hg _ (hf _ h1)) h1
  · have h1 := mem_image_of_mem (D.strand r) h0
    exact D.eq_of_mem_image_strand (hf _ (hg _ h1)) h1
  · obtain ⟨s₀, hs₀, hs₀e⟩ := D.exists_param hs
    obtain ⟨s₁, hs₁, hs₁e⟩ := D'.exists_param hs'
    refine D.eq_of_mem_image_strand ⟨s₀, hs₀, hs₀e _ fun hr => (D.annular_periodic _ hr).1⟩ ?_
    rw [he, ← hs₁e _ fun hr => (D'.annular_periodic _ hr).1]
    exact hf r' ⟨s₁, hs₁, rfl⟩

/-- Diagrams without free ends of which a map takes one onto the other have isomorphic graphs. -/
private theorem nonempty_relabelling (h : IsMoved D' D θ U e) (hfree' : ∀ b, ¬ D'.graph.IsFree b)
    (hfree : ∀ b, ¬ D.graph.IsFree b)
    (hcol : ∀ r' s' r s, D'.IsParam r' s' → D.IsParam r s → D.strand r s = θ (D'.strand r' s') →
      D.colouring.ribbon r = D'.colouring.ribbon r')
    (hcoupon : ∀ c, Arrow.mk (D.colouring.coupon (e c)) = Arrow.mk (D'.colouring.coupon c)) :
    Nonempty (D'.Relabelling D.graph D.colouring) := by
  obtain ⟨f, hf⟩ := exists_ribbonEquiv h
  obtain ⟨R'⟩ := D'.exists_realisation
  obtain ⟨R⟩ := D.exists_realisation
  have hlegs : ∀ c top, D.graph.legs (e c) top = (D'.graph.legs c top).map fun b =>
      (f b.1, xor b.2 (xor (D'.graph.dir b.1) (D.graph.dir (f b.1)))) := fun c top => by
    have h1 := congrArg (List.map fun q : Fin D.graph.ribbons × Bool =>
      (q.1, ((q.2 == !top) == D.graph.dir q.1))) (h.map_legs_eq R' R id f hf c top)
    rw [List.map_map, List.map_map] at h1
    refine Eq.trans ?_ (h1.trans (List.map_congr_left fun b _ => ?_))
    · refine (List.map_id _).symm.trans (List.map_congr_left fun b _ => ?_)
      obtain ⟨r, x⟩ := b
      simp only [Function.comp, id, upward]
      cases x <;> cases D.graph.dir r <;> cases top <;> rfl
    · obtain ⟨r, x⟩ := b
      simp only [Function.comp, upward]
      cases x <;> cases D'.graph.dir r <;> cases D.graph.dir (f r) <;> cases top <;> rfl
  refine ⟨{
    ribbon := f
    coupon := e
    flip := fun r => xor (D'.graph.dir r) (D.graph.dir (f r))
    annular := fun r => ?_
    dir := fun r => by cases D'.graph.dir r <;> cases D.graph.dir (f r) <;> rfl
    legs := hlegs
    colour_ribbon := fun r => ?_
    colour_coupon := hcoupon }⟩
  · have hleg : ∀ {Γ : RibbonGraphB} (_ : ∀ b, ¬ Γ.IsFree b) {r : Fin Γ.ribbons},
        Γ.annular r = false → ∃ c top, (r, true) ∈ Γ.legs c top := fun hΓ r hr => by
      by_contra! h1
      exact hΓ (r, true) ⟨hr, h1⟩
    cases hr : D'.graph.annular r
    · obtain ⟨c, top, hb⟩ := hleg hfree' hr
      have hb' := List.mem_map_of_mem (f := fun b : Fin D'.graph.ribbons × Bool =>
        (f b.1, xor b.2 (xor (D'.graph.dir b.1) (D.graph.dir (f b.1))))) hb
      rw [← hlegs] at hb'
      exact Bool.eq_false_iff.2 fun ha => D.graph.annular_not_leg _ _ _ _ ha hb'
    · by_contra ha
      obtain ⟨c, top, hb⟩ := hleg hfree (Bool.eq_false_iff.2 ha)
      obtain ⟨c, rfl⟩ := e.surjective c
      rw [hlegs] at hb
      obtain ⟨⟨r', x⟩, hb', he⟩ := List.mem_map.1 hb
      obtain rfl : r' = r := f.injective (congrArg Prod.fst he)
      exact D'.graph.annular_not_leg _ _ _ _ hr hb'
  · obtain ⟨r', s, hs, he, -⟩ := h.strand r 0 ⟨le_rfl, zero_le_one⟩
    have h1 : D'.IsParam r 0 := Or.inr ⟨le_rfl, zero_le_one⟩
    obtain rfl := hf _ _ _ _ h1 (Or.inr hs) he
    exact hcol _ _ _ _ h1 (Or.inr hs) he

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- **Two drawings of one ribbon graph** in a manifold are drawings of isomorphic coloured abstract
ribbon graphs. -/
theorem nonempty_relabelling_of_graph_eq {P P' : RibbonGraphB.InManifold.Drawing V o}
    (h : P.graph = P'.graph) :
    Nonempty (P.diagram.Relabelling P'.diagram.graph P'.diagram.colouring) := by
  obtain ⟨θ, U, e, hθ, -, -, hcol, hcoupon⟩ := exists_isMoved_of_image_eq (D' := P.diagram)
    (D := P'.diagram) P'.isEmbeddingOn P'.support_subset_nhd P'.preservesAt_chart
    P.isEmbeddingOn P.support_subset_nhd P.preservesAt_chart
    (P.figure_graph.symm.trans ((congrArg _ h).trans P'.figure_graph))
  exact nonempty_relabelling hθ P.diagram.not_isFree_empty P'.diagram.not_isFree_empty hcol hcoupon

variable {Γ Γ' : RibbonGraphB}

/-- The coloured abstract ribbon graphs `γ` and `γ'` are **isomorphic**: their ribbons and coupons
correspond, with their colours and with the attached bases in their orders.  Some ribbons may be
read from the other end, with the opposite direction. -/
def AreIsomorphic (γ : Γ.Colouring V) (γ' : Γ'.Colouring V) : Prop :=
  ∃ (f : Fin Γ.ribbons ≃ Fin Γ'.ribbons) (g : Fin Γ.coupons ≃ Fin Γ'.coupons)
    (flip : Fin Γ.ribbons → Bool),
    (∀ r, Γ'.annular (f r) = Γ.annular r ∧ Γ'.dir (f r) = xor (Γ.dir r) (flip r) ∧
      γ'.ribbon (f r) = γ.ribbon r) ∧
    ∀ c, Arrow.mk (γ'.coupon (g c)) = Arrow.mk (γ.coupon c) ∧
      ∀ top, Γ'.legs (g c) top = (Γ.legs c top).map fun b => (f b.1, xor b.2 (flip b.1))

/-- A relabelling of a diagram is an isomorphism of its coloured abstract ribbon graph. -/
theorem areIsomorphic_iff (D : Diagram A B) (γ : Γ.Colouring C) :
    AreIsomorphic D.colouring γ ↔ Nonempty (D.Relabelling Γ γ) :=
  ⟨fun ⟨f, g, flip, h, h'⟩ => ⟨⟨f, g, flip, fun r => (h r).1, fun r => (h r).2.1,
      fun c => (h' c).2, fun r => (h r).2.2, fun c => (h' c).1⟩⟩,
    fun ⟨R⟩ => ⟨R.ribbon, R.coupon, R.flip, fun r => ⟨R.annular r, R.dir r, R.colour_ribbon r⟩,
      fun c => ⟨R.colour_coupon c, R.legs c⟩⟩⟩

end Drawings

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [Nonempty M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {T : RibbonGraphB.InManifold V o}
  {G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- A graph that lies in the image of a chart of space is upright in some chart. -/
theorem exists_isUprightIn_of_subset (φ : SpaceChart o) (h : G.1.image ⊆ φ.image) :
    ∃ ψ : SpaceChart o, IsUprightIn ψ G := by
  refine exists_upright_chart G φ.isOpen_image h (D₀ := Skein.ofCoords3 ∘ φ.inv)
    (Skein.ofCoords3.contMDiff.comp_contMDiffOn φ.contMDiffOn_inv)
    (fun x hx y hy e => ?_) fun x hx => ?_
  · rw [← φ.chart_inv hx, ← φ.chart_inv hy, RibbonGraphB.injective_ofCoords3 e]
  · obtain ⟨p, hp, rfl⟩ := hx
    have h0 : PreservesOrientationAt (Manifold.Orientation.toOther _) o.toOther φ.chart p :=
      (Manifold.Orientation.preservesAt_iff_other _ o φ.chart p).1 (φ.preservesAt p hp)
    have h1 := h0.of_comp_right ((preservesOrientationAt_id p).congr
        (Filter.eventually_of_mem (φ.isOpen_nhd.mem_nhds hp) fun _ => φ.inv_chart))
      (φ.mdifferentiableAt_inv ⟨p, hp, rfl⟩) (φ.mdifferentiableAt_chart hp)
    have h2 := (Manifold.Orientation.preserves_toOther_iff _ _ _).2
      RibbonGraphB.preserves_ofCoords3 (φ.inv (φ.chart p))
    rw [Manifold.Orientation.toOther_euclidean] at h2
    exact PreservesOrientationAt.comp h2 h1
      ((Skein.ofCoords3.contMDiff (n := ∞) _).mdifferentiableAt (by simp))
      (φ.mdifferentiableAt_inv ⟨p, hp, rfl⟩)

/-- A graph with a picture is upright in some chart. -/
theorem exists_isUprightIn_of_isPictureOf (h : IsPictureOf G T) :
    ∃ φ : SpaceChart o, IsUprightIn φ G := by
  rcases T.exists_drawing with ⟨h0, -⟩ | ⟨P, hP, -⟩
  · exact exists_upright_chart G (D₀ := fun _ => 0) isOpen_empty (by rw [← h.carrier_eq, h0])
      (fun _ hx => hx.elim) (injOn_empty _) fun _ hx => hx.elim
  · refine exists_isUprightIn_of_subset ⟨P.nhd, P.chart, P.2.1, P.2.2.2.1, P.2.2.2.2.1,
      P.2.2.2.2.2⟩ ?_
    rw [← h.carrier_eq, ← hP]
    exact image_mono P.2.2.1

/-- **Pictures are embeddings of the abstract graph.**  An official ribbon graph that is a picture
of a graph given by curves and squares is an embedding of the abstract ribbon graph of the latter,
with its colouring. -/
theorem isEmbeddingOf_colouringOf (h : IsPictureOf G T) :
    Published2.ColouredRibbonGraph.IsEmbeddingOf T (colouringOf G) := by
  obtain ⟨φ, hφ⟩ := exists_isUprightIn_of_isPictureOf h
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hφ h
  exact ⟨L.drawing hφ, hL, rfl⟩

/-- Every official ribbon graph is the picture of a graph given by curves and squares, so it is an
embedding of the coloured abstract ribbon graph of the latter. -/
theorem exists_isEmbeddingOf_colouringOf (T : RibbonGraphB.InManifold V o) :
    ∃ G : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M, IsPictureOf G T ∧
      Published2.ColouredRibbonGraph.IsEmbeddingOf T (colouringOf G) :=
  (exists_graph_isPictureOf T).imp fun _ h => ⟨h, isEmbeddingOf_colouringOf h⟩

open RibbonGraphB RibbonGraphB.Diagram in
/-- **The abstract graphs of a picture.**  An official ribbon graph that is a picture of a graph
given by curves and squares is an embedding of the coloured abstract ribbon graph of the latter, and
of every isomorphic one, and of no other. -/
theorem isEmbeddingOf_iff (h : IsPictureOf G T) {Γ : RibbonGraphB} (γ : Γ.Colouring V) :
    Published2.ColouredRibbonGraph.IsEmbeddingOf T γ ↔ AreIsomorphic (colouringOf G) γ := by
  obtain ⟨φ, hφ⟩ := exists_isUprightIn_of_isPictureOf h
  obtain ⟨L, rfl⟩ := exists_lift_graph_eq hφ h
  refine Iff.trans ⟨?_, ?_⟩ (areIsomorphic_iff (L.diagram hφ) γ).symm
  · rintro ⟨P, hP, hγ⟩
    obtain ⟨rfl, hγ⟩ := Sigma.mk.inj hγ
    obtain rfl := eq_of_heq hγ
    exact nonempty_relabelling_of_graph_eq (P := L.drawing hφ) hP.symm
  · rintro ⟨R⟩
    have hs : ((L.diagram hφ).relabel R).support = (L.diagram hφ).support := by
      rw [Diagram.support_eq_figure, Diagram.support_eq_figure, figure_relabel]
    refine ⟨⟨((L.diagram hφ).relabel R, φ.nhd, φ.chart), φ.isOpen_nhd,
      hs.trans_subset (L.support_subset_nhd hφ), φ.contMDiffOn, φ.injOn, φ.preservesAt⟩,
      RibbonGraphB.InManifold.ext_figure ?_, rfl⟩
    exact congrArg (Figure.image (𝓡 3) φ.chart) (figure_relabel R)

end Published2.Links.RibbonGraph
