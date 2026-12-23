/-
Essential curves relative to marked points and the official essential circles.
-/
import Canon.Lemmas.FurtherTheory.Manifold3.BoundaryEmbedding
import Canon.Lemmas.Links2.Proofs.Surface.SimpleClosedCurve
import Canon.Lemmas.Surface.Annulus
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.CurveComplementComponents
import Canon.Lemmas.TopManifold.Corner
import Canon.Other.Proofs.Manifold.Surface.PseudoAnosov
import Canon.Skein.EssentialCircle

/-!
# Essential curves relative to marked points

`Canon.SimpleClosedCurve.IsEssentialRel` asks that a curve avoid the boundary and the marked points,
and that every disc and every annulus to the boundary which it bounds contain enough of these
points.  The official `Skein.IsEssentialCircle` asks instead that no component of the complement
have a disc or an annulus with too few of these points as its closure.  On a surface a disc bounded
by the curve is the closure of such a component, by invariance of domain, and the complement has at
most two components, since the curve has two sides.

## Main results

* `Published2.Links.EssentialCircle.isEssentialRel_iff`: on a connected surface the notions agree.
* `Published2.Links.EssentialCircle.isEssentialRel_iff_component`: on any surface the first notion
  is the official one in the component that contains the curve.
-/

open Set Topology TopManifold
open scoped Manifold ContDiff

namespace Published2.Links.EssentialCircle

/-! ### The two sides of a curve -/

section Sides

variable {F : Type*} [TopologicalSpace F] {C : Set F}

/-- Near each of its points a simple closed curve in the interior of a surface has two sides. -/
theorem exists_sides [T2Space F] (hC : Surface.IsSimpleClosedCurve C)
    (hp : ∀ p ∈ C, Surface.IsPlanarAt p) {p : F} (hpC : p ∈ C) :
    ∃ (U : Set F) (D : Bool → Set F), IsOpen U ∧ p ∈ U ∧ (∀ s, IsPreconnected (D s)) ∧
      (∀ s, D s ⊆ Cᶜ) ∧ (U \ C ⊆ D true ∪ D false) ∧ ∀ s, C ∩ U ⊆ closure (D s) := by
  set O : Set F := {x | Surface.IsPlanarAt x} with hOdef
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x ⟨e, he⟩ =>
    Filter.mem_of_superset (e.open_source.mem_nhds he) fun y hy => ⟨e, hy⟩
  have hX : ∀ x : O, ∃ e : OpenPartialHomeomorph O ℂ, x ∈ e.source := fun x => by
    obtain ⟨e, he⟩ := (Surface.isPlanarAt_subtype_iff hO).1 x.2
    exact ⟨e.trans Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph,
      by simpa using he⟩
  have hCO : Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' C : Set O) := by
    obtain ⟨γ, hγ, rfl⟩ := hC
    refine ⟨fun z => ⟨γ z, hp _ ⟨z, rfl⟩⟩, hγ.codRestrict O fun z => hp _ ⟨z, rfl⟩, ?_⟩
    ext x
    simp [Subtype.ext_iff]
  obtain ⟨U, D, hU, hpU, hD, hDC, hcov, hcl⟩ := hCO.exists_sides hX (p := ⟨p, hp p hpC⟩) hpC
  refine ⟨Subtype.val '' U, fun s => Subtype.val '' D s, hO.isOpenMap_subtype_val U hU,
    ⟨_, hpU, rfl⟩, fun s => (hD s).isConnected.isPreconnected.image _
      continuous_subtype_val.continuousOn, ?_, ?_, ?_⟩
  · rintro s _ ⟨x, hx, rfl⟩
    exact hDC s hx
  · rintro _ ⟨⟨x, hx, rfl⟩, hxC⟩
    exact (hcov ⟨hx, hxC⟩).imp (fun h => ⟨x, h, rfl⟩) fun h => ⟨x, h, rfl⟩
  · rintro s _ ⟨hxC, x, hx, rfl⟩
    exact image_closure_subset_closure_image continuous_subtype_val ⟨x, hcl s ⟨hxC, hx⟩, rfl⟩

/-- In a connected surface every component of the complement of a simple closed curve in the
interior has the whole curve in its closure. -/
theorem subset_closure_connectedComponentIn [T2Space F] [PreconnectedSpace F]
    [LocallyConnectedSpace F] (hC : Surface.IsSimpleClosedCurve C)
    (hp : ∀ p ∈ C, Surface.IsPlanarAt p) {x : F} (hx : x ∉ C) :
    C ⊆ closure (connectedComponentIn Cᶜ x) := by
  have hCc : IsClosed C := hC.isCompact.isClosed
  set W := connectedComponentIn Cᶜ x with hW
  have hWo : IsOpen W := hCc.isOpen_compl.connectedComponentIn
  have hWC : W ⊆ Cᶜ := connectedComponentIn_subset _ _
  have hxW : x ∈ W := mem_connectedComponentIn hx
  have hDW : ∀ {D : Set F}, IsPreconnected D → D ⊆ Cᶜ → (D ∩ W).Nonempty → D ⊆ W := by
    rintro D hD hDC ⟨z, hzD, hzW⟩
    rw [hW, connectedComponentIn_eq hzW]
    exact hD.subset_connectedComponentIn hzD hDC
  -- some point of the curve is in the closure
  have hne : (C ∩ closure W).Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    have hclosed : IsClosed W := by
      refine closure_subset_iff_isClosed.1 fun y hy => ?_
      have hy' : y ∈ Cᶜ := fun h => (eq_empty_iff_forall_notMem.1 hempty y) ⟨h, hy⟩
      obtain ⟨z, hzy, hzW⟩ := mem_closure_iff.1 hy _ hCc.isOpen_compl.connectedComponentIn
        (mem_connectedComponentIn hy')
      exact hDW isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
        ⟨z, hzy, hzW⟩ (mem_connectedComponentIn hy')
    obtain ⟨y, hy⟩ := hC.isConnected.nonempty
    exact hWC ((IsClopen.eq_univ ⟨hclosed, hWo⟩ ⟨x, hxW⟩).symm ▸ mem_univ y) hy
  -- the points of the curve in the closure form an open subset of the curve
  have hopen : ∀ p ∈ C ∩ closure W, ∃ U : Set F, IsOpen U ∧ p ∈ U ∧ C ∩ U ⊆ closure W := by
    rintro p ⟨hpC, hpW⟩
    obtain ⟨U, D, hU, hpU, hD, hDC, hcov, hcl⟩ := exists_sides hC hp hpC
    obtain ⟨z, hzU, hzW⟩ := mem_closure_iff.1 hpW U hU hpU
    obtain ⟨s, hzs⟩ : ∃ s, z ∈ D s :=
      (hcov ⟨hzU, hWC hzW⟩).elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
    exact ⟨U, hU, hpU, (hcl s).trans (closure_mono (hDW (hD s) (hDC s) ⟨z, hzs, hzW⟩))⟩
  choose U hU hpU hUsub using hopen
  refine fun y hy => by_contra fun hyW => ?_
  obtain ⟨z, hzC, hz1, hz2⟩ := hC.isConnected.isPreconnected
    (⋃ (p : F) (h : p ∈ C ∩ closure W), U p h) (closure W)ᶜ
    (isOpen_iUnion fun p => isOpen_iUnion fun h => hU p h) isClosed_closure.isOpen_compl
    (fun w hw => (em (w ∈ closure W)).imp (fun h => mem_iUnion₂.2 ⟨w, ⟨hw, h⟩, hpU w ⟨hw, h⟩⟩) id)
    (hne.mono fun w hw => ⟨hw.1, mem_iUnion₂.2 ⟨w, hw, hpU w hw⟩⟩) ⟨y, hy, hyW⟩
  obtain ⟨p, h, hzp⟩ := mem_iUnion₂.1 hz1
  exact hz2 (hUsub p h ⟨hzC, hzp⟩)

/-- In a connected surface, a simple closed curve in the interior whose complement is not connected
has a complement with exactly two components. -/
theorem card_connectedComponents_compl [T2Space F] [PreconnectedSpace F]
    [LocallyConnectedSpace F] (hC : Surface.IsSimpleClosedCurve C)
    (hp : ∀ p ∈ C, Surface.IsPlanarAt p) (hsep : ¬ IsPreconnected Cᶜ) :
    Nat.card (ConnectedComponents ↥(Cᶜ : Set F)) = 2 := by
  obtain ⟨p, hpC⟩ := hC.isConnected.nonempty
  obtain ⟨U, D, hU, hpU, hD, hDC, hcov, hcl⟩ := exists_sides hC hp hpC
  have hDne : ∀ s, (D s).Nonempty := fun s => closure_nonempty_iff.1 ⟨p, hcl s ⟨hpC, hpU⟩⟩
  choose d hd using hDne
  let a : Bool → ↥(Cᶜ : Set F) := fun s => ⟨d s, hDC s (hd s)⟩
  have hall : ∀ x : ↥(Cᶜ : Set F), ∃ s, (a s : ConnectedComponents ↥(Cᶜ : Set F)) = x := by
    intro x
    obtain ⟨z, hzU, hzW⟩ := mem_closure_iff.1
      (subset_closure_connectedComponentIn hC hp x.2 hpC) U hU hpU
    obtain ⟨s, hzs⟩ : ∃ s, z ∈ D s :=
      (hcov ⟨hzU, connectedComponentIn_subset _ _ hzW⟩).elim (fun h => ⟨true, h⟩)
        fun h => ⟨false, h⟩
    refine ⟨s, ConnectedComponents.coe_eq_coe'.2 ?_⟩
    have h1 : d s ∈ connectedComponentIn Cᶜ (x : F) := by
      rw [connectedComponentIn_eq hzW]
      exact (hD s).subset_connectedComponentIn hzs (hDC s) (hd s)
    rw [connectedComponentIn_eq_image x.2] at h1
    obtain ⟨y, hy, hyd⟩ := h1
    rwa [show a s = y from Subtype.ext hyd.symm]
  have hne : (a true : ConnectedComponents ↥(Cᶜ : Set F)) ≠ a false := fun h => by
    have hone : ∀ x : ↥(Cᶜ : Set F), (x : ConnectedComponents ↥(Cᶜ : Set F)) = a true := fun x => by
      obtain ⟨s, hs⟩ := hall x
      cases s
      · exact hs.symm.trans h.symm
      · exact hs.symm
    exact hsep (isPreconnected_iff_preconnectedSpace.2 (preconnectedSpace_iff_connectedComponent.2
      fun x => eq_univ_of_forall fun y =>
        ConnectedComponents.coe_eq_coe'.1 ((hone y).trans (hone x).symm)))
  refine Nat.card_eq_two_iff.2 ⟨_, _, hne, eq_univ_of_forall fun x => ?_⟩
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
  obtain ⟨s, hs⟩ := hall x
  cases s
  · exact Or.inr hs.symm
  · exact Or.inl hs.symm

end Sides

/-! ### Discs and annuli bounded by a curve -/

section Regions

variable {F : Type*} [TopologicalSpace F] [T2Space F] {K : Type*} [TopologicalSpace K]
  [CompactSpace K] {f : K → F} {A : Set K}

omit [T2Space F] [CompactSpace K] in
/-- Let a compact surface be embedded in a surface so that its boundary goes to the boundary, up
to a closed part `A`.  Then the points off `A` form an open set, and if they are connected, a
component of the complement of the image of `A`. -/
theorem isOpen_image_compl (hK : IsTopologicalManifold 2 K) (hF : IsTopologicalManifold 2 F)
    (hf : IsEmbedding f) (hA : IsClosed A)
    (hbd : ∀ k ∈ boundary 2 K, k ∉ A → f k ∈ boundary 2 F) : IsOpen (f '' Aᶜ) := by
  have h := FurtherTheory.isOpenEmbedding_of_mapsTo_boundary (n := 2)
    (hK.of_isOpen hA.isOpen_compl) hF (f := fun k : ↥(Aᶜ) => f k)
    (hf.continuous.comp continuous_subtype_val) (hf.injective.comp Subtype.val_injective)
    fun k hk => hbd k (by rwa [boundary_subtype_of_isOpen hA.isOpen_compl] at hk) k.2
  rw [image_eq_range]
  exact h.isOpen_range

/-- The component of the complement that the points off `A` form. -/
theorem connectedComponentIn_eq_image_compl (hf : IsEmbedding f) (ho : IsOpen (f '' Aᶜ))
    (hA : IsPreconnected Aᶜ) {k : K} (hk : k ∉ A) :
    connectedComponentIn (f '' A)ᶜ (f k) = f '' Aᶜ := by
  have hsub : f '' Aᶜ ⊆ (f '' A)ᶜ := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact ha (hf.injective hab ▸ hb)
  refine Subset.antisymm ?_ ((hA.image f hf.continuous.continuousOn).subset_connectedComponentIn
    ⟨k, hk, rfl⟩ hsub)
  have hK : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho hK.isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_subset_range f _)) (fun x hx => ?_)
    ⟨f k, mem_connectedComponentIn (hsub ⟨k, hk, rfl⟩), k, hk, rfl⟩
  by_cases h : x ∈ range f
  · obtain ⟨y, rfl⟩ := h
    exact Or.inl ⟨y, fun hy => connectedComponentIn_subset _ _ hx ⟨y, hy, rfl⟩, rfl⟩
  · exact Or.inr h

/-- If `A` is part of the boundary and goes to the interior, then its image separates. -/
theorem not_isPreconnected_compl_image (hf : IsEmbedding f) (ho : IsOpen (f '' Aᶜ))
    (hA : A ⊆ boundary 2 K) (hAne : A.Nonempty) (hAc : Aᶜ.Nonempty)
    (hint : Disjoint (f '' A) (boundary 2 F)) : ¬ IsPreconnected (f '' A)ᶜ := by
  intro h
  have hK : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hne : ((range f)ᶜ).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hemp
    let e : K ≃ₜ F := hf.toHomeomorphOfSurjective (range_eq_univ.1 hemp)
    obtain ⟨a, ha⟩ := hAne
    exact hint.le_bot ⟨mem_image_of_mem f ha, (image_boundary (n := 2) e) ▸
      mem_image_of_mem e (hA ha)⟩
  obtain ⟨x, -, hx, hx'⟩ := h (f '' Aᶜ) (range f)ᶜ ho hK.isOpen_compl (fun x hx => by
    by_cases hxf : x ∈ range f
    · obtain ⟨y, rfl⟩ := hxf
      exact Or.inl ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩
    · exact Or.inr hxf) (by
      obtain ⟨a, ha⟩ := hAc
      refine ⟨f a, ?_, a, ha, rfl⟩
      rintro ⟨b, hb, hab⟩
      exact ha (hf.injective hab ▸ hb))
    (hne.mono fun x (hx : x ∉ range f) => ⟨fun ⟨a, _, ha⟩ => hx ⟨a, ha⟩, hx⟩)
  exact hx' (image_subset_range f _ hx)

end Regions

/-! ### Components whose closure is a disc or an annulus -/

section Components

variable {F : Type*} [TopologicalSpace F] [T2Space F] [PreconnectedSpace F]
  [LocallyConnectedSpace F] {C : Set F} {K : Type*} [TopologicalSpace K] {f : K → F}

/-- A compact surface in a connected surface with a part `A` of its boundary on the curve `C` and
the rest of its boundary in the boundary: its points off `C` form one of the two components of the
complement of `C`. -/
theorem exists_component (hF : IsTopologicalManifold 2 F) (hC : Surface.IsSimpleClosedCurve C)
    (hp : ∀ p ∈ C, Surface.IsPlanarAt p) [CompactSpace K] (hK : IsTopologicalManifold 2 K)
    (hf : IsEmbedding f) {A : Set K} (hfA : f '' A = C) (hA : IsClosed A) (hAb : A ⊆ boundary 2 K)
    (hAc : IsConnected Aᶜ) (hbd : ∀ k ∈ boundary 2 K, k ∉ A → f k ∈ boundary 2 F) :
    Nat.card (ConnectedComponents ↥(Cᶜ : Set F)) = 2 ∧
      ∃ x ∉ C, closure (connectedComponentIn Cᶜ x) = range f := by
  have ho := isOpen_image_compl hK hF hf hA hbd
  obtain ⟨k, hk⟩ := hAc.nonempty
  have hW := connectedComponentIn_eq_image_compl hf ho hAc.isPreconnected hk
  have hkC : f k ∉ f '' A := by
    rintro ⟨b, hb, hab⟩
    exact hk (hf.injective hab ▸ hb)
  subst hfA
  refine ⟨card_connectedComponents_compl hC hp (not_isPreconnected_compl_image hf ho hAb
    (hC.isConnected.nonempty.of_image) hAc.nonempty (disjoint_left.2 fun p h ⟨Φ, h1, h2⟩ => ?_)),
    f k, hkC, ?_⟩
  · obtain ⟨ψ, hψ⟩ := hp p h
    exact notMem_boundary_of_mem_source ψ hψ ⟨Φ, h1, h2⟩
  · have hK' : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
    refine Subset.antisymm (closure_minimal (hW.trans_subset (image_subset_range _ _)) hK') ?_
    rintro _ ⟨a, rfl⟩
    by_cases ha : a ∈ A
    · exact subset_closure_connectedComponentIn hC hp hkC ⟨a, ha, rfl⟩
    · exact subset_closure (hW ▸ ⟨a, ha, rfl⟩)

/-- Let the closure of a component of the complement of a separating curve be parametrised by a
surface.  Then the curve is part of the boundary of this surface, and the rest of its boundary lies
in the boundary of the ambient surface. -/
theorem boundary_of_component (hC : Surface.IsSimpleClosedCurve C)
    (hp : ∀ p ∈ C, Surface.IsPlanarAt p) (hsep : ¬ IsPreconnected Cᶜ)
    (hK : IsTopologicalManifold 2 K) (hf : IsEmbedding f) {x : F}
    (hfx : range f = closure (connectedComponentIn Cᶜ x)) {k : K} :
    (f k ∈ C → k ∈ boundary 2 K) ∧
      (k ∈ boundary 2 K → f k ∉ C → ¬ Surface.IsPlanarAt (f k)) := by
  have hCc : IsClosed C := hC.isCompact.isClosed
  have hmeet : ∀ {y z : F}, z ∈ connectedComponentIn Cᶜ y →
      z ∈ closure (connectedComponentIn Cᶜ x) →
        connectedComponentIn Cᶜ y = connectedComponentIn Cᶜ x := fun {y z} hzy hzx => by
    obtain ⟨w, hwy, hwx⟩ := mem_closure_iff.1 hzx _ hCc.isOpen_compl.connectedComponentIn hzy
    exact (connectedComponentIn_eq hwy).trans (connectedComponentIn_eq hwx).symm
  have hpl : Surface.IsPlanarAt (⟨f k, mem_range_self k⟩ : range f) ↔ Surface.IsPlanarAt k :=
    Surface.isPlanarAt_homeomorph_iff hf.toHomeomorph
  constructor
  · intro hkC
    by_contra hkb
    obtain ⟨φ, hφ⟩ := (hK.2.2 k).resolve_right fun ⟨_, Φ, h, h0⟩ => hkb ⟨Φ, h, h0⟩
    have hnhds : range f ∈ 𝓝 (f k) := (hp _ hkC).mem_nhds_of_subtype _ (hpl.2 ⟨φ, hφ⟩)
    obtain ⟨y, hyC, hyx⟩ : ∃ y ∉ C, y ∉ connectedComponentIn Cᶜ x := by
      by_contra! h
      exact hsep ((Subset.antisymm (connectedComponentIn_subset _ _) h :
        connectedComponentIn Cᶜ x = Cᶜ) ▸ isPreconnected_connectedComponentIn)
    obtain ⟨z, hz, hzy⟩ := mem_closure_iff_nhds.1
      (subset_closure_connectedComponentIn hC hp hyC hkC) _ hnhds
    rw [hfx] at hz
    exact hyx (hmeet hzy hz ▸ mem_connectedComponentIn hyC)
  · intro hkb hkC hplan
    have hW : connectedComponentIn Cᶜ (f k) = connectedComponentIn Cᶜ x :=
      hmeet (mem_connectedComponentIn hkC) (hfx ▸ mem_range_self k)
    have hint : f k ∈ interior (range f) := mem_interior.2
      ⟨_, by rw [hfx]; exact subset_closure, hCc.isOpen_compl.connectedComponentIn,
        hW ▸ mem_connectedComponentIn hkC⟩
    obtain ⟨ψ, hψ⟩ := hpl.1 (hplan.of_mem_interior hint)
    exact notMem_boundary_of_mem_source ψ hψ hkb

end Components

/-! ### Essential circles -/

section Essential

/-- The closed disc less its boundary circle is connected. -/
private theorem isConnected_compl_circle :
    IsConnected ({z | ‖(z : ℂ)‖ = 1}ᶜ : Set (Metric.closedBall (0 : ℂ) 1)) := by
  refine ⟨⟨⟨0, by simp⟩, by simp⟩, ?_⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image]
  convert (convex_ball (0 : ℂ) 1).isPreconnected using 1
  ext z
  simp only [mem_image, mem_compl_iff, mem_ofPred_eq, Subtype.exists, exists_and_right,
    exists_eq_right, mem_closedBall_zero_iff, mem_ball_zero_iff]
  exact ⟨fun ⟨h, h'⟩ => lt_of_le_of_ne h h', fun h => ⟨h.le, h.ne⟩⟩

/-- The closed annulus less one boundary circle is connected. -/
private theorem isConnected_compl_end :
    IsConnected ({p | p.2 = 0}ᶜ : Set (Circle × unitInterval)) := by
  have h : ({p | p.2 = 0}ᶜ : Set (Circle × unitInterval)) = univ ×ˢ Ioi 0 := by
    ext p
    simp [unitInterval.pos_iff_ne_zero]
  rw [h]
  exact ⟨⟨(1, 1), trivial, zero_lt_one (α := unitInterval)⟩,
    isPreconnected_univ.prod isPreconnected_Ioi⟩

variable {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] {C V : Set F}

/-- On a connected surface the official essential circles are the simple closed curves, off the
boundary and the points of `V`, such that every closed disc that they bound contains two points of
`V` and every annulus between them and the boundary contains one. -/
theorem isEssentialCircle_iff [ConnectedSpace F] :
    Skein.IsEssentialCircle V C ↔ Surface.IsSimpleClosedCurve C ∧
      Disjoint C ((𝓡∂ 2).boundary F ∪ V) ∧
      (∀ f : Metric.closedBall (0 : ℂ) 1 → F, IsEmbedding f → f '' {z | ‖(z : ℂ)‖ = 1} = C →
        ¬ (range f ∩ V).Subsingleton) ∧
      ∀ f : Circle × unitInterval → F, IsEmbedding f → f '' {x | x.2 = 0} = C →
        f '' {x | x.2 = 1} ⊆ (𝓡∂ 2).boundary F → ¬ Disjoint (range f) V := by
  have hF : IsTopologicalManifold 2 F := .of_chartedSpace
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanHalfSpace 2) F
  unfold Skein.IsEssentialCircle
  have hC : Nonempty (C ≃ₜ Circle) ↔ Surface.IsSimpleClosedCurve C :=
    ⟨fun ⟨e⟩ => (Surface.isSimpleClosedCurve_iff_nonempty_homeomorph C).2 ⟨e.symm⟩,
      fun h => ((Surface.isSimpleClosedCurve_iff_nonempty_homeomorph C).1 h).map Homeomorph.symm⟩
  rw [hC]
  refine and_congr_right fun hC => and_congr_right fun hd => ?_
  have hp : ∀ p ∈ C, Surface.IsPlanarAt p := fun p hp =>
    Surface.isPlanarAt_of_isInteriorPoint (𝓡∂ 2) finrank_euclideanSpace_fin
      (by_contra fun h => hd.le_bot
        ⟨hp, Or.inl (((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint p).2 h)⟩)
  have hK : IsTopologicalManifold 2 (Circle × unitInterval) :=
    isTopologicalManifold_annulus.of_homeomorph (Homeomorph.prodComm _ _)
  constructor
  · intro h
    constructor
    · intro f hf hfC hs
      obtain ⟨h2, x, hx, hcl⟩ := exists_component hF hC hp
        isTopologicalManifold_complexClosedBall hf hfC
        (isClosed_eq (by fun_prop) continuous_const) boundary_complexClosedBall.ge
        isConnected_compl_circle
        fun k hk hk' => absurd (boundary_complexClosedBall.le hk) hk'
      exact h ⟨h2, x, hx, Or.inl ⟨⟨(Homeomorph.setCongr hcl).trans hf.toHomeomorph.symm⟩, hcl ▸ hs⟩⟩
    · intro f hf hfC hfb hs
      obtain ⟨h2, x, hx, hcl⟩ := exists_component hF hC hp hK hf hfC
        (isClosed_eq (by fun_prop) continuous_const)
        (fun k hk => boundary_circle_prod_unitInterval.ge (Or.inl hk)) isConnected_compl_end
        fun k hk hk' => boundary_eq_modelBoundary.ge
          (hfb ⟨k, (boundary_circle_prod_unitInterval.le hk).resolve_left hk', rfl⟩)
      exact h ⟨h2, x, hx, Or.inr ⟨⟨(Homeomorph.setCongr hcl).trans hf.toHomeomorph.symm⟩, hcl ▸ hs⟩⟩
  · rintro ⟨hdisc, hann⟩ ⟨h2, x, hx, h⟩
    have hsep : ¬ IsPreconnected Cᶜ := fun hc => by
      have := isPreconnected_iff_preconnectedSpace.1 hc
      have := Finite.card_le_one_iff_subsingleton.2
        (inferInstance : Subsingleton (ConnectedComponents ↥(Cᶜ : Set F)))
      omega
    have hCW : C ⊆ closure (connectedComponentIn Cᶜ x) :=
      subset_closure_connectedComponentIn hC hp hx
    rcases h with ⟨⟨e⟩, hs⟩ | ⟨⟨e⟩, hs⟩
    · -- the closure of the component is a disc
      let f : Metric.closedBall (0 : ℂ) 1 → F := fun z => e.symm z
      have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
      have hfx : range f = closure (connectedComponentIn Cᶜ x) :=
        (e.symm.surjective.range_comp _).trans Subtype.range_coe
      refine hdisc f hf ?_ (hfx ▸ hs)
      refine (Surface.Annulus.eq_of_subset (Surface.BoundsDisk.isSimpleClosedCurve ⟨f, hf, rfl⟩) hC
        fun p hpC => ?_).symm
      obtain ⟨k, rfl⟩ := hfx.ge (hCW hpC)
      exact ⟨k, boundary_complexClosedBall.le ((boundary_of_component hC hp hsep
        isTopologicalManifold_complexClosedBall hf hfx).1 hpC), rfl⟩
    · -- the closure of the component is an annulus
      have key : ∀ g : Circle × unitInterval → F, IsEmbedding g →
          range g = closure (connectedComponentIn Cᶜ x) → C ⊆ g '' {p | p.2 = 0} → False := by
        intro g hg hgx hCg
        have hCg : g '' {p | p.2 = 0} = C := by
          refine (Surface.Annulus.eq_of_subset ⟨fun z => g (z, 0),
            hg.comp (isEmbedding_prodMkLeft 0), ?_⟩ hC hCg).symm
          ext p
          simp [Prod.exists]
        refine hann g hg hCg ?_ (hgx ▸ hs)
        rintro _ ⟨k, hk, rfl⟩
        refine (Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin).ge
          ((boundary_of_component hC hp hsep hK hg hgx).2
            (boundary_circle_prod_unitInterval.ge (Or.inr hk)) fun hkC => ?_)
        obtain ⟨k', hk', hkk'⟩ := hCg.ge hkC
        rw [hg.injective hkk'] at hk'
        exact zero_ne_one (α := unitInterval) (hk'.symm.trans hk)
      let f : Circle × unitInterval → F := fun z => e.symm z
      have hf : IsEmbedding f := IsEmbedding.subtypeVal.comp e.symm.isEmbedding
      have hfx : range f = closure (connectedComponentIn Cᶜ x) :=
        (e.symm.surjective.range_comp _).trans Subtype.range_coe
      have hsub : C ⊆ f '' {p | p.2 = 0} ∪ f '' {p | p.2 = 1} := fun p hpC => by
        obtain ⟨k, rfl⟩ := hfx.ge (hCW hpC)
        exact (boundary_circle_prod_unitInterval.le ((boundary_of_component hC hp hsep hK hf
          hfx).1 hpC)).imp (fun h => ⟨k, h, rfl⟩) fun h => ⟨k, h, rfl⟩
      have hcl : ∀ t : unitInterval, IsClosed (f '' {p | p.2 = t}) := fun t =>
        (isClosed_eq continuous_snd continuous_const).isCompact.image hf.continuous |>.isClosed
      have hdis : Disjoint (f '' {p | p.2 = 0}) (f '' {p | p.2 = 1}) :=
        (disjoint_image_iff hf.injective).2 (disjoint_left.2 fun p (h : p.2 = 0) (h' : p.2 = 1) =>
          zero_ne_one (α := unitInterval) (h.symm.trans h'))
      rcases (isPreconnected_iff_subset_of_fully_disjoint_closed hC.isCompact.isClosed).1
        hC.isConnected.isPreconnected _ _ (hcl 0) (hcl 1) hsub hdis with h | h
      · exact key f hf hfx h
      · -- turn the annulus round
        let σ : Circle × unitInterval ≃ₜ Circle × unitInterval :=
          (Homeomorph.refl Circle).prodCongr unitInterval.symmHomeomorph
        refine key (f ∘ σ) (hf.comp σ.isEmbedding) ((σ.surjective.range_comp f).trans hfx)
          (h.trans ?_)
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨σ.symm k, by simp [σ, show k.2 = 1 from hk], congrArg f (σ.apply_symm_apply k)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H F]

/-- On a connected surface a curve is essential relative to the points `P`, in the sense of
`Canon.SimpleClosedCurve.IsEssentialRel`, exactly when its set of points is an official essential
circle for `P`.  The curve may be smooth for charts in any model `I` of dimension two; the official
notion is stated for charts in the half-plane, on which it does not depend. -/
theorem isEssentialRel_iff [ConnectedSpace F] (hE : Module.finrank ℝ E = 2)
    (c : Canon.SimpleClosedCurve I F) (P : Set F) :
    c.IsEssentialRel P ↔ Skein.IsEssentialCircle P c.range := by
  rw [isEssentialCircle_iff, and_iff_right (Surface.isSimpleClosedCurve_range c), union_comm,
    Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin,
    ← Surface.boundary_eq_setOf_not_isPlanarAt I hE]
  rfl

/-- On any surface a curve is essential relative to the points `P` exactly when its set of points is
an official essential circle in the component of the surface that contains it. -/
theorem isEssentialRel_iff_component (hE : Module.finrank ℝ E = 2)
    (c : Canon.SimpleClosedCurve I F) (P : Set F)
    {K : TopologicalSpace.Opens F} (hK : (K : Set F) = connectedComponent (c 0)) :
    c.IsEssentialRel P ↔
      Skein.IsEssentialCircle (F := K) (Subtype.val ⁻¹' P) (Subtype.val ⁻¹' c.range) := by
  have : ConnectedSpace K := isConnected_iff_connectedSpace.1 (hK ▸ isConnected_connectedComponent)
  rw [isEssentialCircle_iff]
  have hb : (𝓡∂ 2).boundary K = Subtype.val ⁻¹' I.boundary F := by
    rw [Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin,
      Surface.boundary_eq_setOf_not_isPlanarAt I hE]
    exact Set.ext fun x => not_congr (Surface.isPlanarAt_subtype_iff K.isOpen).symm
  have hcK : c.range ⊆ K := by
    rw [hK]
    exact (isPreconnected_range c.contMDiff_toFun.continuous).subset_connectedComponent ⟨0, rfl⟩
  have hcK' : Subtype.val '' (Subtype.val ⁻¹' c.range : Set K) = c.range :=
    image_preimage_eq_of_subset (by simpa using hcK)
  have hC : Surface.IsSimpleClosedCurve (Subtype.val ⁻¹' c.range : Set K) := by
    obtain ⟨γ, hγ, hr⟩ := Surface.isSimpleClosedCurve_range c
    have hγK : ∀ z, γ z ∈ K := fun z => hcK (hr ▸ mem_range_self z)
    refine ⟨fun z => ⟨γ z, hγK z⟩, hγ.codRestrict K hγK, ?_⟩
    rw [← hr]
    ext x
    simp [Subtype.ext_iff]
  -- discs and annuli that meet the curve lie in its component
  have key : ∀ {L : Type} [TopologicalSpace L] [PreconnectedSpace L] {A : Set L}, A.Nonempty →
      ∀ Q : Set F → (L → F) → Prop,
        (∀ f : L → F, IsEmbedding f → f '' A = c.range → Q (range f) f) ↔
          ∀ g : L → K, IsEmbedding g → g '' A = Subtype.val ⁻¹' c.range →
            Q (Subtype.val '' range g) (Subtype.val ∘ g) := by
    rintro L _ _ A ⟨a, ha⟩ Q
    constructor
    · intro h g hg hgA
      rw [← range_comp]
      exact h _ (IsEmbedding.subtypeVal.comp hg) (by rw [image_comp, hgA, hcK'])
    · intro h f hf hfA
      have hfK : ∀ x, f x ∈ K := fun x => by
        have h1 : f a ∈ (K : Set F) := hcK (hfA ▸ mem_image_of_mem f ha)
        rw [hK] at h1
        have h2 := (isPreconnected_range hf.continuous).subset_connectedComponent
          (mem_range_self a) (mem_range_self x)
        rw [← connectedComponent_eq h1, ← hK] at h2
        exact h2
      have := h (fun x => ⟨f x, hfK x⟩) (hf.codRestrict K hfK)
        (Subtype.val_injective.image_injective (by rw [← image_comp, hcK']; exact hfA))
      rwa [← range_comp] at this
  have := isPreconnected_iff_preconnectedSpace.1 (convex_closedBall (0 : ℂ) 1).isPreconnected
  refine and_congr ?_ (and_congr ?_ ?_) |>.trans (and_iff_right hC).symm
  · rw [union_comm, hb, ← preimage_union, ← disjoint_image_left, hcK']
  · refine (key (A := {z : Metric.closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1}) ⟨⟨1, by simp⟩, by simp⟩
      fun R _ => ¬ (R ∩ P).Subsingleton).trans ?_
    simp only [← image_inter_preimage, Subtype.val_injective.subsingleton_image_iff]
  · refine (key (A := {p : Circle × unitInterval | p.2 = 0}) ⟨(1, 0), rfl⟩
      fun R f => f '' {x | x.2 = 1} ⊆ I.boundary F → ¬ Disjoint R P).trans ?_
    simp only [hb, disjoint_image_left, image_comp, image_subset_iff]

end Essential

end Published2.Links.EssentialCircle
