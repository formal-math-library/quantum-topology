/-
First properties of fibred knots and of fibre surfaces.
-/
import Canon.Knot.Fibred
import Canon.Lemmas.Knot.Seifert

/-!
# First properties of fibred knots and fibre surfaces

Lemmas on `Knot.IsFibration`, `Knot.IsFibred` and `Knot.IsFibreSurface`: a fibration of a knot
complement is continuous and onto the circle; the closure of a fibre is the fibre together with
the knot; a fibre surface is the closure of a fibre, hence a Seifert surface; a knot is
fibred exactly when it has a fibre surface; and the ambient manifold of a fibred knot is
connected and, when Hausdorff, compact.
-/

open Set
open scoped Manifold ContDiff

namespace Knot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Link (𝓡 3) M 1} {p : ↥(K.carrierᶜ) → Circle} {F : Set M}

/-- A fibration of a knot complement is a continuous map. -/
theorem IsFibration.continuous (h : IsFibration K p) : Continuous p := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨e, he⟩ := h.1 (p x)
  exact e.continuousAt_proj (e.mem_source.mpr he)

/-- A fibration of a knot complement is onto the circle. -/
theorem IsFibration.surjective (h : IsFibration K p) : Function.Surjective p := by
  intro z
  by_contra hz
  have hg := h.2 z
  have hempty : p ⁻¹' {z} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hz ⟨x, hx⟩
  rw [hempty, image_empty, closure_empty] at hg
  exact not_isSeifertSurface_empty hg

/-- The closure in the ambient manifold of a fibre of a fibration of a knot complement is the
fibre together with the knot. -/
theorem IsFibration.closure_fibre (h : IsFibration K p) (z : Circle) :
    closure (Subtype.val '' (p ⁻¹' {z})) = Subtype.val '' (p ⁻¹' {z}) ∪ K.carrier := by
  refine Subset.antisymm (fun x hx => ?_) (union_subset subset_closure ?_)
  · by_cases hxK : x ∈ K.carrier
    · exact Or.inr hxK
    · have hcl : IsClosed (p ⁻¹' {z}) := isClosed_singleton.preimage h.continuous
      have hmem : (⟨x, hxK⟩ : ↥(K.carrierᶜ)) ∈ closure (p ⁻¹' {z}) :=
        closure_subtype.mpr hx
      rw [hcl.closure_eq] at hmem
      exact Or.inl ⟨⟨x, hxK⟩, hmem, rfl⟩
  · exact (h.2 z).carrier_subset

/-- A fibre of a fibration of a knot complement does not meet the knot. -/
theorem disjoint_image_fibre (p : ↥(K.carrierᶜ) → Circle) (z : Circle) :
    Disjoint (Subtype.val '' (p ⁻¹' {z})) K.carrier := by
  rw [disjoint_left]
  rintro _ ⟨x, -, rfl⟩ hx
  exact x.2 hx

/-- The closure of each fibre of a fibration of the complement of `K` is a fibre surface of
`K`. -/
theorem IsFibration.isFibreSurface (h : IsFibration K p) (z : Circle) :
    IsFibreSurface K (closure (Subtype.val '' (p ⁻¹' {z}))) := by
  refine ⟨(h.2 z).carrier_subset, p, h, z, ?_⟩
  rw [h.closure_fibre z, union_sdiff_right, (disjoint_image_fibre p z).sdiff_eq_left]

/-- A fibre surface of `K` is the closure of a fibre of a fibration of the complement of `K`. -/
theorem IsFibreSurface.exists_eq_closure (h : IsFibreSurface K F) :
    ∃ p : ↥(K.carrierᶜ) → Circle, IsFibration K p ∧
      ∃ z : Circle, F = closure (Subtype.val '' (p ⁻¹' {z})) := by
  obtain ⟨hKF, p, hp, z, hz⟩ := h
  refine ⟨p, hp, z, ?_⟩
  rw [hp.closure_fibre z, hz, sdiff_union_self, union_eq_left.mpr hKF]

/-- A fibre surface of a knot is a Seifert surface of that knot. -/
theorem IsFibreSurface.isSeifertSurface (h : IsFibreSurface K F) : IsSeifertSurface K F := by
  obtain ⟨p, hp, z, rfl⟩ := h.exists_eq_closure
  exact hp.2 z

/-- A knot with a fibre surface is fibred. -/
theorem IsFibreSurface.isFibred (h : IsFibreSurface K F) : IsFibred K := by
  obtain ⟨-, p, hp, -⟩ := h
  exact ⟨p, hp⟩

/-- A knot is fibred exactly when it has a fibre surface. -/
theorem isFibred_iff_exists_isFibreSurface : IsFibred K ↔ ∃ F : Set M, IsFibreSurface K F :=
  ⟨fun ⟨_, hp⟩ => ⟨_, hp.isFibreSurface 1⟩, fun ⟨_, hF⟩ => hF.isFibred⟩

/-- A fibre surface is compact. -/
theorem IsFibreSurface.isCompact (h : IsFibreSurface K F) : IsCompact F :=
  h.isSeifertSurface.isCompact

/-- The closures of the fibres of a fibration of a knot complement cover the ambient manifold. -/
theorem IsFibration.iUnion_closure_fibre (h : IsFibration K p) :
    ⋃ z : Circle, closure (Subtype.val '' (p ⁻¹' {z})) = univ := by
  refine eq_univ_of_forall fun x => mem_iUnion.mpr ?_
  by_cases hx : x ∈ K.carrier
  · exact ⟨1, (h.2 1).carrier_subset hx⟩
  · exact ⟨p ⟨x, hx⟩, subset_closure ⟨⟨x, hx⟩, rfl, rfl⟩⟩

/-- **The ambient manifold of a fibred knot is connected**: it is the union of the closures of
the fibres, which are connected and all contain the knot. -/
theorem IsFibred.connectedSpace (h : IsFibred K) : ConnectedSpace M := by
  obtain ⟨p, hp⟩ := h
  have hpre : IsPreconnected (⋃ z : Circle, closure (Subtype.val '' (p ⁻¹' {z}))) :=
    isPreconnected_iUnion
      ⟨K 0 0, mem_iInter.mpr fun z =>
        (hp.2 z).carrier_subset (mem_iUnion.mpr ⟨0, mem_range_self 0⟩)⟩
      fun z => (hp.2 z).isConnected.isPreconnected
  rw [hp.iUnion_closure_fibre] at hpre
  exact { isPreconnected_univ := hpre, toNonempty := ⟨K 0 0⟩ }

/-- A knot in a manifold that is not connected is not fibred. -/
theorem not_isFibred_of_not_connectedSpace (hM : ¬ ConnectedSpace M) : ¬ IsFibred K :=
  fun h => hM h.connectedSpace

/-- Over a neighbourhood of each point of the circle, the closures of the fibres of a fibration
of a knot complement lie in one compact set: a compact neighbourhood of the closure of the fibre
over that point, whose frontier the nearby fibres do not meet; a fibre closure is connected and
contains the knot, so it stays inside. -/
theorem IsFibration.exists_isCompact_nhds [T2Space M] (h : IsFibration K p) (z₀ : Circle) :
    ∃ V ∈ nhds z₀, ∃ C : Set M, IsCompact C ∧
      ∀ z ∈ V, closure (Subtype.val '' (p ⁻¹' {z})) ⊆ C := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨C, hC, hFC⟩ := exists_compact_superset (h.2 z₀).isCompact
  have hKW : K.carrier ⊆ interior C := (h.2 z₀).carrier_subset.trans hFC
  have hBc : IsCompact (Subtype.val ⁻¹' (C \ interior C) : Set ↥(K.carrierᶜ)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe]
    have h1 : K.carrierᶜ ∩ (C \ interior C) = C \ interior C :=
      inter_eq_right.2 fun x hx hxK => hx.2 (hKW hxK)
    rw [h1]
    exact hC.diff isOpen_interior
  have hpB : IsCompact (p '' (Subtype.val ⁻¹' (C \ interior C))) := hBc.image h.continuous
  have hz₀ : z₀ ∉ p '' (Subtype.val ⁻¹' (C \ interior C)) := by
    rintro ⟨x, hx, hxz⟩
    exact hx.2 (hFC (subset_closure ⟨x, hxz, rfl⟩))
  refine ⟨(p '' (Subtype.val ⁻¹' (C \ interior C)))ᶜ, hpB.isClosed.isOpen_compl.mem_nhds hz₀, C,
    hC, fun z hz => ?_⟩
  have hsub : closure (Subtype.val '' (p ⁻¹' {z})) ⊆ interior C ∪ Cᶜ := by
    rw [h.closure_fibre z]
    rintro x (⟨y, hy, rfl⟩ | hx)
    · by_cases hyC : (y : M) ∈ C
      · refine Or.inl ?_
        by_contra hyW
        exact hz ⟨y, ⟨hyC, hyW⟩, hy⟩
      · exact Or.inr hyC
    · exact Or.inl (hKW hx)
  have hK0 : K 0 0 ∈ K.carrier := mem_iUnion.mpr ⟨0, mem_range_self 0⟩
  have hne : (closure (Subtype.val '' (p ⁻¹' {z})) ∩ interior C).Nonempty :=
    ⟨K 0 0, (h.2 z).carrier_subset hK0, hKW hK0⟩
  have hdisj : Disjoint (interior C) Cᶜ := disjoint_compl_right.mono_left interior_subset
  exact ((h.2 z).isConnected.isPreconnected.subset_left_of_subset_union isOpen_interior
    hC.isClosed.isOpen_compl hdisj hsub hne).trans interior_subset

/-- **The ambient manifold of a fibred knot is compact** (when it is Hausdorff): the closures of
the fibres are compact, they cover the manifold, and those over a small arc of the circle lie in
one compact set. -/
theorem IsFibration.compactSpace [T2Space M] (h : IsFibration K p) : CompactSpace M := by
  choose V hV C hC hVC using h.exists_isCompact_nhds
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover V hV
  have hcov : (univ : Set M) ⊆ ⋃ z ∈ t, C z := by
    intro x _
    have hx : x ∈ ⋃ z : Circle, closure (Subtype.val '' (p ⁻¹' {z})) := by
      rw [h.iUnion_closure_fibre]
      exact mem_univ x
    obtain ⟨z, hz⟩ := mem_iUnion.1 hx
    have hz' : z ∈ ⋃ w ∈ t, V w := by
      rw [ht]
      exact mem_univ z
    obtain ⟨w, hw, hzw⟩ := mem_iUnion₂.1 hz'
    exact mem_iUnion₂.2 ⟨w, hw, hVC w z hzw hz⟩
  exact isCompact_univ_iff.1
    ((t.isCompact_biUnion fun z _ => hC z).of_isClosed_subset isClosed_univ hcov)

/-- A fibred knot lies in a compact manifold. -/
theorem IsFibred.compactSpace [T2Space M] (h : IsFibred K) : CompactSpace M := by
  obtain ⟨p, hp⟩ := h
  exact hp.compactSpace

/-- No knot of a Hausdorff manifold that is not compact, such as `ℝ³`, is fibred: the fibres of
a fibred knot have compact closures, which fill the manifold. -/
theorem not_isFibred_of_noncompactSpace [T2Space M] [NoncompactSpace M] : ¬ IsFibred K :=
  fun h => by
    have := h.compactSpace
    exact not_compactSpace_iff.2 ‹NoncompactSpace M› this

/-- A constant map from a knot complement to the circle is not a fibration. -/
theorem not_isFibration_const (z₀ : Circle) : ¬ IsFibration K (fun _ : ↥(K.carrierᶜ) => z₀) := by
  intro h
  obtain ⟨x₁, h1⟩ := h.surjective 1
  obtain ⟨x₂, h2⟩ := h.surjective (Circle.exp Real.pi)
  have h3 : ((1 : Circle) : ℂ) = (Circle.exp Real.pi : ℂ) := by rw [← h1, ← h2]
  rw [Circle.coe_one, Circle.coe_exp, Complex.exp_pi_mul_I] at h3
  norm_num at h3

end Knot
