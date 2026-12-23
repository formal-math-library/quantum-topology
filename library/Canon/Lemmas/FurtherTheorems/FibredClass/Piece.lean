/-
Heights along the orbits of a pseudo-Anosov piece of a surface homeomorphism.
-/
import Canon.Lemmas.FurtherTheorems.FibredClass.Beyond
import Canon.Lemmas.FurtherTheorems.FibredClass.Shadow
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Coarse

/-!
# Pseudo-Anosov pieces

The universal cover `X` of a piece of a compact surface lies in the universal cover `Y` of the whole
surface, and each other point of `Y` lies beyond one of the boundary lines of `X`.  A flat structure
on the open piece has its cusps there.  So the points beyond a cusp are projected to its star, the
complete leaves of `X` separate `Y`, and by compactness the projection carries points which are near
each other in `Y` to points at a bounded distance in `X`.

## Main definition

* `FurtherTheorems.FibredClass.IsPiece`: a flat cover inside a larger space, all other points of which
  lie beyond its cusps.

## Main result

* `FurtherTheorems.FibredClass.IsPiece.exists_forall_le`: let continuous maps to `Y` follow the orbits
  of the stretch map of the piece up to a bounded error in each step.  If an equivariant height does
  not decrease from a point to its images under these maps, it decreases by a bounded amount only
  along the orbits of the stretch map.
-/

open Complex Filter Topology Set Surface Surface.FlatCover FurtherTheorems.PseudoAnosov

namespace FurtherTheorems.FibredClass

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]

section Star

variable {D : FlatCover G X} {q : D.Special} {x y : X} {s : ℝ}

/-- The star of radius `s` around a special point, without its centre. -/
def openStar (D : FlatCover G X) (q : D.Special) (s : ℝ) : Set X :=
  ⋃ k, D.quarter q k '' quarterDisc s

/-- A smaller star lies in a larger one. -/
theorem openStar_mono {t : ℝ} (h : s ≤ t) : openStar D q s ⊆ openStar D q t :=
  iUnion_mono fun _ => image_mono (quarterDisc_mono h)

/-- The stars do not change when the foliations are exchanged. -/
theorem openStar_rotate : openStar D.rotate q s = openStar D q s :=
  (Equiv.subRight (1 : ℤ)).surjective.iUnion_comp fun k => D.quarter q k '' quarterDisc s

/-- A star has points. -/
theorem ofReal_mem_openStar {t : ℝ} (ht : t ∈ Ioo 0 s) : D.quarter q 0 t ∈ openStar D q s :=
  mem_iUnion.2 ⟨0, mem_image_of_mem _ (ofReal_mem_quarterDisc ht)⟩

/-- A star is connected. -/
theorem isPreconnected_openStar (hs : 0 < s) (hs' : s ≤ D.radius) :
    IsPreconnected (openStar D q s) := by
  refine IsPreconnected.iUnion_of_chain (fun k => (convex_quarterDisc s).isPreconnected.image _
    ((continuousOn_quarter q k).mono (quarterDisc_mono hs'))) fun k => ?_
  have h := half_lt_self hs
  refine ⟨_, ⟨((s / 2 : ℝ) : ℂ) * I, ⟨by simp, by simpa using (half_pos hs).le, by simp [hs.ne'],
    ?_⟩, rfl⟩, ((s / 2 : ℝ) : ℂ), ofReal_mem_quarterDisc ⟨half_pos hs, h⟩,
    (D.quarter_glue q k _ (half_pos hs) (h.trans_le hs')).symm⟩
  rwa [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (half_pos hs).le]

/-- A star is bounded for the vertical distance. -/
theorem vdist_openStar_le [PreconnectedSpace X] (hx : x ∈ openStar D q D.radius)
    (hy : y ∈ openStar D q D.radius) : vdist D x y ≤ 2 * D.radius := by
  obtain ⟨k, z, hz, rfl⟩ := mem_iUnion.1 hx
  obtain ⟨l, w, hw, rfl⟩ := mem_iUnion.1 hy
  have := vdist_quarter_le D q k l hz hw
  linarith [hz.2.2.2, hw.2.2.2]

/-- A complete vertical leaf stays away from the cusps. -/
theorem exists_disjoint_openStar [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (P : D.IsIrreducible) {m : ℝ → X} (hm : D.IsVSeg m univ) (hq : D.point q = none) :
    ∃ s ∈ Ioc 0 D.radius, Disjoint (openStar D q s) (range m) := by
  by_cases h : ∃ t₀, m t₀ ∈ openStar D q D.radius
  · obtain ⟨t₀, ht₀⟩ := h
    obtain ⟨s, hs, hsr, h⟩ := exists_forall_cusp_notMem D ((isCompact_Icc
      (a := t₀ - 2 * D.radius) (b := t₀ + 2 * D.radius)).image_of_continuousOn
        (hm.continuousOn.mono (subset_univ _)))
    refine ⟨s, ⟨hs, hsr⟩, disjoint_left.2 ?_⟩
    rintro _ hx ⟨t, rfl⟩
    have h1 := vdist_openStar_le (openStar_mono hsr hx) ht₀
    rw [vdist_vseg P hm ordConnected_univ (mem_univ _) (mem_univ _), abs_le] at h1
    obtain ⟨k, z, hz, e⟩ := mem_iUnion.1 hx
    refine h q hq k z hz 1 ?_
    rw [one_smul, e]
    exact mem_image_of_mem _ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  · push Not at h
    exact ⟨_, ⟨D.radius_pos, le_rfl⟩, disjoint_left.2 fun x hx ⟨t, ht⟩ => h t (ht ▸ hx)⟩

/-- The quarters of a singular point are relatively compact. -/
theorem exists_isCompact_quarter [T2Space X] (hq : D.point q = some x) (k : ℤ) :
    ∃ K, IsCompact K ∧ D.quarter q k '' quarterDisc (D.radius / 2) ⊆ K := by
  have hr := half_lt_self D.radius_pos
  set A : Set ℂ := {z | 0 ≤ z.re ∧ 0 ≤ z.im} ∩ Metric.closedBall 0 (D.radius / 2)
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_left
    ((isClosed_le continuous_const continuous_re).inter
      (isClosed_le continuous_const continuous_im))
  have hsub : A \ {0} ⊆ quarterDisc D.radius := fun z hz => ⟨hz.1.1.1, hz.1.1.2, hz.2,
    (mem_closedBall_zero_iff.1 hz.1.2).trans_lt hr⟩
  refine ⟨Function.update (D.quarter q k) 0 x '' A, hA.image_of_continuousOn
    (continuousOn_update_iff.2 ⟨(continuousOn_quarter q k).mono hsub, fun _ =>
      (D.tendsto_point q x hq k).mono_left (nhdsWithin_mono _ hsub)⟩), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, ⟨⟨hz.1, hz.2.1⟩, mem_closedBall_zero_iff.2 hz.2.2.2.le⟩,
    Function.update_of_ne hz.2.2.1 _ _⟩

end Star

variable {Y : Type*} [TopologicalSpace Y] {Γ : Type*} [Group Γ] [MulAction Γ Y]

/-- The flat cover `X` is a piece of the space `Y` on which the group `Γ` acts.  Each other point
`y` of `Y` lies beyond the cusp `b y` of `X`, the rays at the cusps do not spiral, and only finitely
many translates of `X` meet a given compact set. -/
structure IsPiece (D : FlatCover G X) (i : X → Y) (j : G → Γ) (b : Y → D.Special) : Prop where
  isOpenEmbedding : IsOpenEmbedding i
  map_smul : ∀ g x, i (g • x) = j g • i x
  point_eq_none : ∀ y ∉ range i, D.point (b y) = none
  mem_nhds : ∀ y ∉ range i, ∀ s ∈ Ioo 0 D.radius,
    i '' openStar D (b y) s ∪ {y' | y' ∉ range i ∧ b y' = b y} ∈ 𝓝 y
  exists_isCompact : ∀ q, D.point q = none → ∀ k, ∃ K, IsCompact K ∧
    i '' (D.quarter q k '' quarterDisc (D.radius / 2)) ⊆ K
  exists_finite : ∀ K : Set Y, IsCompact K → ∃ T : Set Γ, T.Finite ∧
    ∀ γ : Γ, (∃ y ∈ K, γ • y ∈ range i) → ∃ g : G, ∃ t ∈ T, γ = j g * t

namespace IsPiece

variable {D : FlatCover G X} {i : X → Y} {j : G → Γ} {b : Y → D.Special} {ρ : Y → X} {h : Y → ℝ}

/-- Exchanging the foliations does not change the position of a piece. -/
theorem rotate (hi : IsPiece D i j b) : IsPiece D.rotate i j b where
  isOpenEmbedding := hi.isOpenEmbedding
  map_smul := hi.map_smul
  point_eq_none := hi.point_eq_none
  mem_nhds y hy s hs := by
    rw [openStar_rotate]
    exact hi.mem_nhds y hy s hs
  exists_isCompact q hq k := hi.exists_isCompact q hq (k - 1)
  exists_finite := hi.exists_finite

/-- Points of a connected set outside the piece lie beyond the same cusp. -/
theorem eq_of_isPreconnected (hi : IsPiece D i j b) {S : Set Y} (hS : IsPreconnected S)
    (hd : S ⊆ (range i)ᶜ) {y y' : Y} (hy : y ∈ S) (hy' : y' ∈ S) : b y = b y' := by
  let _ : TopologicalSpace D.Special := ⊥
  have : DiscreteTopology D.Special := ⟨rfl⟩
  have hc : ContinuousOn b S := fun z hz => by
    refine (continuousWithinAt_const (b := b z)).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hi.mem_nhds z (hd hz) _
      ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩), self_mem_nhdsWithin] with w hw hwS
    exact (hw.resolve_left fun h => hd hwS (image_subset_range _ _ h)).2
  exact hS.constant hc hy hy'

/-- The group of the piece keeps the rest of the space. -/
theorem smul_notMem (hi : IsPiece D i j b) (g : G) {y : Y} (hy : y ∉ range i) :
    j g • y ∉ range i := by
  rintro ⟨x, hx⟩
  refine hy ⟨g⁻¹ • x, smul_left_cancel (j g) ?_⟩
  rw [← hi.map_smul, smul_inv_smul]
  exact hx

/-- There is a projection to the piece which carries the points beyond a cusp to its star. -/
theorem exists_projection (hi : IsPiece D i j b) : ∃ ρ : Y → X, (∀ x, ρ (i x) = x) ∧
    ∀ y ∉ range i, ρ y ∈ openStar D (b y) D.radius := by
  classical
  refine ⟨fun y => if h : y ∈ range i then h.choose else D.quarter (b y) 0 (D.radius / 2 : ℝ),
    fun x => ?_, fun y hy => ?_⟩
  · have h : i x ∈ range i := mem_range_self x
    simp only [h, dif_pos]
    exact hi.isOpenEmbedding.injective h.choose_spec
  · simp only [hy, dif_neg, not_false_eq_true]
    exact ofReal_mem_openStar ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩

/-- **A complete vertical leaf of the piece separates the whole space.** -/
theorem exists_sides [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (hi : IsPiece D i j b) (P : D.IsIrreducible) (hρ : ∀ x, ρ (i x) = x)
    (hρ' : ∀ y ∉ range i, ρ y ∈ openStar D (b y) D.radius) {m : ℝ → X} (hm : D.IsVSeg m univ)
    {U W : Set X} (hUW : IsSidePair (range m) U W) :
    ∃ U' W' : Set Y, IsOpen U' ∧ IsOpen W' ∧ Disjoint U' W' ∧ (i '' range m)ᶜ ⊆ U' ∪ W' ∧
      ∀ y, 2 * D.radius < vdist D.rotate (ρ y) (m 0) →
        (ρ y ∈ U → y ∈ U') ∧ (ρ y ∈ W → y ∈ W') := by
  have hinj := hi.isOpenEmbedding.injective
  set V : Set X → Set Y := fun U => i '' U ∪
    {y | y ∉ range i ∧ ∃ s ∈ Ioo 0 D.radius, openStar D (b y) s ⊆ U}
  have hV : ∀ U, IsOpen U → IsOpen (V U) := fun U hU => isOpen_iff_mem_nhds.2 fun y hy => by
    rcases hy with hy | ⟨hy, s, hs, hsU⟩
    · exact mem_of_superset ((hi.isOpenEmbedding.isOpenMap _ hU).mem_nhds hy) subset_union_left
    · refine mem_of_superset (hi.mem_nhds y hy s hs) (union_subset_union (image_mono hsU) ?_)
      rintro y' ⟨hy', e⟩
      exact ⟨hy', s, hs, e ▸ hsU⟩
  have key : ∀ U W, IsSidePair (range m) U W → ∀ y, 2 * D.radius < vdist D.rotate (ρ y) (m 0) →
      ρ y ∈ U → y ∈ V U := fun U W hUW y hy hyU => by
    by_cases hyi : y ∈ range i
    · obtain ⟨x, rfl⟩ := hyi
      exact .inl (mem_image_of_mem _ (hρ x ▸ hyU))
    · refine .inr ⟨hyi, D.radius / 2, ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩,
        fun x hx => ?_⟩
      refine mem_side_of_vdist_lt (isHSeg_rotate_univ.2 hm) hUW hyU (t := 0) (hy.trans_le' ?_)
      refine vdist_openStar_le (D := D.rotate) (q := b y) ?_ ?_ <;> rw [openStar_rotate]
      exacts [hρ' y hyi, openStar_mono (half_le_self D.radius_pos.le) hx]
  refine ⟨V U, V W, hV U hUW.isOpen_left, hV W hUW.isOpen_right, disjoint_left.2 ?_, fun y hy => ?_,
    fun y hy => ⟨key U W hUW y hy, key W U hUW.symm y hy⟩⟩
  · rintro y (⟨x, hx, rfl⟩ | ⟨hy, s, hs, hsU⟩) (⟨x', hx', e⟩ | ⟨hy', s', hs', hsW⟩)
    · exact disjoint_left.1 hUW.disjoint hx (hinj e ▸ hx')
    · exact hy' (mem_range_self x)
    · exact hy ⟨x', e⟩
    · have ht := lt_min hs.1 hs'.1
      have h1 : D.quarter (b y) 0 (min s s' / 2 : ℝ) ∈ openStar D (b y) (min s s') :=
        ofReal_mem_openStar ⟨half_pos ht, half_lt_self ht⟩
      exact disjoint_left.1 hUW.disjoint (hsU (openStar_mono (min_le_left _ _) h1))
        (hsW (openStar_mono (min_le_right _ _) h1))
  · by_cases hyi : y ∈ range i
    · obtain ⟨x, rfl⟩ := hyi
      have hx : x ∈ U ∪ W := hUW.union_eq.symm.subset fun h => hy (mem_image_of_mem i h)
      exact hx.imp (fun h => .inl (mem_image_of_mem i h)) fun h => .inl (mem_image_of_mem i h)
    · obtain ⟨s, hs, hd⟩ := exists_disjoint_openStar P hm (hi.point_eq_none y hyi)
      have hs' : s / 2 ∈ Ioo 0 D.radius :=
        ⟨half_pos hs.1, (half_lt_self hs.1).trans_le hs.2⟩
      exact (hUW.subset_or_subset (isPreconnected_openStar hs'.1 hs'.2.le)
        (hd.mono_left (openStar_mono (half_le_self hs.1.le)))).imp
          (fun h => .inr ⟨hyi, _, hs', h⟩) fun h => .inr ⟨hyi, _, hs', h⟩

/-- **The projection is compatible with maps of the space which keep the piece**, up to a bounded
error. -/
theorem vdist_map_le [PreconnectedSpace X] [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    (hi : IsPiece D i j b) (hρ : ∀ x, ρ (i x) = x)
    (hρ' : ∀ y ∉ range i, ρ y ∈ openStar D (b y) D.radius) {Ψ : Y → Y} (hΨ : Continuous Ψ)
    {Φ : X → X} (hΦ : ∀ x, Ψ (i x) = i (Φ x)) (hout : ∀ y ∉ range i, Ψ y ∉ range i) {L : ℝ}
    (hL : 0 ≤ L) (hvL : ∀ x x', vdist D (Φ x) (Φ x') ≤ L * vdist D x x') (y : Y) :
    vdist D (ρ (Ψ y)) (Φ (ρ y)) ≤ 2 * D.radius * (1 + L) := by
  have hr := D.radius_pos
  by_cases hy : y ∈ range i
  · obtain ⟨x, rfl⟩ := hy
    rw [hΦ, hρ, hρ, vdist_self]
    positivity
  have hhalf : D.radius / 2 ∈ Ioo 0 D.radius := ⟨half_pos hr, half_lt_self hr⟩
  obtain ⟨y₁, hy₁, hcl⟩ := exists_mem_closure_connectedComponentIn hi.isOpenEmbedding.isOpen_range
    ⟨i (ρ y), mem_range_self _⟩ hy
  have hyC := mem_connectedComponentIn (F := (range i)ᶜ) hy
  have hsub := connectedComponentIn_subset (range i)ᶜ y
  have e : b y₁ = b y := hi.eq_of_isPreconnected isPreconnected_connectedComponentIn hsub hy₁ hyC
  have e' : b (Ψ y₁) = b (Ψ y) := hi.eq_of_isPreconnected
    (isPreconnected_connectedComponentIn.image Ψ hΨ.continuousOn)
    (by rintro _ ⟨z, hz, rfl⟩; exact hout z (hsub hz)) (mem_image_of_mem Ψ hy₁)
    (mem_image_of_mem Ψ hyC)
  obtain ⟨_, ⟨h1, h2⟩, x, rfl⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem
    (hi.mem_nhds y₁ (hsub hy₁) _ hhalf)
    (hΨ.continuousAt.preimage_mem_nhds (hi.mem_nhds _ (hout _ (hsub hy₁)) _ hhalf)))
  have hstar : ∀ {x y}, i x ∈ i '' openStar D (b y) (D.radius / 2) ∪
      {y' | y' ∉ range i ∧ b y' = b y} → x ∈ openStar D (b y) D.radius := fun {x y} h => by
    obtain ⟨x', hx', e⟩ := h.resolve_right fun h => h.1 (mem_range_self x)
    exact openStar_mono hhalf.2.le (hi.isOpenEmbedding.injective e ▸ hx')
  rw [mem_preimage, hΦ] at h2
  have h3 := hstar h1
  have h4 := hstar h2
  rw [e] at h3
  rw [e'] at h4
  have h5 := vdist_openStar_le (hρ' (Ψ y) (hout y hy)) h4
  have h6 := (hvL x (ρ y)).trans (mul_le_mul_of_nonneg_left (vdist_openStar_le h3 (hρ' y hy)) hL)
  linarith [vdist_triangle D (ρ (Ψ y)) (Φ x) (Φ (ρ y))]

/-- The projection of a compact set is bounded. -/
theorem exists_vdist_le_of_isCompact [PreconnectedSpace X] (hi : IsPiece D i j b)
    (hρ : ∀ x, ρ (i x) = x) (hρ' : ∀ y ∉ range i, ρ y ∈ openStar D (b y) D.radius) {K : Set Y}
    (hK : IsCompact K) : ∃ R, ∀ y ∈ K, ∀ y' ∈ K, vdist D (ρ y) (ρ y') ≤ R := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨y₀, -⟩
  · exact ⟨0, by simp⟩
  suffices h : ∃ R, ∀ y ∈ K, vdist D (ρ y) (ρ y₀) ≤ R by
    obtain ⟨R, hR⟩ := h
    refine ⟨R + R, fun y hy y' hy' => (vdist_triangle D _ (ρ y₀) _).trans (add_le_add (hR y hy) ?_)⟩
    rw [vdist_comm]
    exact hR y' hy'
  refine hK.induction_on (p := fun S => ∃ R, ∀ y ∈ S, vdist D (ρ y) (ρ y₀) ≤ R) ⟨0, by simp⟩
    (fun S S' hS ⟨R, hR⟩ => ⟨R, fun y hy => hR y (hS hy)⟩)
    (fun S S' ⟨R, hR⟩ ⟨R', hR'⟩ => ⟨max R R', fun y hy => hy.elim
      (fun hy => (hR y hy).trans (le_max_left _ _)) fun hy => (hR' y hy).trans (le_max_right _ _)⟩)
    fun y _ => ?_
  suffices h : ∃ N ∈ 𝓝 y, ∃ R, ∀ y' ∈ N, vdist D (ρ y') (ρ y) ≤ R by
    obtain ⟨N, hN, R, hR⟩ := h
    exact ⟨N, mem_nhdsWithin_of_mem_nhds hN, R + vdist D (ρ y) (ρ y₀), fun y' hy' =>
      (vdist_triangle D _ (ρ y) _).trans (add_le_add_left (hR y' hy') _)⟩
  by_cases hy : y ∈ range i
  · obtain ⟨x, rfl⟩ := hy
    refine ⟨i '' {x' | vdist D x' x ≤ 1}, hi.isOpenEmbedding.image_mem_nhds.2
      (eventually_vdist_le D x one_pos), 1, ?_⟩
    rintro _ ⟨x', hx', rfl⟩
    rw [hρ, hρ]
    exact hx'
  · have hhalf : D.radius / 2 ∈ Ioo 0 D.radius := ⟨half_pos D.radius_pos, half_lt_self D.radius_pos⟩
    refine ⟨_, hi.mem_nhds y hy _ hhalf, 2 * D.radius, fun y' hy' =>
      vdist_openStar_le (q := b y) ?_ (hρ' y hy)⟩
    rcases hy' with ⟨x, hx, rfl⟩ | ⟨hy', e⟩
    · rw [hρ]
      exact openStar_mono hhalf.2.le hx
    · exact e ▸ hρ' y' hy'

/-- **The projections of the translates of a compact set are bounded**, with the same bound. -/
theorem exists_vdist_smul_le [PreconnectedSpace X] [ContinuousConstSMul G X] [PreconnectedSpace Y]
    [LocallyConnectedSpace Y] [LocallyCompactSpace Y] [T2Space Y] [ContinuousConstSMul Γ Y]
    (hi : IsPiece D i j b) (hρ : ∀ x, ρ (i x) = x)
    (hρ' : ∀ y ∉ range i, ρ y ∈ openStar D (b y) D.radius) {K : Set Y} (hK : IsCompact K) :
    ∃ R, ∀ γ : Γ, ∀ y ∈ K, ∀ y' ∈ K, vdist D (ρ (γ • y)) (ρ (γ • y')) ≤ R := by
  obtain ⟨K', hK', hKc, hKK'⟩ := exists_isCompact_isPreconnected_superset hK
  obtain ⟨T, hT, hfin⟩ := hi.exists_finite K' hK'
  choose R hR using fun t : Γ => hi.exists_vdist_le_of_isCompact hρ hρ'
    (hK'.image (continuous_const_smul t))
  obtain ⟨M, hM⟩ := (hT.image R).bddAbove
  refine ⟨max (2 * D.radius) (M + 8 * D.radius), fun γ y hy y' hy' => ?_⟩
  replace hy := hKK' hy
  replace hy' := hKK' hy'
  by_cases h : ∃ y ∈ K', γ • y ∈ range i
  · obtain ⟨g, t, ht, rfl⟩ := hfin γ h
    have key : ∀ y, vdist D (ρ ((j g * t) • y)) (g • ρ (t • y)) ≤ 2 * D.radius * (1 + 1) :=
      fun y => by
        rw [mul_smul]
        exact hi.vdist_map_le hρ hρ' (continuous_const_smul (j g)) (fun x => (hi.map_smul g x).symm)
          (fun y => hi.smul_notMem g) zero_le_one (fun x x' => by rw [vdist_smul, one_mul]) (t • y)
    have h1 := key y
    have h2 := key y'
    have h3 := (hR t _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hy')).trans
      (hM (mem_image_of_mem R ht))
    rw [← vdist_smul D g] at h3
    rw [vdist_comm] at h2
    refine le_max_of_le_right ?_
    linarith [vdist_triangle D (ρ ((j g * t) • y)) (g • ρ (t • y)) (ρ ((j g * t) • y')),
      vdist_triangle D (g • ρ (t • y)) (g • ρ (t • y')) (ρ ((j g * t) • y'))]
  · push Not at h
    have hout : (γ • ·) '' K' ⊆ (range i)ᶜ := image_subset_iff.2 h
    have e := hi.eq_of_isPreconnected (hKc.image _ (continuous_const_smul γ).continuousOn) hout
      (mem_image_of_mem _ hy) (mem_image_of_mem _ hy')
    exact le_max_of_le_left (vdist_openStar_le (hρ' _ (h y hy)) (e ▸ hρ' _ (h y' hy')))

/-- An equivariant height changes at most linearly along the horizontal leaves of the piece. -/
private theorem exists_abs_sub_le_hseg [T2Space X] [ContinuousConstSMul G X] (hi : IsPiece D i j b)
    (hh : Continuous h) {u : G → ℝ} (hu : ∀ g x, h (i (g • x)) = h (i x) + u g) :
    ∃ C ≥ 0, ∀ f a, 0 ≤ a → D.IsHSeg f (Icc 0 a) → |h (i (f 0)) - h (i (f a))| ≤ C * (a + 1) := by
  obtain ⟨P, K, η, hP, hK, hη, hreg⟩ := D.exists_horizontal_region
  have hhi : Continuous fun x => h (i x) := hh.comp hi.isOpenEmbedding.continuous
  -- the region is bounded
  have hquarter : ∀ p : D.Special × ℤ, ∃ C, ∀ z ∈ quarterDisc (D.radius / 2),
      |h (i (D.quarter p.1 p.2 z))| ≤ C := fun p => by
    rcases hq : D.point p.1 with _ | x
    · obtain ⟨K, hK, hsub⟩ := hi.exists_isCompact p.1 hq p.2
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hh.continuousOn
      exact ⟨C, fun z hz => hC _ (hsub (mem_image_of_mem _ (mem_image_of_mem _ hz)))⟩
    · obtain ⟨K, hK, hsub⟩ := exists_isCompact_quarter hq p.2
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hhi.continuousOn
      exact ⟨C, fun z hz => hC _ (hsub (mem_image_of_mem _ hz))⟩
  choose C₁ hC₁ using hquarter
  obtain ⟨M₁, hM₁⟩ := (hP.image C₁).bddAbove
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hhi.continuousOn
  have hM : ∀ x ∈ D.stepRegion P K (D.radius / 8) (D.radius / 2), |h (i x)| ≤ max 0 (max M₁ M₂) :=
    fun x hx => by
      rcases hx with hx | hx
      · obtain ⟨p, hp, z, hz, rfl⟩ := mem_iUnion₂.1 hx
        exact (hC₁ p z hz).trans ((hM₁ (mem_image_of_mem _ hp)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
      · exact (hM₂ x hx.1).trans ((le_max_right _ _).trans (le_max_right _ _))
  set M := max 0 (max M₁ M₂)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hshort : ∀ f a, 0 ≤ a → a ≤ η → D.IsHSeg f (Icc 0 a) →
      |h (i (f 0)) - h (i (f a))| ≤ 2 * M := fun f a ha haη hf => by
    obtain ⟨g, h1, h2⟩ := hreg f a ha haη hf
    have h3 := abs_le.1 (hM _ h1)
    have h4 := abs_le.1 (hM _ h2)
    rw [hu] at h3 h4
    exact abs_le.2 ⟨by linarith [h3.1, h4.2], by linarith [h3.2, h4.1]⟩
  have key : ∀ n : ℕ, ∀ f a, 0 ≤ a → a ≤ n * η → D.IsHSeg f (Icc 0 a) →
      |h (i (f 0)) - h (i (f a))| ≤ n * (2 * M) := fun n => by
    induction n with
    | zero =>
      intro f a ha ha' _
      rw [le_antisymm (by simpa using ha') ha]
      simp
    | succ n ih =>
      intro f a ha ha' hf
      push_cast at ha' ⊢
      rcases le_total a η with h' | h'
      · refine (hshort f a ha h' hf).trans ?_
        nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      · have h1 := ih f (a - η) (by linarith) (by linarith)
          (hf.mono (Icc_subset_Icc_right (by linarith)))
        have h2 := hshort _ η hη.le le_rfl (hf.comp_add_const (a - η) (s' := Icc 0 η)
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        rw [zero_add, add_sub_cancel] at h2
        linarith [abs_sub_le (h (i (f 0))) (h (i (f (a - η)))) (h (i (f a)))]
  refine ⟨2 * M * (1 / η + 1), by positivity, fun f a ha hf => ?_⟩
  refine (key ⌈a / η⌉₊ f a ha ((div_le_iff₀ hη).1 (Nat.le_ceil _)) hf).trans ?_
  have h1 := (Nat.ceil_lt_add_one (div_nonneg ha hη.le)).le
  have h2 : a / η = 1 / η * a := by ring
  have h3 : 0 ≤ 1 / η := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two hM0), mul_nonneg hM0 h3,
    mul_nonneg hM0 ha]

/-- **An equivariant height changes at most linearly along the leaves of the piece.** -/
theorem exists_isCoarse [T2Space X] [ContinuousConstSMul G X] (hi : IsPiece D i j b)
    (hh : Continuous h) {u : G → ℝ} (hu : ∀ g x, h (i (g • x)) = h (i x) + u g) :
    ∃ C ≥ 0, IsCoarse D (h ∘ i) C := by
  obtain ⟨C₁, hC₁, h1⟩ := hi.exists_abs_sub_le_hseg hh hu
  obtain ⟨C₂, hC₂, h2⟩ := hi.rotate.exists_abs_sub_le_hseg hh hu
  refine ⟨max C₁ C₂, le_max_of_le_left hC₁, fun f a b hab hf => ?_⟩
  have hab' : 0 ≤ b - a + 1 := by linarith
  rcases hf with hf | hf
  · have := h1 (fun t => f (t + a)) (b - a) (sub_nonneg.2 hab) (hf.comp_add_const a
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    rw [zero_add, sub_add_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hab')
  · have hf' : D.IsVSeg (fun t => f (b - -t)) (-Icc 0 (b - a)) := by
      simpa [add_comm] using hf.comp_add_const b (s' := -Icc 0 (b - a)) fun t ht =>
        ⟨by linarith [(mem_neg.1 ht).2], by linarith [(mem_neg.1 ht).1]⟩
    have := h2 (fun t => f (b - t)) (b - a) (sub_nonneg.2 hab) (isHSeg_rotate.2 hf')
    rw [sub_zero, sub_sub_cancel, abs_sub_comm] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hab')

/-- **Heights along the orbits of a pseudo-Anosov piece.**  Let continuous maps `Z n` of the piece
to the whole space follow the orbits of a homeomorphism which stretches the piece, so that in each
step the error is bounded by a translate of a compact set.  If an equivariant height decreases by at
most `a n` from a point to its image under `Z n`, it decreases by at most `a n` and a constant along
the orbits of the homeomorphism. -/
theorem exists_forall_le [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    [ContinuousConstSMul G X] [PreconnectedSpace Y] [LocallyConnectedSpace Y]
    [LocallyCompactSpace Y] [T2Space Y] [ContinuousConstSMul Γ Y] (hi : IsPiece D i j b)
    (P : D.IsIrreducible) {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hΦ : D.IsStretch Φ θ c)
    (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hc : 1 < c) {Ψ : Y ≃ₜ Y} (hΨ : ∀ x, Ψ (i x) = i (Φ x))
    {Z : ℕ → X → Y} (hZ : ∀ n, Continuous (Z n)) {K : Set Y} (hK : IsCompact K)
    (hZ₀ : ∀ x, ∃ γ : Γ, γ • i x ∈ K ∧ γ • Z 0 x ∈ K)
    (hZK : ∀ n x, ∃ γ : Γ, γ • Ψ (Z n x) ∈ K ∧ γ • Z (n + 1) x ∈ K) (hh : Continuous h)
    {u : Γ → ℝ} (hu : ∀ γ y, h (γ • y) = h y + u γ) {a : ℕ → ℝ}
    (hle : ∀ n x, h (i x) ≤ h (Z n x) + a n) :
    ∃ C, ∀ (n : ℕ) x, h (i x) ≤ h (i ((Φ ^ n) x)) + a n + C := by
  have hc0 : 0 < c := one_pos.trans hc
  obtain ⟨ρ, hρ, hρ'⟩ := hi.exists_projection
  have hρr : ∀ y ∉ range i, ρ y ∈ openStar D.rotate (b y) D.rotate.radius := fun y hy => by
    rw [openStar_rotate]
    exact hρ' y hy
  obtain ⟨C, hC, hcoarse⟩ := hi.exists_isCoarse hh (u := fun g => u (j g)) fun g x => by
    rw [hi.map_smul, hu]
  have hout : ∀ y ∉ range i, Ψ y ∉ range i := by
    rintro y hy ⟨x, hx⟩
    refine hy ⟨Φ.symm x, Ψ.injective ?_⟩
    rw [hΨ, Φ.apply_symm_apply, hx]
  obtain ⟨R₁, hR₁⟩ := hi.exists_vdist_smul_le hρ hρ' hK
  obtain ⟨R₂, hR₂⟩ := hi.rotate.exists_vdist_smul_le hρ hρr hK
  have hL₁ := hi.vdist_map_le hρ hρ' Ψ.continuous hΨ hout (inv_nonneg.2 hc0.le)
    (vdist_stretch_le hc0 hΦ)
  have hL₂ := hi.rotate.vdist_map_le hρ hρr Ψ.continuous hΨ hout
    (inv_nonneg.2 (inv_nonneg.2 hc0.le)) (vdist_stretch_le (inv_pos.2 hc0) hΦ.rotate)
  have hr := D.radius_pos
  have h₁ : 0 ≤ 2 * D.radius * (1 + c⁻¹) := by positivity
  have h₂ : 0 ≤ 2 * D.radius * (1 + c⁻¹⁻¹) := by positivity
  set R := max (R₁ + 2 * D.radius * (1 + c⁻¹)) (R₂ + 2 * D.radius * (1 + c⁻¹⁻¹))
  have hnear₁ : ∀ y y' : Y, (∃ γ : Γ, γ • y ∈ K ∧ γ • y' ∈ K) → vdist D (ρ y') (ρ y) ≤ R₁ := by
    rintro y y' ⟨γ, hy, hy'⟩
    simpa using hR₁ γ⁻¹ _ hy' _ hy
  have hnear₂ : ∀ y y' : Y, (∃ γ : Γ, γ • y ∈ K ∧ γ • y' ∈ K) →
      vdist D.rotate (ρ y') (ρ y) ≤ R₂ := by
    rintro y y' ⟨γ, hy, hy'⟩
    simpa using hR₂ γ⁻¹ _ hy' _ hy
  refine exists_forall_le_of_projection P hΦ hΦ' hc hρ hZ (hh.comp hi.isOpenEmbedding.continuous) hC
    hcoarse (R := R) (K := 2 * D.radius) (fun x => ?_) (fun x => ?_) (fun n x => ?_)
    (fun n x => ?_) (fun m U W hm hUW => hi.exists_sides P hρ hρ' hm hUW) hle
  · have := hnear₁ _ _ (hZ₀ x)
    rw [hρ] at this
    exact le_max_of_le_left (by linarith)
  · have := hnear₂ _ _ (hZ₀ x)
    rw [hρ] at this
    exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left ((vdist_triangle D _ _ _).trans
      (add_le_add (hnear₁ _ _ (hZK n x)) (hL₁ (Z n x))))
  · exact le_max_of_le_right ((vdist_triangle D.rotate _ _ _).trans
      (add_le_add (hnear₂ _ _ (hZK n x)) (hL₂ (Z n x))))

end IsPiece

end FurtherTheorems.FibredClass
