/-
Transport of relative framed links by a diffeomorphism of the plane of a column.
-/
import Canon.Lemmas.FurtherNotions.Column.PushEquiv

/-!
# Transport of relative framed links by a diffeomorphism of the plane

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, and let `H` be a diffeomorphism of the
plane which is the identity outside a disc of radius less than `1`.  Its lift
`FurtherNotions.Column.planeLift Φ (fun p => H p.1)` to `W` moves the points over the open unit disc
horizontally and fixes all the other points.  It maps the region `FurtherNotions.Column.dented Φ` with a
dent to itself, and the complement of the cocore over `w` to the complement of the cocore over
`H w`. So it carries relative framed links of this region to such links, and isotopies of bands in
the complement of one cocore to isotopies of bands in the complement of the other.

## Main results

* `FurtherNotions.Column.IsColumn.isRegionPush_planeLift`: the lift is a push of regions
  (`Skein.IsRegionPush`) as soon as it maps one region into the other.
* `FurtherNotions.Column.IsColumn.isRelLinkParam_planeLift`: relative framed links of the region with a
  dent.
* `FurtherNotions.Column.IsColumn.relBandIsotopic_planeLift_image`: isotopies of bands in the complement
  of a cocore.
* `FurtherNotions.Column.planeLift_image_eq_self`: the subsets of the complement of the open cylinder
  are fixed. -/

open Set Function Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

/-! ### The lift on the region with a dent and on the cocores -/

section Sets

variable {W : Type*} {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}
  {H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The lift of a map of the plane which is the identity outside a disc of radius less than `1`
fixes the points of the complement of the open cylinder. -/
theorem planeLift_eq_self_of_mem_outer (hΦ : Injective Φ) (hr : r < 1)
    (hid : ∀ u, r ≤ ‖u‖ → H u = u) {x : W} (hx : x ∈ outer Φ) :
    planeLift Φ (fun p => H p.1) x = x := by
  by_cases hx1 : x ∈ range Φ
  · obtain ⟨p, rfl⟩ := hx1
    rw [planeLift_apply hΦ]
    exact congrArg Φ (Prod.ext (hid _ (hr.le.trans ((apply_mem_outer_iff hΦ).1 hx))) rfl)
  · exact planeLift_of_notMem _ hx1

/-- The lift of a map of the plane which is the identity outside a disc of radius less than `1`
fixes the subsets of the complement of the open cylinder. -/
theorem planeLift_image_eq_self (hΦ : Injective Φ) (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u)
    {L : Set W} (hL : L ⊆ outer Φ) : planeLift Φ (fun p => H p.1) '' L = L :=
  (image_congr fun _ hx => planeLift_eq_self_of_mem_outer hΦ hr hid (hL hx)).trans (image_id' L)

/-- The lift of a map of the plane which is the identity outside a disc of radius less than `1` maps
the region with a dent into itself. -/
theorem planeLift_mem_dented (hΦ : Injective Φ) (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u) {x : W}
    (hx : x ∈ dented Φ) : planeLift Φ (fun p => H p.1) x ∈ dented Φ := by
  by_cases hout : x ∈ outer Φ
  · rw [planeLift_eq_self_of_mem_outer hΦ hr hid hout]
    exact hx
  · obtain ⟨p, -, rfl⟩ := not_not.1 hout
    rw [planeLift_apply hΦ]
    exact (apply_mem_dented_iff hΦ).2 (Or.inr (((apply_mem_dented_iff hΦ).1 hx).resolve_left
      fun h => hout ((apply_mem_outer_iff hΦ).2 h)))

/-- The lift of an injective map `H` of the plane maps the complement of the cocore over `w` into
the complement of the cocore over `H w`. -/
theorem planeLift_notMem_cocore (hΦ : Injective Φ) (hH : Injective H)
    (w : EuclideanSpace ℝ (Fin 2)) {x : W} (hx : x ∉ cocore Φ w) :
    planeLift Φ (fun p => H p.1) x ∉ cocore Φ (H w) := by
  intro hmem
  by_cases hx1 : x ∈ range Φ
  · obtain ⟨p, rfl⟩ := hx1
    rw [planeLift_apply hΦ, apply_mem_cocore_iff hΦ] at hmem
    exact hx ((apply_mem_cocore_iff hΦ).2 ⟨hH hmem.1, hmem.2⟩)
  · rw [planeLift_of_notMem _ hx1] at hmem
    exact hx1 (image_subset_range _ _ hmem)

end Sets

/-! ### The lift as a push of regions -/

section Push

variable {E H₀ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H₀]
  {I : ModelWithCorners ℝ E H₀} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H₀ W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}
  {H H₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {r : ℝ} {k : ℕ} {ξ : Fin k → ℝ → W}

namespace IsColumn

/-- The lift of a smooth map of the plane which is the identity outside a disc is smooth. -/
theorem contMDiff_planeLift_of_eq_self (hΦ : IsColumn I Φ) (hH : ContDiff ℝ ∞ H)
    (hid : ∀ u, r ≤ ‖u‖ → H u = u) : ContMDiff I I ∞ (planeLift Φ (fun p => H p.1)) := by
  have h1 := hΦ.contMDiff_planeLift (V := ℝ) (G := fun q => H q.2.1)
    (hH.comp (contDiff_fst.comp contDiff_snd))
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) fun _ z _ hz => hid z (by
      rw [mem_closedBall_zero_iff, not_le] at hz
      exact hz.le)
  exact h1.comp (contMDiff_const (c := (0 : ℝ)).prodMk contMDiff_id)

/-- **The lift is a push of regions.**  The lift of a diffeomorphism of the plane which is the
identity outside a disc of radius less than `1` pushes every part of a region `N` into a region
`N'` as soon as it maps `N` into `N'`, for framed points on the boundary circle of the disc. -/
theorem isRegionPush_planeLift (hΦ : IsColumn I Φ) (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) (hr : r < 1)
    (hid : ∀ u, r ≤ ‖u‖ → H u = u) (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {N N' C : Set W} (hmaps : ∀ x ∈ N, planeLift Φ (fun p => H p.1) x ∈ N') :
    IsRegionPush I N N' ξ C (planeLift Φ (fun p => H p.1)) := by
  have hinj : Injective Φ := hΦ.injective
  have hid₁ : ∀ u, r ≤ ‖u‖ → H₁ u = u := fun u hu => by
    have h := hH₁H u
    rwa [hid u hu] at h
  exact ⟨hΦ.contMDiff_planeLift_of_eq_self hH hid,
    ⟨planeLift Φ (fun p => H₁ p.1), hΦ.contMDiff_planeLift_of_eq_self hH₁ hid₁,
      planeLift_planeLift hinj fun p => hH₁H p.1, planeLift_planeLift hinj fun p => hHH₁ p.1⟩,
    ⟨univ, isOpen_univ, subset_univ _, fun x hx => hmaps x hx.1⟩, fun i t ht =>
      planeLift_eq_self_of_mem_outer hinj hr hid (lowCircle_subset_outer hinj (hc i t ht))⟩

/-! ### Transport of links and of isotopies of bands -/

/-- The lift of a diffeomorphism of the plane which is the identity outside a disc of radius less
than `1` carries parametrisations of relative framed links of the region with a dent to such
parametrisations. -/
theorem isRelLinkParam_planeLift [IsManifold I ∞ W] (hΦ : IsColumn I Φ) (hH : ContDiff ℝ ∞ H)
    (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u) (hHH₁ : ∀ u, H (H₁ u) = u) (hr : r < 1)
    (hid : ∀ u, r ≤ ‖u‖ → H u = u) (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I (dented Φ) ξ b a) :
    IsRelLinkParam I (dented Φ) ξ (fun i q => planeLift Φ (fun p => H p.1) (b i q))
      (fun j q => planeLift Φ (fun p => H p.1) (a j q)) :=
  h.regionPush (hΦ.isRegionPush_planeLift hH hH₁ hH₁H hHH₁ hr hid hc
    fun _ hx => planeLift_mem_dented hΦ.injective hr hid hx)
    fun i t ht => hΦ.lowCircle_subset_regionBoundary (hc i t ht)

/-- The lift of a diffeomorphism `H` of the plane which is the identity outside a disc of radius
less than `1` carries isotopies of bands in the complement of the cocore over `w` to isotopies of
bands in the complement of the cocore over `H w`. -/
theorem relBandIsotopic_planeLift_image [IsManifold I ∞ W] (hΦ : IsColumn I Φ)
    (hH : ContDiff ℝ ∞ H) (hH₁ : ContDiff ℝ ∞ H₁) (hH₁H : ∀ u, H₁ (H u) = u)
    (hHH₁ : ∀ u, H (H₁ u) = u) (hr : r < 1) (hid : ∀ u, r ≤ ‖u‖ → H u = u)
    (w : EuclideanSpace ℝ (Fin 2)) (hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {K L : Set W} (h : Directed.RelBandIsotopic I (dented Φ \ cocore Φ w) ξ K L) :
    Directed.RelBandIsotopic I (dented Φ \ cocore Φ (H w)) ξ
      (planeLift Φ (fun p => H p.1) '' K) (planeLift Φ (fun p => H p.1) '' L) := by
  have hinj : Injective Φ := hΦ.injective
  obtain ⟨C, -, -, -, -, hpush⟩ := h.exists_regionPush
  refine hpush _ _ (hΦ.isRegionPush_planeLift hH hH₁ hH₁H hHH₁ hr hid hc fun x hx =>
    ⟨planeLift_mem_dented hinj hr hid hx.1,
      planeLift_notMem_cocore hinj (LeftInverse.injective hH₁H) w hx.2⟩) fun i t ht => ?_
  refine (mem_regionBoundary_diff_iff (hΦ.isClosed_cocore (H w)) fun hmem => ?_).2
    (hΦ.lowCircle_subset_regionBoundary (hc i t ht))
  exact disjoint_left.1 (disjoint_lowCircle_cocore hinj (H w)) (hc i t ht) hmem

end IsColumn

end Push

end FurtherNotions.Column
