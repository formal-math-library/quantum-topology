/-
Constant holomorphic annuli in a family of surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Structures
import Canon.Lemmas.FurtherNotions.CircleCapping.TurnedFamily
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Basic

/-!
# Annuli in families of surfaces

## Main definitions

* `FurtherNotions.CircleCapping.HasAnnuli`: constant holomorphic annuli at open boundaries of a family
  of surfaces.

## Main results

* `FurtherNotions.CircleCapping.IsCapped.exists_hasAnnuli`
-/

open Set Filter Topology Function Manifold TopologicalSpace ChainFactorization
open FurtherNotions StatementNotions.OpenModuli OpenClosedTFT
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

section Topology

variable {S κ : Type*} [TopologicalSpace S] [LocallyConnectedSpace S]

/-- An open part of a space from which disjoint open sets are missing, each up to a connected part,
has no more components than the space. -/
theorem mem_connectedComponentIn_of_cover {U : Set S} (hU : IsOpen U) {B : κ → Set S}
    (hB : ∀ k, IsOpen (B k)) (hBU : ∀ k, IsPreconnected (U ∩ B k))
    (hBB : ∀ k k', ∀ x ∈ B k, x ∈ B k' → k = k') (h : ∀ x, x ∈ U ∨ ∃ k, x ∈ B k) {x y : S}
    (hx : x ∈ U) (hy : y ∈ U) (hxy : y ∈ connectedComponent x) :
    y ∈ connectedComponentIn U x := by
  have h1 : ∀ k z, z ∈ U → z ∈ B k → ∀ w ∈ U, w ∈ B k → w ∈ connectedComponentIn U z :=
    fun k z hz hz' w hw hw' =>
      (hBU k).subset_connectedComponentIn ⟨hz, hz'⟩ inter_subset_left ⟨hw, hw'⟩
  let T : Set S := connectedComponentIn U x ∪
    ⋃ k, {z | z ∈ B k ∧ (B k ∩ connectedComponentIn U x).Nonempty}
  have hT : IsClopen T := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_),
      hU.connectedComponentIn.union (isOpen_iUnion fun k => (hB k).and isOpen_const)⟩
    rcases h z with hz' | ⟨k, hk⟩
    · refine mem_of_superset (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hz'))
        fun w hw hw' => hz (.inl ?_)
      have hwD : w ∈ connectedComponentIn U x := hw'.elim id fun hw' => by
        obtain ⟨k, hk, v, hv, hvD⟩ := mem_iUnion.1 hw'
        exact connectedComponentIn_eq hvD ▸
          h1 k v (connectedComponentIn_subset _ _ hvD) hv w (connectedComponentIn_subset _ _ hw) hk
      rw [connectedComponentIn_eq hwD, ← connectedComponentIn_eq hw]
      exact mem_connectedComponentIn hz'
    · refine mem_of_superset ((hB k).mem_nhds hk) fun w hw hw' =>
        hz (.inr (mem_iUnion.2 ⟨k, hk, ?_⟩))
      rcases hw' with hw' | hw'
      · exact ⟨w, hw, hw'⟩
      · obtain ⟨k', hk', hv⟩ := mem_iUnion.1 hw'
        exact hBB k k' w hw hk' ▸ hv
  rcases hT.connectedComponent_subset (.inl (mem_connectedComponentIn hx)) hxy with hy' | hy'
  · exact hy'
  · obtain ⟨k, hk, v, hv, hvD⟩ := mem_iUnion.1 hy'
    exact connectedComponentIn_eq hvD ▸ h1 k v (connectedComponentIn_subset _ _ hvD) hv y hy hk

end Topology

theorem mem_annulus_of_norm_sub {x : EuclideanHalfSpace 2} (h : 1 < ‖x.1 - !₂[9, 0]‖)
    (h' : ‖x.1 - !₂[9, 0]‖ ≤ 8) : x ∈ annulus 1 := by
  refine ⟨h, ?_⟩
  have h1 : ‖!₂[(9 : ℝ), 0]‖ = 9 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp
  have h2 := norm_le_norm_sub_add x.1 !₂[9, 0]
  linarith

/-- The dilation carries the collars of open boundaries into the annuli. -/
theorem dilate_mem_annulus {ρ : ℝ} (hρ : ρ < 11) (z : halfAnnulus) : dilate z.1 ∈ annulus ρ := by
  have h1 : 1 < ‖z.1.1‖ := z.2.1
  have h8 : ‖z.1.1‖ < 8 := z.2.2
  apply mem_annulus_of_norm hρ <;> rw [norm_dilate] <;> linarith

/-- The annuli about `9 i` are connected. -/
theorem isPreconnected_ring {r R : ℝ} (hr : 0 < r) (hR : R < 9) :
    IsPreconnected {x : EuclideanHalfSpace 2 | r < ‖x.1 - !₂[9, 0]‖ ∧ ‖x.1 - !₂[9, 0]‖ < R} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have h2 : 1 < Module.rank ℝ Plane := by
    simpa using Module.lt_rank_of_lt_finrank (R := ℝ) (M := Plane) (n := 1) (by simp)
  have h : IsPreconnected ((fun p : ℝ × Plane => !₂[9, 0] + p.1 • p.2) ''
      (Ioo r R ×ˢ Metric.sphere 0 1)) :=
    (isPreconnected_Ioo.prod (isPreconnected_sphere h2 0 1)).image _ (by fun_prop)
  convert h using 1
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h0 : ‖x.1 - !₂[9, 0]‖ ≠ 0 := (hr.trans hx.1).ne'
    refine ⟨(‖x.1 - !₂[9, 0]‖, ‖x.1 - !₂[9, 0]‖⁻¹ • (x.1 - !₂[9, 0])), ⟨hx, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
    · show _ + _ • _ • _ = _
      rw [smul_smul, mul_inv_cancel₀ h0, one_smul, add_sub_cancel]
  · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
    have h1 : ‖t • u‖ = t := by
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one, Real.norm_of_nonneg (hr.trans ht.1).le]
    have h2 := (abs_le.1 ((PiLp.norm_apply_le (t • u) 0).trans h1.le)).1
    have h3 : 0 ≤ (!₂[9, 0] + t • u : Plane) 0 := by
      rw [PiLp.add_apply]
      have := ht.2
      show 0 ≤ 9 + _
      linarith
    refine ⟨⟨_, h3⟩, ?_, rfl⟩
    show r < ‖(!₂[9, 0] + t • u : Plane) - !₂[9, 0]‖ ∧ ‖(!₂[9, 0] + t • u : Plane) - !₂[9, 0]‖ < R
    rw [add_sub_cancel_left, h1]
    exact ht

/-- The boundary points of an annulus belong to one part of the boundary. -/
theorem mk_eq_mk_of_annulus {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {g : EuclideanHalfSpace 2 → S}
    (hg : ∀ x ∈ annulus 1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g x) {x x' : EuclideanHalfSpace 2}
    (hx : x ∈ annulus 1) (hx' : x' ∈ annulus 1) {y y' : (𝓡∂ 2).boundary S} (h : g x = y)
    (h' : g x' = y') : ConnectedComponents.mk y = .mk y' := by
  have h1 : ∀ u ∈ Ioo (-160 : ℝ) 160, edgePoint u ∈ annulus 1 := fun u hu => by
    refine ⟨lt_of_lt_of_le ?_ (PiLp.norm_apply_le _ 0), ?_⟩
    · simp [edgePoint_val]
    · rw [norm_edgePoint, abs_lt]
      exact hu
  have h2 : ∀ x ∈ annulus 1, ∀ y : (𝓡∂ 2).boundary S, g x = y →
      y.1 ∈ g '' (edgePoint '' Ioo (-160) 160) := fun x hx y hy => by
    have h0 : x.1 0 = 0 := HalfSpace.mem_boundary_iff.1
      (((hg x hx).isBoundaryPoint_iff (by simp)).2 (hy ▸ y.2))
    have h3 : edgePoint (x.1 1) = x := by
      refine Subtype.ext ?_
      ext i
      fin_cases i
      · simp [edgePoint_val, h0]
      · simp [edgePoint_val]
    refine ⟨x, ⟨x.1 1, abs_lt.1 ?_, h3⟩, hy⟩
    rw [← norm_edgePoint, h3]
    exact hx.2
  refine mk_eq_mk_of_isPreconnected ((isPreconnected_Ioo.image _
    continuous_edgePoint.continuousOn).image g ?_) ?_ (h2 x hx y h) (h2 x' hx' y' h')
  · rintro _ ⟨u, hu, rfl⟩
    exact (hg _ (h1 u hu)).contMDiffAt.continuousAt.continuousWithinAt
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ((hg _ (h1 u hu)).isBoundaryPoint_iff (by simp)).1 (HalfSpace.mem_boundary_iff.2
      (by simp [edgePoint_val]))

section Families

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {κ κ' : Type}

/-- The collars of the open boundaries, all read in the direction of the outgoing ones. -/
def openEnd (Z : OpenClosedFamily α β n) (b : ExtendedSimplex n) :
    Fin α.numOpen ⊕ Fin β.numOpen → halfAnnulus → Z.carrier
  | .inl k, z => Z.incoming (.inr k) b
      (turnCollar (z : collar (.inr k : Fin α.numClosed ⊕ Fin α.numOpen)))
  | .inr k, z => Z.outgoing (.inr k) b z

/-- Constant holomorphic annuli `G k` in the members of `Z` that contain the collars of the open
boundaries `s k` and do not meet each other and the other collars. -/
structure HasAnnuli (Z : OpenClosedFamily α β n) (s : κ → Fin α.numOpen ⊕ Fin β.numOpen)
    (G : κ → EuclideanHalfSpace 2 → Z.carrier) : Prop where
  isLocalDiffeomorphAt : ∀ k, ∀ x ∈ annulus 1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (G k) x
  holomorphic : ∀ b k, ∀ x ∈ annulus 1, ∀ v : Plane, mfderiv (𝓡∂ 2) (𝓡∂ 2) (G k) x (planeI v) =
    Z.J b (G k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G k) x v)
  eq_of_eq : ∀ k k', ∀ x ∈ annulus 1, ∀ x' ∈ annulus 1, G k x = G k' x' → k = k' ∧ x = x'
  eq_openEnd : ∀ k b (z : halfAnnulus), G k (dilate z.1) = openEnd Z b (s k) z
  ne_openEnd : ∀ k, ∀ x ∈ annulus 1, ∀ i ∉ range s, ∀ b z, G k x ≠ openEnd Z b i z
  ne_incoming_closed : ∀ k, ∀ x ∈ annulus 1, ∀ i b z, G k x ≠ Z.incoming (.inl i) b z
  ne_outgoing_closed : ∀ k, ∀ x ∈ annulus 1, ∀ j b z, G k x ≠ Z.outgoing (.inl j) b z
  isClosed : ∀ r, 1 < r → IsClosed (⋃ k, G k '' {x ∈ annulus 1 | r ≤ ‖x.1 - !₂[9, 0]‖})

namespace HasAnnuli

variable {Z : OpenClosedFamily α β n} {s : κ → Fin α.numOpen ⊕ Fin β.numOpen}
  {G : κ → EuclideanHalfSpace 2 → Z.carrier}

theorem isOpen_image (h : HasAnnuli Z s G) (k : κ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    IsOpen (G k '' annulus ρ) := isOpen_iff_mem_nhds.2 fun _ ⟨x, hx, hxy⟩ => by
  rw [← hxy, ← (h.isLocalDiffeomorphAt k x ⟨hρ.trans_lt hx.1, hx.2⟩).map_nhds_eq']
  exact image_mem_map ((isOpen_annulus ρ).mem_nhds hx)

/-- A part of the annuli. -/
theorem comp (h : HasAnnuli Z s G) {f : κ' → κ} (hf : Injective f) :
    HasAnnuli Z (s ∘ f) (G ∘ f) where
  isLocalDiffeomorphAt k := h.isLocalDiffeomorphAt (f k)
  holomorphic b k := h.holomorphic b (f k)
  eq_of_eq k k' x hx x' hx' e := (h.eq_of_eq _ _ x hx x' hx' e).imp_left (hf ·)
  eq_openEnd k := h.eq_openEnd (f k)
  ne_openEnd k x hx i hi b z e := by
    by_cases hi' : i ∈ range s
    · obtain ⟨k', rfl⟩ := hi'
      rw [← h.eq_openEnd] at e
      exact hi ⟨k, congrArg s (h.eq_of_eq _ _ x hx _ (dilate_mem_annulus (by norm_num) z) e).1⟩
    · exact h.ne_openEnd _ x hx i hi' b z e
  ne_incoming_closed k := h.ne_incoming_closed (f k)
  ne_outgoing_closed k := h.ne_outgoing_closed (f k)
  isClosed r hr := by
    have h1 : ⋃ k, (G ∘ f) k '' {x ∈ annulus 1 | r ≤ ‖x.1 - !₂[9, 0]‖} =
        (⋃ k, G k '' {x ∈ annulus 1 | r ≤ ‖x.1 - !₂[9, 0]‖}) ∩
          (⋃ k ∈ (range f)ᶜ, G k '' annulus 1)ᶜ := by
      ext y
      constructor
      · intro hy
        obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hy
        refine ⟨mem_iUnion.2 ⟨f k, x, hx, rfl⟩, fun h' => ?_⟩
        obtain ⟨k', hk', x', hx', e⟩ := mem_iUnion₂.1 h'
        exact hk' ⟨k, (h.eq_of_eq _ _ x' hx' x hx.1 e).1.symm⟩
      · rintro ⟨hy, hy'⟩
        obtain ⟨k, x, hx, rfl⟩ := mem_iUnion.1 hy
        obtain ⟨k', rfl⟩ : k ∈ range f := by_contra fun hk =>
          hy' (mem_iUnion₂.2 ⟨k, hk, x, hx.1, rfl⟩)
        exact mem_iUnion.2 ⟨k', x, hx, rfl⟩
    rw [h1]
    exact (h.isClosed r hr).inter (isOpen_biUnion fun k _ => h.isOpen_image k le_rfl).isClosed_compl

/-- Annuli in a turned family. -/
theorem turn (h : HasAnnuli Z s G) (hZ : IsTurnable Z) :
    HasAnnuli (turnFamily Z hZ) (fun k => (s k).swap) G := by
  have h1 : ∀ i b (z : halfAnnulus), openEnd (turnFamily Z hZ) b i.swap z =
      openEnd Z b i z := by
    rintro (i | i) b z
    · rfl
    · exact congrArg (Z.outgoing (.inr i) b)
        (turnCollar_turnCollar (k := (.inr i : Fin β.numClosed ⊕ Fin β.numOpen)) z)
  exact
    { isLocalDiffeomorphAt := h.isLocalDiffeomorphAt
      holomorphic := h.holomorphic
      eq_of_eq := h.eq_of_eq
      eq_openEnd := fun k b z => (h.eq_openEnd k b z).trans (h1 (s k) b z).symm
      ne_openEnd := fun k x hx i hi b z => by
        rw [← i.swap_swap, h1]
        exact h.ne_openEnd k x hx _ (fun ⟨k', hk'⟩ =>
          hi ⟨k', (congrArg Sum.swap hk').trans i.swap_swap⟩) b z
      ne_incoming_closed := fun k x hx i b z => h.ne_outgoing_closed k x hx i b (turnCollar z)
      ne_outgoing_closed := fun k x hx i b z => h.ne_incoming_closed k x hx i b (turnCollar z)
      isClosed := h.isClosed }

/-- The surfaces without the annuli. -/
def rest (h : HasAnnuli Z s G) : Opens Z.carrier :=
  ⟨(⋃ k, G k '' {x ∈ annulus 1 | 8 ≤ ‖x.1 - !₂[9, 0]‖})ᶜ,
    (h.isClosed 8 (by norm_num)).isOpen_compl⟩

theorem mem_rest_iff (h : HasAnnuli Z s G) {k : κ} {x : EuclideanHalfSpace 2} (hx : x ∈ annulus 1) :
    G k x ∈ h.rest ↔ ‖x.1 - !₂[9, 0]‖ < 8 := by
  refine ⟨fun h' => not_le.1 fun h8 => h' (mem_iUnion.2 ⟨k, x, ⟨hx, h8⟩, rfl⟩), fun h8 h' => ?_⟩
  obtain ⟨k', x', hx', e⟩ := mem_iUnion.1 h'
  exact h8.not_ge ((h.eq_of_eq _ _ _ hx'.1 _ hx e).2 ▸ hx'.2)

theorem exists_of_notMem_rest (h : HasAnnuli Z s G) {x : Z.carrier} (hx : x ∉ h.rest) :
    ∃ k, ∃ w ∈ annulus 1, 8 ≤ ‖w.1 - !₂[9, 0]‖ ∧ G k w = x := by
  obtain ⟨k, w, hw, e⟩ := mem_iUnion.1 (not_not.1 hx)
  exact ⟨k, w, hw.1, hw.2, e⟩

/-- Cutting off the annuli does not disconnect the surfaces. -/
theorem mem_connectedComponentIn (h : HasAnnuli Z s G) {x y : Z.carrier} (hx : x ∈ h.rest)
    (hy : y ∈ h.rest) (hxy : y ∈ connectedComponent x) :
    y ∈ connectedComponentIn (h.rest : Set Z.carrier) x := by
  have : LocallyConnectedSpace Z.carrier :=
    ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) Z.carrier
  have h4 : ∀ x ∈ annulus 4, x ∈ annulus 1 := fun x hx => ⟨lt_trans (by norm_num) hx.1, hx.2⟩
  have h6 : ∀ x : EuclideanHalfSpace 2, 4 < ‖x.1 - !₂[9, 0]‖ ∧ ‖x.1 - !₂[9, 0]‖ < 8 →
      x ∈ annulus 1 := fun x hx => mem_annulus_of_norm_sub (by linarith) hx.2.le
  refine mem_connectedComponentIn_of_cover h.rest.isOpen
    (fun k => h.isOpen_image k (ρ := 4) (by norm_num)) (fun k => ?_) ?_ (fun x => ?_) hx hy hxy
  · have h5 : (h.rest : Set Z.carrier) ∩ G k '' annulus 4 =
        G k '' {x | 4 < ‖x.1 - !₂[9, 0]‖ ∧ ‖x.1 - !₂[9, 0]‖ < 8} := by
      ext y
      constructor
      · rintro ⟨hy, w, hw, rfl⟩
        exact ⟨w, ⟨hw.1, (h.mem_rest_iff (h4 w hw)).1 hy⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(h.mem_rest_iff (h6 w hw)).2 hw.2, w, ⟨hw.1, (h6 w hw).2⟩, rfl⟩
    rw [h5]
    exact (isPreconnected_ring (by norm_num) (by norm_num)).image _ fun w hw =>
      (h.isLocalDiffeomorphAt k w (h6 w hw)).contMDiffAt.continuousAt.continuousWithinAt
  · rintro k k' _ ⟨w, hw, rfl⟩ ⟨w', hw', e⟩
    exact (h.eq_of_eq k k' w (h4 w hw) w' (h4 w' hw') e.symm).1
  · refine or_iff_not_imp_left.2 fun hx => ?_
    obtain ⟨k, w, hw, hw8, e⟩ := h.exists_of_notMem_rest hx
    exact ⟨k, w, ⟨lt_of_lt_of_le (by norm_num) hw8, hw.2⟩, e⟩

/-- Annuli that lie in a part of the surfaces. -/
theorem exists_lift (h : HasAnnuli Z s G) {α' β' : OpenClosedBoundary L}
    {Y : OpenClosedFamily α' β' n} {i : Y.carrier → Z.carrier}
    (hi : OpenClosedFamily.IsEmbedding Y Z fun _ => i) (hr : ∀ k, ∀ x ∈ annulus 1, G k x ∈ range i)
    {s' : κ → Fin α'.numOpen ⊕ Fin β'.numOpen}
    (h1 : ∀ k b (z : halfAnnulus), G k (dilate z.1) = i (openEnd Y b (s' k) z))
    (h2 : ∀ k, ∀ x ∈ annulus 1, ∀ j ∉ range s', ∀ b z, G k x ≠ i (openEnd Y b j z))
    (h3 : ∀ k, ∀ x ∈ annulus 1, ∀ j b z, G k x ≠ i (Y.incoming (.inl j) b z))
    (h4 : ∀ k, ∀ x ∈ annulus 1, ∀ j b z, G k x ≠ i (Y.outgoing (.inl j) b z)) :
    ∃ G', HasAnnuli Y s' G' := by
  have b₀ : ExtendedSimplex n := Classical.arbitrary _
  have hG : ∀ k x, ∃ y, x ∈ annulus 1 → i y = G k x := fun k x => by
    by_cases hx : x ∈ annulus 1
    · obtain ⟨y, hy⟩ := hr k x hx
      exact ⟨y, fun _ => hy⟩
    · obtain ⟨y, -⟩ := hr k _ (dilate_mem_annulus (by norm_num) (middlePoint 0))
      exact ⟨y, fun h => (hx h).elim⟩
  choose G' hG' using hG
  have hn : ∀ k, ∀ x ∈ annulus 1, i ∘ G' k =ᶠ[𝓝 x] G k := fun k x hx =>
    eventually_of_mem ((isOpen_annulus 1).mem_nhds hx) fun y hy => hG' k y hy
  have hl : ∀ k, ∀ x ∈ annulus 1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (G' k) x := fun k x hx =>
    isLocalDiffeomorphAt_of_comp_left (hi.injective b₀)
      (hi.isEmbeddingFamily.isLocalDiffeomorph_apply b₀ _)
      (isLocalDiffeomorphAt_congr_of_eventuallyEq (h.isLocalDiffeomorphAt k x hx) (hn k x hx).symm)
  refine ⟨G', hl, fun b k x hx v => (hi.isEmbeddingFamily.isInvertible_mfderiv b _).injective ?_,
    fun k k' x hx x' hx' e => h.eq_of_eq k k' x hx x' hx' (by rw [← hG' k x hx, e, hG' k' x' hx']),
    fun k b z => hi.injective b ((hG' k _ (dilate_mem_annulus (by norm_num) z)).trans (h1 k b z)),
    fun k x hx j hj b z e => h2 k x hx j hj b z (by rw [← e, hG' k x hx]),
    fun k x hx j b z e => h3 k x hx j b z (by rw [← e, hG' k x hx]),
    fun k x hx j b z e => h4 k x hx j b z (by rw [← e, hG' k x hx]), fun r hr => ?_⟩
  · have h5 : ∀ v : Plane, (mfderiv (𝓡∂ 2) (𝓡∂ 2) i (G' k x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) (G' k) x v) :
        Plane) = mfderiv (𝓡∂ 2) (𝓡∂ 2) (G k) x v := fun v => by
      rw [← (hn k x hx).mfderiv_eq]
      exact (DFunLike.congr_fun (mfderiv_comp x (hi.mdifferentiableAt b _)
        ((hl k x hx).mdifferentiableAt (by simp))) v).symm
    have h6 : ∀ p q : Z.carrier, p = q → ∀ v : Plane, (Z.J b p v : Plane) = Z.J b q v :=
      fun p q e v => by rw [e]
    refine (h5 _).trans ((h.holomorphic b k x hx v).trans ((h6 _ _ (hG' k x hx).symm _).trans ?_))
    exact (congrArg (Z.J b (i (G' k x))) (h5 v).symm).trans (hi.holomorphic b _ _).symm
  · refine (congrArg IsClosed ?_).mpr
      ((h.isClosed r hr).preimage (hi.isEmbeddingFamily.isOpenEmbedding b₀).continuous)
    ext y
    simp only [mem_iUnion, mem_image, mem_preimage]
    refine exists_congr fun k => exists_congr fun x => and_congr_right fun hx => ?_
    rw [← hG' k x hx.1]
    exact (hi.injective b₀).eq_iff.symm

end HasAnnuli

/-- The annuli of capped families. -/
theorem IsCapped.exists_hasAnnuli {γ β : OpenBoundary L} {Z : OpenClosedFamily γ.1 β.1 n}
    {s : κ → Fin γ.1.numOpen ⊕ Fin β.1.numOpen} (h : IsCapped Z.toOpen s) :
    ∃ G, HasAnnuli Z s G := by
  obtain ⟨R, ρ, o, E, G, hR, hρ, hE, hEZ, hG, hJ⟩ := h
  have h1 : ∀ x ∈ annulus 1, x ∈ annulus ρ := fun x hx => ⟨hρ.trans hx.1, hx.2⟩
  have h0 : ∀ z : halfAnnulus, halfTurn (halfTurn z.1) = z.1 := fun z =>
    halfTurn_halfTurn (norm_pos_iff.1 (one_pos.trans z.2.1))
  have h2 : ∀ i b (z : halfAnnulus), E i (halfTurn z.1) = openEnd Z b i z := fun i b z => by
    have h3 := SurfaceFamily.halfTurn_mem z.2.1 z.2.2
    rw [← hEZ b i _ h3.1 h3.2]
    rcases i with i | i
    · exact congrArg (Z.incoming (.inr i) b) (Subtype.ext ((coe_toHalfAnnulus h3).trans
        (coe_turnCollar (c := γ.1.numClosed) (k := i) z).symm))
    · exact congrArg (Z.outgoing (.inr i) b) (Subtype.ext
        ((congrArg (fun w => (toHalfAnnulus w).1) (h0 z)).trans (coe_toHalfAnnulus z.2)))
  refine ⟨G, fun k x hx => hG.isLocalDiffeomorphAt k x (h1 x hx), hJ,
    fun k k' x hx x' hx' => hG.eq_of_eq k k' x (h1 x hx) x' (h1 x' hx'), fun k b z => ?_,
    fun k x hx i hi b z h => ?_, fun k x hx i => (OpenClosedFamily.isEmpty_closed γ).elim i,
    fun k x hx i => (OpenClosedFamily.isEmpty_closed β).elim i, fun r hr => ?_⟩
  · have h3 := SurfaceFamily.halfTurn_mem z.2.1 z.2.2
    exact (congrArg (G k ∘ dilate) (h0 z)).symm.trans
      ((hG.eq_end k _ h3.1 h3.2.le).trans (h2 (s k) b z))
  · have h3 := SurfaceFamily.halfTurn_mem z.2.1 z.2.2
    exact hG.ne_end k x (h1 x hx) i hi _ h3.1 (h3.2.trans hR) (h.trans (h2 i b z).symm)
  · have h3 : {x ∈ annulus 1 | r ≤ ‖x.1 - !₂[9, 0]‖} = {x ∈ annulus ρ | r ≤ ‖x.1 - !₂[9, 0]‖} :=
      ext fun x => ⟨fun hx => ⟨h1 x hx.1, hx.2⟩, fun hx => ⟨⟨hr.trans_le hx.2, hx.1.2⟩, hx.2⟩⟩
    rw [h3]
    exact hG.isClosed_iUnion hE (by linarith) (by linarith)

end Families

end FurtherNotions.CircleCapping

end
