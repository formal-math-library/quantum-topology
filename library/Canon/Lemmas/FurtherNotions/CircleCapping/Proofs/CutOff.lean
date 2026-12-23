/-
Cutting annuli off a family of surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCapping.Capping
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.Annuli
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.Part

/-!
# Cutting off annuli

A family of surfaces with constant holomorphic annuli at some outgoing boundaries is capped: the
annuli are cut off along circles.

## Main results

* `FurtherNotions.CircleCapping.HasAnnuli.isBoundedPart`: the surfaces without the annuli are bounded by
  collars.
* `FurtherNotions.CircleCapping.HasAnnuli.exists_isComposite`
-/

open Set Filter Topology Function Manifold TopologicalSpace ChainFactorization
open StatementNotions.OpenModuli OpenClosedTFT
open FurtherNotions.OpenClosedModuli (isCollar_const exists_desc_of_pieces IsBoundedPart)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

/-- The label of the boundary of an annulus. -/
theorem label_eq_of_annulus {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ}
    {X : OpenClosedFamily α β n} {g : EuclideanHalfSpace 2 → X.carrier}
    (hg : ∀ x ∈ annulus 1, IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ g x) {j : Fin β.numOpen}
    {b : ExtendedSimplex n} (h : ∀ z : halfAnnulus, X.outgoing (.inr j) b z = g (dilate z.1))
    {x : EuclideanHalfSpace 2} (hx : x ∈ annulus 1) {y : (𝓡∂ 2).boundary X.carrier}
    (hy : g x = y) : X.label y = β.tgt j := by
  let z : halfAnnulus := ⟨edgePoint 2, by
    show 1 < ‖(edgePoint 2).1‖ ∧ ‖(edgePoint 2).1‖ < 8
    norm_num [norm_edgePoint]⟩
  have hz := dilate_mem_annulus (ρ := 1) (by norm_num) z
  have hz' : g (dilate z.1) ∈ (𝓡∂ 2).boundary X.carrier :=
    ((hg _ hz).isBoundaryPoint_iff (by simp)).1 (HalfSpace.mem_boundary_iff.2
      (by simp [z, edgePoint_val, coe_dilation]))
  rw [X.isLocallyConstant_label.apply_eq_of_isPreconnected isPreconnected_connectedComponent
    mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1
      (mk_eq_mk_of_annulus hg hz hx (y := ⟨_, hz'⟩) rfl hy)),
    X.label_outgoing j b z ⟨_, hz'⟩ (h z).symm]
  simp [z, edgePoint_val]

variable {L : Type u} {δ : OpenClosedBoundary L} {β : OpenBoundary L} {n : ℕ}
  {Z : OpenClosedFamily δ β.1 n}

namespace HasAnnuli

variable {κ : Type} {s : κ → Fin β.1.numOpen} {G : κ → EuclideanHalfSpace 2 → Z.carrier}

theorem eq_outgoing (h : HasAnnuli Z (fun k => .inr (s k)) G) (k : κ) (b : ExtendedSimplex n)
    (z : halfAnnulus) : G k (dilate z.1) = Z.outgoing (.inr (s k)) b z := h.eq_openEnd k b z

theorem ne_incoming (h : HasAnnuli Z (fun k => .inr (s k)) G) (k : κ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ annulus 1) : ∀ i b z, G k x ≠ Z.incoming i b z
  | .inl i, b, z => h.ne_incoming_closed k x hx i b z
  | .inr i, b, z => fun h' => by
    refine h.ne_openEnd k x hx (.inl i) (by simp) b (turnCollar z) (h'.trans ?_)
    exact (congrArg (Z.incoming (.inr i) b) (turnCollar_turnCollar z)).symm

theorem ne_outgoing (h : HasAnnuli Z (fun k => .inr (s k)) G) (k : κ) {x : EuclideanHalfSpace 2}
    (hx : x ∈ annulus 1) {j : Fin β.1.numOpen} (hj : j ∉ range s) (b : ExtendedSimplex n)
    (z : halfAnnulus) : G k x ≠ Z.outgoing (.inr j) b z :=
  h.ne_openEnd k x hx (.inr j) (fun ⟨k', hk'⟩ => hj ⟨k', Sum.inr_injective hk'⟩) b z

end HasAnnuli

variable {α : OpenClosedBoundary L} {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}
  {G : Fin α.numClosed → EuclideanHalfSpace 2 → Z.carrier}

/-- The outgoing collars of the surfaces without annuli. -/
def restOutgoing (Z : OpenClosedFamily δ β.1 n)
    (e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen)
    (G : Fin α.numClosed → EuclideanHalfSpace 2 → Z.carrier) :
    ∀ k : Fin α.numClosed ⊕ Fin α.numOpen, ExtendedSimplex n → collar k → Z.carrier
  | .inl k, _, z => G k z.1
  | .inr k, b, z => Z.outgoing (.inr (e (.inr k))) b z

/-- The surfaces without the annuli are bounded by collars. -/
theorem HasAnnuli.isBoundedPart (hG : HasAnnuli Z (fun k => .inr (e (.inl k))) G)
    (hs : ∀ k, β.1.src (e (.inr k)) = α.src k) (ht : ∀ k, β.1.tgt (e (.inr k)) = α.tgt k) :
    IsBoundedPart (γ := δ) (δ := α) Z hG.rest Z.incoming (restOutgoing Z e G) := by
  have he : ∀ k, e (.inr k) ∉ range fun k => e (.inl k) := fun k ⟨k', h⟩ => by
    simpa using e.injective h
  have h1 : ∀ (k : Fin α.numClosed) (z : collar (.inl k : Fin α.numClosed ⊕ Fin α.numOpen)),
      z.1 ∈ annulus 1 := fun k z => mem_annulus_of_norm_sub z.2.1 z.2.2.le
  have hc : ∀ k, IsCollar Z.J (restOutgoing Z e G k) {z | 4 < collarRadius k z.1}
    | .inl k => isCollar_const (fun x hx => hG.isLocalDiffeomorphAt k x (h1 k ⟨x, hx⟩))
        (fun x hx y hy h => (hG.eq_of_eq k k x (h1 k ⟨x, hx⟩) y (h1 k ⟨y, hy⟩) h).2)
        (fun b x hx => hG.holomorphic b k x (h1 k ⟨x, hx⟩)) _
    | .inr k => Z.isCollar_outgoing (.inr (e (.inr k)))
  have h4 : ∀ x ∈ annulus 4, x ∈ annulus 1 := fun x hx => ⟨lt_trans (by norm_num) hx.1, hx.2⟩
  refine ⟨Z.isCollar_incoming, hc, fun k b z h => ?_, ?_,
    fun k b x _ => OpenClosedModuli.exists_le_radius Z k b x, ?_,
    fun k k' b z z' h => by_contra fun hk => Z.incoming_ne k k' hk b z z' h, ?_, ?_, fun b => ?_,
    Z.label_incoming, fun k b z x hx => (Z.label_outgoing (e (.inr k)) b z x hx).trans (by
      rw [hs, ht])⟩
  · obtain ⟨k', x, hx, h⟩ := mem_iUnion.1 h
    exact hG.ne_incoming k' hx.1 k b z h
  · rintro (k | k) b z
    · exact (hG.mem_rest_iff (h1 k z)).2 z.2.2
    · intro h
      obtain ⟨k', x, hx, h⟩ := mem_iUnion.1 h
      exact hG.ne_outgoing k' hx.1 (he k) b z h
  · rintro (k | k) b x hx
    · obtain ⟨r, hr, hr8, h⟩ : ∃ r, 1 < r ∧ r < 8 ∧
          x ∉ ⋃ k, G k '' {x ∈ annulus 1 | r ≤ ‖x.1 - !₂[9, 0]‖} := by
        by_cases h : ∃ k, ∃ x' ∈ annulus 1, G k x' = x
        · obtain ⟨k, x', hx', rfl⟩ := h
          obtain ⟨r, hr, hr8⟩ := exists_between ((hG.mem_rest_iff hx').1 hx)
          refine ⟨r, hx'.1.trans hr, hr8, fun h => ?_⟩
          obtain ⟨k', x, hx, h⟩ := mem_iUnion.1 h
          exact hr.not_ge ((hG.eq_of_eq _ _ _ hx.1 _ hx' h).2 ▸ hx.2)
        · refine ⟨2, by norm_num, by norm_num, fun h' => h ?_⟩
          obtain ⟨k', x, hx, h'⟩ := mem_iUnion.1 h'
          exact ⟨k', x, hx.1, h'⟩
      refine ⟨r, hr8, ?_⟩
      filter_upwards [(hG.isClosed r hr).isOpen_compl.mem_nhds h] with y hy z hz
      exact not_lt.1 fun hrz => hy (mem_iUnion.2 ⟨k, z.1, ⟨h1 k z, hrz.le⟩, hz⟩)
    · exact OpenClosedModuli.exists_radius_le Z (.inr (e (.inr k))) b x
  · rintro (k | k) (k' | k') b z z' h
    · exact congrArg Sum.inl (hG.eq_of_eq k k' _ (h1 k z) _ (h1 k' z') h).1
    · exact absurd h (hG.ne_outgoing k (h1 k z) (he k') b z')
    · exact absurd h.symm (hG.ne_outgoing k' (h1 k' z') (he k) b z)
    · by_contra hk
      exact Z.outgoing_ne (.inr (e (.inr k))) (.inr (e (.inr k'))) (by simpa using hk) b z z' h
  · rintro k (k' | k') b z w h
    · exact absurd h.symm (hG.ne_incoming k' (h1 k' w) k b z)
    · exact Z.radius_le_radius k (.inr (e (.inr k'))) b z w h
  · refine (Z.isCompact_core b).of_isClosed_subset
      (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)) fun x hx h => ?_
    · by_cases hxB : ∃ k, x ∈ G k '' annulus 4
      · obtain ⟨k, hk⟩ := hxB
        refine mem_of_superset ((hG.isOpen_image k (by norm_num)).mem_nhds hk) ?_
        rintro _ ⟨w, hw, rfl⟩ h
        exact h.2 (.inr (mem_iUnion.2
          ⟨.inl k, ⟨w, (h4 w hw).1, (hG.mem_rest_iff (h4 w hw)).1 h.1⟩, hw.1, rfl⟩))
      · refine mem_of_superset (((isOpen_iUnion fun k => ?_).union
          (isOpen_iUnion fun k => ?_)).mem_nhds
            (by_contra fun h => hx ⟨by_contra fun hxC => hxB ?_, h⟩)) fun y hy h => h.2 hy
        · exact ((Z.isCollar_incoming k).1.isOpenEmbedding b).isOpenMap _
            (isOpen_lt (OpenClosedModuli.continuous_radius k) continuous_const)
        · exact ((hc k).1.isOpenEmbedding b).isOpenMap _
            (isOpen_lt continuous_const (OpenClosedModuli.continuous_radius k))
        · obtain ⟨k, w, hw, hw8, e⟩ := hG.exists_of_notMem_rest hxC
          exact ⟨k, w, ⟨lt_of_lt_of_le (by norm_num) hw8, hw.2⟩, e⟩
    · rcases h with h | h
      · exact hx.2 (.inl h)
      · obtain ⟨j | j, w, hw, rfl⟩ := mem_iUnion.1 h
        · exact (OpenClosedFamily.isEmpty_closed β).elim j
        · obtain ⟨k | k, rfl⟩ := e.surjective j
          · have h8 := (hG.mem_rest_iff (dilate_mem_annulus (by norm_num) w)).1
              ((hG.eq_outgoing k b w).symm ▸ hx.1)
            exact h8.not_ge (dilate_mem_annulus (ρ := 8) (by norm_num) w).1.le
          · exact hx.2 (.inr (mem_iUnion.2 ⟨.inr k, w, hw, rfl⟩))

variable {A : OpenClosedFamily α β.1 0} {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier}

/-- Capping closed boundaries keeps the labels of the open ones. -/
theorem IsCapping.src_eq_and_tgt_eq (hA : IsCapping A e g) (k : Fin α.numOpen) :
    β.1.src (e (.inr k)) = α.src k ∧ β.1.tgt (e (.inr k)) = α.tgt k := by
  have b : ExtendedSimplex 0 := Classical.arbitrary _
  have h : ∀ u : ℝ, |u| = 2 → (if u < 0 then β.1.src (e (.inr k)) else β.1.tgt (e (.inr k))) =
      if u < 0 then α.src k else α.tgt k := fun u hu => by
    let z : halfAnnulus := ⟨edgePoint u, by
      show 1 < ‖(edgePoint u).1‖ ∧ ‖(edgePoint u).1‖ < 8
      norm_num [norm_edgePoint, hu]⟩
    have hz : A.incoming (.inr k) b z ∈ (𝓡∂ 2).boundary A.carrier :=
      ((A.isCollar_incoming (.inr k)).1.mem_boundary_iff b).2 <|
        ((isLocalDiffeomorph_subtype_val halfAnnulus z).isBoundaryPoint_iff (n := ∞) (by simp)).2
          (HalfSpace.mem_boundary_iff.2 (by simp [z, edgePoint_val]))
    have h1 := (A.label_outgoing (e (.inr k)) b z ⟨_, hz⟩ (hA.outgoing_open k b z).symm).symm.trans
      (A.label_incoming k b z ⟨_, hz⟩ rfl)
    simpa [z, edgePoint_val] using h1
  have h2 : ¬ (2 : ℝ) < 0 := by norm_num
  exact ⟨by simpa using h (-2) (by norm_num), by simpa [h2] using h 2 (by norm_num)⟩

/-- The capping surface is a part of each family with annuli. -/
theorem HasAnnuli.exists_isEmbedding (hG : HasAnnuli Z (fun k => .inr (e (.inl k))) G)
    (hA : IsCapping A e g) (θ : Fin (n + 1) → Fin (0 + 1)) :
    ∃ j : ExtendedSimplex n → A.carrier → Z.carrier,
      OpenClosedFamily.IsEmbedding (A.comap θ) Z j ∧
      (∀ b k, ∀ x ∈ annulus 1, j b (g k x) = G k x) ∧
      ∀ b b' k z, j b (A.incoming (.inr k) b' z) = Z.outgoing (.inr (e (.inr k))) b z := by
  have he : ∀ k, e (.inr k) ∉ range fun k => e (.inl k) := fun k ⟨k', h⟩ => by
    simpa using e.injective h
  let V : Fin α.numClosed ⊕ Fin α.numOpen → Opens (EuclideanHalfSpace 2) :=
    Sum.elim (fun _ => ⟨annulus 1, isOpen_annulus 1⟩) fun _ => halfAnnulus
  let a : ∀ k, ExtendedSimplex n → V k → A.carrier
    | .inl k, _, z => g k z.1
    | .inr k, b, z => (A.comap θ).incoming (.inr k) b z
  let c : ∀ k, ExtendedSimplex n → V k → Z.carrier
    | .inl k, _, z => G k z.1
    | .inr k, b, z => Z.outgoing (.inr (e (.inr k))) b z
  have ha : ∀ k, IsCollar (A.comap θ).J (a k) ∅
    | .inl k => isCollar_const (hA.isLocalDiffeomorphAt k)
        (fun x hx y hy h => (hA.eq_of_eq k k x hx y hy h).2) (fun b => hA.holomorphic _ k) _
    | .inr k =>
      have h := (A.comap θ).isCollar_incoming (.inr k)
      ⟨h.1, h.2.1, fun _ _ _ => False.elim⟩
  have hc : ∀ k, IsCollar Z.J (c k) ∅
    | .inl k => isCollar_const (hG.isLocalDiffeomorphAt k)
        (fun x hx y hy h => (hG.eq_of_eq k k x hx y hy h).2) (fun b => hG.holomorphic b k) _
    | .inr k =>
      have h := Z.isCollar_outgoing (.inr (e (.inr k)))
      ⟨h.1, h.2.1, fun _ _ _ => False.elim⟩
  have hS : ∀ b x, ∃ k z, a k b z = x := fun b x => by
    rcases hA.mem_range (ExtendedSimplex.map θ b) x with ⟨k, x, hx, rfl⟩ | ⟨k, z, rfl⟩
    exacts [⟨.inl k, ⟨x, hx⟩, rfl⟩, ⟨.inr k, z, rfl⟩]
  obtain ⟨j, hj, hjJ, hja⟩ := exists_desc_of_pieces ha hc hS (by
    rintro b (k | k) (k' | k') z w
    · exact ⟨fun h => by
        obtain ⟨rfl, h⟩ := hA.eq_of_eq k k' _ z.2 _ w.2 h
        exact congrArg (G k) h, fun h => by
        obtain ⟨rfl, h⟩ := hG.eq_of_eq k k' _ z.2 _ w.2 h
        exact congrArg (g k) h⟩
    · exact iff_of_false (hA.ne_incoming k _ z.2 k' _ w) (hG.ne_outgoing k z.2 (he k') b w)
    · exact iff_of_false (hA.ne_incoming k' _ w.2 k _ z).symm
        (hG.ne_outgoing k' w.2 (he k) b z).symm
    · by_cases hk : k = k'
      · subst hk
        exact ((ha (.inr k)).1.injective b).eq_iff.trans ((hc (.inr k)).1.injective b).eq_iff.symm
      · exact iff_of_false ((A.comap θ).incoming_ne (.inr k) (.inr k') (by simpa using hk) b z w)
          (Z.outgoing_ne (.inr (e (.inr k))) (.inr (e (.inr k'))) (by simpa using hk) b z w))
  refine ⟨j, ⟨⟨hj, fun b x v => ⟨0, 1, one_pos, ?_⟩, fun b x y hxy => ?_⟩, hjJ⟩,
    fun b k x hx => hja b (.inl k) ⟨x, hx⟩, fun b b' k z => ?_⟩
  · rw [zero_smul, one_smul, zero_add]
    exact hjJ b x v
  · obtain ⟨k, z, hz⟩ := hS b x.1
    have hy : c k b z = y := (hja b k z).symm.trans ((congrArg (j b) hz).trans hxy)
    rcases k with k | k
    · exact (label_eq_of_annulus (hG.isLocalDiffeomorphAt k) (fun z => (hG.eq_outgoing k b z).symm)
        z.2 hy).trans (label_eq_of_annulus (hA.isLocalDiffeomorphAt k)
          (hA.outgoing_closed k (ExtendedSimplex.map θ b)) z.2 hz).symm
    · refine (Z.label_outgoing (e (.inr k)) b z y hy.symm).trans
        (Eq.trans ?_ (A.label_incoming k _ z x hz.symm).symm)
      rw [(hA.src_eq_and_tgt_eq k).1, (hA.src_eq_and_tgt_eq k).2]
  · rw [Subsingleton.elim b' (ExtendedSimplex.map θ b)]
    exact hja b (.inr k) z

variable {γ : OpenBoundary L} {Z : OpenClosedFamily γ.1 β.1 n}
  {G : Fin α.numClosed → EuclideanHalfSpace 2 → Z.carrier}

/-- Surfaces without annuli have free boundaries, if the annuli are at rims. -/
theorem HasAnnuli.exists_mem_boundary (hG : HasAnnuli Z (fun k => .inr (e (.inl k))) G)
    (h : Z.toOpen.HasRims (range fun k => e (.inl k))) {x : Z.carrier} (hx : x ∈ hG.rest) :
    (connectedComponentIn (hG.rest : Set Z.carrier) x ∩ (𝓡∂ 2).boundary Z.carrier).Nonempty := by
  have b : ExtendedSimplex n := Classical.arbitrary _
  obtain ⟨y, hy, hy'⟩ := h.exists_boundary x
  refine ⟨y, hG.mem_connectedComponentIn hx (by_contra fun hyC => ?_) hy, y.2⟩
  obtain ⟨k, x', hx', -, hxy⟩ := hG.exists_of_notMem_rest hyC
  obtain ⟨z, w, hw, -, hw'⟩ := Z.toOpen.exists_mk_eq_side b (.inr (e (.inl k))) false
  exact hy' _ ⟨k, rfl⟩ ((mk_eq_mk_of_annulus (hG.isLocalDiffeomorphAt k) hx'
    (dilate_mem_annulus (by norm_num) z) hxy ((hG.eq_outgoing k b z).trans hw)).trans hw')

/-- **Cutting off annuli**: families of surfaces with constant holomorphic annuli at the boundaries
that come from closed ones are capped. -/
theorem HasAnnuli.exists_isComposite (hG : HasAnnuli Z (fun k => .inr (e (.inl k))) G)
    (h : Z.toOpen.HasRims (range fun k => e (.inl k))) (hA : IsCapping A e g)
    (θ : Fin (n + 1) → Fin (0 + 1)) :
    ∃ (X : OpenClosedFamily γ.1 α n) (i : X.carrier → Z.carrier) (j : _),
      OpenClosedFamily.IsComposite X (A.comap θ) Z (fun _ => i) j ∧ range i = hG.rest ∧
        ∀ k b z, i (X.outgoing k b z) = restOutgoing Z e G k b z := by
  obtain ⟨X, i, hi, hr, hin, hc⟩ := (hG.isBoundedPart (fun k => (hA.src_eq_and_tgt_eq k).1)
    fun k => (hA.src_eq_and_tgt_eq k).2).exists_family fun b x hx =>
      .inl (hG.exists_mem_boundary h hx)
  obtain ⟨j, hj, hjg, hjA⟩ := hG.exists_isEmbedding hA θ
  refine ⟨X, i, j, ⟨hi, hj, fun b z => ?_, fun b x y => ⟨fun hxy => ?_, ?_⟩,
    fun k b z => (hin b k z).symm, (OpenClosedFamily.forall_boundary β).2 fun k b z => ?_⟩, hr,
    fun k b => hc b k⟩
  · rw [hr, or_iff_not_imp_left]
    intro hz
    obtain ⟨k, x, hx, -, rfl⟩ := hG.exists_of_notMem_rest hz
    exact ⟨g k x, hjg b k x hx⟩
  · rcases hA.mem_range (ExtendedSimplex.map θ b) y with ⟨k, w, hw, rfl⟩ | ⟨k, z, rfl⟩
    · have hw8 : ‖w.1 - !₂[9, 0]‖ < 8 := by
        have hx := hr.le (mem_range_self x)
        rw [hxy, hjg b k w hw] at hx
        exact (hG.mem_rest_iff hw).1 hx
      refine ⟨.inl k, ⟨w, hw.1, hw8⟩, hi.1.1.injective b ?_, hA.incoming_closed k _ _⟩
      exact (hc b (.inl k) _).trans ((hjg b k w hw).symm.trans hxy.symm)
    · refine ⟨.inr k, z, hi.1.1.injective b ?_, rfl⟩
      exact (hc b (.inr k) z).trans ((hjA b _ k z).symm.trans hxy.symm)
  · rintro ⟨k | k, z, rfl, rfl⟩
    · refine (hc b (.inl k) z).trans ((hjg b k z.1
        (mem_annulus_of_norm_sub z.2.1 z.2.2.le)).symm.trans ?_)
      exact congrArg (j b) (hA.incoming_closed k _ z).symm
    · exact (hc b (.inr k) z).trans (hjA b _ k z).symm
  · obtain ⟨k | k, rfl⟩ := e.surjective k
    · refine (hG.eq_outgoing k b z).symm.trans ((hjg b k _ ?_).symm.trans
        (congrArg (j b) (hA.outgoing_closed k _ z).symm))
      exact dilate_mem_annulus (by norm_num) z
    · exact (hjA b _ k z).symm.trans (congrArg (j b) (hA.outgoing_open k _ z).symm)

end FurtherNotions.CircleCapping

end
