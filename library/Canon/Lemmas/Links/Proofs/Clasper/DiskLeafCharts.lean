import Canon.Bridge.Proofs.Clasper.CentredLeaves

/-!
# Gathering the crossings of a disk-leaf

A link crosses a disk-leaf of `Canon.GraphClasper` in vertical segments over finitely many points of
a long rectangle, and a disk-leaf of `Clasper.GraphClasper` in vertical segments over points of a
small disc.  A change of the chart of the disk-leaf, supported in a closed box that misses the
hairpin and the joint, gathers the segments near the axis.  The constituents, the edges, the region
and the framed link of the clasper stay the same.

## Main results

* `Published.Links.Clasper.exists_gatheringMap`: the change of coordinates.
* `Published.Links.Clasper.exists_gathered`: the clasper in the new charts.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Published.Links.Clasper

open Canon Canon.Clasper
open Canon.UnknotTube (V)

/-- The plane of the hairpin. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The projection of space to the plane of the hairpin. -/
def toPlane (p : V) : Plane := !₂[p 0, p 1]

/-- The map of space which moves the vertical lines as a map moves the points of the plane. -/
def liftPlane (f : Plane → Plane) (p : V) : V := !₂[f (toPlane p) 0, f (toPlane p) 1, p 2]

theorem toPlane_liftPlane (f : Plane → Plane) (p : V) :
    toPlane (liftPlane f p) = f (toPlane p) := by
  ext i; fin_cases i <;> rfl

theorem liftPlane_liftPlane {f g : Plane → Plane} (h : ∀ z, f (g z) = z) (p : V) :
    liftPlane f (liftPlane g p) = p := by
  show !₂[f (toPlane (liftPlane g p)) 0, f (toPlane (liftPlane g p)) 1, p 2] = p
  rw [toPlane_liftPlane, h]
  ext i; fin_cases i <;> rfl

theorem liftPlane_eq_self {f : Plane → Plane} {p : V} (h : f (toPlane p) = toPlane p) :
    liftPlane f p = p := by
  show !₂[f (toPlane p) 0, f (toPlane p) 1, p 2] = p
  rw [h]
  ext i; fin_cases i <;> rfl

theorem contDiff_toPlane : ContDiff ℝ ∞ toPlane := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [contDiff_euclidean.1 contDiff_id 0, contDiff_euclidean.1 contDiff_id 1]

theorem contDiff_liftPlane {f : Plane → Plane} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (liftPlane f) := by
  have h := contDiff_euclidean.1 (hf.comp contDiff_toPlane)
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  exacts [h 0, h 1, contDiff_euclidean.1 contDiff_id 2]

/-- A diffeomorphism of the plane that fixes the outside of an open rectangle gives a positive
embedding of space that keeps the box of the hairpin. -/
theorem isPositiveEmbeddingOn_liftPlane (φ : Plane ≃ₘ⟮𝓡 2, 𝓡 2⟯ Plane) {b : ℝ} (hb : b < 4)
    (hφ : ∀ z, ¬(z 0 ∈ Ioo (-1 / 2 : ℝ) b ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) → φ z = z) :
    IsPositiveEmbeddingOn (standardOrientation 3) univ (liftPlane φ) ∧
      liftPlane φ '' slab = slab ∧ ∀ p ∉ centringBox b, liftPlane φ p = p := by
  have hgg : ∀ p, liftPlane φ (liftPlane φ.symm p) = p := liftPlane_liftPlane φ.apply_symm_apply
  have hg'g : ∀ p, liftPlane φ.symm (liftPlane φ p) = p := liftPlane_liftPlane φ.symm_apply_apply
  have hgs := contDiff_liftPlane (contMDiff_iff_contDiff.1 φ.contMDiff)
  have hg's := contDiff_liftPlane (contMDiff_iff_contDiff.1 φ.symm.contMDiff)
  have hfix : ∀ p ∉ centringBox b, liftPlane φ p = p := fun p hp =>
    liftPlane_eq_self (hφ _ fun h => hp ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩)
  have hd : ∀ p, (fderiv ℝ (liftPlane φ) p).det ≠ 0 := fun p h0 => by
    have e : (fderiv ℝ (liftPlane φ.symm) (liftPlane φ p)).comp (fderiv ℝ (liftPlane φ) p) =
        ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp p (hg's.differentiable (by simp) _) (hgs.differentiable (by simp) _),
        show liftPlane φ.symm ∘ liftPlane φ = id from funext hg'g, fderiv_id]
    have e' := congrArg (fun L : V →L[ℝ] V => LinearMap.det L.toLinearMap) e
    refine zero_ne_one (α := ℝ) (Eq.trans ?_ (e'.trans LinearMap.det_id))
    exact ((LinearMap.det_comp _ _).trans (by rw [show LinearMap.det
      (fderiv ℝ (liftPlane φ) p).toLinearMap = 0 from h0, mul_zero])).symm
  have hfar : liftPlane φ =ᶠ[𝓝 (EuclideanSpace.single (0 : Fin 3) (9 : ℝ))] id := by
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show (5 : ℝ) < (EuclideanSpace.single (0 : Fin 3) (9 : ℝ) : V) 0 by simp; norm_num)]
      with p (hp : (5 : ℝ) < p 0)
    exact hfix p fun h => by linarith [h.1.2]
  have hslab : ∀ ψ : Plane ≃ Plane,
      (∀ z, ¬(z 0 ∈ Ioo (-1 / 2 : ℝ) b ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) → ψ z = z) →
      MapsTo (liftPlane ψ) slab slab := fun ψ hψ p hp => by
    by_cases hm : toPlane p 0 ∈ Ioo (-1 / 2 : ℝ) b ∧ toPlane p 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)
    · obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ : ψ (toPlane p) 0 ∈ Ioo (-1 / 2 : ℝ) b ∧
          ψ (toPlane p) 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := by
        by_contra h
        exact h ((ψ.injective (hψ _ h)).symm ▸ hm)
      exact ⟨⟨by show -3 ≤ ψ (toPlane p) 0; linarith, by show ψ (toPlane p) 0 ≤ 6; linarith⟩,
        ⟨by show -2 ≤ ψ (toPlane p) 1; linarith, by show ψ (toPlane p) 1 ≤ 2; linarith⟩, hp.2.2⟩
    · rwa [liftPlane_eq_self (hψ _ hm)]
  refine ⟨isPositiveEmbeddingOn_of_det_pos isOpen_univ hgs.contDiffOn
    (fun x _ y _ h => by rw [← hg'g x, h, hg'g]) (fun p _ => ⟨_,
      (hgs.differentiable (by simp) p).hasFDerivAt,
      det_fderiv_pos_of_eventuallyEq_id hgs hd hfar p⟩),
    Subset.antisymm (hslab φ.toEquiv hφ).image_subset fun p hp =>
      ⟨_, hslab φ.toEquiv.symm (fun z hz => ?_) hp, hgg p⟩, hfix⟩
  exact φ.toEquiv.symm_apply_eq.2 (hφ z hz).symm

/-- Finitely many points of the disc of the hairpin are gathered near the origin by a positive
embedding of space that keeps the vertical lines and fixes the outside of a box missing the
hairpin and the joint. -/
theorem exists_gatheringMap {P : Finset (ℝ × ℝ)}
    (hP : ∀ a ∈ P, a.1 ∈ Ioo (-1 / 2 : ℝ) 4 ∧ a.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ∃ (g : V → V) (Q : Finset (ℝ × ℝ)), IsPositiveEmbeddingOn (standardOrientation 3) univ g ∧
      g '' slab = slab ∧ Q.card = P.card ∧ (∀ a ∈ Q, a.1 ∈ Ioo (0 : ℝ) (1 / 4) ∧ a.2 = 0) ∧
      (∀ p, (g p 0, g p 1) ∈ P ↔ (p 0, p 1) ∈ Q) ∧ ∃ b < 4, ∀ p ∉ centringBox b, g p = p := by
  classical
  obtain ⟨b, hb1, hb4, hbP⟩ : ∃ b : ℝ, 1 < b ∧ b < 4 ∧ ∀ a ∈ P, a.1 < b := by
    obtain ⟨b, hb, hb4⟩ := exists_between (a₁ := (insert 1 (P.image Prod.fst)).max' (by simp))
      (a₂ := (4 : ℝ)) ((Finset.max'_lt_iff _ _).2 fun y hy => by
        rcases Finset.mem_insert.1 hy with rfl | hy
        · norm_num
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
          exact (hP a ha).1.2)
    have h := (Finset.max'_lt_iff _ _).1 hb
    exact ⟨b, h 1 (Finset.mem_insert_self _ _), hb4, fun a ha =>
      h _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha))⟩
  let R : Set Plane := {z | z 0 ∈ Ioo (-1 / 2 : ℝ) b ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  have hRo : IsOpen R := (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hRc : Convex ℝ R := fun x hx y hy s t hs ht hst =>
    ⟨convex_Ioo (-1 / 2 : ℝ) b hx.1 hy.1 hs ht hst,
      convex_Ioo (-1 / 2 : ℝ) (1 / 2) hx.2 hy.2 hs ht hst⟩
  -- the new crossings, on the first axis
  let s : P → ℝ := fun a => ((P.equivFin a : ℕ) + 1 : ℝ) / (4 * (P.card + 1))
  have hs : ∀ a, s a ∈ Ioo (0 : ℝ) (1 / 4) := fun a => by
    have h : ((P.equivFin a : ℕ) : ℝ) < P.card := by exact_mod_cast (P.equivFin a).2
    refine ⟨by positivity, ?_⟩
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hsi : Injective s := fun a a' h => by
    have h' := (div_left_inj' (by positivity)).1 h
    exact P.equivFin.injective (Fin.ext (by exact_mod_cast add_right_cancel h'))
  obtain ⟨φ, hφ, hφR, -, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (M := Plane) (by simp) hRo hRc.isPreconnected
    (fun x _ => BoundarylessManifold.isInteriorPoint) (x := fun a : P => (!₂[s a, 0] : Plane))
    (y := fun a : P => (!₂[a.1.1, a.1.2] : Plane))
    (fun a a' h => hsi (by simpa using congrArg (fun z : Plane => z 0) h))
    (fun a a' h => Subtype.ext (Prod.ext (by simpa using congrArg (fun z : Plane => z 0) h)
      (by simpa using congrArg (fun z : Plane => z 1) h)))
    (fun a => ⟨⟨by simp; linarith [(hs a).1], by simp; linarith [(hs a).2]⟩, by norm_num⟩)
    (fun a => ⟨⟨by simpa using (hP _ a.2).1.1, by simpa using hbP _ a.2⟩, by
      simpa using (hP _ a.2).2⟩)
  obtain ⟨h1, h2, h3⟩ := isPositiveEmbeddingOn_liftPlane φ hb4 hφR
  refine ⟨liftPlane φ, P.attach.image fun a => (s a, 0), h1, h2, ?_, ?_, fun p => ?_, b, hb4, h3⟩
  · rw [Finset.card_image_of_injective _ fun a a' h => hsi (congrArg Prod.fst h),
      Finset.card_attach]
  · intro a ha
    obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨hs a', rfl⟩
  · have key : ∀ a : P, φ (toPlane p) = !₂[a.1.1, a.1.2] ↔ toPlane p = !₂[s a, 0] := fun a => by
      rw [← hφ a]; exact φ.injective.eq_iff
    have h0 : ∀ (z : Plane) (x y : ℝ), z = !₂[x, y] ↔ z 0 = x ∧ z 1 = y := fun z x y =>
      ⟨fun h => by simp [h], fun h => by ext i; fin_cases i <;> [exact h.1; exact h.2]⟩
    constructor
    · intro hp
      have h := (key ⟨_, hp⟩).1 ((h0 _ _ _).2 ⟨rfl, rfl⟩)
      exact Finset.mem_image.2 ⟨⟨_, hp⟩, Finset.mem_attach _ _,
        Prod.ext ((h0 _ _ _).1 h).1.symm ((h0 _ _ _).1 h).2.symm⟩
    · intro hp
      obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hp
      have h := (h0 _ _ _).1 ((key a).2 ((h0 _ _ _).2
        ⟨(congrArg Prod.fst ha).symm, (congrArg Prod.snd ha).symm⟩))
      have e : (liftPlane φ p 0, liftPlane φ p 1) = a.1 := Prod.ext h.1 h.2
      rw [e]
      exact a.2

/-- A change of the chart of a constituent: the identity, or at a disk-leaf a positive embedding
that keeps the box of the hairpin and fixes the outside of a box missing the hairpin and the
joint. -/
structure IsRecharting (k : Constituent) (g : V → V) : Prop where
  isPositiveEmbeddingOn : IsPositiveEmbeddingOn (standardOrientation 3) univ g
  image_slab : g '' slab = slab
  exists_fixed : ∃ b < 4, ∀ p ∉ centringBox b, g p = p
  eq_id : k ≠ .diskLeaf → g = id

namespace IsRecharting

variable {k : Constituent} {g : V → V} (h : IsRecharting k g)

include h

theorem image_region : g '' k.region = k.region := by
  by_cases hk : k = .diskLeaf
  · rw [hk]; exact h.image_slab
  · rw [h.eq_id hk, image_id]

theorem apply_turn (j : Fin k.numEnds) {p : V} (hp : p ∈ hairpin ∪ joint) :
    g (k.turn j p) = k.turn j p := by
  by_cases hk : k = .diskLeaf
  · obtain ⟨b, hb, hfix⟩ := h.exists_fixed
    rw [ClasperModels.turn_eq_self (by rw [hk]; decide)]
    exact hfix _ (notMem_centringBox hb hp)
  · rw [h.eq_id hk]; rfl

end IsRecharting

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} (G : GraphClasper o) {g : Fin G.numConstituents → V → V}
  (h : ∀ v, IsRecharting (G.kind v) (g v))

/-- A graph clasper with other charts at its disk-leaves. -/
def rechart : GraphClasper o where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.kind
  endEquiv := G.endEquiv
  constituentChart v := G.constituentChart v ∘ g v
  edgeChart := G.edgeChart
  constituentChart_isPositiveEmbeddingOn v := by
    by_cases hk : G.kind v = .diskLeaf
    · have hv := G.constituentChart_isPositiveEmbeddingOn v
      rw [hk] at hv ⊢
      exact (h v).isPositiveEmbeddingOn.comp_on isOpen_univ isOpen_univ (fun _ _ => mem_univ _) hv
    · rw [(h v).eq_id hk]
      exact G.constituentChart_isPositiveEmbeddingOn v
  edgeChart_isPositiveEmbeddingOn := G.edgeChart_isPositiveEmbeddingOn
  constituents_disjoint v w hvw := by
    simp only [image_comp, (h _).image_region]
    exact G.constituents_disjoint hvw
  edges_disjoint := G.edges_disjoint
  joined x := by
    obtain ⟨s, hs⟩ := G.joined x
    exact ⟨s, fun p hp => (congrArg _ ((h x.1).apply_turn x.2 (.inr hp))).trans (hs p hp)⟩
  inter_subset v e := by
    rw [image_comp, (h v).image_region]
    refine (G.inter_subset v e).trans (iUnion_mono fun j => iUnion_mono fun _ => ?_)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hp, congrArg _ ((h v).apply_turn j (.inr hp))⟩

theorem halfEdgeImage_rechart (i : Fin G.numEdges × Bool) {S : Set V} (hS : S ⊆ hairpin ∪ joint) :
    (rechart G h).halfEdgeImage i S = G.halfEdgeImage i S := by
  refine congrArg (· ∪ _) ?_
  show (G.constituentChart (G.endEquiv.symm i).1 ∘ g (G.endEquiv.symm i).1) ''
    ((G.kind (G.endEquiv.symm i).1).turn (G.endEquiv.symm i).2 '' S) = _
  rw [image_comp, image_image (g _)]
  exact congrArg _ (image_congr fun p hp => (h _).apply_turn _ (hS hp))

include h in
/-- The points moved in the chart of a disk-leaf stay away from the hairpins. -/
theorem exists_isOpen_mem_of_mem_halfEdgeImage [T2Space M] {i : Fin G.numEdges × Bool} {x : M}
    (hx : x ∈ G.halfEdgeImage i hairpin) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ p ∈ slab, g (G.endEquiv.symm i).1 p ≠ p →
      G.constituentChart (G.endEquiv.symm i).1 (g (G.endEquiv.symm i).1 p) ∉ U := by
  rw [← halfEdgeImage_rechart G h i subset_union_left] at hx
  set v := (G.endEquiv.symm i).1
  by_cases hk : G.kind v = .diskLeaf
  swap
  · exact ⟨univ, isOpen_univ, mem_univ _, fun p _ hp => (hp (by rw [(h v).eq_id hk]; rfl)).elim⟩
  obtain ⟨b, hb, hfix⟩ := (h v).exists_fixed
  have hemb := (rechart G h).constituentChart_isPositiveEmbeddingOn v
  have hdom : ((rechart G h).kind v).domain = univ := by
    show (G.kind v).domain = univ
    rw [hk]; rfl
  rw [hdom] at hemb
  have hinj : ∀ {p q}, (rechart G h).constituentChart v p = (rechart G h).constituentChart v q →
      p = q := fun e => hemb.injOn (mem_univ _) (mem_univ _) e
  have hturn : ∀ (j : Fin (G.kind v).numEnds) p, (G.kind v).turn j p = p := fun j p =>
    ClasperModels.turn_eq_self (by rw [hk]; decide) j p
  have hclosed : IsClosed ((rechart G h).constituentChart v '' (slab ∩ centringBox b)) := by
    refine (IsCompact.image_of_continuousOn (isCompact_slab.inter_right ?_)
      (hemb.2.1.continuousOn.mono (subset_univ _))).isClosed
    exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
  refine ⟨_, hclosed.isOpen_compl, ?_, fun p hp hne hn => hn
    ⟨p, ⟨hp, not_not.1 fun hm => hne (hfix _ hm)⟩, rfl⟩⟩
  rintro ⟨q, ⟨hq, hqb⟩, rfl⟩
  rcases hx with ⟨_, ⟨p, hp, rfl⟩, hpx⟩ | ⟨_, ⟨p, hp, rfl⟩, hpx⟩
  · have e := (hinj hpx).symm.trans (hturn _ p)
    exact notMem_centringBox hb (.inl hp) (e ▸ hqb)
  · have hmem : (rechart G h).constituentChart v q ∈
        (rechart G h).constituentChart v '' ((rechart G h).kind v).region ∩
          (rechart G h).edgeChart i.1 '' edgeRegion := by
      refine ⟨mem_image_of_mem _ ?_, hpx ▸ mem_image_of_mem _ (mem_iUnion.2 ⟨i.2,
        mem_image_of_mem _ (hairpinBox_subset_slab (hairpin_bounds hp).1)⟩)⟩
      show q ∈ (G.kind v).region
      rw [hk]
      exact hq
    obtain ⟨j, -, _, ⟨r, hr, rfl⟩, hrq⟩ := by
      simpa only [mem_iUnion] using (rechart G h).inter_subset v i.1 hmem
    have e := (hinj hrq).symm.trans (hturn j r)
    exact notMem_centringBox hb (.inr hr) (e ▸ hqb)

/-- A framed link carried onto the link of the clasper in the new charts is carried onto the link
of the clasper. -/
theorem isCarriedLink_of_rechart [T2Space M] {κ : Type*} {Φ : M → M} (hΦ : Continuous Φ)
    {e : κ ≃ Fin G.numEdges × Bool} {τ : κ → Circle × ℂ → M}
    (hc : (rechart G h).IsCarriedLink Φ e τ) : G.IsCarriedLink Φ e τ := by
  refine ⟨hc.link, fun i => (hc.core i).trans (halfEdgeImage_rechart G h _ subset_union_left),
    fun i z => ?_⟩
  have hcore : Φ (τ i (z, ((0 : ℝ) : ℂ))) ∈ G.halfEdgeImage (e i) hairpin := by
    rw [← halfEdgeImage_rechart G h _ subset_union_left, Complex.ofReal_zero]
    exact (hc.core i).subset ⟨z, rfl⟩
  obtain ⟨U, hU, hxU, hout⟩ := exists_isOpen_mem_of_mem_halfEdgeImage G h hcore
  have hcont : Continuous fun t : ℝ => Φ (τ i (z, (t : ℂ))) :=
    hΦ.comp ((hc.link.tube i).isOpenEmbedding.continuous.comp
      (continuous_const.prodMk Complex.continuous_ofReal))
  filter_upwards [hc.plane i z, hcont.continuousAt.eventually_mem (hU.mem_nhds hxU)] with t ht htU
  rcases ht with ⟨_, ⟨p, hp, rfl⟩, hpx⟩ | ht
  · refine Or.inl ⟨_, mem_image_of_mem _ hp, Eq.trans (congrArg _ ?_) hpx⟩
    by_contra hne
    have hk : G.kind (G.endEquiv.symm (e i)).1 = .diskLeaf :=
      by_contra fun hk => hne (congrFun ((h _).eq_id hk) _).symm
    refine hout _ ?_ (Ne.symm hne) (hpx ▸ htU)
    rw [ClasperModels.turn_eq_self (by rw [hk]; decide)]
    exact hp.1
  · exact Or.inr ht

theorem region_rechart : (rechart G h).region = G.region :=
  congrArg (· ∪ _) (iUnion_congr fun v => by
    show (G.constituentChart v ∘ g v) '' (G.kind v).region = _
    rw [image_comp, (h v).image_region])

/-- The points over which a set crosses a disk-leaf are determined by it. -/
theorem eq_of_diskLeafMeets {γ : Set M} {v : Fin G.numConstituents} {P Q : Finset (ℝ × ℝ)}
    (hP : G.DiskLeafMeets γ v P) (hQ : G.DiskLeafMeets γ v Q) : P = Q := by
  have key : ∀ {P : Finset (ℝ × ℝ)}, G.DiskLeafMeets γ v P → ∀ a : ℝ × ℝ, a ∈ P ↔
      !₂[a.1, a.2, 0] ∈ slab ∧ G.constituentChart v !₂[a.1, a.2, 0] ∈ γ := by
    refine fun {P} h a => ⟨fun ha => ?_, fun ha => by simpa using (h.2 _ ha.1).1 ha.2⟩
    obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := h.1 a ha
    have hs : (!₂[a.1, a.2, 0] : V) ∈ slab :=
      ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩, by simp⟩
    exact ⟨hs, (h.2 _ hs).2 (by simpa using ha)⟩
  exact Finset.ext fun a => (key hP a).trans (key hQ a).symm

/-- The charts of the disk-leaves of a clasper for a set can be changed so that the set crosses each
disk-leaf in vertical segments near its axis. -/
theorem exists_gathered {γ : Set M} (hG : G.IsFor γ) :
    ∃ (g : Fin G.numConstituents → V → V) (h : ∀ v, IsRecharting (G.kind v) (g v)),
      (rechart G h).IsFor γ ∧ ∀ v, G.kind v = .diskLeaf → ∃ P Q : Finset (ℝ × ℝ),
        G.DiskLeafMeets γ v P ∧ (rechart G h).DiskLeafMeets γ v Q ∧ Q.card = P.card ∧
          ∀ a ∈ Q, a.1 ∈ Ioo (0 : ℝ) (1 / 4) ∧ a.2 = 0 := by
  have hg : ∀ v, ∃ g : V → V, IsRecharting (G.kind v) g ∧ (G.kind v = .diskLeaf →
      ∃ P Q : Finset (ℝ × ℝ), G.DiskLeafMeets γ v P ∧ Q.card = P.card ∧
        (∀ a ∈ Q, a.1 ∈ Ioo (0 : ℝ) (1 / 4) ∧ a.2 = 0) ∧
        ∀ p ∈ slab, G.constituentChart v (g p) ∈ γ ↔ (p 0, p 1) ∈ Q) := by
    intro v
    by_cases hk : G.kind v = .diskLeaf
    · obtain ⟨P, hP⟩ := (hG.2 v).1 hk
      obtain ⟨g, Q, hg, hgs, hcard, hQ, hPQ, hfix⟩ := exists_gatheringMap hP.1
      exact ⟨g, ⟨hg, hgs, hfix, fun hn => absurd hk hn⟩, fun _ => ⟨P, Q, hP, hcard, hQ, fun p hp =>
        (hP.2 _ (hgs ▸ mem_image_of_mem g hp)).trans (hPQ p)⟩⟩
    · exact ⟨id, ⟨isPositiveEmbeddingOn_of_det_pos isOpen_univ contDiffOn_id injective_id.injOn
        fun p _ => ⟨_, hasFDerivAt_id p, by simp⟩, image_id _, ⟨0, by norm_num, fun _ _ => rfl⟩,
        fun _ => rfl⟩, fun h => absurd h hk⟩
  choose g h hγ using hg
  have hmeets : ∀ v, G.kind v = .diskLeaf → ∃ P Q : Finset (ℝ × ℝ),
      G.DiskLeafMeets γ v P ∧ (rechart G h).DiskLeafMeets γ v Q ∧ Q.card = P.card ∧
        ∀ a ∈ Q, a.1 ∈ Ioo (0 : ℝ) (1 / 4) ∧ a.2 = 0 := fun v hv => by
    obtain ⟨P, Q, hP, hcard, hQ, hQγ⟩ := hγ v hv
    refine ⟨P, Q, hP, ⟨fun a ha => ?_, hQγ⟩, hcard, hQ⟩
    obtain ⟨⟨h0, h0'⟩, h1⟩ := hQ a ha
    exact ⟨⟨by linarith, by linarith⟩, by rw [h1]; norm_num⟩
  refine ⟨g, h, ⟨hG.1, fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩, hmeets⟩
  · obtain ⟨-, Q, -, hQ, -⟩ := hmeets v hv
    exact ⟨Q, hQ⟩
  · show Disjoint ((G.constituentChart v ∘ g v) '' (G.kind v).region) γ
    rw [image_comp, (h v).image_region]
    exact (hG.2 v).2 hv

end Published.Links.Clasper
