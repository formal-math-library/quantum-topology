/-
Claspers in hairpin charts may be crossed near the centres of their disk-leaves.
-/
import Canon.Bridge.Proofs.Clasper.CentredLeaves

/-!
# Squeezing the crossings of a disk-leaf

A link crosses each disk-leaf of a clasper in finitely many vertical segments. A change of the
chart of the disk-leaf, supported in a closed box that misses the hairpin and the joint, moves them
close to the axis. It keeps the region, the hairpins and the germs of their framing planes, so a
framed link carried onto the link of the new clasper is carried onto the link of the given one.

## Main results

* `Published3.Links.ClasperSurgery.exists_squeezingMap`: the change of coordinates.
* `Published3.Links.ClasperSurgery.exists_squeezed`: the clasper crossed close to its axes.
-/

noncomputable section

open Set Topology Filter Function
open scoped Manifold ContDiff

namespace Published3.Links.ClasperSurgery

open Canon Canon.Clasper
open Canon.UnknotTube (V)

/-- The map of space that acts on the first two coordinates by a map of the plane. -/
def planarMap (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : V) : V :=
  !₂[f !₂[p 0, p 1] 0, f !₂[p 0, p 1] 1, p 2]

/-- The maps of space over maps of the plane compose. -/
theorem planarMap_planarMap (f f' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (p : V) :
    planarMap f (planarMap f' p) = planarMap (f ∘ f') p := by
  have h : !₂[planarMap f' p 0, planarMap f' p 1] = f' !₂[p 0, p 1] := by
    ext i; fin_cases i <;> rfl
  show !₂[f !₂[planarMap f' p 0, planarMap f' p 1] 0, f !₂[planarMap f' p 0, planarMap f' p 1] 1,
    p 2] = _
  rw [h]
  rfl

/-- The map of space over a map of the plane is the identity where that map is. -/
theorem planarMap_eq_self {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {p : V}
    (h : f !₂[p 0, p 1] = !₂[p 0, p 1]) : planarMap f p = p := by
  show !₂[f !₂[p 0, p 1] 0, f !₂[p 0, p 1] 1, p 2] = p
  rw [h]
  ext i
  fin_cases i <;> rfl

/-- The map of space over a smooth map of the plane is smooth. -/
theorem contDiff_planarMap {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (planarMap f) := by
  have hπ : ContDiff ℝ ∞ fun p : V => (!₂[p 0, p 1] : EuclideanSpace ℝ (Fin 2)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact UnknotTube.contDiff_coord 0
    · exact UnknotTube.contDiff_coord 1
  have h := fun j => contDiff_euclidean.1 (hf.comp hπ) j
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact h 0
  · exact h 1
  · exact UnknotTube.contDiff_coord 2

/-- Finitely many points of the disc of the hairpin are moved close to the origin by a positive
embedding of space that keeps the vertical lines and fixes the outside of a box missing the hairpin
and the joint. -/
theorem exists_squeezingMap {P : Finset (ℝ × ℝ)}
    (hP : ∀ c ∈ P, c.1 ∈ Ioo (-1 / 2 : ℝ) 4 ∧ c.2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    ∃ (g : V → V) (P' : Finset (ℝ × ℝ)),
      IsPositiveEmbeddingOn (standardOrientation 3) univ g ∧ g '' slab = slab ∧
        (∀ c ∈ P', |c.1| < 1 / 4 ∧ |c.2| < 1 / 4) ∧
        (∀ p, (p 0, p 1) ∈ P' ↔ (g p 0, g p 1) ∈ P) ∧ ∃ b < 4, ∀ p ∉ centringBox b, g p = p := by
  classical
  obtain ⟨b, hb0, hb4, hbP⟩ : ∃ b : ℝ, 1 / 2 < b ∧ b < 4 ∧ ∀ c ∈ P, c.1 < b := by
    have h : ∀ᶠ b in 𝓝[<] (4 : ℝ), ∀ c ∈ P, c.1 < b := (eventually_all_finset P).2 fun c hc =>
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hP c hc).1.2)
    obtain ⟨b, h1, h2, h3⟩ := (h.and (Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 4 by norm_num))).exists
    exact ⟨b, h2, h3, h1⟩
  -- the plane map
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    {z | z 0 ∈ Ioo (-1 / 2 : ℝ) b ∧ z 1 ∈ Ioo (-1 / 2 : ℝ) (1 / 2)}
  have hRo : IsOpen R :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1))
  have hRc : Convex ℝ R := fun x hx y hy s t hs ht hst =>
    ⟨convex_Ioo (-1 / 2 : ℝ) b hx.1 hy.1 hs ht hst,
      convex_Ioo (-1 / 2 : ℝ) (1 / 2) hx.2 hy.2 hs ht hst⟩
  let t : P → ℝ := fun c => ((P.equivFin c : ℕ) : ℝ) / (4 * P.card)
  have ht : ∀ c, 0 ≤ t c ∧ t c < 1 / 4 := fun c => by
    have h1 : ((P.equivFin c : ℕ) : ℝ) < P.card := by exact_mod_cast (P.equivFin c).isLt
    have h2 : (0 : ℝ) ≤ (P.equivFin c : ℕ) := Nat.cast_nonneg _
    refine ⟨by positivity, ?_⟩
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have hti : Injective t := fun c c' h => by
    have h0 : (4 * P.card : ℝ) ≠ 0 := by
      have := (P.equivFin c).pos
      positivity
    have h1 : ((P.equivFin c : ℕ) : ℝ) = (P.equivFin c' : ℕ) := (div_left_inj' h0).1 h
    exact P.equivFin.injective (Fin.ext (by exact_mod_cast h1))
  obtain ⟨φ, hφ, hφfix, -⟩ := Manifold.exists_diffeomorph_forall_apply_eq_of_isPreconnected
    (I := 𝓡 2) (by simp) hRo hRc.isPreconnected (fun x _ => BoundarylessManifold.isInteriorPoint)
    (x := fun c => !₂[t c, 0]) (y := fun c : P => !₂[c.1.1, c.1.2])
    (fun c c' h => hti (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h))
    (fun c c' h => Subtype.ext (Prod.ext
      (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h)
      (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h)))
    (fun c => ⟨⟨show -1 / 2 < t c by linarith [(ht c).1], show t c < b by linarith [(ht c).2]⟩,
      by norm_num, by norm_num⟩)
    (fun c => ⟨⟨(hP c c.2).1.1, hbP c c.2⟩, (hP c c.2).2⟩)
  have hφ' : ∀ z ∉ R, φ.symm z = z := fun z hz => by
    conv_lhs => rw [← hφfix z hz]
    exact φ.symm_apply_apply z
  -- its product with the identity of the third coordinate
  set g := planarMap φ
  set g' := planarMap φ.symm
  have hgg : ∀ p, g (g' p) = p := fun p => (planarMap_planarMap ..).trans
    (planarMap_eq_self (φ.apply_symm_apply _))
  have hg'g : ∀ p, g' (g p) = p := fun p => (planarMap_planarMap ..).trans
    (planarMap_eq_self (φ.symm_apply_apply _))
  have hgs : ContDiff ℝ ∞ g := contDiff_planarMap (contMDiff_iff_contDiff.1 φ.contMDiff)
  have hg's : ContDiff ℝ ∞ g' := contDiff_planarMap (contMDiff_iff_contDiff.1 φ.symm.contMDiff)
  have hfix : ∀ p ∉ centringBox b, g p = p := fun p hp => planarMap_eq_self
    (hφfix _ fun h => hp ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2⟩)
  have hd : ∀ p, (fderiv ℝ g p).det ≠ 0 := fun p h0 => by
    have e : (fderiv ℝ g' (g p)).comp (fderiv ℝ g p) = ContinuousLinearMap.id ℝ V := by
      rw [← fderiv_comp p (hg's.differentiable (by simp) _) (hgs.differentiable (by simp) _),
        show g' ∘ g = id from funext hg'g, fderiv_id]
    have e' : LinearMap.det ((fderiv ℝ g' (g p)).toLinearMap ∘ₗ (fderiv ℝ g p).toLinearMap) = 1 :=
      (congrArg LinearMap.det (congrArg ContinuousLinearMap.toLinearMap e)).trans LinearMap.det_id
    rw [LinearMap.det_comp, show LinearMap.det (fderiv ℝ g p).toLinearMap = 0 from h0,
      mul_zero] at e'
    exact zero_ne_one e'
  have hfar : g =ᶠ[𝓝 (EuclideanSpace.single (0 : Fin 3) (9 : ℝ))] id := by
    filter_upwards [(isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).mem_nhds
      (show (5 : ℝ) < (EuclideanSpace.single (0 : Fin 3) (9 : ℝ) : V) 0 by simp; norm_num)]
      with p (hp : (5 : ℝ) < p 0)
    exact hfix p fun h => by linarith [h.1.2]
  refine ⟨g, P.attach.image fun c => (t c, 0), isPositiveEmbeddingOn_of_det_pos isOpen_univ
    hgs.contDiffOn (fun x _ y _ h => by rw [← hg'g x, h, hg'g]) (fun p _ => ⟨_,
      (hgs.differentiable (by simp) p).hasFDerivAt,
      det_fderiv_pos_of_eventuallyEq_id hgs hd hfar p⟩), ?_, fun c hc => ?_, fun p => ?_, b, hb4,
    hfix⟩
  · have hsub : ∀ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), (∀ z ∉ R, f z = z) →
        Injective f → MapsTo (planarMap f) slab slab := by
      intro f hf hinj p hp
      by_cases hm : !₂[p 0, p 1] ∈ R
      · have hm' : f !₂[p 0, p 1] ∈ R := by
          by_contra h
          exact h ((hinj (hf _ h)).symm ▸ hm)
        obtain ⟨⟨h0, h0'⟩, h1, h1'⟩ := hm'
        exact ⟨⟨by show -3 ≤ f !₂[p 0, p 1] 0; linarith, by show f !₂[p 0, p 1] 0 ≤ 6; linarith⟩,
          ⟨by show -2 ≤ f !₂[p 0, p 1] 1; linarith, by show f !₂[p 0, p 1] 1 ≤ 2; linarith⟩, hp.2.2⟩
      · rwa [planarMap_eq_self (hf _ hm)]
    exact Subset.antisymm (hsub φ hφfix φ.injective).image_subset fun p hp =>
      ⟨g' p, hsub φ.symm hφ' φ.symm.injective hp, hgg p⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(abs_of_nonneg (ht c).1).trans_lt (ht c).2, by norm_num⟩
  · constructor
    · intro h
      obtain ⟨c, -, hc⟩ := Finset.mem_image.1 h
      obtain ⟨h0, h1⟩ := Prod.mk.inj hc
      have e := hφ c
      rw [h0, h1] at e
      show (φ !₂[p 0, p 1] 0, φ !₂[p 0, p 1] 1) ∈ P
      rw [e]
      exact c.2
    · intro h
      have e : φ !₂[p 0, p 1] = φ !₂[t ⟨_, h⟩, 0] := by
        rw [hφ]
        ext i
        fin_cases i <;> rfl
      have e' := φ.injective e
      exact Finset.mem_image.2 ⟨⟨_, h⟩, Finset.mem_attach .., Prod.ext
        (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) e').symm
        (congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) e').symm⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- Changes of the charts of the disk-leaves of a clasper inside the discs of their hairpins. -/
structure IsLeafChange (G : Canon.GraphClasper o) (g : Fin G.numConstituents → V → V) : Prop where
  /-- A change of coordinates of space. -/
  embedding : ∀ v, IsPositiveEmbeddingOn (standardOrientation 3) univ (g v)
  /-- The box around the hairpin is kept. -/
  image_slab : ∀ v, g v '' slab = slab
  /-- The points near the hairpin and the joint are fixed. -/
  fixed : ∀ v, ∃ b < 4, ∀ p ∉ centringBox b, g v p = p
  /-- Other constituents keep their charts. -/
  eq_id : ∀ v, G.kind v ≠ .diskLeaf → g v = id

namespace IsLeafChange

variable {G : Canon.GraphClasper o} {g : Fin G.numConstituents → V → V} (h : IsLeafChange G g)

include h

/-- The part of the chart that belongs to the clasper is kept. -/
theorem image_region (v : Fin G.numConstituents) :
    g v '' (G.kind v).region = (G.kind v).region := by
  by_cases hk : G.kind v = .diskLeaf
  · rw [hk]
    exact h.image_slab v
  · rw [h.eq_id v hk, image_id]

/-- The points of the hairpins and joints are fixed. -/
theorem turn_fixed (v : Fin G.numConstituents) (j : Fin (G.kind v).numEnds) {p : V}
    (hp : p ∈ hairpin ∪ joint) : g v ((G.kind v).turn j p) = (G.kind v).turn j p := by
  by_cases hk : G.kind v = .diskLeaf
  · obtain ⟨b, hb, hfix⟩ := h.fixed v
    refine hfix _ ?_
    rw [ClasperModels.turn_eq_self (by rw [hk]; decide)]
    exact notMem_centringBox hb hp
  · rw [h.eq_id v hk]
    rfl

/-- The constituents of the clasper with changed charts lie where they were. -/
theorem image_comp_region (v : Fin G.numConstituents) :
    (G.constituentChart v ∘ g v) '' (G.kind v).region =
      G.constituentChart v '' (G.kind v).region := by
  rw [image_comp, h.image_region]

/-- The clasper with changed charts. -/
def clasper : Canon.GraphClasper o where
  numConstituents := G.numConstituents
  numEdges := G.numEdges
  kind := G.kind
  endEquiv := G.endEquiv
  constituentChart v := G.constituentChart v ∘ g v
  edgeChart := G.edgeChart
  constituentChart_isPositiveEmbeddingOn v := by
    by_cases hk : G.kind v = .diskLeaf
    · have hv : IsPositiveEmbeddingOn o univ (G.constituentChart v) := by
        simpa [hk, Constituent.domain] using G.constituentChart_isPositiveEmbeddingOn v
      rw [hk]
      exact (h.embedding v).comp_on isOpen_univ isOpen_univ (fun _ _ => mem_univ _) hv
    · rw [h.eq_id v hk]
      exact G.constituentChart_isPositiveEmbeddingOn v
  edgeChart_isPositiveEmbeddingOn := G.edgeChart_isPositiveEmbeddingOn
  constituents_disjoint v w hvw := by
    show Disjoint _ _
    rw [h.image_comp_region, h.image_comp_region]
    exact G.constituents_disjoint hvw
  edges_disjoint := G.edges_disjoint
  joined x := by
    obtain ⟨s, hs⟩ := G.joined x
    exact ⟨s, fun p hp => (congrArg _ (h.turn_fixed x.1 x.2 (.inr hp))).trans (hs p hp)⟩
  inter_subset v e := by
    rw [h.image_comp_region]
    refine (G.inter_subset v e).trans (iUnion_mono fun j => iUnion_mono fun _ => ?_)
    rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨_, mem_image_of_mem _ hp, congrArg _ (h.turn_fixed v j (.inr hp))⟩

/-- The clasper with changed charts has the same region. -/
theorem region_clasper : h.clasper.region = G.region :=
  congrArg (· ∪ _) (iUnion_congr h.image_comp_region)

/-- Near a point of a hairpin or of an edge a change of the chart at a disk-leaf moves nothing. -/
theorem exists_isOpen_fixed [T2Space M] (i : Fin G.numEdges × Bool) {x : M}
    (hx : x ∈ h.clasper.halfEdgeImage i hairpin) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ q ∈ slab, G.kind (G.endEquiv.symm i).1 = .diskLeaf →
      g (G.endEquiv.symm i).1 q ≠ q →
        (G.constituentChart (G.endEquiv.symm i).1 ∘ g (G.endEquiv.symm i).1) q ∉ U := by
  set v := (G.endEquiv.symm i).1
  by_cases hk : G.kind v = .diskLeaf
  swap
  · exact ⟨univ, isOpen_univ, mem_univ _, fun q _ hd => absurd hd hk⟩
  obtain ⟨b, hb, hfix⟩ := h.fixed v
  have hdom : ∀ q, q ∈ (G.kind v).domain := fun q => by rw [hk]; exact mem_univ q
  have hinj : Injective (G.constituentChart v ∘ g v) := fun q r e =>
    (h.clasper.constituentChart_isPositiveEmbeddingOn v).injOn (hdom _) (hdom _) e
  have hclosed : IsClosed ((G.constituentChart v ∘ g v) '' (slab ∩ centringBox b)) := by
    refine (IsCompact.image_of_continuousOn (isCompact_slab.inter_right ?_) ?_).isClosed
    · exact (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1))
    · exact (h.clasper.constituentChart_isPositiveEmbeddingOn v).2.1.continuousOn.mono
        fun q _ => hdom q
  refine ⟨_, hclosed.isOpen_compl, ?_, fun q hq _ hne hn => hn
    ⟨q, ⟨hq, not_not.1 fun hm => hne (hfix q hm)⟩, rfl⟩⟩
  have hturn : ∀ j q, (G.kind v).turn j q = q := fun j q =>
    ClasperModels.turn_eq_self (by rw [hk]; decide) j q
  rintro ⟨q, ⟨hq, hqb⟩, hqx⟩
  rcases hx with ⟨_, ⟨p, hp, rfl⟩, hpx⟩ | ⟨_, ⟨p, hp, rfl⟩, hpx⟩
  · have e : q = p := (hinj (hqx.trans hpx.symm)).trans (hturn _ p)
    exact notMem_centringBox hb (.inl hp) (e ▸ hqb)
  · obtain ⟨j, -, _, ⟨r, hr, rfl⟩, hrq⟩ := by
      simpa only [mem_iUnion] using h.clasper.inter_subset v i.1
        ⟨mem_image_of_mem (G.constituentChart v ∘ g v)
          (show q ∈ (G.kind v).region by rw [hk]; exact hq), hqx ▸ hpx ▸
            mem_image_of_mem _ (mem_iUnion.2 ⟨i.2, mem_image_of_mem _
              (hairpinBox_subset_slab (hairpin_bounds hp).1)⟩)⟩
    have e : q = r := (hinj hrq.symm).trans (hturn j r)
    exact notMem_centringBox hb (.inr hr) (e ▸ hqb)

/-- A framed link carried onto the link of the clasper with changed charts is carried onto the link
of the clasper. -/
theorem isCarriedLink [T2Space M] {κ : Type*} {Φ : M → M} {e : κ ≃ Fin G.numEdges × Bool}
    {τ : κ → Circle × ℂ → M} (hΦ : Continuous Φ)
    (hc : Canon.GraphClasper.IsCarriedLink h.clasper Φ e τ) : G.IsCarriedLink Φ e τ := by
  refine ⟨hc.link, fun i => ?_, fun i z => ?_⟩
  · rw [hc.core i]
    refine congrArg (· ∪ _) ((image_comp (G.constituentChart (G.endEquiv.symm (e i)).1)
      (g (G.endEquiv.symm (e i)).1) _).trans (congrArg _ ?_))
    rw [image_image]
    exact image_congr fun p hp => h.turn_fixed _ _ (.inl hp)
  · set v := (G.endEquiv.symm (e i)).1
    obtain ⟨U, hU, hxU, hout⟩ := h.exists_isOpen_fixed (e i) (x := Φ (τ i (z, 0)))
      (hc.core i ▸ ⟨z, rfl⟩)
    have hcont : Continuous fun t : ℝ => Φ (τ i (z, (t : ℂ))) :=
      hΦ.comp ((hc.link.tube i).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal))
    filter_upwards [hc.plane i z, hcont.continuousAt.eventually_mem
      (hU.mem_nhds (show Φ (τ i (z, ((0 : ℝ) : ℂ))) ∈ U by rwa [Complex.ofReal_zero]))]
      with t ht htU
    rcases ht with ⟨_, ⟨p, hp, rfl⟩, hpx⟩ | ht
    · refine Or.inl ⟨_, mem_image_of_mem _ hp, Eq.trans ?_ hpx⟩
      show G.constituentChart v _ = G.constituentChart v (g v _)
      refine congrArg _ ?_
      by_contra hne
      have hk : G.kind v = .diskLeaf := by_contra fun hk => hne (by rw [h.eq_id v hk]; rfl)
      have hturn : ∀ j, (G.kind v).turn j p = p := fun j =>
        ClasperModels.turn_eq_self (by rw [hk]; decide) j p
      refine hout _ ((hturn _).symm ▸ hp.1 : (G.kind v).turn _ p ∈ slab) hk (Ne.symm hne) ?_
      rw [← hpx] at htU
      exact htU
    · exact Or.inr ht

end IsLeafChange

/-- The charts of the disk-leaves of a clasper for a link may be changed so that the link crosses
them close to their axes. -/
theorem exists_squeezed {G : Canon.GraphClasper o} {γ : Set M} (hG : G.IsFor γ) :
    ∃ (g : Fin G.numConstituents → V → V) (h : IsLeafChange G g), h.clasper.IsFor γ ∧
      ∀ v, G.kind v = .diskLeaf → ∃ P : Finset (ℝ × ℝ), (∀ c ∈ P, |c.1| < 1 / 4 ∧ |c.2| < 1 / 4) ∧
        h.clasper.DiskLeafMeets γ v P := by
  have hcg : ∀ v, ∃ (g : V → V) (P : Finset (ℝ × ℝ)),
      IsPositiveEmbeddingOn (standardOrientation 3) univ g ∧ g '' slab = slab ∧
        (∃ b < 4, ∀ p ∉ centringBox b, g p = p) ∧ (G.kind v ≠ .diskLeaf → g = id) ∧
          (∀ c ∈ P, |c.1| < 1 / 4 ∧ |c.2| < 1 / 4) ∧ (G.kind v = .diskLeaf →
            ∀ p ∈ slab, G.constituentChart v (g p) ∈ γ ↔ (p 0, p 1) ∈ P) := by
    intro v
    by_cases hk : G.kind v = .diskLeaf
    · obtain ⟨P, hP⟩ := (hG.2 v).1 hk
      obtain ⟨g, P', hg, hgs, hP', hgP, hb⟩ := exists_squeezingMap hP.1
      exact ⟨g, P', hg, hgs, hb, fun hn => absurd hk hn, hP', fun _ p hp =>
        (hP.2 (g p) (hgs ▸ mem_image_of_mem g hp)).trans (hgP p).symm⟩
    · exact ⟨id, ∅, isPositiveEmbeddingOn_of_det_pos isOpen_univ contDiffOn_id injective_id.injOn
        fun p _ => ⟨_, hasFDerivAt_id p, by simp⟩, image_id _, ⟨0, by norm_num, fun _ _ => rfl⟩,
        fun _ => rfl, by simp, fun h => absurd h hk⟩
  choose g P hg hgs hb hid hP hgP using hcg
  have h : IsLeafChange G g := ⟨hg, hgs, hb, hid⟩
  have hm : ∀ v, G.kind v = .diskLeaf → h.clasper.DiskLeafMeets γ v (P v) := fun v hk =>
    ⟨fun c hc => by
      obtain ⟨h0, h1⟩ := hP v c hc
      rw [abs_lt] at h0 h1
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, hgP v hk⟩
  exact ⟨g, h, ⟨hG.1, fun v => ⟨fun hk => ⟨_, hm v hk⟩, fun hk =>
    (congrArg (Disjoint · γ) (h.image_comp_region v)).mpr ((hG.2 v).2 hk)⟩⟩, fun v hk =>
      ⟨P v, hP v, hm v hk⟩⟩

end Published3.Links.ClasperSurgery
