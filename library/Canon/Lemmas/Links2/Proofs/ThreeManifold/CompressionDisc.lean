import Canon.Lemmas.Links2.Proofs.ThreeManifold.EllipticCoordinates
import Canon.Lemmas.Links2.Proofs.ThreeManifold.HalfDisc
import Canon.Lemmas.Topology.CompactMoebiusBand
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.NotchBand

/-!
# Notches and boundary compression discs

A carving of a 3-manifold has a compact surface with a band, and the two sides of the band are two
parallel copies of the surface.  A notch of the carving, `Canon.Carving.Notch`, is a slab in the
rest of the manifold that is a thickened boundary compression disc for the two sides,
`Published2.BoundaryCompression.IsCompressionDisc`.

## Main results

* `Published2.Links.ThreeManifold.exists_isCompressionDisc`: the slab of a notch is such a disc.
* `Published2.Links.ThreeManifold.nonempty_notch_iff`: there is a notch just when there is such a
  disc.
-/

open Canon Carving Set Topology
open scoped NNReal unitInterval

noncomputable section

namespace Published2.Links.ThreeManifold

variable {W : Type} [TopologicalSpace W] {K : Carving W} (n : K.Notch)

/-- The part of the half-space that is mapped to the frame of a notch. -/
private def frameDomain : Set (EuclideanHalfSpace 3) :=
  {y | |(elliptic.symm y).1.2| < 2 ∧ (elliptic.symm y).2 < 3}

/-- The frame of the notch in elliptic coordinates. -/
private def frameChart (y : EuclideanHalfSpace 3) : W :=
  n.frameMap ((((elliptic.symm y).1.1 : ℝ) + 1) / 2, (elliptic.symm y).1.2,
    2 - ((elliptic.symm y).2 : ℝ))

private theorem mem_notchFrame {y : EuclideanHalfSpace 3} (hy : y ∈ frameDomain) :
    ((((elliptic.symm y).1.1 : ℝ) + 1) / 2, (elliptic.symm y).1.2,
      2 - ((elliptic.symm y).2 : ℝ)) ∈ notchFrame := by
  obtain ⟨p, rfl⟩ := elliptic.surjective y
  rw [frameDomain, mem_ofPred_eq, elliptic.symm_apply_apply] at hy
  rw [elliptic.symm_apply_apply]
  have h3 : (p.2 : ℝ) < 3 := hy.2
  refine ⟨⟨by linarith [p.1.1.2.1], by linarith [p.1.1.2.2]⟩, ?_⟩
  rcases le_total (2 - (p.2 : ℝ)) 1 with h | h
  · exact .inl ⟨by linarith [hy.1], abs_le.2 ⟨by linarith, h⟩⟩
  · exact .inr ⟨hy.1.le, h, by linarith [p.2.coe_nonneg]⟩

private theorem isOpen_frameDomain : IsOpen frameDomain :=
  (isOpen_lt (f := fun y => |(elliptic.symm y).1.2|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun y => (elliptic.symm y).2) (by fun_prop) continuous_const)

private theorem continuousOn_frameChart : ContinuousOn (frameChart n) frameDomain :=
  n.continuousOn_frameMap.comp (by fun_prop) fun _ => mem_notchFrame

private theorem injOn_frameChart : InjOn (frameChart n) frameDomain := fun y hy z hz h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (n.injOn_frameMap (mem_notchFrame hy) (mem_notchFrame hz) h)
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h2
  refine elliptic.symm.injective (Prod.ext (Prod.ext (Subtype.ext ?_) h2) (NNReal.eq ?_))
  · linarith
  · linarith

private theorem frameChart_mem_boundary_iff {y : EuclideanHalfSpace 3} (hy : y ∈ frameDomain) :
    frameChart n y ∈ manifoldBoundary 3 W ↔ y.1 0 = 0 := by
  refine (n.frameMap_mem_boundary_iff (mem_notchFrame hy)).trans ?_
  obtain ⟨p, rfl⟩ := elliptic.surjective y
  rw [elliptic_apply_zero_eq_zero_iff, elliptic.symm_apply_apply, abs_eq zero_le_one,
    ← NNReal.coe_eq_zero]
  constructor
  · rintro (h | h | h)
    exacts [.inr (.inr (by linarith)), .inr (.inl (by linarith)), .inl (by linarith)]
  · rintro (h | h | h)
    exacts [.inr (.inr (by linarith)), .inr (.inl (by linarith)), .inl (by linarith)]

private theorem isOpenMap_frameChart (hW : IsTopologicalManifoldWithBoundary 3 W) :
    IsOpenMap (frameDomain.domRestrict (frameChart n)) := by
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    inferInstanceAs (SecondCountableTopology {y : EuclideanSpace ℝ (Fin 3) // 0 ≤ y 0})
  let D : TopologicalSpace.Opens (EuclideanHalfSpace 3) := ⟨_, isOpen_frameDomain⟩
  have : SecondCountableTopology D := TopologicalSpace.Subtype.secondCountableTopology _
  refine isOpenMap_of_injective_boundary (X := D)
    isTopologicalManifoldWithBoundary_of_chartedSpace hW
    (continuousOn_frameChart n).domRestrict (injOn_frameChart n).injective fun x hx => ?_
  refine (frameChart_mem_boundary_iff n x.2).2 (mem_manifoldBoundary_halfSpace_iff.1 ?_)
  exact (OpenPartialHomeomorph.mem_manifoldBoundary_iff
    (D.openPartialHomeomorphSubtypeCoe ⟨x⟩) (mem_univ x)).1 hx

private theorem frameChart_mem_bandSides_iff {y : EuclideanHalfSpace 3} (hy : y ∈ frameDomain) :
    frameChart n y ∈ K.bandSides ↔ y.1 0 ^ 2 + y.1 1 ^ 2 = 1 := by
  have hF := mem_notchFrame hy
  rw [frameChart]
  obtain ⟨p, rfl⟩ := elliptic.surjective y
  rw [frameDomain, mem_ofPred_eq, elliptic.symm_apply_apply] at hy
  rw [elliptic.symm_apply_apply] at hF ⊢
  have h3 : (p.2 : ℝ) < 3 := hy.2
  rw [elliptic_sq_eq, ← NNReal.coe_eq_one]
  constructor
  · intro h
    have h1 : 2 - (p.2 : ℝ) ≤ 1 := not_lt.1 fun h' => n.frameMap_notMem_bandSides hF h' h
    rcases (n.frameMap_mem_body_iff hF).1 (bandSides_subset_body h) with h' | h'
    · rcases (abs_eq zero_le_one).1 h' with h' | h' <;> linarith
    · linarith
  · intro h
    rw [n.frameMap_band (by rw [h]; norm_num)]
    refine mem_image_of_mem K.band ?_
    show |(n.bandLevel (2 - (p.2 : ℝ)) : ℝ)| = 1
    rw [h, n.abs_bandLevel (by norm_num)]
    norm_num

/-- The chart of the manifold on the frame of the notch. -/
private def notchChart (hW : IsTopologicalManifoldWithBoundary 3 W) :
    OpenPartialHomeomorph W (EuclideanHalfSpace 3) :=
  (OpenPartialHomeomorph.ofContinuousOpenRestrict (injOn_frameChart n).toPartialEquiv
    (continuousOn_frameChart n) (isOpenMap_frameChart n hW) isOpen_frameDomain).symm

private theorem notchChart_frameChart (hW : IsTopologicalManifoldWithBoundary 3 W)
    {y : EuclideanHalfSpace 3} (hy : y ∈ frameDomain) : notchChart n hW (frameChart n y) = y :=
  (notchChart n hW).symm.left_inv hy

/-- The thickened half disc in elliptic coordinates. -/
private theorem elliptic_mem_frameDomain {p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0} (h : p.2 ≤ 1)
    (h' : |p.1.2| ≤ 1) : elliptic p ∈ frameDomain := by
  rw [frameDomain, mem_ofPred_eq, elliptic.symm_apply_apply]
  exact ⟨h'.trans_lt one_lt_two, h.trans_lt (by norm_num)⟩

private theorem frameChart_elliptic {p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0} (h : p.2 ≤ 1)
    (h' : |p.1.2| ≤ 1) : frameChart n (elliptic p) =
      n.slab (n.disc (((p.1.1 : ℝ) + 1) / 2, 2 - (p.2 : ℝ)), ⟨p.1.2 / 2, abs_le.1 (by
        rw [abs_div, abs_two]; linarith)⟩) := by
  rw [frameChart, elliptic.symm_apply_apply]
  have h1 : (p.2 : ℝ) ≤ 1 := h
  exact n.frameMap_slab ⟨by linarith [p.1.1.2.1], by linarith [p.1.1.2.2]⟩
    (h'.trans one_le_two) (by linarith)

private theorem frameChart_elliptic_one (u : Icc (-1 : ℝ) 1) (s : ℝ) :
    frameChart n (elliptic ((u, s), 1)) =
      K.band (n.arc (((u : ℝ) + 1) / 2, s), faceLevel n.side) := by
  have h : 2 - ((1 : ℝ≥0) : ℝ) = 1 := by norm_num
  rw [frameChart, elliptic.symm_apply_apply, h, n.frameMap_band le_rfl, n.bandLevel_one]

/-- The two sides of the band project to the surface. -/
private theorem exists_projection (K : Carving W) :
    ∃ r : C(K.bandSides, K.surface),
      ∀ (x : K.bandSides) g t, (x : W) = K.band (g, t) → r x = g := by
  let e := K.isEmbedding_band.toHomeomorph
  let r (x : K.bandSides) : K.surface := (e.symm ⟨x, x.2.imp fun _ h => h.2⟩).1
  refine ⟨⟨r, by fun_prop⟩, fun x g t h => ?_⟩
  have : e (g, t) = ⟨x, x.2.imp fun _ h => h.2⟩ := Subtype.ext h.symm
  exact congrArg Prod.fst (e.symm_apply_eq.2 this.symm)

/-- **The slab of a notch is a thickened boundary compression disc for the two sides of the band.**
The chart shows the middle half of the slab. -/
theorem exists_isCompressionDisc (hW : IsTopologicalManifoldWithBoundary 3 W) (n : K.Notch) :
    ∃ Φ : OpenPartialHomeomorph W (EuclideanHalfSpace 3),
      BoundaryCompression.IsCompressionDisc K.bandSides Φ ∧
        Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} =
          n.slab '' {w | |(w.2 : ℝ)| ≤ 1 / 2} := by
  refine ⟨notchChart n hW, ⟨⟨fun y hy => ?_, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨p, rfl⟩ := elliptic.surjective y
    exact elliptic_mem_frameDomain ((elliptic_sq_le_iff p).1 hy.1) hy.2
  · rintro _ ⟨y, hy, rfl⟩
    rw [notchChart_frameChart n hW hy]
    exact frameChart_mem_bandSides_iff n hy
  · have h0 (t : I) : ((t : ℝ), (0 : ℝ)) ∈ arcDomain := ⟨t.2, by norm_num⟩
    let α : Path (X := K.bandSides)
        ⟨K.band (n.arc (0, 0), faceLevel n.side), _, abs_faceLevel _, rfl⟩
        ⟨K.band (n.arc (1, 0), faceLevel n.side), _, abs_faceLevel _, rfl⟩ :=
      { toFun t := ⟨K.band (n.arc (t, 0), faceLevel n.side), _, abs_faceLevel _, rfl⟩
        continuous_toFun := (K.isEmbedding_band.continuous.comp
          ((n.continuousOn_arc.comp_continuous (by fun_prop) h0).prodMk
            continuous_const)).subtype_mk _
        source' := rfl
        target' := rfl }
    have hb (x : K.bandSides) : x ∈ (Subtype.val ⁻¹' TopManifold.boundary 3 W : Set K.bandSides) ↔
        (x : W) ∈ manifoldBoundary 3 W := by
      rw [mem_preimage, TopManifold.boundary_eq_other_of_other hW]
    have hα (t : I) (ht : (t : ℝ) = 0 ∨ (t : ℝ) = 1) :
        α t ∈ (Subtype.val ⁻¹' TopManifold.boundary 3 W : Set K.bandSides) :=
      (hb _).2 ((K.band_mem_boundary_iff _).2 ((n.arc_mem_boundary_iff _ (h0 t)).2 ht))
    obtain ⟨r, hr⟩ := exists_projection K
    refine ⟨_, _, α, fun s t h => ?_, ?_, hα 0 (.inl rfl), hα 1 (.inr rfl), ?_⟩
    · have h1 := K.isEmbedding_band.injective (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext_iff.1 (n.injOn_arc (h0 s) (h0 t) (Prod.ext_iff.1 h1).1)).1
    · ext x
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        refine ⟨elliptic ((⟨2 * t - 1, by linarith [t.2.1], by linarith [t.2.2]⟩, 0), 1),
          ⟨(elliptic_sq_eq _).2 rfl, rfl⟩, (frameChart_elliptic_one n _ _).trans ?_⟩
        exact congrArg (fun a => K.band (n.arc (a, 0), _)) (by ring)
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨⟨⟨u, s⟩, v⟩, rfl⟩ := elliptic.surjective y
        obtain rfl : v = 1 := (elliptic_sq_eq _).1 hy.1
        obtain rfl : s = 0 := hy.2
        exact ⟨_, ⟨⟨((u : ℝ) + 1) / 2, by linarith [u.2.1], by linarith [u.2.2]⟩, rfl⟩,
          (frameChart_elliptic_one n _ _).symm⟩
    · rintro ⟨β, hβ, hh⟩
      refine n.essential ((β.map r.continuous).cast (hr _ _ _ rfl).symm (hr _ _ _ rfl).symm)
        ((α.map r.continuous).cast (hr _ _ _ rfl).symm (hr _ _ _ rfl).symm)
        (fun t => hr _ _ _ rfl) (fun t => ?_)
        (homotopic_of_map hh.symm r (fun _ => rfl) fun _ => rfl)
      obtain ⟨q, -, hq⟩ := (β t).2
      show r (β t) ∈ _
      rw [hr _ q.1 q.2 hq.symm]
      exact (K.band_mem_boundary_iff q).1 (hq ▸ (hb _).1 (hβ t))
  · ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨p, rfl⟩ := elliptic.surjective y
      refine ⟨_, ?_, (frameChart_elliptic n ((elliptic_sq_le_iff p).1 hy.1) hy.2).symm⟩
      show |p.1.2 / 2| ≤ 1 / 2
      rw [abs_div, abs_two]
      linarith [show |p.1.2| ≤ 1 from hy.2]
    · rintro ⟨⟨z, r⟩, hr, rfl⟩
      obtain ⟨⟨t, h⟩, hq, rfl⟩ := n.bijOn_disc.surjOn (mem_univ z)
      have hr' : |(r : ℝ)| ≤ 1 / 2 := hr
      have h1 : |2 * (r : ℝ)| ≤ 1 := by rw [abs_mul, abs_two]; linarith
      let p : (Icc (-1 : ℝ) 1 × ℝ) × ℝ≥0 :=
        ((⟨2 * t - 1, by linarith [hq.1.1], by linarith [hq.1.2]⟩, 2 * r),
          ⟨2 - h, by linarith [hq.2.2]⟩)
      have h2 : p.2 ≤ 1 := show 2 - h ≤ 1 by linarith [hq.2.1]
      refine ⟨elliptic p, ⟨(elliptic_sq_le_iff p).2 h2, h1⟩, ?_⟩
      refine (frameChart_elliptic n h2 h1).trans (congrArg n.slab (Prod.ext (congrArg n.disc
        (Prod.ext ?_ ?_)) (Subtype.ext ?_)))
      · show (2 * t - 1 + 1) / 2 = t
        ring
      · show 2 - (2 - h) = h
        ring
      · show 2 * (r : ℝ) / 2 = r
        ring

/-- The points of the flat side of the half disc. -/
private def edge (a : ℝ) : EuclideanHalfSpace 3 := ⟨!₂[0, a, 0], le_rfl⟩

private theorem continuous_edge : Continuous edge :=
  ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)
    ).subtype_mk _

private theorem edge_mem {a : ℝ} (h : a ^ 2 ≤ 1) :
    edge a ∈ {y : EuclideanHalfSpace 3 | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} :=
  ⟨by simpa [edge] using h, by simp [edge]⟩

/-- **A carving has a notch just when its two sides have a boundary compression disc in the rest of
the manifold, off the slabs.** -/
theorem nonempty_notch_iff [T2Space W] (hW : IsTopologicalManifoldWithBoundary 3 W) :
    Nonempty K.Notch ↔ ∃ Φ : OpenPartialHomeomorph W (EuclideanHalfSpace 3),
      BoundaryCompression.IsCompressionDisc K.bandSides Φ ∧
        Φ.symm '' {y | y.1 0 ^ 2 + y.1 1 ^ 2 ≤ 1 ∧ |y.1 2| ≤ 1} ⊆
          K.body \ ⋃ i, range (K.slab i) := by
  constructor
  · rintro ⟨n⟩
    obtain ⟨Φ, hΦ, he⟩ := exists_isCompressionDisc hW n
    refine ⟨Φ, hΦ, he ▸ ?_⟩
    rintro _ ⟨w, -, rfl⟩
    refine ⟨n.range_slab_subset_body (mem_range_self w), fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (n.slabsInBody_cons.disjoint (Fin.succ_ne_zero i).symm)
      (mem_range_self w) hi
  · rintro ⟨Φ, hΦ, hsub⟩
    obtain ⟨x, y, α, hα, hr, hx, hy, hess⟩ := hΦ.essential
    have hΦb {z : W} (hz : z ∈ Φ.source) : z ∈ manifoldBoundary 3 W ↔ (Φ z).1 0 = 0 :=
      (OpenPartialHomeomorph.mem_manifoldBoundary_iff Φ hz).trans mem_manifoldBoundary_halfSpace_iff
    have hb (z : K.bandSides) : z ∈ (Subtype.val ⁻¹' TopManifold.boundary 3 W : Set K.bandSides) ↔
        (z : W) ∈ manifoldBoundary 3 W := by
      rw [mem_preimage, TopManifold.boundary_eq_other_of_other hW]
    -- the corners of the half disc
    have hcorner {z : K.bandSides} (hz : z ∈ range α) (hzb : (z : W) ∈ manifoldBoundary 3 W) :
        ∃ a : ℝ, a ^ 2 = 1 ∧ (z : W) = Φ.symm (edge a) := by
      obtain ⟨w, ⟨hw, hw2⟩, he⟩ := hr.subset (mem_image_of_mem _ hz)
      have hwt : w ∈ Φ.target := hΦ.prod_subset ⟨hw.le, by rw [hw2]; simp⟩
      have hw0 : w.1 0 = 0 := by
        rw [← he, hΦb (Φ.map_target hwt), Φ.right_inv hwt] at hzb
        exact hzb
      refine ⟨w.1 1, by simpa [hw0] using hw, he.symm.trans (congrArg Φ.symm (Subtype.ext
        (PiLp.ext fun i => ?_)))⟩
      fin_cases i
      exacts [hw0, rfl, hw2]
    obtain ⟨a, ha, hxa⟩ := hcorner ⟨0, α.source⟩ ((hb x).1 hx)
    obtain ⟨b, hab, hyb⟩ := hcorner ⟨1, α.target⟩ ((hb y).1 hy)
    have hxy : (x : W) ≠ y := fun h => by
      have : α 0 = α 1 := by rw [α.source, α.target, Subtype.ext h]
      exact zero_ne_one (hα this)
    obtain rfl : b = -a := (sq_eq_sq_iff_eq_or_eq_neg.1 (hab.trans ha.symm)).resolve_left
      fun h => hxy (by rw [hxa, hyb, h])
    -- the flat side
    have hI (t : I) : ((1 - 2 * (t : ℝ)) * a) ^ 2 ≤ 1 := by
      rw [mul_pow, ha, mul_one, sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [t.2.1, t.2.2]
    have ht (t : I) : edge ((1 - 2 * (t : ℝ)) * a) ∈ Φ.target := hΦ.prod_subset (edge_mem (hI t))
    let β : Path (x : W) y :=
      { toFun t := Φ.symm (edge ((1 - 2 * (t : ℝ)) * a))
        continuous_toFun := Φ.symm.continuousOn.comp_continuous
          (continuous_edge.comp (by fun_prop)) ht
        source' := by rw [hxa]; simp
        target' := by rw [hyb]; norm_num }
    have hβb (t : I) : β t ∈ manifoldBoundary 3 W :=
      (hΦb (Φ.map_target (ht t))).2 (by rw [Φ.right_inv (ht t)]; rfl)
    have hβ (t : I) : β t ∈ K.body \ ⋃ i, range (K.slab i) :=
      hsub (mem_image_of_mem _ (edge_mem (hI t)))
    have hαm (t : I) : (α t : W) ∈ K.body \ ⋃ i, range (K.slab i) := by
      refine hsub ?_
      obtain ⟨w, ⟨hw, hw2⟩, he⟩ := hr.subset (mem_image_of_mem _ (mem_range_self t))
      exact ⟨w, ⟨hw.le, by rw [hw2]; simp⟩, he⟩
    have hballs : K.body \ ⋃ i, range (K.slab i) ⊆ K.balls :=
      sdiff_subset_sdiff_right (iUnion_mono fun i => image_subset_range _ _)
    have hcomp (γ : Path (x : W) y) (hγ : ∀ t, γ t ∈ K.body \ ⋃ i, range (K.slab i)) (t : I) :
        γ t ∈ connectedComponentIn K.balls x :=
      (isPreconnected_range γ.continuous).subset_connectedComponentIn ⟨0, γ.source⟩
        (range_subset_iff.2 fun t => hballs (hγ t)) (mem_range_self t)
    have hseam {z : K.bandSides} (hz : (z : W) ∈ manifoldBoundary 3 W) : (z : W) ∈ K.seam :=
      bandSides_inter_outer.subset ⟨z.2, hz, bandSides_subset_body z.2⟩
    let H : K.HalfDisc :=
      { source := x
        target := y
        outerArc := β
        bandArc := α.map continuous_subtype_val
        source_mem := hseam ((hb x).1 hx)
        target_mem := hseam ((hb y).1 hy)
        source_ne := hxy
        injective_outerArc := fun s t h => by
          have h1 := congrArg (fun z => z.1 1) (Φ.symm.injOn (ht s) (ht t) h)
          have h2 : a ≠ 0 := fun h => by simp [h] at ha
          have h3 : 1 - 2 * (s : ℝ) = 1 - 2 * (t : ℝ) := mul_right_cancel₀ h2 h1
          exact Subtype.ext (by linarith)
        injective_bandArc := Subtype.val_injective.comp hα
        outerArc_mem := fun t => ⟨hcomp β hβ t, hβb t, (hβ t).1⟩
        bandArc_mem := fun t => ⟨hcomp (α.map continuous_subtype_val) hαm t, (α t).2⟩
        outerArc_notMem_seam := fun t h0 h1 h => by
          have h2 := (hΦ.mem_iff _ (Φ.map_target (ht t))).1 (seam_subset_bandSides h)
          rw [Φ.right_inv (ht t)] at h2
          have h3 : ((1 - 2 * (t : ℝ)) * a) ^ 2 = 1 := by simpa [edge] using h2
          rw [mul_pow, ha, mul_one] at h3
          rcases mul_eq_zero.1 (show (t : ℝ) * (1 - (t : ℝ)) = 0 by linear_combination -h3 / 4)
            with h4 | h4
          exacts [h0 (Subtype.ext h4), h1 (Subtype.ext (sub_eq_zero.1 h4).symm)]
        bandArc_notMem_seam := fun t h0 h1 h => by
          obtain ⟨c, hc, he⟩ := hcorner ⟨t, rfl⟩ (seam_subset_outer h).1
          rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hc.trans ha.symm) with rfl | rfl
          · exact h0 (hα (Subtype.ext (he.trans (hxa.symm.trans (by rw [α.source])))))
          · exact h1 (hα (Subtype.ext (he.trans (hyb.symm.trans (by rw [α.target])))))
        outerArc_notMem_slab := fun t i h => (hβ t).2 (mem_iUnion.2 ⟨i, h⟩)
        bandArc_notMem_slab := fun t i h => (hαm t).2 (mem_iUnion.2 ⟨i, h⟩) }
    have hB : TopManifold.boundary 2 K.bandSides = Subtype.val ⁻¹' TopManifold.boundary 3 W := by
      ext z
      rw [mem_boundary_bandSides_iff, hb]
      exact ⟨fun h => (seam_subset_outer h).1, hseam⟩
    refine HalfDisc.IsEssential.nonempty_notch (H := H) ((halfDisc_isEssential_iff H).2 ?_)
    rw [hB]
    exact ⟨hx, hy, hess⟩

end Published2.Links.ThreeManifold
