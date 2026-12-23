/-
Paths transverse to an ideal triangulation: the notion used in the proofs and the official one.
-/
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.Cells
import Canon.Lemmas.Links2.Proofs.IdealTriangulation.CrossingArc
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeHits
import Canon.Published2.IdealTriangulation.Transverse

/-!
# Paths transverse to an ideal triangulation

In the proofs a path crosses an edge of an ideal triangulation `T` of a marked surface when it runs
from the sector of one side of the edge to the sector of the other side, a sector being a third of a
triangle.  Officially it comes from a point of a triangle and goes on from a different point, both
glued to the same point of the edge.

## Main results

* `Published2.Links.IdealTriangulation.map_faceMap_toClosed`: the neighbourhoods of a point of an
  open side within the open triangle become those of the point of the edge within the sector.
* `Published2.Links.IdealTriangulation.crossesAt_toClosed_iff`: the crossings of an edge agree.
* `Published2.Links.IdealTriangulation.isTransverse_toClosed_iff`: the transverse paths agree.
-/

open Filter Set Topology

namespace Published2.Links.IdealTriangulation

variable {M : Canon.MarkedSurface} (T : Canon.IdealTriangulation M)

/-- The characteristic map of a triangle is a bijection from each open side onto its open edge. -/
theorem bijOn_faceMap_toClosed (f : Fin T.numFaces) (k : Fin 3) :
    BijOn ((toClosed T).faceMap f) {x | planePoint x ∈ Canon.stdTriangleSide k}
      (T.edge (T.side f k)).inner := by
  obtain ⟨h, -, -, -, hk, hf⟩ := exists_faceMap_toClosed T f
  have hp : BijOn (fun x : stdSimplex ℝ (Fin 3) => planePoint x)
      {x | planePoint x ∈ Canon.stdTriangleSide k} (Canon.stdTriangleSide k) := by
    refine ⟨fun _ hx => hx, fun x _ y _ e => Subtype.ext ?_, fun w hw => ?_⟩
    · rw [← planeToTriangle_planePoint x.2, ← planeToTriangle_planePoint y.2]
      exact congrArg _ e
    · have e := planePoint_planeToTriangle w
      exact ⟨⟨Surface.planeToTriangle w, Surface.mem_stdTriangle_iff.1
        (Canon.stdTriangleSide_subset k hw), (Fin.sum_univ_three _).trans
          (Surface.planeToTriangle_sum w)⟩, mem_preimage.2 (mem_of_eq_of_mem e hw), e⟩
  exact ((T.face_side f k).comp ((hk k).comp hp)).congr fun x _ => (hf x).symm

/-- The points of triangles over an open edge lie on the open sides along it. -/
theorem faceMap_toClosed_mem_inner {f : Fin T.numFaces} {x : stdSimplex ℝ (Fin 3)}
    {e : Fin T.numEdges} (h : (toClosed T).faceMap f x ∈ (T.edge e).inner) :
    ∃ k, T.side f k = e ∧ planePoint x ∈ Canon.stdTriangleSide k := by
  obtain ⟨g, -, hb, -, hk, hf⟩ := exists_faceMap_toClosed T f
  obtain ⟨k, hz, e⟩ := T.exists_side_of_face_mem_inner (hb.mapsTo (planePoint_mem x.2)) (hf x ▸ h)
  obtain ⟨w, hw, hwx⟩ := (hk k).surjOn hz
  exact ⟨k, e, hb.injOn (Canon.stdTriangleSide_subset k hw) (planePoint_mem x.2) hwx ▸ hw⟩

/-- **The two sides of an edge.**  The characteristic map of a triangle takes the neighbourhoods,
within the open triangle, of a point of the open side `k` to the neighbourhoods of the image point
within the sector of that side. -/
theorem map_faceMap_toClosed (f : Fin T.numFaces) {k : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (hx : planePoint x ∈ Canon.stdTriangleSide k) :
    map ((toClosed T).faceMap f) (𝓝[{y | ∀ i, 0 < y i}] x) =
      𝓝[T.face f '' Canon.stdTriangleSector k] ((toClosed T).faceMap f x) := by
  obtain ⟨h, hc, -, hi, hk, hf⟩ := exists_faceMap_toClosed T f
  have hhc : Continuous fun y : stdSimplex ℝ (Fin 3) => h (planePoint y) :=
    hc.comp_continuous (continuous_planePoint.comp continuous_subtype_val) fun y =>
      planePoint_mem y.2
  have hpos : ∀ y : stdSimplex ℝ (Fin 3), (∀ i, 0 < y i) →
      h (planePoint y) ∈ Canon.stdTriangleInterior := fun y hy =>
    hi.mapsTo (Surface.mem_stdTriangleInterior_iff.2 ((planeToTriangle_planePoint y.2).symm ▸ hy))
  have hfc := (toClosed T).continuous_faceMap f
  refine le_antisymm (tendsto_nhdsWithin_iff.2
    ⟨(hfc.tendsto x).mono_left nhdsWithin_le_nhds, ?_⟩) fun W hW => ?_
  · have hlim : Tendsto (fun y : stdSimplex ℝ (Fin 3) => h (planePoint y))
        (𝓝[{y | ∀ i, 0 < y i}] x) (𝓝[Canon.stdTriangleInterior] (h (planePoint x))) :=
      tendsto_nhdsWithin_iff.2 ⟨(hhc.tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall hpos⟩
    filter_upwards [hlim.eventually (eventually_mem_sector ((hk k).mapsTo hx))] with y hy
    exact hf y ▸ mem_image_of_mem _ hy
  · obtain ⟨U, hU, hxU, hUW⟩ := mem_nhdsWithin.1 (mem_map.1 hW)
    -- the points of the closed sector away from `x` stay away from the image of `x`
    let K : Set (stdSimplex ℝ (Fin 3)) :=
      (fun y => h (planePoint y)) ⁻¹' Canon.stdTriangleClosedSector k \ U
    have hK : IsClosed ((toClosed T).faceMap f '' K) :=
      (((Canon.isCompact_stdTriangleClosedSector k).isClosed.preimage hhc).isCompact.diff
        hU).image hfc |>.isClosed
    have hnot : (toClosed T).faceMap f x ∉ (toClosed T).faceMap f '' K := by
      rintro ⟨y, ⟨hy, hyU⟩, e⟩
      obtain ⟨m, -, hm⟩ := faceMap_toClosed_mem_inner T
        (e ▸ (bijOn_faceMap_toClosed T f k).mapsTo hx)
      obtain rfl := Canon.eq_of_mem_side_of_mem_closedSector ((hk m).mapsTo hm) hy
      exact hyU ((bijOn_faceMap_toClosed T f m).injOn hm hx e ▸ hxU)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hnot)]
    rintro _ ⟨z, hz, rfl⟩ hzK
    obtain ⟨w, hw, rfl⟩ := hi.surjOn hz.1
    have hw' := Surface.mem_stdTriangleInterior_iff.1 hw
    let y : stdSimplex ℝ (Fin 3) :=
      ⟨Surface.planeToTriangle w, (Surface.planeToTriangle_mem_of_pos hw').1⟩
    have hy : planePoint y = w := planePoint_planeToTriangle w
    have e : (toClosed T).faceMap f y = T.face f (h w) := by rw [hf, hy]
    refine e ▸ hUW ⟨by_contra fun hyU => hzK ⟨y, ⟨?_, hyU⟩, e⟩, hw'⟩
    exact mem_preimage.2 (hy.symm ▸ Canon.stdTriangleSector_subset_closedSector k hz)

variable {T} {γ : C(unitInterval, M.carrier)} {δ : ℝ → M.carrier}

/-- A path runs inside a triangle towards a point of the open side `k`, or from it, exactly when it
runs in the sector of that side. -/
theorem tendsto_map_faceMap_iff {f : Fin T.numFaces} {k : Fin 3} {x : stdSimplex ℝ (Fin 3)}
    (hx : planePoint x ∈ Canon.stdTriangleSide k) {t : unitInterval} {l : Filter unitInterval}
    (hl : l ≤ 𝓝 t) (h : (toClosed T).faceMap f x = γ t) :
    Tendsto γ l (map ((toClosed T).faceMap f) (𝓝[{y | ∀ i, 0 < y i}] x)) ↔
      ∀ᶠ s in l, γ s ∈ T.face f '' Canon.stdTriangleSector k := by
  rw [map_faceMap_toClosed T f hx, h, tendsto_nhdsWithin_iff]
  exact and_iff_right ((γ.continuous.tendsto t).mono_left hl)

/-- Just before a positive time there are the same times in the unit interval and on the line. -/
theorem map_coe_nhdsLT {t : unitInterval} (ht : 0 < t) :
    map ((↑) : unitInterval → ℝ) (𝓝[<] t) = 𝓝[<] (t : ℝ) := by
  rw [IsEmbedding.subtypeVal.map_nhdsWithin_eq,
    ← nhdsWithin_Ico_eq_nhdsLT (show (0 : ℝ) < t from ht)]
  congr 1
  ext s
  exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2.1, hu⟩, fun hs => ⟨⟨s, hs.1, hs.2.le.trans t.2.2⟩, hs.2, rfl⟩⟩

/-- Just after a time before the end there are the same times in the unit interval and on the
line. -/
theorem map_coe_nhdsGT {t : unitInterval} (ht : t < 1) :
    map ((↑) : unitInterval → ℝ) (𝓝[>] t) = 𝓝[>] (t : ℝ) := by
  rw [IsEmbedding.subtypeVal.map_nhdsWithin_eq,
    ← nhdsWithin_Ioc_eq_nhdsGT (show (t : ℝ) < 1 from ht)]
  congr 1
  ext s
  exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨hu, u.2.2⟩, fun hs => ⟨⟨s, t.2.1.trans hs.1.le, hs.2⟩, hs.1, rfl⟩⟩

/-- **The crossings of an edge agree.**  Let the path `δ` in a marked surface, with a real time, be
the continuous path `γ` on the unit interval.  Then `γ` crosses an edge of the ideal triangulation
officially at the time `t` if and only if `t` is not an end of the interval and `δ` crosses an edge
at `t` in the sense of the proofs. -/
theorem crossesAt_toClosed_iff (h : ∀ t : unitInterval, δ t = γ t) (t : unitInterval) :
    Published2.IdealTriangulation.CrossesAt (toClosed T) γ t ↔ t ∈ Ioo 0 1 ∧ T.CrossesAt δ t := by
  refine and_congr_right fun ht => ?_
  have := nhdsLT_neBot_of_exists_lt ⟨0, ht.1⟩
  have := nhdsGT_neBot_of_exists_gt ⟨1, ht.2⟩
  simp only [Canon.IdealTriangulation.CrossesAt, ← map_coe_nhdsLT ht.1, ← map_coe_nhdsGT ht.2,
    eventually_map, h, openEdge_toClosed]
  constructor
  · rintro ⟨⟨e, he⟩, ⟨f, x⟩, ⟨g, y⟩, hpq, hp, hq⟩
    -- the points of triangles that the path comes from and goes to lie on sides along the edge
    have key : ∀ {f : Fin T.numFaces} {x : stdSimplex ℝ (Fin 3)} {l : Filter unitInterval},
        l.NeBot → l ≤ 𝓝 t →
        Tendsto γ l (map ((toClosed T).faceMap f) (𝓝[{y | ∀ i, 0 < y i}] x)) →
        (toClosed T).faceMap f x = γ t ∧
          ∃ k, T.side f k = e ∧ planePoint x ∈ Canon.stdTriangleSide k := fun {f x l} _ hl hp => by
      have e' := tendsto_nhds_unique (hp.mono_right ((((toClosed T).continuous_faceMap f).tendsto
        x).mono_left nhdsWithin_le_nhds)) ((γ.continuous.tendsto t).mono_left hl)
      exact ⟨e', faceMap_toClosed_mem_inner T (e' ▸ he)⟩
    obtain ⟨ex, k, hk, hx⟩ := key ‹_› nhdsWithin_le_nhds hp
    obtain ⟨ey, l, hl, hy⟩ := key ‹_› nhdsWithin_le_nhds hq
    refine ⟨(f, k), (g, l), fun e' => hpq ?_, hk.trans hl.symm, hk ▸ he,
      (tendsto_map_faceMap_iff hx nhdsWithin_le_nhds ex).1 hp,
      (tendsto_map_faceMap_iff hy nhdsWithin_le_nhds ey).1 hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    exact Prod.ext rfl ((bijOn_faceMap_toClosed T f k).injOn hx hy (ex.trans ey.symm))
  · rintro ⟨⟨f, k⟩, ⟨g, l⟩, hpq, hside, hin, hp, hq⟩
    obtain ⟨x, hx, ex⟩ := (bijOn_faceMap_toClosed T f k).surjOn hin
    obtain ⟨y, hy, ey⟩ := (bijOn_faceMap_toClosed T g l).surjOn (hside ▸ hin)
    refine ⟨⟨_, hin⟩, (f, x), (g, y), fun e' => hpq ?_,
      (tendsto_map_faceMap_iff hx nhdsWithin_le_nhds ex).2 hp,
      (tendsto_map_faceMap_iff hy nhdsWithin_le_nhds ey).2 hq⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    obtain ⟨m, hm⟩ := Canon.exists_mem_stdTriangleClosedSector (planePoint_mem x.2)
    exact Prod.ext rfl ((Canon.eq_of_mem_side_of_mem_closedSector hx hm).trans
      (Canon.eq_of_mem_side_of_mem_closedSector hy hm).symm)

/-- **The transverse paths agree.**  Let the path `δ` in a marked surface, with a real time, be the
continuous path `γ` on the unit interval.  Then `γ` is officially transverse to the ideal
triangulation `T` if and only if `δ` is transverse to it in the sense of the proofs and the two ends
of the path are on no open edge. -/
theorem isTransverse_toClosed_iff (h : ∀ t : unitInterval, δ t = γ t) :
    Published2.IdealTriangulation.IsTransverse (toClosed T) γ ↔
      T.IsTransverse δ ∧ ∀ e, δ 0 ∉ (T.edge e).inner ∧ δ 1 ∉ (T.edge e).inner := by
  simp only [Published2.IdealTriangulation.IsTransverse, openEdge_toClosed,
    crossesAt_toClosed_iff h, ← h]
  constructor
  · rintro ⟨hfin, hcross⟩
    refine ⟨⟨(hfin.image (↑)).subset ?_, ?_⟩, fun e => ⟨fun he => ?_, fun he => ?_⟩⟩
    · rintro t ⟨ht, he⟩
      exact ⟨⟨t, Ioo_subset_Icc_self ht⟩, he, rfl⟩
    · rintro t ⟨ht, e, he⟩
      exact (hcross ⟨t, Ioo_subset_Icc_self ht⟩ e he).2
    · exact lt_irrefl _ (hcross 0 e he).1.1
    · exact lt_irrefl _ (hcross 1 e he).1.2
  · rintro ⟨⟨hfin, hcross⟩, hends⟩
    have hin : ∀ (t : unitInterval) (e : Fin T.numEdges), δ t ∈ (T.edge e).inner → t ∈ Ioo 0 1 :=
      fun t e he => ⟨t.2.1.lt_of_ne fun e' => (hends e).1 (e' ▸ he),
        t.2.2.lt_of_ne fun e' => (hends e).2 (e' ▸ he)⟩
    exact ⟨(hfin.preimage Subtype.val_injective.injOn).subset fun t ⟨e, he⟩ => ⟨hin t e he, e, he⟩,
      fun t e he => ⟨hin t e he, hcross t ⟨hin t e he, e, he⟩⟩⟩

/-- **The transverse paths between marked points agree.**  A path between marked points is
officially transverse to the ideal triangulation `T` if and only if it is transverse to it in the
sense of the proofs. -/
theorem isTransverse_toClosed_iff_of_mem_marked (h : ∀ t : unitInterval, δ t = γ t)
    (h₀ : δ 0 ∈ M.marked) (h₁ : δ 1 ∈ M.marked) :
    Published2.IdealTriangulation.IsTransverse (toClosed T) γ ↔ T.IsTransverse δ :=
  (isTransverse_toClosed_iff h).trans <| and_iff_left fun e =>
    ⟨fun ⟨t, ht, e'⟩ => (T.edge e).notMem_marked t ht (e' ▸ h₀),
      fun ⟨t, ht, e'⟩ => (T.edge e).notMem_marked t ht (e' ▸ h₁)⟩

end Published2.Links.IdealTriangulation
