import Canon.Lemmas.HigherFusion.Ribbon.Bundles.EdgeCylinder
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IntervalProducts
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkComposites
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.LinkSources
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.OffWalls
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.UnframedNerve
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.WallFolds

/-!
# Constructible bundles over the edge are open mapping cylinders of folds

Let `X` be a constructible bundle over the 1-simplex, of manifolds with walls, without parameters.
The link map from an open part of the fibre over the end to the fibre over the start is a proper map
that is a fold over the walls and a finite covering off them.  The total space without its end is
the open mapping cylinder of this map.

## Main results

* `HigherFusion.WalledBundle.HasConstructibleLinks.isFoldMap`: the link map is a fold map.
* `HigherFusion.WalledBundle.HasConstructibleLinks.exists_isOpenCylinder`: the total space.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

/-- Whether a map is a fold depends only on the points of the walls in its source. -/
theorem Topology.Fold.IsFoldAt.congr_wall {E V V' : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] {X₀ A₀ : Set V'} {U A A' : Set V} {p : V → V'} {b : V'}
    (h : Topology.Fold.IsFoldAt E X₀ A₀ U A p b) (hA : ∀ y ∈ U, y ∈ A ↔ y ∈ A') :
    Topology.Fold.IsFoldAt E X₀ A₀ U A' p b := by
  obtain ⟨s₀, δ₀, c₀, φ₀, C, δ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨s₀, δ₀, c₀, φ₀, C, δ, h1, h2, h3, h4, fun x => ⟨(h5 x).1, ?_, (h5 x).2.2⟩, h6⟩
  have h7 := (h5 x).2.1
  obtain ⟨O, -, hO⟩ := h7.isBoxChart.exists_isOpen
  have h8 {z} (hz : z ∈ Topology.Fold.sideBox E (C x).sides (δ x)) :=
    hA _ (hO.ge (mem_image_of_mem (C x).param hz)).1
  refine { h7 with isBoxChart := { h7.isBoxChart with mem_wall := ?_ } }
  exact h7.isBoxChart.mem_wall.imp (fun h z hz => (h8 hz).symm.trans (h z hz))
    fun h => ⟨h.1, fun z hz => mt (h8 hz).2 (h.2 z hz)⟩

namespace HigherFusion

open ParameterSpace (cube simplex IsSmooth)

namespace WalledBundle

variable {P : ParameterSpace} {X : WalledBundle P 1}
  {U : Set ((P.prod (cube (1 : Fin 2))).Points (X.unzip 1).dim)}
  {f g : (P.prod (cube (1 : Fin 2))).Points (X.unzip 1).dim → Fin (X.unzip 1).dim → ℝ}

variable (X U) in
/-- The part of the fibre over the end that goes to the start, as a family over the start. -/
abbrev linkFamily : WalledFamily (P.prod (cube (0 : Fin 2))) :=
  ((X.unzip 1).pull fun _ => edge P 1).inter {w | (w.1, edge P 0) ∈ U}

/-- The restriction of a smooth function to the start of the edge is smooth. -/
theorem isSmoothOn_start {N : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {k : (P.prod (cube (1 : Fin 2))).Points N → F} {S : Set ((P.prod (cube (1 : Fin 2))).Points N)}
    (hk : (P.prod (cube (1 : Fin 2))).IsSmoothOn k S) :
    (P.prod (cube (0 : Fin 2))).IsSmoothOn (fun w => k (w.1, edge P 0))
      {w | (w.1, edge P 0) ∈ S} := by
  refine hk.comp (Q' := P.prod (cube (0 : Fin 2))) (a := Prod.fst) (g := fun _ => edge P 0)
    (ParameterSpace.isSmoothOn_fst _) ?_ fun w hw => hw
  exact fun _ _ => ⟨_, .of_forall fun _ => contDiffAt_const, .of_forall fun _ => rfl⟩

/-- The link map extends to a smooth map near each of its points. -/
theorem isSmoothOn_linkMap [FiniteDimensional ℝ P.Vec]
    (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    (P.prod (cube (0 : Fin 2))).IsSmoothOn (fun w => linkMap X U g w.1)
      (linkFamily X U).space := by
  have h1 := FramedFamily.isSmoothOn_face (W := (X.unzip 1).withFrame 0)
    (X.isManifold 1).exists_isChartAt (X.isLinkMap 0 1 (Fin.zero_le 1)).contDiffOn
  refine (h1.comp (Q' := P.prod (cube (0 : Fin 2))) (g := fun _ => edge P 0)
    ((isSmoothOn_start h.smooth_snd).mono fun w hw => mem_linkPart_iff.2 hw)
      (fun _ _ => ⟨_, .of_forall fun _ => contDiffAt_const, .of_forall fun _ => rfl⟩)
        fun w hw => ⟨(h.snd _ (mem_linkPart_iff.2 hw)).1, edge_zero_mem⟩).congr
          fun w hw => linkMap_of_mem hw

variable [Subsingleton P.Point]

/-- The part of the fibre over the end is a manifold with walls. -/
theorem isManifold_linkFamily (hU : IsOpen U) : (linkFamily X U).IsManifold {start P} := by
  have hc : IsSmooth (P := P.prod (cube (0 : Fin 2))) (Q := P.prod (cube (1 : Fin 2)))
    fun _ => edge P 1 := contDiff_const
  have h := ((X.isManifold 1).pull hc).inter_isOpen (S := {w | (w.1, edge P 0) ∈ U})
    (hU.preimage (by fun_prop))
  refine (congrArg (linkFamily X U).IsManifold (Set.ext fun b => ?_)).mp h
  exact iff_of_true (fun _ => ⟨zero_le_one, le_rfl⟩) (eq_start b)

variable (X) in
/-- The fibre over the start is a manifold with walls. -/
theorem isManifold_start : (X.unzip 0).IsManifold {start P} :=
  (congrArg (X.unzip 0).IsManifold (Set.ext fun b =>
    iff_of_true (fun k => Fin.elim0 k) (eq_start b))).mp (X.isManifold 0)

/-- Smooth maps of families over the start, extended by `0`. -/
theorem isSmoothMap_indicator {V W : WalledFamily (P.prod (cube (0 : Fin 2)))}
    {k : (P.prod (cube (0 : Fin 2))).Points V.dim → Fin W.dim → ℝ}
    (hk : (P.prod (cube (0 : Fin 2))).IsSmoothOn k V.space)
    (hm : ∀ w ∈ V.space, (k w, w.2) ∈ W.space) (hw : ∀ w ∈ V.wall, (k w, w.2) ∈ W.wall)
    (hV : V.wall ⊆ V.space) : V.IsSmoothMap W id {start P} (V.space.indicator k) where
  eq_zero w h := indicator_of_notMem (fun hw => h ⟨hw, eq_start w.2⟩) _
  mapsTo w h _ := (indicator_of_mem h k).symm ▸ hm w h
  mapsTo_wall w h _ := (indicator_of_mem (hV h) k).symm ▸ hw w h
  contDiffOn := (hk.contDiffOn.mono fun _ hv => hv.1).congr fun _ hv => indicator_of_mem hv.1 k

/-- The link map on the family over the start. -/
theorem isLinkMap_linkMap (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    (linkFamily X U).IsLinkMap (X.unzip 0) id {start P} fun w => linkMap X U g w.1 := by
  have hc : IsSmooth (P := P.prod (cube (0 : Fin 2))) (Q := P.prod (cube (1 : Fin 2)))
    fun _ => edge P 0 := contDiff_const
  have h0 := (X.isLinkMap 0 1 (Fin.zero_le 1)).pullOn (R := P.prod (cube (0 : Fin 2)))
    (R' := P.prod (cube (0 : Fin 2))) (g' := id) (σ := id) (E := {start P}) hc
    (fun b hb => ⟨edge_zero_mem, (eq_start _).trans (eq_start _).symm⟩) (X.isManifold 1).subset
  have hV := (isManifold_linkFamily (X := X) h.isOpen).subset
  have ha : (linkFamily X U).IsSmoothMap ((X.unzip 1).pull fun _ => edge P 0) id {start P}
      ((linkFamily X U).space.indicator fun w => g (w.1, edge P 0)) :=
    isSmoothMap_indicator ((isSmoothOn_start h.smooth_snd).mono fun w hw => mem_linkPart_iff.2 hw)
      (fun w hw => (h.snd _ (mem_linkPart_iff.2 hw)).1)
        (fun w hw => (h.snd _ (mem_linkPart_iff.2 (hV hw))).2.2 hw.1) hV
  have hb : ((X.unzip 1).pull fun _ => edge P 0).IsSmoothMap (linkFamily X U) id {start P}
      (((X.unzip 1).pull fun _ => edge P 0).space.indicator fun w => f (w.1, edge P 0)) := by
    have hp := (X.isManifold 1).subset
    refine isSmoothMap_indicator (isSmoothOn_start h.smooth_fst)
      (fun w hw => mem_linkPart_iff.1 (h.fst _ hw).1)
        (fun w hw => ⟨(h.fst _ (hp hw)).2.2 hw, (h.fst _ (hp hw)).1.2⟩) fun w hw => hp hw
  have ha' : ∀ v ∈ (linkFamily X U).space, (linkFamily X U).space.indicator
      (fun w => g (w.1, edge P 0)) v = g (v.1, edge P 0) := fun v hv => indicator_of_mem hv _
  have hb' : ∀ w ∈ ((X.unzip 1).pull (Q' := P.prod (cube (0 : Fin 2))) fun _ => edge P 0).space,
      ((X.unzip 1).pull fun _ => edge P 0).space.indicator (fun w => f (w.1, edge P 0)) w =
        f (w.1, edge P 0) := fun w hw => indicator_of_mem hw _
  have h1 := h0.comp_iso ha hb (fun v hv _ => ?_) (fun w hw _ => ?_) hV
  · refine (congrArg ((linkFamily X U).IsLinkMap (X.unzip 0) id {start P})
      (funext fun w => ?_)).mp h1
    by_cases hw : w ∈ (linkFamily X U).space
    · refine (indicator_of_mem (s := {v ∈ (linkFamily X U).space | v.2 ∈ ({start P} : Set _)})
        ⟨hw, eq_start w.2⟩ _).trans ?_
      rw [ha' w hw]
      refine (indicator_of_mem (s := {w ∈ ((X.unzip 1).pull fun _ => edge P 0).space |
        w.2 ∈ ({start P} : Set _)}) (a := (g (w.1, edge P 0), w.2))
          ⟨(h.snd _ (mem_linkPart_iff.2 hw)).1, eq_start w.2⟩ _).trans ?_
      exact (linkMap_of_mem hw).symm
    · refine (indicator_of_notMem (s := {v ∈ (linkFamily X U).space | v.2 ∈ ({start P} : Set _)})
        (fun h => hw h.1) _).trans ?_
      exact (indicator_of_notMem (s := linkPart X U) hw _).symm
  · have h2 := h.snd _ (mem_linkPart_iff.2 hv)
    rw [ha' v hv]
    exact (hb' _ h2.1).trans h2.2.1
  · have h2 := h.fst _ hw
    rw [hb' w hw]
    exact (ha' (f (w.1, edge P 0), w.2) (mem_linkPart_iff.1 h2.1 :)).trans h2.2.1

/-- Over the walls the link map is a fibre bundle. -/
theorem HasConstructibleLinks.isFibreBundle_linkMap (hX : X.HasConstructibleLinks)
    (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    (((linkFamily X U).withFrame 0).fibres fun w => linkMap X U g w.1).IsFibreBundle
      {z | (z.1, z.2) ∈ (X.unzip 0).wall ∧ z.2 ∈ ({start P} : Set _)} := by
  have h1 := (hX 0 1 (Fin.zero_le 1) (P.retract 0) univ).1
  let Q' := (cube (X.unzip 0).dim).prod (P.prod (cube (0 : Fin 2)))
  have hc {N : ℕ} (S : Set (Q'.Points N)) :
      Q'.IsSmoothOn (fun _ => (P.prod (cube (1 : Fin 2))).vec (edge P 0)) S :=
    fun _ _ => ⟨_, .of_forall fun _ => contDiffAt_const, .of_forall fun _ => rfl⟩
  have hg : IsSmooth (P := Q') (Q := (cube (X.unzip 0).dim).prod (P.prod (cube (1 : Fin 2))))
    fun z => (z.1, edge P 0) := contDiff_fst.prodMk contDiff_const
  refine h1.transport (g := fun z => (z.1, edge P 0)) (φ := fun w => g (w.1, edge P 0))
    (χ := fun w => f (w.1, edge P 0)) (fun N => hg.isSmoothOn _) (fun z hz => ⟨?_, ?_⟩) ?_ ?_
      (fun w hw _ => ?_) fun w hw _ => ?_
  · exact (congrArg (fun b => (z.1, b) ∈ (X.unzip 0).wall)
      ((eq_start _).trans (eq_start _).symm)).mp hz.1
  · exact ⟨rfl, edge_zero_mem, fun _ => iff_of_true rfl trivial⟩
  · exact h.smooth_snd.comp (ParameterSpace.isSmoothOn_fst _) (hc _)
      fun w hw => mem_linkPart_iff.2 hw.1.1
  · exact h.smooth_fst.comp (ParameterSpace.isSmoothOn_fst _) (hc _) fun w hw => hw.1.1
  · have h2 := h.snd _ (mem_linkPart_iff.2 hw.1)
    have h3 := (linkMap_of_mem hw.1).symm.trans hw.2
    refine ⟨⟨h2.1, h3⟩, h2.2.1, fun h4 => ⟨⟨?_, hw.1.2⟩, hw.2⟩, fun h4 => ⟨h2.2.2 h4.1.1, h3⟩⟩
    exact (congrArg (fun y => (y, edge P 1) ∈ (X.unzip 1).wall) h2.2.1).mp ((h.fst _ h2.1).2.2 h4.1)
  · have h2 := h.fst _ hw.1
    refine ⟨⟨mem_linkPart_iff.1 h2.1, (linkMap_of_mem (mem_linkPart_iff.1 h2.1)).trans ?_⟩, h2.2.1⟩
    exact (congrArg (fun y => X.link 0 1 (Fin.zero_le 1) (y, edge P 0)) h2.2.1).trans hw.2

variable [FiniteDimensional ℝ P.Vec]

/-- **The link map is a fold map**: proper, a fold over the walls and a finite covering off them.
-/
theorem HasConstructibleLinks.isFoldMap (hX : X.HasConstructibleLinks)
    (h : ((X.unzip 1).withFrame 0).IsOpenProduct U f g) :
    Topology.Fold.IsFoldMap 2 ((X.unzip 0).points (start P)) {y | (y, start P) ∈ (X.unzip 0).wall}
      ((X.unzip 1).points (edge P 1)) (linkPart X U) {y | (y, edge P 1) ∈ (X.unzip 1).wall}
        (linkMap X U g) where
  exists_isOpen := ⟨{y | (y, edge P 0) ∈ U}, h.isOpen.preimage (by fun_prop), rfl⟩
  contDiffOn := (isLinkMap_linkMap h).contDiffOn_points (mem_singleton _)
  mapsTo y hy := (isLinkMap_linkMap h).mapsTo (y, start P) hy rfl
  mapsTo_wall y hy := (isLinkMap_linkMap h).mapsTo_wall (y, start P) ⟨hy.2, hy.1.2⟩ rfl
  proper K hK hKc := by
    have hK' : IsCompact {x : (X.unzip 0).points (start P) | x.1 ∈ K} :=
      IsEmbedding.subtypeVal.isInducing.isCompact_preimage_iff (by simpa) |>.2 hKc
    refine (congrArg IsCompact (Set.ext fun y => ⟨?_, fun hy => ?_⟩)).mp
      (((isProperMap_linkFibre h).isCompact_preimage hK').image continuous_subtype_val)
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, (congrArg (· ∈ K) (linkFibre_val h y)).mp hy⟩
    · exact ⟨⟨y, hy.1⟩, (congrArg (· ∈ K) (linkFibre_val h ⟨y, hy.1⟩)).mpr hy.2, rfl⟩
  wall_subset := fun y hy => (X.isManifold 0).subset hy
  exists_isClosed := by
    obtain ⟨Z, hZ, h⟩ := isClosed_induced_iff.1 ((X.isManifold 0).isClosed_walls (start P))
    refine ⟨Z, hZ, Set.ext fun y => ⟨fun hy => (Set.ext_iff.1 h ⟨y, hy.1⟩).1 hy.2, fun hy => ?_⟩⟩
    exact ⟨(X.isManifold 0).subset hy, (Set.ext_iff.1 h ⟨y, (X.isManifold 0).subset hy⟩).2 hy⟩
  isFoldAt b hb := by
    refine ((isLinkMap_linkMap h).isFoldAt (isManifold_linkFamily h.isOpen) (isManifold_start X)
      (isSmoothOn_linkMap h) (hX.isFibreBundle_linkMap h) hb).congr_wall fun y hy => ?_
    exact and_iff_left hy.2
  isEvenAt b hb := (isLinkMap_linkMap h).isEvenAt (isManifold_linkFamily h.isOpen)
    (isManifold_start X) (isSmoothOn_linkMap h) hb

/-- **The total space over the 1-simplex, without its end, is an open mapping cylinder** of a fold
map `p` from an open part `U` of the fibre `X₁` over the end to the fibre `X₀` over the start.  The
walls of the total space are those of `X₀` and of `X₁`, and the product of `X₁` and the open edge
has charts near each of its points. -/
theorem HasConstructibleLinks.exists_isOpenCylinder {X : WalledBundle (simplex 0) 1}
    (hX : X.HasConstructibleLinks) :
    ∃ (N N' : ℕ) (X₀ A₀ : Set (Fin N' → ℝ)) (X₁ U A : Set (Fin N → ℝ))
      (p : (Fin N → ℝ) → Fin N' → ℝ) (i₀ : X₀ → X.belowEnd)
      (i₁ : (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set ((Fin N → ℝ) × ℝ)) → X.belowEnd),
      Topology.Fold.IsFoldMap 2 X₀ A₀ X₁ U A p ∧
        Topology.Fold.IsOpenCylinder X₀ X₁ U p i₀ i₁ ∧
          (∀ x, (i₀ x).1.1 = 0 ∧ ((i₀ x).1 ∈ X.walls ↔ x.1 ∈ A₀)) ∧
            (∀ z, (base (i₁ z).1).2.1 1 = z.1.2 ∧ ((i₁ z).1 ∈ X.walls ↔ z.1.1 ∈ A)) ∧
              ∃ (W : Set (X₁ ×ˢ Ioo (0 : ℝ) 1 : Set ((Fin N → ℝ) × ℝ))) (hW : IsClosed W),
                W = {z | z.1.1 ∈ A} ∧ ∀ x, ∀ O ∈ 𝓝 x,
                  ∃ φ ∈ Topology.wallCharts hW, x ∈ range φ.map ∧ range φ.map ⊆ O := by
  have hm := X.isManifold 1
  obtain ⟨U, f, g, h⟩ := ((X.unzip 1).withFrame 0).exists_isOpenProduct hm.exists_isChartAt
    hm.subset (X.isFibreBundle 1)
  refine ⟨_, _, _, _, _, _, _, _, ofStart, ofEdge h, hX.isFoldMap h, isOpenCylinder h,
    fun x => ?_, fun z => ⟨base_ofEdge h z, ?_⟩, _, hm.isClosed_prodWalls, rfl,
      fun y O hO => hm.exists_mem_wallCharts_prod isOpen_Ioo y hO⟩
  · have e : (ofStart x).1 = totalPoint (⟨(x.1, start (simplex 0)), x.2⟩ : (X.unzip 0).space)
        fun k => Fin.elim0 k := toTotal_eq_totalPoint _
    rw [e]
    exact ⟨rfl, Iff.rfl⟩
  · have hz := (mem_part_iff h z.2.2.1).2 ⟨z.2.1, z.2.2.2.le⟩
    have e : (ofEdge h z).1 = totalPoint (h.homeomorph.symm ⟨(z.1.1, edge _ z.1.2), hz⟩)
        fun _ => ⟨z.2.2.1, z.2.2.2.le⟩ := toTotal_eq_totalPoint _
    have h1 := h.snd _ hz
    rw [e]
    refine ⟨fun hw => ?_, h1.2.2⟩
    exact (congrArg (fun y => (y, edge (simplex 0) 1) ∈ (X.unzip 1).wall) h1.2.1).mp
      ((h.fst _ h1.1).2.2 hw)

end WalledBundle

end HigherFusion
