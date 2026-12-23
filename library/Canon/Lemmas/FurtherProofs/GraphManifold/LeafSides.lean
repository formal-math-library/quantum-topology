/-
The leaves of the universal cover of a taut foliation, and their sides.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Lemmas.FurtherProofs.GraphManifold.CompactLeaf
import Canon.Lemmas.FurtherProofs.GraphManifold.FacingLeaves
import Canon.Lemmas.FurtherProofs.GraphManifold.LeafUniversalCover
import Canon.Lemmas.FurtherProofs.GraphManifold.PlaneSide
import Canon.Lemmas.FurtherProofs.GraphManifold.TiltedPath
import Canon.Lemmas.Surface.FlatCover.LiftBasic

/-!
# The leaves of the universal cover and their sides

Let `F` be a taut foliation of codimension one of a closed three-manifold whose maps to the circle
have logarithms.  If the leaves of the universal cover are simply connected and no upward path
returns to one of them, then they are closed planes.  The universal cover with the action of the
fundamental group is then a cocompact action on a foliated space, and the sides of the leaves are
simply connected.

## Main results

* `LeafSpace.exists_isBox`: boxes in the universal cover.
* `LeafSpace.nonempty_homeomorph_plane`: the leaves of the universal cover are planes.
* `LeafSpace.exists_isLeafAction`: the action of the fundamental group.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {x : Y}

/-- The charts of a foliation make the space a manifold. -/
abbrev foliationCharts (F : CodimensionFoliation 3 1 Y) :
    ChartedSpace (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1)) Y where
  atlas := F.charts
  chartAt y := (F.exists_mem_charts y).choose
  mem_chart_source y := (F.exists_mem_charts y).choose_spec.2
  chart_mem_atlas y := (F.exists_mem_charts y).choose_spec.1

theorem locallyPathConnectedSpace_of_foliation (F : CodimensionFoliation 3 1 Y) :
    LocallyPathConnectedSpace Y :=
  let _ := foliationCharts F
  ChartedSpace.locallyPathConnectedSpace
    (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1)) Y

theorem semilocallySimplyConnected_of_foliation (F : CodimensionFoliation 3 1 Y) :
    SemilocallySimplyConnected Y :=
  let _ := foliationCharts F
  ChartedSpace.semilocallySimplyConnected
    (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1)) Y

theorem secondCountableTopology_of_foliation [CompactSpace Y] (F : CodimensionFoliation 3 1 Y) :
    SecondCountableTopology Y :=
  let _ := foliationCharts F
  ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin (3 - 1)) × EuclideanSpace ℝ (Fin 1)) Y

namespace LeafSpace

open UniversalCover

section

variable [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]

/-- The ends of a path in the universal cover differ by its image. -/
theorem snd_eq_trans (hY : SemilocallySimplyConnected Y) {z w : UniversalCover Y x} (c : Path z w) :
    w.2 = z.2.trans (.mk (c.map (isCoveringMap_proj hY).continuous)) :=
  eq_of_heq (Sigma.mk.inj ((congrArg Subtype.val
    ((isCoveringMap_proj hY).monodromy_map (.mk c))).symm.trans (monodromy_proj hY z.2 _))).2

/-- A path in a leaf of the universal cover. -/
theorem mk_eq_of_isLeafMap (hY : SemilocallySimplyConnected Y) {z w : UniversalCover Y x}
    (c : Path z w) (hc : IsLeafMap F fun t => (c t).proj) : mk F z.2 = mk F w.2 :=
  mk_eq_mk_iff.2 ⟨_, hc, snd_eq_trans hY c⟩

/-- A path in the universal cover that crosses the leaves upwards. -/
theorem isBelow_of_isHeightAt (hY : SemilocallySimplyConnected Y) {z w : UniversalCover Y x}
    (c : Path z w) (hc : ∀ s, IsHeightAt S (fun t => (c t).proj) (fun r => (r : ℝ)) s) :
    IsBelow S (mk F z.2) (mk F w.2) :=
  ⟨_, _, z.2, _, isUpPath_iff.2 hc, rfl, by rw [snd_eq_trans hY c]⟩

/-- Along an upward path in the universal cover the leaves become larger. -/
theorem isBelow_of_lt (hY : SemilocallySimplyConnected Y) {z w : UniversalCover Y x}
    {c : Path z w} (hc : ∀ s, IsHeightAt S (fun t => (c t).proj) (fun r => (r : ℝ)) s) {s t : I}
    (h : s < t) : IsBelow S (mk F (c s).2) (mk F (c t).2) :=
  isBelow_of_isHeightAt hY (c.subpath s t) fun r =>
    ((hc _).comp (Icc.continuous_convexComb s t).continuousAt).congr <| .of_forall fun p => by
      have h : (s : ℝ) < t := h
      simp only [Function.comp_apply, Icc.coe_convexComb]
      constructor <;> intro h' <;> nlinarith

/-- Points of the universal cover that differ by a path are joined by its lift. -/
theorem exists_lift (hY : SemilocallySimplyConnected Y) {z w : UniversalCover Y x}
    {t : Path z.1 w.1} (h : w.2 = z.2.trans (.mk t)) : ∃ c : Path z w, ∀ r, (c r).proj = t r := by
  have h0 : t 0 = z.proj := t.source
  have h1 := monodromy_proj hY z.2 (.mk t)
  rw [← h] at h1
  exact ⟨⟨(isCoveringMap_proj hY).liftPath t z h0, (isCoveringMap_proj hY).liftPath_zero _ _ h0,
    h1⟩, congrFun ((isCoveringMap_proj hY).liftPath_lifts _ _ h0)⟩

/-- Along an upward path the leaves near the ends lie between those of the ends. -/
theorem frequently_isBelow (hY : SemilocallySimplyConnected Y) {z w : UniversalCover Y x}
    {t : Path z.1 w.1} (ht : IsUpPath S t) (h : w.2 = z.2.trans (.mk t)) :
    (∃ᶠ v in 𝓝 z, IsBelow S (mk F z.2) (mk F v.2) ∧ IsBelow S (mk F v.2) (mk F w.2)) ∧
      ∃ᶠ v in 𝓝 w, IsBelow S (mk F z.2) (mk F v.2) ∧ IsBelow S (mk F v.2) (mk F w.2) := by
  obtain ⟨c, hc⟩ := exists_lift hY h
  have hc' : ∀ s, IsHeightAt S (fun t => (c t).proj) (fun r => (r : ℝ)) s := by
    simpa only [hc] using isUpPath_iff.1 ht
  have key : ∀ r ∈ Ioo (0 : I) 1,
      IsBelow S (mk F z.2) (mk F (c r).2) ∧ IsBelow S (mk F (c r).2) (mk F w.2) := fun r hr => by
    have h := And.intro (isBelow_of_lt (F := F) hY hc' hr.1) (isBelow_of_lt (F := F) hY hc' hr.2)
    rwa [c.source, c.target] at h
  have h₀ := left_nhdsWithin_Ioo_neBot (zero_lt_one (α := I))
  have h₁ := right_nhdsWithin_Ioo_neBot (zero_lt_one (α := I))
  have hc₀ := (c.continuous.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))
  have hc₁ := (c.continuous.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioo 0 1))
  rw [c.source] at hc₀
  rw [c.target] at hc₁
  exact ⟨hc₀.frequently (eventually_mem_nhdsWithin.mono key).frequently,
    hc₁.frequently (eventually_mem_nhdsWithin.mono key).frequently⟩

/-- Just below a leaf of the universal cover lie leaves above a given lower one. -/
theorem IsBelow.frequently_lower (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    {l : LeafSpace F x} {z : UniversalCover Y x} (h : IsBelow S l (mk F z.2)) :
    ∃ᶠ w in 𝓝 z, IsBelow S l (mk F w.2) ∧ IsBelow S (mk F w.2) (mk F z.2) := by
  obtain ⟨y, _, g, t, ht, rfl, e⟩ := h
  obtain ⟨δ, hδ, hz⟩ := mk_eq_mk_iff.1 e.symm
  obtain ⟨t', ht', he⟩ := ht.exists_homotopic_trans hS hδ
  exact (frequently_isBelow hY (z := ⟨y, g⟩) ht' (by
    rw [hz, Path.Homotopic.Quotient.eq.2 he, Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.trans_assoc])).2

/-- Just above a leaf of the universal cover lie leaves below a given higher one. -/
theorem IsBelow.frequently_upper (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    {l : LeafSpace F x} {z : UniversalCover Y x} (h : IsBelow S (mk F z.2) l) :
    ∃ᶠ w in 𝓝 z, IsBelow S (mk F z.2) (mk F w.2) ∧ IsBelow S (mk F w.2) l := by
  obtain ⟨_, y, g, t, ht, e, rfl⟩ := h
  obtain ⟨δ, hδ, rfl⟩ := mk_eq_mk_iff.1 e
  obtain ⟨t', ht', he⟩ := ht.exists_homotopic_leaf_trans hS hδ
  exact (frequently_isBelow hY (w := ⟨y, (z.2.trans (.mk δ)).trans (.mk t)⟩) ht' (by
    rw [Path.Homotopic.Quotient.eq.2 he, Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.trans_assoc])).1

/-- Around every point of the universal cover there are small boxes. -/
theorem exists_isBox (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (z : UniversalCover Y x) {W : Set (UniversalCover Y x)} (hW : W ∈ 𝓝 z) :
    ∃ B : EuclideanSpace ℝ (Fin 2) × ℝ → UniversalCover Y x, IsOpenEmbedding B ∧
      IsBox S (proj ∘ B) ∧ z ∈ range B ∧ range B ⊆ W := by
  obtain ⟨e, hz, he⟩ := (isCoveringMap_proj (x₀ := x) hY).isLocalHomeomorph z
  obtain ⟨β, hβ, hzβ, hβW⟩ := hS.exists_isBox (proj z) (W := e.target ∩ e.symm ⁻¹' W) <| by
    rw [he]
    exact inter_mem (e.open_target.mem_nhds (e.map_source hz))
      ((e.continuousAt_symm (e.map_source hz)).preimage_mem_nhds (by rwa [e.left_inv hz]))
  have hβe : proj ∘ e.symm ∘ β = β := funext fun w => by
    rw [Function.comp_apply, he]
    exact e.right_inv (hβW ⟨w, rfl⟩).1
  have hc : Continuous (e.symm ∘ β) :=
    e.continuousOn_symm.comp_continuous hβ.isOpenEmbedding.continuous fun w => (hβW ⟨w, rfl⟩).1
  refine ⟨e.symm ∘ β, (isCoveringMap_proj hY).isLocalHomeomorph.isOpenEmbedding_of_comp
    (by rw [hβe]; exact hβ.isOpenEmbedding) hc, by rwa [hβe], ?_,
    range_subset_iff.2 fun w => (hβW ⟨w, rfl⟩).2⟩
  obtain ⟨w, hw⟩ := hzβ
  exact ⟨w, by rw [Function.comp_apply, hw, he, e.left_inv hz]⟩

/-- The points of a box at one height lie in one leaf. -/
theorem mk_eq_of_isBox (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    {B : EuclideanSpace ℝ (Fin 2) × ℝ → UniversalCover Y x} (hB : Continuous B)
    (hβ : IsBox S (proj ∘ B)) {v w : EuclideanSpace ℝ (Fin 2) × ℝ} (h : v.2 = w.2) :
    mk F (B v).2 = mk F (B w).2 :=
  mk_eq_of_isLeafMap hY ((Path.segment v w).map hB) <|
    (hβ.isLeafMap_iff hS (Path.segment v w).continuous).2 fun s => .of_forall fun t => by
      simp [AffineMap.lineMap_apply, h]

/-- In a box the leaves are ordered by their heights. -/
theorem isBelow_of_isBox (hY : SemilocallySimplyConnected Y)
    {B : EuclideanSpace ℝ (Fin 2) × ℝ → UniversalCover Y x} (hB : Continuous B)
    (hβ : IsBox S (proj ∘ B)) {v w : EuclideanSpace ℝ (Fin 2) × ℝ} (h : v.2 < w.2) :
    IsBelow S (mk F (B v).2) (mk F (B w).2) :=
  isBelow_of_isHeightAt hY ((Path.segment v w).map hB) fun s =>
    ((hβ.isHeightAt _).comp (Path.segment v w).continuous.continuousAt).congr <|
      .of_forall fun t => by
        simp [AffineMap.lineMap_apply, h]

variable [PartialOrder (LeafSpace F x)]

/-- Around every point of the universal cover the leaves are ordered like a line. -/
theorem exists_strictMono_box (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (z : UniversalCover Y x) :
    ∃ (B : EuclideanSpace ℝ (Fin 2) × ℝ → UniversalCover Y x) (f : ℝ → LeafSpace F x),
      IsOpenEmbedding B ∧ z ∈ range B ∧ StrictMono f ∧ ∀ v, mk F (B v).2 = f v.2 := by
  obtain ⟨B, hB, hβ, hz, -⟩ := exists_isBox hS hY z univ_mem
  exact ⟨B, fun r => mk F (B (0, r)).2, hB, hz,
    fun r s h => (hlt _ _).2 (isBelow_of_isBox hY hB.continuous hβ h),
    fun v => mk_eq_of_isBox hS hY hB.continuous hβ rfl⟩

/-- Leaves that are near each other are comparable. -/
theorem eventually_cmp (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (z : UniversalCover Y x) :
    ∀ᶠ w in 𝓝 z, LeafOrder.Cmp (mk F z.2) (mk F w.2) := by
  obtain ⟨B, f, hB, ⟨v, rfl⟩, hf, h⟩ := exists_strictMono_box hS hY hlt z
  filter_upwards [hB.isOpen_range.mem_nhds ⟨v, rfl⟩]
  rintro _ ⟨w, rfl⟩
  rw [h, h]
  exact (le_total v.2 w.2).imp (hf.monotone ·) (hf.monotone ·)

/-- The leaves above a given one fill an open set. -/
theorem isOpen_setOf_lt_mk (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (a : LeafSpace F x) :
    IsOpen {z : UniversalCover Y x | a < mk F z.2} := isOpen_iff_mem_nhds.2 fun z hz => by
  obtain ⟨B, f, hB, hz', hf, h⟩ := exists_strictMono_box hS hY hlt z
  obtain ⟨_, ⟨h₁, h₂⟩, w, rfl⟩ := (((hlt _ _).1 hz).frequently_lower hS hY).and_eventually
    (hB.isOpen_range.mem_nhds hz') |>.exists
  obtain ⟨v, rfl⟩ := hz'
  have hwv : f w.2 < f v.2 := (h w).symm.trans_lt (((hlt _ _).2 h₂).trans_eq (h v))
  refine mem_of_superset (hB.isOpenMap.image_mem_nhds
    ((isOpen_lt continuous_const continuous_snd).mem_nhds (hf.lt_iff_lt.1 hwv))) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ((hlt _ _).2 h₁).trans ((h w).trans_lt ((hf hu).trans_eq (h u).symm))

/-- The leaves below a given one fill an open set. -/
theorem isOpen_setOf_mk_lt (hS : IsCoorientation F S) (hY : SemilocallySimplyConnected Y)
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m) (a : LeafSpace F x) :
    IsOpen {z : UniversalCover Y x | mk F z.2 < a} := isOpen_iff_mem_nhds.2 fun z hz => by
  obtain ⟨B, f, hB, hz', hf, h⟩ := exists_strictMono_box hS hY hlt z
  obtain ⟨_, ⟨h₁, h₂⟩, w, rfl⟩ := (((hlt _ _).1 hz).frequently_upper hS hY).and_eventually
    (hB.isOpen_range.mem_nhds hz') |>.exists
  obtain ⟨v, rfl⟩ := hz'
  have hvw : f v.2 < f w.2 := (h v).symm.trans_lt (((hlt _ _).2 h₁).trans_eq (h w))
  refine mem_of_superset (hB.isOpenMap.image_mem_nhds
    ((isOpen_lt continuous_snd continuous_const).mem_nhds (hf.lt_iff_lt.1 hvw))) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ((h u).trans_lt ((hf hu).trans_eq (h w).symm)).trans ((hlt _ _).2 h₂)

end

/-- **The leaves of the universal cover are planes.** -/
theorem nonempty_homeomorph_plane [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y]
    (hS : IsCoorientation F S) (hF : IsTopologicallyTaut F)
    (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u) (h₁ : ∀ l : LeafSpace F x, ¬ IsBelow S l l)
    (h₂ : ∀ a (d : Path a a), IsLeafMap F d → d.Homotopic (.refl a) → IsLeafHomotopic F d (.refl a))
    (l : LeafSpace F x) : Nonempty ({z : UniversalCover Y x | mk F z.2 = l} ≃ₜ ℂ) := by
  have := locallyPathConnectedSpace_of_foliation F
  have := secondCountableTopology_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  have hπ := isCoveringMap_proj (x₀ := x) hsc
  have := simplyConnectedSpace (x₀ := x) hsc
  obtain ⟨⟨y, g⟩, rfl⟩ := Quot.exists_rep l
  obtain ⟨p, hp, rfl⟩ := exists_isLeafPlane (F := F)
    (fun C ho hne => not_isCompact_of_isTopologicallyTaut hS hF hY ho hne) y
  obtain ⟨P, ⟨hP0, hPp⟩, -⟩ :=
    hπ.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ 0 ⟨p 0, g⟩ rfl
  obtain rfl : (fun w => (P w).proj) = p := hPp
  have hq : IsCoveringMap fun w => Leafwise.of F (P w).proj := hp
  have hleaf {Z : Type} [TopologicalSpace Z] {f : Z → ℂ} (hf : Continuous f) :
      IsLeafMap F fun t => (P (f t)).proj :=
    (Leafwise.continuous_of_comp_iff.1 (hq.continuous.comp hf)).2
  -- the lifted plane is the leaf
  have hl : ∀ w, mk F (P w).2 = mk F g := fun w => by
    rw [← mk_eq_of_isLeafMap hsc ((Path.segment 0 w).map P.continuous) (hleaf (map_continuous _)),
      hP0]
  have hsurj : ∀ z : UniversalCover Y x, mk F z.2 = mk F g → ∃ w, P w = z := fun z hz => by
    obtain ⟨δ, hδ, he⟩ := mk_eq_mk_iff.1 hz.symm
    have h0 : Leafwise.path δ hδ 0 = Leafwise.of F (P 0).proj := (Leafwise.path δ hδ).source
    have h := monodromy_proj hsc g (.mk δ)
    rw [← he] at h
    refine ⟨hq.liftPath _ 0 h0 1, Eq.trans ?_ h⟩
    exact DFunLike.congr_fun ((hπ.eq_liftPath_iff' (Γ := P.comp (hq.liftPath _ 0 h0)) _).2
      ⟨hq.liftPath_lifts _ 0 h0, by rw [ContinuousMap.comp_apply, hq.liftPath_zero _ 0 h0, hP0]⟩) 1
  have hinj : Function.Injective P := fun v w hvw => by
    have h0 := (SimplyConnectedSpace.paths_homotopic (((Path.segment v w).map P.continuous).cast rfl
      hvw) (.refl _)).map ⟨_, hπ.continuous⟩
    have hd := hleaf (map_continuous (Path.segment v w))
    have h := (Leafwise.isLeafHomotopic_iff hd (.refl F _)).1 (h₂ _ _ hd h0)
    exact congrArg Subtype.val <| (congrFun hq.monodromy_refl _).symm.trans <|
      hq.monodromy_eq_of_map_eq (ex := ⟨v, rfl⟩)
        (ey := ⟨w, congrArg (fun z : UniversalCover Y x => Leafwise.of F z.proj) hvw.symm⟩)
        (.mk (Path.segment v w)) (Path.Homotopic.Quotient.eq.2 h)
  have hopen : ∀ w, ∀ O ∈ 𝓝 w, ∀ᶠ z in 𝓝 (P w), mk F z.2 = mk F g → z ∈ P '' O := fun w O hO => by
    obtain ⟨B, hB, hβ, ⟨v, hv⟩, -⟩ := exists_isBox hS hsc (P w) univ_mem
    obtain ⟨s, ⟨hsv, hs⟩, -⟩ := hq.existsUnique_continuousMap_lifts
      (A := EuclideanSpace ℝ (Fin 2)) ⟨fun u => Leafwise.of F (B (u, v.2)).proj,
        Leafwise.continuous_of_comp_iff.2 ⟨hβ.isOpenEmbedding.continuous.comp (by fun_prop),
          (hβ.isLeafMap_iff hS (by fun_prop)).2 fun _ => .of_forall fun _ => rfl⟩⟩ v.1 w
      (congrArg (fun z : UniversalCover Y x => Leafwise.of F z.proj) hv.symm)
    have hPs : ∀ u, P (s u) = B (u, v.2) := congrFun <| hπ.eq_of_comp_eq
      (P.continuous.comp s.continuous) (hB.continuous.comp (by fun_prop)) hs v.1
      ((congrArg P hsv).trans hv.symm)
    have hO' : B '' (Prod.fst ⁻¹' (s ⁻¹' O)) ∈ 𝓝 (P w) := by
      rw [← hv]
      exact hB.isOpenMap.image_mem_nhds (continuous_fst.continuousAt
        (s.continuous.continuousAt (by rwa [hsv])))
    filter_upwards [hO']
    rintro _ ⟨u, hu, rfl⟩ hz
    have hvg : mk F (B v).2 = mk F g := by rw [hv, hl]
    refine ⟨s u.1, hu, (hPs _).trans (congrArg B (Prod.ext rfl ?_))⟩
    rcases lt_trichotomy v.2 u.2 with h | h | h
    · exact absurd (hz ▸ hvg ▸ isBelow_of_isBox (F := F) hsc hB.continuous hβ h) (h₁ _)
    · exact h
    · exact absurd (hz ▸ hvg ▸ isBelow_of_isBox (F := F) hsc hB.continuous hβ h) (h₁ _)
  let P' : ℂ → {z : UniversalCover Y x | mk F z.2 = mk F g} := fun w => ⟨P w, hl w⟩
  refine ⟨((Equiv.ofBijective P' ⟨fun v w h => hinj (congrArg Subtype.val h), fun z => ?_⟩
    ).toHomeomorphOfContinuousOpen (P.continuous.subtype_mk _) ?_).symm⟩
  · obtain ⟨w, hw⟩ := hsurj z z.2
    exact ⟨w, Subtype.ext hw⟩
  · refine IsOpenMap.of_nhds_le fun w O hO => ?_
    filter_upwards [(continuousAt_subtype_val (x := P' w)).eventually (hopen w _ hO)] with z hz
    obtain ⟨v, hv, hvz⟩ := hz z.2
    exact (Subtype.ext hvz : P' v = z) ▸ hv

/-- The fundamental group acts on the universal cover as on the leaf space. -/
abbrev coverAction (x : Y) : MulAction (FundamentalGroup Y x) (UniversalCover Y x) :=
  letI := UniversalCover.mulAction x
  .compHom _ (MulEquiv.inv' (FundamentalGroup Y x)).toMonoidHom

/-- The universal cover is a regular covering for this action. -/
theorem isQuotientCoveringMap_coverAction [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (hY : SemilocallySimplyConnected Y) :
    letI := coverAction x
    IsQuotientCoveringMap (proj : UniversalCover Y x → Y) (FundamentalGroup Y x) := by
  let _ := UniversalCover.mulAction x
  let _ := coverAction x
  have h := isQuotientCoveringMap_proj (x₀ := x) hY
  exact
    { toIsQuotientMap := h.toIsQuotientMap
      continuous_const_smul := fun g => h.continuous_const_smul _
      apply_eq_iff_mem_orbit := fun {a b} => h.apply_eq_iff_mem_orbit.trans
        ((MulEquiv.inv' (FundamentalGroup Y x)).surjective.exists (p := fun g => g • b = a))
      disjoint := fun z => by
        obtain ⟨U, hU, h⟩ := h.disjoint z
        exact ⟨U, hU, fun g hg => (map_eq_one_iff _
          (MulEquiv.inv' (FundamentalGroup Y x)).injective).1 (h _ hg)⟩ }

/-- **The action of the fundamental group on the universal cover** is a cocompact action on a
foliated space. -/
theorem exists_isLeafAction [T2Space Y] [CompactSpace Y] [PathConnectedSpace Y]
    (hS : IsCoorientation F S) (hF : IsTopologicallyTaut F)
    (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u)
    (h₂ : ∀ a (d : Path a a), IsLeafMap F d → d.Homotopic (.refl a) → IsLeafHomotopic F d (.refl a))
    [PartialOrder (LeafSpace F x)] [IsLeafOrder (LeafSpace F x)]
    (hlt : ∀ l m : LeafSpace F x, l < m ↔ IsBelow S l m)
    {ρ : FundamentalGroup Y x →* (LeafSpace F x ≃o LeafSpace F x)} (hρ : ∀ g l, ρ g l = g • l) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : MulAction (FundamentalGroup Y x) E)
      (ℓ : E → LeafSpace F x), T2Space E ∧ LocallyCompactSpace E ∧ SecondCountableTopology E ∧
        ConnectedSpace E ∧ ContinuousConstSMul (FundamentalGroup Y x) E ∧
          ProperlyDiscontinuousSMul (FundamentalGroup Y x) E ∧ LeafOrder.IsLeafAction ρ ℓ := by
  have := locallyPathConnectedSpace_of_foliation F
  have := secondCountableTopology_of_foliation F
  have hsc := semilocallySimplyConnected_of_foliation F
  have := simplyConnectedSpace (x₀ := x) hsc
  let _ := coverAction x
  have hq := isQuotientCoveringMap_coverAction (x := x) hsc
  have : T2Space (UniversalCover Y x) := Port.t2Space_of_isCoveringMap hq.isCoveringMap
  have : SecondCountableTopology (UniversalCover Y x) :=
    Port.secondCountableTopology_of_isCoveringMap hq.isCoveringMap
  have : LocallyCompactSpace (UniversalCover Y x) :=
    Port.locallyCompactSpace_of_isCoveringMap hq.isCoveringMap
  have : LocallyPathConnectedSpace (UniversalCover Y x) :=
    hq.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  let ℓ : UniversalCover Y x → LeafSpace F x := fun z => mk F z.2
  have hcmp := eventually_cmp hS hsc hlt
  have hlower := isOpen_setOf_lt_mk hS hsc hlt
  have hupper := isOpen_setOf_mk_lt hS hsc hlt
  have hside : ∀ a, SimplyConnectedSpace (LeafOrder.lowerSide ℓ a) ∧
      LocallyPathConnectedSpace (LeafOrder.lowerSide ℓ a) := fun a => by
    have hbelow : IsOpen {z | LeafOrder.Below a (ℓ z)} := by
      simpa only [LeafOrder.above_toDual] using LeafOrder.isOpen_above
        (ℓ := fun z => OrderDual.toDual (ℓ z)) (a := OrderDual.toDual a) (hupper a)
        fun z => (hcmp z).mono fun w hw => hw.symm
    obtain ⟨e⟩ := nonempty_homeomorph_plane hS hF hY (fun l => by simp [← hlt]) h₂ a
    refine simplyConnectedSpace_side (LeafOrder.isOpen_above (hlower a) hcmp).isClosed_compl
      hbelow.isClosed_compl ?_ ((Homeomorph.setCongr ?_).trans e)
    · exact eq_univ_of_forall fun z => (em _).symm.imp_right LeafOrder.Above.not_below
    · ext z
      refine ⟨fun h => ((LeafOrder.eq_or_above_or_below a (ℓ z)).resolve_right
        (not_or.2 h)), fun h => ?_⟩
      exact ⟨LeafOrder.not_above_of_le (le_of_eq h), fun h' => h'.1 h⟩
  refine ⟨UniversalCover Y x, inferInstance, coverAction x, ℓ, inferInstance,
    inferInstance, inferInstance, inferInstance, hq.toContinuousConstSMul, ⟨fun {K L} hK hL =>
      (hq.finite_smul_inter (hK.union hL)).subset ?_⟩, ?_⟩
  · rintro g ⟨_, ⟨z, hz, rfl⟩, h⟩
    exact ⟨_, ⟨z, .inl hz, rfl⟩, .inr h⟩
  · exact
    { map_smul := fun g z => by rw [hρ]; rfl
      isOpen_lt := hlower
      isOpen_gt := hupper
      exists_lt_lt := fun z => by
        obtain ⟨B, f, hB, ⟨v, rfl⟩, hf, h⟩ := exists_strictMono_box hS hsc hlt z
        exact ⟨f (v.2 - 1), f (v.2 + 1), by
          rw [show ℓ (B v) = f v.2 from h v]
          exact ⟨hf (by simp), hf (by simp)⟩⟩
      eventually_cmp := hcmp
      simplyConnectedSpace := fun a => (hside a).1
      locallyPathConnectedSpace := fun a => (hside a).2
      exists_isCompact := by
        obtain ⟨D, hD, h⟩ := hq.exists_isCompact_image_superset isCompact_univ
        refine ⟨D, hD, fun z => ?_⟩
        obtain ⟨w, hw, hwz⟩ := h (mem_univ z.proj)
        obtain ⟨g, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 hwz.symm
        exact ⟨g, smul_mem_smul_set hw⟩ }

end LeafSpace

end FurtherProofs.GraphManifold
