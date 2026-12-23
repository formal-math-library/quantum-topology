import Canon.Lemmas.HigherFusion.Ribbon.Bun.Pieces
import Canon.Lemmas.HigherFusion.Ribbon.Bun.Walls
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Spaces over the simplex with local models

Let open parts of a space over the simplex be open parts of total spaces of resolved bundles, such
that the changes of these charts lift to smooth maps of the unzips.  A point of an unzip is known
from the points of its stratum near it.  So the unzips of the models fit together to an unzip of the
space.

## Main definitions

* `HigherFusion.LocalModels`: the local models of a space.
* `HigherFusion.LocalModels.Unzip`: the unzips of the space.
* `HigherFusion.LocalModels.toSpace`: their maps to the space.

## Main results

* `HigherFusion.LocalModels.isProperMap_toSpace`: the unzips map properly to the space.
* `HigherFusion.LocalModels.isWalledCover`: they are covered by the unzips of the models.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open WalledBundle (toTotal base toTotal_eq_totalPoint)

variable {P : ParameterSpace} {n : ℕ} {X ι : Type} [TopologicalSpace X]

/-- Local models of a space `X` over the parameters and the simplex: open parts of `X` are open
parts of total spaces of constructible bundles, and the changes of these charts lift to smooth maps
of the unzips. -/
structure LocalModels (P : ParameterSpace) (n : ℕ) (X ι : Type) [TopologicalSpace X] where
  /-- The projection. -/
  proj : X → P.Point × stdSimplex ℝ (Fin (n + 1))
  /-- The walls. -/
  walls : Set X
  /-- The bundles. -/
  bundle : ι → WalledBundle P n
  /-- The charts. -/
  chart : ∀ a, OpenPartialHomeomorph X (bundle a).TotalSpace
  exists_mem_source : ∀ x, ∃ a, x ∈ (chart a).source
  base_chart : ∀ a, ∀ x ∈ (chart a).source, base (chart a x) = proj x
  mem_walls : ∀ a, ∀ x ∈ (chart a).source, chart a x ∈ (bundle a).walls ↔ x ∈ walls
  exists_lift : ∀ a b j (y : ((bundle a).unzip j).space), toTotal y ∈ (chart a).target →
    (chart a).symm (toTotal y) ∈ (chart b).source →
      ∃ g : ((bundle a).unzip j).space → ((bundle b).unzip j).space,
        (P.prod (cube j)).IsSmoothAlong (fun z => z.1.2) (fun z => z.1.1) (fun z => (g z).1.1) y ∧
          ∀ᶠ z in 𝓝 y, (g z).1.2 = z.1.2 ∧ toTotal (g z) = chart b ((chart a).symm (toTotal z))

/-- A function that is smooth along another one is so near the point. -/
theorem ParameterSpace.IsSmoothAlong.eventually {Q : ParameterSpace} {Y E F : Type*}
    [TopologicalSpace Y] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {base : Y → Q.Point} {f : Y → E} {g : Y → F} {y : Y}
    (h : Q.IsSmoothAlong base f g y) (hf : ContinuousAt f y) (hb : ContinuousAt base y) :
    ∀ᶠ z in 𝓝 y, Q.IsSmoothAlong base f g z := by
  obtain ⟨G, hG, hg⟩ := h
  have hc : ContinuousAt (fun z => (f z, Q.vec (base z))) y :=
    hf.prodMk (Q.continuous_vec.continuousAt.comp hb)
  filter_upwards [hc.eventually hG.eventually_nhds, hg.eventually_nhds] with z hz hz'
  exact ⟨G, hz, hz'⟩

namespace LocalModels

variable (L : LocalModels P n X ι) (j : Fin (n + 1)) {a b : ι}

/-- The part of an unzip over the chart. -/
def piece (a : ι) : Set ((L.bundle a).unzip j).space := {y | toTotal y ∈ (L.chart a).target}

/-- The point of `X` under a point of an unzip. -/
def under (a : ι) (y : ((L.bundle a).unzip j).space) : X := (L.chart a).symm (toTotal y)

/-- The points of the stratum near a point of an unzip. -/
def near (a : ι) (y : ((L.bundle a).unzip j).space) : Filter X :=
  map (L.under j a) (𝓝[(L.bundle a).inner j] y)

variable {L j}

/-- The part of an unzip over the chart is open. -/
theorem isOpen_piece : IsOpen (L.piece j a) :=
  (L.chart a).open_target.preimage WalledBundle.continuous_toTotal

/-- The map to `X` is continuous over the chart. -/
theorem continuousOn_under : ContinuousOn (L.under j a) (L.piece j a) :=
  (L.chart a).continuousOn_symm.comp WalledBundle.continuous_toTotal.continuousOn fun _ h => h

/-- The near points of a point of an unzip are near its point of `X`. -/
theorem near_le {y : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a) :
    L.near j a y ≤ 𝓝 (L.under j a y) :=
  (map_mono nhdsWithin_le_nhds).trans (continuousOn_under.continuousAt (isOpen_piece.mem_nhds hy))

instance (y : ((L.bundle a).unzip j).space) : NeBot (L.near j a y) := map_neBot

/-- Points of the unzips over the open cube are determined by their points in `X`. -/
theorem injOn_under : InjOn (L.under j a) ((L.bundle a).inner j ∩ L.piece j a) :=
  fun _ hx _ hy h => WalledBundle.injOn_toTotal hx.1 hy.1 ((L.chart a).symm.injOn hx.2 hy.2 h)

/-- A point of an unzip is known from its near points. -/
theorem eq_of_near_le {y y' : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a)
    (hy' : y' ∈ L.piece j a) (h : L.near j a y ≤ L.near j a y') : y = y' := by
  have hs {y} (hy : y ∈ L.piece j a) :
      (L.bundle a).inner j ∩ L.piece j a ∈ 𝓝[(L.bundle a).inner j] y :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_piece.mem_nhds hy))
  have h1 := (map_le_map_iff_of_injOn (hs hy) (hs hy') injOn_under).1 h
  have := (P.prod (cube j)).t2Space
  exact tendsto_nhds_unique (f := id) (l := 𝓝[(L.bundle a).inner j] y) nhdsWithin_le_nhds
    (h1.trans nhdsWithin_le_nhds)

/-- Lifts of the change of two charts take near points to near points. -/
theorem near_le_near {y : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a)
    (hb : L.under j a y ∈ (L.chart b).source)
    {g : ((L.bundle a).unzip j).space → ((L.bundle b).unzip j).space} (hc : ContinuousAt g y)
    (hg : ∀ᶠ z in 𝓝 y, (g z).1.2 = z.1.2 ∧ toTotal (g z) = L.chart b (L.under j a z)) :
    L.near j a y ≤ L.near j b (g y) := by
  have h1 : Tendsto g (𝓝[(L.bundle a).inner j] y) (𝓝[(L.bundle b).inner j] (g y)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hc.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hg, self_mem_nhdsWithin] with z hz hzi k
    exact (congrArg (fun b => b.2 k ∈ Ioc 0 1) hz.1).mpr (hzi k)
  refine le_trans (le_of_eq ?_) (map_mono h1 : map (L.under j b) _ ≤ _)
  rw [map_map]
  refine Filter.map_congr (nhdsWithin_le_nhds ?_)
  have h2 := (continuousOn_under.continuousAt (isOpen_piece.mem_nhds hy)).eventually
    ((L.chart b).open_source.mem_nhds hb)
  filter_upwards [hg, h2] with z hz hz'
  exact ((congrArg (L.chart b).symm hz.2).trans ((L.chart b).left_inv hz')).symm

/-- Near a point of two charts the points of the unzips are the same. -/
theorem exists_near_eq {y : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a)
    (hb : L.under j a y ∈ (L.chart b).source) :
    ∃ g : ((L.bundle a).unzip j).space → ((L.bundle b).unzip j).space,
      (P.prod (cube j)).IsSmoothAlong (fun z => z.1.2) (fun z => z.1.1) (fun z => (g z).1.1) y ∧
        ContinuousAt g y ∧ ∀ᶠ z in 𝓝 y, (g z).1.2 = z.1.2 ∧ g z ∈ L.piece j b ∧
          L.near j a z = L.near j b (g z) := by
  have key {a b} {y : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a)
      (hb : L.under j a y ∈ (L.chart b).source) :
      ∃ g : ((L.bundle a).unzip j).space → ((L.bundle b).unzip j).space,
      (P.prod (cube j)).IsSmoothAlong (fun z => z.1.2) (fun z => z.1.1) (fun z => (g z).1.1) y ∧
        ContinuousAt g y ∧ ∀ᶠ z in 𝓝 y, (g z).1.2 = z.1.2 ∧ z ∈ L.piece j a ∧
          L.under j a z ∈ (L.chart b).source ∧ toTotal (g z) = L.chart b (L.under j a z) ∧
            L.near j a z ≤ L.near j b (g z) := by
    obtain ⟨g, hs, hg⟩ := L.exists_lift a b j y hy hb
    have hc : ∀ᶠ z in 𝓝 y, ContinuousAt g z := by
      filter_upwards [hs.eventually (by fun_prop) (by fun_prop), hg.eventually_nhds] with z hz hz'
      refine IsInducing.subtypeVal.continuousAt_iff.2 ?_
      refine (hz.continuousAt (by fun_prop) (by fun_prop)).prodMk
        (ContinuousAt.congr (f := fun z => z.1.2) (by fun_prop) ?_)
      exact hz'.mono fun _ h => h.1.symm
    have h2 := (continuousOn_under.continuousAt (isOpen_piece.mem_nhds hy)).eventually
      ((L.chart b).open_source.mem_nhds hb)
    refine ⟨g, hs, hc.self_of_nhds, ?_⟩
    filter_upwards [hc, hg.eventually_nhds, isOpen_piece.mem_nhds hy, h2] with z hz hz' hza hzb
    exact ⟨hz'.self_of_nhds.1, hza, hzb, hz'.self_of_nhds.2, near_le_near hza hzb hz hz'⟩
  obtain ⟨g, hs, hc, hg⟩ := key hy hb
  refine ⟨g, hs, hc, ?_⟩
  filter_upwards [hg] with z ⟨hzg, hza, hzb, hz, hle⟩
  have hgb : g z ∈ L.piece j b := 
    (congrArg (· ∈ (L.chart b).target) hz).mpr ((L.chart b).map_source hzb)
  have hu : L.under j b (g z) = L.under j a z :=
    (congrArg (L.chart b).symm hz).trans ((L.chart b).left_inv hzb)
  have hua : L.under j b (g z) ∈ (L.chart a).source := hu ▸ (L.chart a).map_target hza
  obtain ⟨g', -, -, hg'⟩ := key hgb hua
  obtain ⟨-, -, -, hz', hle'⟩ := hg'.self_of_nhds
  have e : z = g' (g z) := eq_of_near_le hza
    ((congrArg (· ∈ (L.chart a).target) hz').mpr ((L.chart a).map_source hua)) (hle.trans hle')
  exact ⟨hzg, hgb, hle.antisymm (hle'.trans_eq (congrArg (L.near j a) e.symm))⟩

/-- Points of the unzips with the same near points have the same point of `X`. -/
theorem under_eq [T2Space X] {y : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a)
    {y' : ((L.bundle b).unzip j).space} (hy' : y' ∈ L.piece j b)
    (h : L.near j a y = L.near j b y') : L.under j a y = L.under j b y' :=
  eq_of_nhds_neBot (.mono inferInstance (le_inf (near_le hy) (h.trans_le (near_le hy'))))

/-- Near points with the same near points the unzips are the same. -/
theorem exists_eq_near_eq [T2Space X] {y : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a)
    {y' : ((L.bundle b).unzip j).space} (hy' : y' ∈ L.piece j b)
    (h : L.near j a y = L.near j b y') :
    ∃ g : ((L.bundle a).unzip j).space → ((L.bundle b).unzip j).space, g y = y' ∧
      (P.prod (cube j)).IsSmoothAlong (fun z => z.1.2) (fun z => z.1.1) (fun z => (g z).1.1) y ∧
        ContinuousAt g y ∧ ∀ᶠ z in 𝓝 y, (g z).1.2 = z.1.2 ∧ g z ∈ L.piece j b ∧
          L.near j a z = L.near j b (g z) := by
  obtain ⟨g, hs, hc, hg⟩ := exists_near_eq hy
    ((congrArg (· ∈ (L.chart b).source) (under_eq hy hy' h)).mpr ((L.chart b).map_target hy'))
  exact ⟨g, eq_of_near_le hg.self_of_nhds.2.1 hy' (hg.self_of_nhds.2.2.symm.trans h).le, hs, hc, hg⟩

variable (L j) in
/-- The unzip of the closure of the stratum `j` of `X`, which consists of those of the charts. -/
def Unzip : Type := Quotient (Setoid.ker fun y : Σ a, L.piece j a => L.near j y.1 y.2.1)

instance : TopologicalSpace (L.Unzip j) :=
  inferInstanceAs (TopologicalSpace (Quotient (Setoid.ker fun y : Σ a, L.piece j a =>
    L.near j y.1 y.2.1)))

variable (L j) in
/-- The point of the unzip in a chart. -/
def ofPiece (a : ι) (y : L.piece j a) : L.Unzip j := Quotient.mk _ ⟨a, y⟩

/-- Points of the unzips of two models are the same if their near points are. -/
theorem ofPiece_eq_ofPiece {y : L.piece j a} {y' : L.piece j b} :
    L.ofPiece j a y = L.ofPiece j b y' ↔ L.near j a y.1 = L.near j b y'.1 := Quotient.eq

/-- Every point of the unzip lies in a chart. -/
theorem exists_ofPiece_eq (q : L.Unzip j) : ∃ a y, L.ofPiece j a y = q :=
  Quotient.inductionOn q fun y => ⟨y.1, y.2, rfl⟩

/-- The unzip of a model is, over the chart, an open part of the unzip. -/
theorem isOpenEmbedding_ofPiece [T2Space X] (a : ι) : IsOpenEmbedding (L.ofPiece j a) := by
  refine .of_continuous_injective_isOpenMap (continuous_quotient_mk'.comp continuous_sigmaMk)
    (fun y y' h => Subtype.ext (eq_of_near_le y.2 y'.2 (ofPiece_eq_ofPiece.1 h).le)) fun s hs => ?_
  refine isQuotientMap_quotient_mk'.isOpen_preimage.1 (isOpen_sigma_iff.2 fun b => ?_)
  refine isOpen_iff_mem_nhds.2 fun y ⟨y', hy', h⟩ => ?_
  obtain ⟨g, hgy, -, hc, hg⟩ := exists_eq_near_eq y.2 y'.2 (ofPiece_eq_ofPiece.1 h).symm
  have h1 := hc.eventually (p := fun z => ∀ h : z ∈ L.piece j a, (⟨z, h⟩ : L.piece j a) ∈ s) ?_
  · refine mem_of_superset (continuous_subtype_val.continuousAt.eventually (hg.and h1)) ?_
    exact fun z hz => ⟨⟨g z.1, hz.1.2.1⟩, hz.2 _, ofPiece_eq_ofPiece.2 hz.1.2.2.symm⟩
  · rw [hgy]
    obtain ⟨t, ht, rfl⟩ := isOpen_induced_iff.1 hs
    exact mem_of_superset (ht.mem_nhds hy') fun z hz _ => hz

/-- A point of the unzip lies in every chart that contains its point of `X`. -/
theorem exists_ofPiece_eq_of_mem [T2Space X] {y : ((L.bundle a).unzip j).space}
    (hy : y ∈ L.piece j a) (hb : L.under j a y ∈ (L.chart b).source) :
    ∃ y' : L.piece j b, L.ofPiece j b y' = L.ofPiece j a ⟨y, hy⟩ :=
  have ⟨g, _, _, hg⟩ := exists_near_eq hy hb
  ⟨⟨g y, hg.self_of_nhds.2.1⟩, ofPiece_eq_ofPiece.2 hg.self_of_nhds.2.2.symm⟩

variable [T2Space X]

/-- The map of the unzip to `X`. -/
def toSpace (q : L.Unzip j) : X :=
  Quotient.lift (fun y : Σ a, L.piece j a => L.under j y.1 y.2.1)
    (fun y y' h => under_eq y.2.2 y'.2.2 h) q

@[simp]
theorem toSpace_ofPiece (y : L.piece j a) : toSpace (L.ofPiece j a y) = L.under j a y.1 := rfl

/-- The map of the unzip to `X` is continuous. -/
theorem continuous_toSpace : Continuous (toSpace : L.Unzip j → X) :=
  Continuous.quotient_lift (continuous_sigma fun _ =>
    continuousOn_iff_continuous_domRestrict.1 continuousOn_under) _

/-- The points of the unzip over a chart. -/
theorem range_ofPiece : range (L.ofPiece j a) = toSpace ⁻¹' (L.chart a).source := by
  refine Set.ext fun q => ⟨?_, fun hq => ?_⟩
  · rintro ⟨y, rfl⟩
    exact (L.chart a).map_target y.2
  · obtain ⟨b, y, rfl⟩ := exists_ofPiece_eq q
    exact exists_ofPiece_eq_of_mem y.2 hq

instance : T2Space (L.Unzip j) := by
  refine ⟨fun q q' h => ?_⟩
  by_cases hx : toSpace q = toSpace q'
  swap
  · exact separated_by_continuous continuous_toSpace hx
  obtain ⟨a, ha⟩ := L.exists_mem_source (toSpace q)
  obtain ⟨y', rfl⟩ := range_ofPiece.ge ((congrArg (· ∈ (L.chart a).source) hx).mp ha)
  obtain ⟨y, rfl⟩ := range_ofPiece.ge ha
  have := (P.prod (cube j)).t2Space
  exact separated_by_isOpenEmbedding (isOpenEmbedding_ofPiece a) fun e => h (e ▸ rfl)

omit [T2Space X] in
/-- The charts cover the unzip. -/
theorem iUnion_range_ofPiece : ⋃ a, range (L.ofPiece j a) = univ :=
  eq_univ_of_forall fun q =>
    have ⟨a, y, h⟩ := exists_ofPiece_eq q
    mem_iUnion.2 ⟨a, y, h⟩

instance [Countable ι] [FiniteDimensional ℝ P.Vec] : SecondCountableTopology (L.Unzip j) := by
  have := fun a => ((L.bundle a).unzip j).secondCountableTopology
  have := fun a => (isOpenEmbedding_ofPiece (L := L) (j := j) a).isEmbedding.toHomeomorph.symm
    |>.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover
    (fun a => (isOpenEmbedding_ofPiece a).isOpen_range) iUnion_range_ofPiece

/-- The unzip maps properly to `X`. -/
theorem isProperMap_toSpace : IsProperMap (toSpace : L.Unzip j → X) := by
  refine isProperMap_iff_ultrafilter.2 ⟨continuous_toSpace, fun 𝒰 x hx => ?_⟩
  obtain ⟨a, ha⟩ := L.exists_mem_source x
  have h1 : range (L.ofPiece j a) ∈ 𝒰 := by
    rw [range_ofPiece]
    exact hx.eventually ((L.chart a).open_source.mem_nhds ha)
  let 𝒱 : Ultrafilter (L.piece j a) := 𝒰.comap (isOpenEmbedding_ofPiece a).injective h1
  have h2 : map (L.ofPiece j a) 𝒱 = 𝒰 := map_comap_of_mem h1
  have h3 : Tendsto (fun y : L.piece j a => toTotal y.1) 𝒱 (𝓝 (L.chart a x)) := by
    have h4 : Tendsto (fun y : L.piece j a => L.under j a y.1) 𝒱 (𝓝 x) := by
      rw [← h2] at hx
      exact hx
    exact (((L.chart a).continuousAt ha).tendsto.comp h4).congr fun y => (L.chart a).right_inv y.2
  obtain ⟨y, hy, h5⟩ := (isProperMap_iff_ultrafilter.1 ((L.bundle a).isProperMap_toTotal j)).2
    (𝒰 := 𝒱.map Subtype.val) h3
  have hya : y ∈ L.piece j a :=
    (congrArg (· ∈ (L.chart a).target) hy).mpr ((L.chart a).map_source ha)
  refine ⟨L.ofPiece j a ⟨y, hya⟩,
    (congrArg (L.chart a).symm hy).trans ((L.chart a).left_inv ha), ?_⟩
  rw [← h2]
  refine le_trans (map_mono ?_) (isOpenEmbedding_ofPiece a).continuous.continuousAt
  rw [nhds_subtype]
  exact map_le_iff_le_comap.1 h5

omit [T2Space X] in
/-- The walls of the unzips in terms of the near points. -/
theorem mem_wall_iff {y : ((L.bundle a).unzip j).space} (hy : y ∈ L.piece j a) :
    y.1 ∈ ((L.bundle a).unzip j).wall ↔ ∃ᶠ x in L.near j a y, x ∈ L.walls := by
  rw [WalledBundle.mem_wall_iff_frequently, near, frequently_map]
  refine frequently_congr ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_piece.mem_nhds hy)] with z hz hzp
  have h := L.mem_walls a (L.under j a z) ((L.chart a).map_target hzp)
  rw [under, (L.chart a).right_inv hzp, toTotal_eq_totalPoint hz] at h
  exact h.trans (by rw [under, toTotal_eq_totalPoint hz])

/-- The parameters. -/
def param (q : L.Unzip j) : (P.prod (cube j)).Point :=
  Quotient.lift (fun y : Σ a, L.piece j a => y.2.1.1.2) (fun y y' h => by
    obtain ⟨g, hg, -, -, hz⟩ := exists_eq_near_eq y.2.2 y'.2.2 h
    exact hz.self_of_nhds.1.symm.trans (congrArg (fun z => z.1.2) hg)) q

/-- The walls. -/
def wall : Set (L.Unzip j) := {q | Quotient.lift (fun y : Σ a, L.piece j a =>
  ∃ᶠ x in L.near j y.1 y.2.1, x ∈ L.walls) 
    (fun _ _ h => congrArg (fun F : Filter X => ∃ᶠ x in F, x ∈ L.walls) h) q}

variable (L j) in
open Classical in
/-- The positions in the unzip of a model. -/
def position (a : ι) : L.Unzip j → Fin ((L.bundle a).unzip j).dim → ℝ :=
  Function.extend (L.ofPiece j a) (fun y => y.1.1.1) 0

/-- The position of a point in a chart. -/
theorem position_ofPiece (y : L.piece j a) : L.position j a (L.ofPiece j a y) = y.1.1.1 :=
  (isOpenEmbedding_ofPiece a).injective.extend_apply _ _ _

/-- The glued unzip is covered by those of the models. -/
theorem isWalledCover : IsWalledCover (overCube P j) (param (L := L)) wall
    (fun a => range (L.ofPiece j a)) (fun a => (L.bundle a).unzip j) (L.position j) where
  isManifold a := (L.bundle a).isManifold j
  isOpen a := (isOpenEmbedding_ofPiece a).isOpen_range
  exists_mem q := mem_iUnion.1 (iUnion_range_ofPiece.ge (mem_univ q))
  injOn a := by
    rintro _ ⟨y, rfl⟩ _ ⟨y', rfl⟩ h
    simp only [position_ofPiece] at h
    exact congrArg _ (Subtype.ext (Subtype.ext h))
  map_nhds a := by
    rintro _ ⟨y, rfl⟩
    rw [← (isOpenEmbedding_ofPiece a).map_nhds_eq, map_map]
    simp only [Function.comp_def, position_ofPiece]
    refine Eq.trans ?_ (nhdsWithin_eq_map_subtype_coe y.1.2).symm
    rw [← isOpen_piece.isOpenEmbedding_subtypeVal.map_nhds_eq, map_map]
    rfl
  mem_wall a := by
    rintro _ ⟨y, rfl⟩
    rw [position_ofPiece]
    exact (mem_wall_iff y.2).symm
  isSmoothAlong a b := by
    rintro _ ⟨y, rfl⟩ ⟨y', h⟩
    obtain ⟨g, hgy, ⟨G, hG, hgG⟩, -, hg⟩ := exists_eq_near_eq y.2 y'.2 (ofPiece_eq_ofPiece.1 h.symm)
    refine ⟨G, by rwa [position_ofPiece], ?_⟩
    rw [← (isOpenEmbedding_ofPiece a).map_nhds_eq, eventually_map]
    filter_upwards [continuous_subtype_val.continuousAt.eventually (hgG.and hg)] with z hz
    have e : L.ofPiece j a z = L.ofPiece j b ⟨g z.1, hz.2.2.1⟩ := ofPiece_eq_ofPiece.2 hz.2.2.2
    rw [position_ofPiece]
    exact ((congrArg (L.position j b) e).trans (position_ofPiece _)).trans hz.1

end LocalModels

end HigherFusion

end
