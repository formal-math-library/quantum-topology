/-
The leaves through a transversal line, unrolled.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.Development
import Canon.Lemmas.FurtherProofs.GraphManifold.SectionTopology
import Mathlib.Topology.Subpath

/-!
# The fan of a box

The *fan* of a curve that crosses the leaves of a foliation is the union of the universal covers of
the leaves through its points.  If the loops that bound in their leaves form a closed set, then the
fan of the axis of a box is a Hausdorff space over the foliated space, and a development.

## Main definitions

* `Fan F κ`: the classes of the paths in leaves that end on the curve `κ`.

## Main results

* `IsBox.exists_isFan`: the fan of a box, with the box lifted to it.
-/

open Set Filter Topology Topology.Pseudogroup
open scoped unitInterval

noncomputable section

namespace FurtherProofs.GraphManifold

universe u

variable {Y : Type u} [TopologicalSpace Y] {F : CodimensionFoliation 3 1 Y}
  {S : Set (HeightChart Y)} {J : Type*} [TopologicalSpace J]

theorem IsLeafHomotopic.refl {a b : Y} {p : Path a b} (hp : IsLeafMap F p) :
    IsLeafHomotopic F p p :=
  (Leafwise.isLeafHomotopic_iff hp hp).2 (.refl _)

/-- A loop in a leaf bounds if it does not change the class of a path. -/
theorem isLeafHomotopic_refl_of_symm_trans {a b : Y} {d : Path a a} {e : Path a b}
    (hd : IsLeafMap F d) (he : IsLeafMap F e) (h : IsLeafHomotopic F e (d.symm.trans e)) :
    IsLeafHomotopic F d (.refl a) := by
  rw [Leafwise.isLeafHomotopic_iff he (hd.symm.trans he), ← Path.Homotopic.Quotient.eq,
    Leafwise.path_trans hd.symm he, Path.Homotopic.Quotient.mk_trans,
    show Leafwise.path d.symm hd.symm = (Leafwise.path d hd).symm from rfl,
    Path.Homotopic.Quotient.mk_symm] at h
  rw [Leafwise.isLeafHomotopic_iff hd (.refl F a), ← Path.Homotopic.Quotient.eq]
  set D := Path.Homotopic.Quotient.mk (Leafwise.path d hd)
  set E := Path.Homotopic.Quotient.mk (Leafwise.path e he)
  calc D = D.trans (E.trans E.symm) := by
        rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.trans_refl]
    _ = (D.trans (D.symm.trans E)).trans E.symm := by
        rw [← h, Path.Homotopic.Quotient.trans_assoc]
    _ = .refl _ := by
        rw [← Path.Homotopic.Quotient.trans_assoc D, Path.Homotopic.Quotient.trans_symm,
          Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]

/-- The leaves through the points of the curve `κ`, unrolled: a point is a class of paths in a leaf
that end on the curve. -/
structure Fan (F : CodimensionFoliation 3 1 Y) (κ : ℝ → Y) where
  /-- The first point of the path. -/
  base : Y
  /-- The parameter of its last point. -/
  height : ℝ
  /-- The class of the path in its leaf. -/
  path : Path.Homotopic.Quotient (Leafwise.of F base) (Leafwise.of F (κ height))

namespace Fan

variable {κ : ℝ → Y} {y y' : Y} {v v' : ℝ}

/-- The point of the fan that is given by a path. -/
def mk' (d : Path y (κ v)) (hd : IsLeafMap F d) : Fan F κ :=
  ⟨y, v, .mk (Leafwise.path d hd)⟩

theorem exists_eq_mk' (e : Fan F κ) :
    ∃ (d : Path e.base (κ e.height)) (hd : IsLeafMap F d), e = mk' d hd := by
  obtain ⟨y, v, g⟩ := e
  induction g using Path.Homotopic.Quotient.ind with | mk g =>
  exact ⟨g.map Leafwise.continuous_of_symm, Leafwise.isLeafMap_map g, rfl⟩

/-- Paths with the same ends give one point if they are homotopic in the leaf. -/
theorem mk'_eq_mk'_iff {d d' : Path y (κ v)} {hd : IsLeafMap F d} {hd' : IsLeafMap F d'} :
    mk' d hd = mk' d' hd' ↔ IsLeafHomotopic F d d' := by
  rw [Leafwise.isLeafHomotopic_iff hd hd', ← Path.Homotopic.Quotient.eq]
  exact ⟨fun h => by simpa [mk'] using h, fun h => by rw [mk', mk', h]⟩

/-- Paths that give one point of the fan are homotopic in the leaf. -/
theorem exists_of_mk'_eq_mk' {d : Path y (κ v)} {d' : Path y (κ v')} {hd : IsLeafMap F d}
    {hd' : IsLeafMap F d'} (h : mk' d hd = mk' d' hd') :
    ∃ hv : κ v = κ v', IsLeafHomotopic F d (d'.cast rfl hv) := by
  obtain rfl : v = v' := congrArg height h
  exact ⟨rfl, mk'_eq_mk'_iff.1 h⟩

theorem mk'_congr {d : Path y (κ v)} {d' : Path y' (κ v')} {hd : IsLeafMap F d}
    {hd' : IsLeafMap F d'} (hy : y = y') (hv : v = v') (h : ∀ t, d t = d' t) :
    mk' d hd = mk' d' hd' := by
  subst hy hv
  obtain rfl : d = d' := Path.ext (funext h)
  rfl

/-- Two paths with the same ends give one point if they form a loop that bounds in the leaf. -/
theorem mk'_eq_mk'_iff_loop {d : Path y (κ v)} {d' : Path y (κ v')} {hd : IsLeafMap F d}
    {hd' : IsLeafMap F d'} (hv : v = v') :
    mk' d hd = mk' d' hd' ↔
      IsLeafHomotopic F (d.trans (d'.symm.cast (congrArg κ hv) rfl)) (.refl y) := by
  subst hv
  refine ⟨fun h => ?_, fun h => mk'_eq_mk'_iff.2 (isLeafHomotopic_of_trans_symm hd hd' h)⟩
  rw [mk'_eq_mk'_iff, Leafwise.isLeafHomotopic_iff hd hd', ← Path.Homotopic.Quotient.eq] at h
  rw [Path.cast_rfl_rfl, Leafwise.isLeafHomotopic_iff (hd.trans hd'.symm) (.refl F y),
    ← Path.Homotopic.Quotient.eq, Leafwise.path_trans hd hd'.symm, Path.Homotopic.Quotient.mk_trans,
    h]
  exact Path.Homotopic.Quotient.trans_symm _

end Fan

/-- A continuous family of paths in leaves that end on the curve `κ`, one from each point of an open
set. -/
structure FanSection (F : CodimensionFoliation 3 1 Y) (κ : ℝ → Y) where
  /-- The first points of the paths. -/
  dom : Set Y
  isOpen : IsOpen dom
  /-- The parameters of the last points. -/
  height : dom → ℝ
  /-- The paths. -/
  path : ∀ y : dom, Path (y : Y) (κ (height y))
  continuous_path : Continuous fun z : dom × I => path z.1 z.2
  isLeafMap : ∀ y, IsLeafMap F (path y)

/-- The section of the fan that is given by a family of paths. -/
def FanSection.toFan {κ : ℝ → Y} (s : FanSection F κ) (y : s.dom) : Fan F κ :=
  .mk' (s.path y) (s.isLeafMap y)

instance {κ : ℝ → Y} : TopologicalSpace (Fan F κ) :=
  sectionTopology FanSection.toFan

namespace IsBox

variable {β : EuclideanSpace ℝ (Fin 2) × ℝ → Y} (hβ : IsBox S β)
include hβ

/-- Paths to the axis of a box give one point of the fan if they differ by a path in the box. -/
theorem mk'_eq_mk' (hS : IsCoorientation F S) {y : Y} {v v' : ℝ} {d : Path y (β (0, v))}
    {d' : Path y (β (0, v'))} (hd : IsLeafMap F d) (hd' : IsLeafMap F d')
    {c : Path (β (0, v)) (β (0, v'))} (hc : IsLeafMap F c) (hcβ : range c ⊆ range β)
    (h : IsLeafHomotopic F (d.trans c) d') :
    (Fan.mk' d hd : Fan F fun v => β (0, v)) = Fan.mk' d' hd' := by
  have hcβ' := range_subset_iff.1 hcβ
  obtain ⟨g, w, -, hg⟩ := hβ.exists_leaf_comp_eq hS c.continuous hc hcβ'
  obtain rfl : w = v := congrArg Prod.snd (hβ.isOpenEmbedding.injective ((hg 0).trans c.source))
  obtain rfl : w = v' := congrArg Prod.snd (hβ.isOpenEmbedding.injective ((hg 1).trans c.target))
  have h1 := hβ.isLeafHomotopic hS hc (.refl F _) hcβ' fun _ => mem_range_self _
  rw [Leafwise.isLeafHomotopic_iff hc (.refl F _), ← Path.Homotopic.Quotient.eq] at h1
  rw [Leafwise.isLeafHomotopic_iff (hd.trans hc) hd', ← Path.Homotopic.Quotient.eq,
    Leafwise.path_trans hd hc, Path.Homotopic.Quotient.mk_trans, h1] at h
  rw [Fan.mk'_eq_mk'_iff, Leafwise.isLeafHomotopic_iff hd hd', ← Path.Homotopic.Quotient.eq, ← h]
  exact (Path.Homotopic.Quotient.trans_refl _).symm

/-- Families of paths that give one point of the fan do so for all nearby parameters. -/
theorem eventually_mk'_eq (hS : IsCoorientation F S) {a : J → Y} {v v' : J → ℝ}
    {p : ∀ u, Path (a u) (β (0, v u))} {q : ∀ u, Path (a u) (β (0, v' u))}
    (hp : Continuous fun z : J × I => p z.1 z.2) (hq : Continuous fun z : J × I => q z.1 z.2)
    (hpF : ∀ u, IsLeafMap F (p u)) (hqF : ∀ u, IsLeafMap F (q u)) {u : J}
    (h : (Fan.mk' (p u) (hpF u) : Fan F fun v => β (0, v)) = Fan.mk' (q u) (hqF u)) :
    ∀ᶠ w in 𝓝 u, (Fan.mk' (p w) (hpF w) : Fan F fun v => β (0, v)) = Fan.mk' (q w) (hqF w) := by
  obtain ⟨hv, h⟩ := Fan.exists_of_mk'_eq_mk' h
  filter_upwards [eventually_exists_isLeafHomotopic hS hp hq hpF hqF hv h
    (hβ.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self _))] with w ⟨c, hc, hcβ, h⟩
  exact hβ.mk'_eq_mk' hS _ _ hc hcβ h

/-- The straight path in a plane of a box. -/
def segment (x y : EuclideanSpace ℝ (Fin 2)) (v : ℝ) : Path (β (x, v)) (β (y, v)) where
  toFun t := β (AffineMap.lineMap x y (t : ℝ), v)
  continuous_toFun := hβ.isOpenEmbedding.continuous.comp (by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop)
  source' := by simp
  target' := by simp

theorem isLeafMap_segment (hS : IsCoorientation F S) (x y : EuclideanSpace ℝ (Fin 2)) (v : ℝ) :
    IsLeafMap F (hβ.segment x y v) :=
  (hβ.isLeafMap_iff hS (f := fun t : I => (AffineMap.lineMap x y (t : ℝ), v)) (by
    simp only [AffineMap.lineMap_apply_module]
    fun_prop)).2 fun _ => .of_forall fun _ => rfl

/-- Every point of the fan lies on a section. -/
theorem exists_toFan_eq (hS : IsCoorientation F S) (e : Fan F fun v => β (0, v)) :
    ∃ (s : FanSection F fun v => β (0, v)) (y : s.dom), s.toFan y = e := by
  obtain ⟨d, hd, he⟩ := e.exists_eq_mk'
  obtain ⟨V, hb, k, Φ, hΦ, hl, hΦd⟩ := hS.exists_slide hd
  have hk : Continuous k := by
    convert hΦ.comp (Continuous.prodMk_left 1) using 1
    ext z
    simp
  set D : Set Y := {y | ∃ h : y ∈ V, k ⟨y, h⟩ ∈ range β}
  have hD : IsOpen D := by
    convert V.isOpen.isOpenMap_subtype_val _ (hβ.isOpenEmbedding.isOpen_range.preimage hk) using 1
    ext y
    simp [D]
  have hι : Continuous fun y : D => (⟨y, y.2.1⟩ : V) := by fun_prop
  obtain ⟨g, hg, hgΦ⟩ := hβ.exists_continuous_comp_eq
    (f := fun y : D => k ⟨y, y.2.1⟩) (hk.comp hι) fun y => y.2.2
  let P : ∀ y : D, Path (y : Y) (β ((g y).1, (g y).2)) := fun y =>
    (Φ ⟨y, y.2.1⟩).cast rfl (hgΦ y)
  have hP : ∀ y, IsLeafMap F (P y) := fun y => hl _
  have hPc : Continuous fun z : D × I => P z.1 z.2 := hΦ.comp (hι.prodMap continuous_id)
  have hsc : Continuous fun z : D × I => hβ.segment (g z.1).1 0 (g z.1).2 z.2 := by
    refine hβ.isOpenEmbedding.continuous.comp ?_
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  let s : FanSection F fun v => β (0, v) :=
    { dom := D
      isOpen := hD
      height := fun y => (g y).2
      path := fun y => (P y).trans (hβ.segment (g y).1 0 (g y).2)
      continuous_path := Path.trans_continuous_family P hPc
        (fun y => hβ.segment (g y).1 0 (g y).2) hsc
      isLeafMap := fun y => (hP y).trans (hβ.isLeafMap_segment hS _ _ _) }
  have hk1 : k ⟨e.base, hb⟩ = β (0, e.height) := by
    rw [← (Φ _).target, hΦd, d.target]
  have hy : e.base ∈ D := ⟨hb, hk1 ▸ mem_range_self _⟩
  have hd1 : β (0, e.height) = β ((g ⟨_, hy⟩).1, (g ⟨_, hy⟩).2) := by
    rw [Prod.mk.eta, hgΦ, ← hk1]
  refine ⟨s, ⟨e.base, hy⟩, .trans (hβ.mk'_eq_mk' hS hd (s.isLeafMap ⟨_, hy⟩)
    (c := (hβ.segment (g ⟨_, hy⟩).1 0 (g ⟨_, hy⟩).2).cast hd1 rfl)
    (hβ.isLeafMap_segment hS _ _ _) (range_subset_iff.2 fun t => mem_range_self _) ?_).symm he.symm⟩
  convert IsLeafHomotopic.refl (s.isLeafMap ⟨_, hy⟩) using 1
  ext t
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  exacts [(hΦd _).symm, rfl]

/-- The sections are open embeddings. -/
theorem isOpenEmbedding_toFan (hS : IsCoorientation F S) (s : FanSection F fun v => β (0, v)) :
    IsOpenEmbedding s.toFan := by
  refine isOpenEmbedding_sectionTopology (p := Fan.base) (s := FanSection.toFan)
    (fun s => s.isOpen.isOpenEmbedding_subtypeVal) (fun s s' x y h => ?_) s
  have hxy : (x : Y) = y := congrArg Fan.base h
  set T : Set s'.dom := {z | (z : Y) ∈ s.dom}
  have hT : IsOpen T := s.isOpen.preimage continuous_subtype_val
  have hy : y ∈ T := show (y : Y) ∈ s.dom from hxy ▸ x.2
  have hι : Continuous fun w : T => (⟨w.1, w.2⟩ : s.dom) := by fun_prop
  have hc : Continuous fun z : T × I => s.path ⟨z.1.1, z.1.2⟩ z.2 :=
    s.continuous_path.comp ((hι.comp continuous_fst).prodMk continuous_snd)
  have hc' : Continuous fun z : T × I => s'.path z.1.1 z.2 :=
    s'.continuous_path.comp (continuous_subtype_val.prodMap continuous_id)
  have h' := hβ.eventually_mk'_eq hS (J := T) (p := fun w => s.path ⟨w.1, w.2⟩)
    (q := fun w => s'.path w.1) hc hc' (fun w => s.isLeafMap _) (fun w => s'.isLeafMap _)
    (u := ⟨y, hy⟩) ((congrArg s.toFan (Subtype.ext hxy.symm)).trans h)
  rw [← hT.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨y, hy⟩]
  exact h'.mono fun w hw => ⟨⟨w.1, w.2⟩, hw⟩

theorem isLocalHomeomorph_base (hS : IsCoorientation F S) :
    IsLocalHomeomorph (Fan.base : (Fan F fun v => β (0, v)) → Y) :=
  isLocalHomeomorph_of_forall_mem_range fun e =>
    let ⟨s, y, hy⟩ := hβ.exists_toFan_eq hS e
    ⟨s.dom, inferInstance, s.toFan, hβ.isOpenEmbedding_toFan hS s,
      s.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph, y, hy⟩

/-- Continuous families of paths give continuous maps to the fan. -/
theorem continuous_mk' (hS : IsCoorientation F S) {a : J → Y} {v : J → ℝ}
    {p : ∀ u, Path (a u) (β (0, v u))} (hp : Continuous fun z : J × I => p z.1 z.2)
    (hpF : ∀ u, IsLeafMap F (p u)) :
    Continuous fun u => (Fan.mk' (p u) (hpF u) : Fan F fun v => β (0, v)) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  obtain ⟨s, y, h⟩ := hβ.exists_toFan_eq hS (Fan.mk' (p u) (hpF u))
  have ha : Continuous a := by
    convert hp.comp (Continuous.prodMk_left 0) using 1
    ext u
    simp
  set T : Set J := {u | a u ∈ s.dom}
  have hT : IsOpen T := s.isOpen.preimage ha
  have hyu : (y : Y) = a u := congrArg Fan.base h
  have hu : u ∈ T := show a u ∈ s.dom from hyu ▸ y.2
  have hι : Continuous fun w : T => (⟨a w, w.2⟩ : s.dom) := by fun_prop
  have h' := hβ.eventually_mk'_eq hS (J := T) (p := fun w => s.path ⟨a w, w.2⟩)
    (q := fun w => p w.1) (s.continuous_path.comp ((hι.comp continuous_fst).prodMk continuous_snd))
    (hp.comp (continuous_subtype_val.prodMap continuous_id)) (fun w => s.isLeafMap _)
    (fun w => hpF w) (u := ⟨u, hu⟩)
    ((congrArg s.toFan (Subtype.ext hyu.symm)).trans h)
  rw [← hT.isOpenEmbedding_subtypeVal.continuousAt_iff (f := Subtype.val) (x := ⟨u, hu⟩)]
  exact (((hβ.isOpenEmbedding_toFan hS s).continuous.comp hι).continuousAt).congr h'

theorem continuous_sectionHeight (s : FanSection F fun v => β (0, v)) : Continuous s.height := by
  have h : Topology.IsEmbedding fun v => β (0, v) :=
    hβ.isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkRight 0)
  refine h.isInducing.continuous_iff.2 ?_
  convert s.continuous_path.comp (Continuous.prodMk_left 1) using 1
  ext y
  simp

/-- The height of the fan. -/
theorem isHeightAt_height (hS : IsCoorientation F S) (e : Fan F fun v => β (0, v)) :
    IsHeightAt S Fan.base Fan.height e := by
  obtain ⟨s, y, rfl⟩ := hβ.exists_toFan_eq hS e
  refine .of_isOpenEmbedding (hβ.isOpenEmbedding_toFan hS s) ?_
  have h := (hS.isHeightAt_slide s.continuous_path s.isLeafMap (a := s.height) (z := y) (s := 1) (by
    simp only [Path.target]
    exact (hβ.isHeightAt (0, s.height y)).comp (g := fun y => (0, s.height y))
      (continuous_const.prodMk (hβ.continuous_sectionHeight s)).continuousAt) 0).comp
        (g := fun y => (y, 0)) (by fun_prop)
  simp only [Function.comp_def, Path.source] at h
  exact h

/-- If the loops that bound in their leaves form a closed set, then the fan is Hausdorff. -/
theorem t2Space_fan [T2Space Y] [FirstCountableTopology Y] (hS : IsCoorientation F S)
    (hF : NullLoopsClosed F) : T2Space (Fan F fun v => β (0, v)) := by
  refine ⟨fun e e' hne => ?_⟩
  have hb := (hβ.isLocalHomeomorph_base (F := F) hS).continuous
  by_cases he : e.base = e'.base
  swap
  · obtain ⟨U, V, hU, hV, h1, h2, hd⟩ := t2_separation he
    exact ⟨_, _, hU.preimage hb, hV.preimage hb, h1, h2, hd.preimage _⟩
  obtain ⟨s, y, rfl⟩ := hβ.exists_toFan_eq hS e
  obtain ⟨s', y', rfl⟩ := hβ.exists_toFan_eq hS e'
  have hy : (y : Y) = y' := he
  by_cases h : ∀ᶠ z in 𝓝 (y : Y), ∀ (h : z ∈ s.dom) (h' : z ∈ s'.dom),
    s.toFan ⟨z, h⟩ ≠ s'.toFan ⟨z, h'⟩
  · obtain ⟨U, hU, hUo, hyU⟩ := eventually_nhds_iff.1 h
    refine ⟨s.toFan '' (Subtype.val ⁻¹' U), s'.toFan '' (Subtype.val ⁻¹' U),
      (hβ.isOpenEmbedding_toFan hS s).isOpenMap _ (hUo.preimage continuous_subtype_val),
      (hβ.isOpenEmbedding_toFan hS s').isOpenMap _ (hUo.preimage continuous_subtype_val),
      ⟨y, hyU, rfl⟩, ⟨y', by rwa [mem_preimage, ← hy], rfl⟩, disjoint_left.2 ?_⟩
    rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
    have hzz : (z' : Y) = z := congrArg Fan.base he
    exact hU z hz z.2 (hzz ▸ z'.2) (he.symm.trans (congrArg s'.toFan (Subtype.ext hzz)))
  · refine (hne ?_).elim
    simp only [not_eventually, not_forall, not_not] at h
    obtain ⟨z, hz, hzs⟩ := exists_seq_forall_of_frequently h
    choose h1 h2 h3 using hzs
    have hy1 : (y : Y) ∈ s'.dom := hy ▸ y'.2
    have hz1 : Tendsto (fun n => (⟨z n, h1 n⟩ : s.dom)) atTop (𝓝 y) := tendsto_subtype_rng.2 hz
    have hz2 : Tendsto (fun n => (⟨z n, h2 n⟩ : s'.dom)) atTop (𝓝 ⟨y, hy1⟩) :=
      tendsto_subtype_rng.2 hz
    have hv : s.height y = s'.height ⟨y, hy1⟩ :=
      tendsto_nhds_unique (((hβ.continuous_sectionHeight s).tendsto y).comp hz1)
        ((((hβ.continuous_sectionHeight s').tendsto ⟨y, hy1⟩).comp hz2).congr fun n =>
          (congrArg Fan.height (h3 n)).symm)
    let T := {w : Y // ∃ (h : w ∈ s.dom) (h' : w ∈ s'.dom), s.height ⟨w, h⟩ = s'.height ⟨w, h'⟩}
    let γ : ∀ w : T, Path (w : Y) w := fun w => (s.path ⟨w, w.2.1⟩).trans
      ((s'.path ⟨w, w.2.2.1⟩).symm.cast (congrArg (fun v => β (0, v)) w.2.2.2) rfl)
    have hγ : Continuous fun x : T × I => γ x.1 x.2 := by
      refine Path.trans_continuous_family (fun w : T => s.path ⟨w, w.2.1⟩) ?_
        (fun w : T => (s'.path ⟨w, w.2.2.1⟩).symm.cast (congrArg (fun v => β (0, v)) w.2.2.2)
          rfl) ?_
      · exact s.continuous_path.comp
          ((by fun_prop : Continuous fun w : T => (⟨w, w.2.1⟩ : s.dom)).prodMap continuous_id)
      · exact s'.continuous_path.comp
          ((by fun_prop : Continuous fun w : T => (⟨w, w.2.2.1⟩ : s'.dom)).prodMap
            unitInterval.continuous_symm)
    let z' : ℕ → T := fun n => ⟨z n, h1 n, h2 n, congrArg Fan.height (h3 n)⟩
    let y' : T := ⟨y, y.2, hy1, hv⟩
    have hz' : Tendsto z' atTop (𝓝 y') := tendsto_subtype_rng.2 hz
    have hl : IsLeafHomotopic F (γ y') (.refl (y : Y)) := by
      refine hF (fun n => z n) y (fun n => γ (z' n)) (γ y') (fun n => ?_) ?_ ?_
      · exact (Fan.mk'_eq_mk'_iff_loop (κ := fun v => β (0, v)) (hd := s.isLeafMap ⟨z n, h1 n⟩)
          (hd' := s'.isLeafMap ⟨z n, h2 n⟩) (z' n).2.2.2).1 (h3 n)
      · exact ((ContinuousMap.curry ⟨_, hγ⟩).continuous.tendsto y').comp hz'
      · exact (s.isLeafMap _).trans (s'.isLeafMap _).symm
    have := (Fan.mk'_eq_mk'_iff_loop (κ := fun v => β (0, v)) (hd := s.isLeafMap y)
      (hd' := s'.isLeafMap ⟨y, hy1⟩) hv).2 hl
    exact this.trans (congrArg s'.toFan (Subtype.ext hy))

/-- Paths in leaves lift to the fan. -/
theorem exists_path_fan (hS : IsCoorientation F S) {y z : Y} {v : ℝ} {δ : Path y (β (0, v))}
    (hδ : IsLeafMap F δ) {d : Path y z} (hd : IsLeafMap F d) :
    ∃ c : Path (Fan.mk' δ hδ : Fan F fun v => β (0, v))
      (Fan.mk' (d.symm.trans δ) (hd.symm.trans hδ)),
      ∀ t, (c t).base = d t := by
  have hs : ∀ t, IsLeafMap F (d.subpath t 0) := fun t =>
    hd.comp (Set.Icc.continuous_convexComb_prod.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
  have hc := hβ.continuous_mk' hS (J := I) (a := d) (v := fun _ => v)
    (p := fun t => (d.subpath t 0).trans (δ.cast d.source rfl))
    (Path.trans_continuous_family (fun t => d.subpath t 0)
      (d.subpath_continuous_family.comp (continuous_fst.prodMk
        (continuous_const.prodMk continuous_snd)))
      (fun _ => δ.cast d.source rfl) (δ.continuous.comp continuous_snd)) fun t => (hs t).trans hδ
  refine ⟨⟨⟨_, hc⟩, ?_, ?_⟩, fun t => rfl⟩
  · have h1 : IsLeafMap F ((Path.refl y).trans δ) := (IsLeafMap.refl F y).trans hδ
    refine .trans (Fan.mk'_congr (hd' := h1) d.source rfl fun t => ?_) (Fan.mk'_eq_mk'_iff.2 ?_)
    · rw [Path.trans_apply, Path.trans_apply]
      split_ifs <;> simp
    · rw [Leafwise.isLeafHomotopic_iff h1 hδ, ← Path.Homotopic.Quotient.eq,
        Leafwise.path_trans (.refl F y) hδ, Path.Homotopic.Quotient.mk_trans]
      exact Path.Homotopic.Quotient.refl_trans _
  · refine Fan.mk'_congr d.target rfl fun t => ?_
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · rw [← Path.symm_subpath, Path.subpath_zero_one]
      rfl
    · rfl

/-- The fan of a box is a development. -/
theorem isDevelopment_fan [T2Space Y] [FirstCountableTopology Y] (hS : IsCoorientation F S)
    (hF : NullLoopsClosed F) :
    IsDevelopment F S (Fan.base : (Fan F fun v => β (0, v)) → Y) where
  isLocalHomeomorph := hβ.isLocalHomeomorph_base hS
  exists_lift e d h hd := by
    obtain ⟨δ, hδ, he⟩ := e.exists_eq_mk'
    obtain ⟨c, hc⟩ := hβ.exists_path_fan hS hδ (d := ⟨d, h, rfl⟩) hd
    exact ⟨c, c.source.trans he.symm, hc⟩
  isLeafHomotopic e c hc := by
    have := hβ.t2Space_fan hS hF
    obtain ⟨δ, hδ, he⟩ := e.exists_eq_mk'
    have hb := hβ.isLocalHomeomorph_base (F := F) hS
    obtain ⟨c', hc'⟩ := hβ.exists_path_fan hS hδ (d := c.map hb.continuous) hc
    have h1 := congrFun ((T2Space.isSeparatedMap Fan.base).eq_of_comp_eq hb.isLocallyInjective
      c.continuous c'.continuous (funext fun t => (hc' t).symm) 0
      (c.source.trans (he.trans c'.source.symm))) 1
    rw [c.target, c'.target] at h1
    exact isLeafHomotopic_refl_of_symm_trans hc hδ (Fan.mk'_eq_mk'_iff.1 (he.symm.trans h1))
  exists_isHeightAt := ⟨Fan.height, hβ.isHeightAt_height hS⟩

theorem continuous_height (hS : IsCoorientation F S) :
    Continuous (Fan.height : (Fan F fun v => β (0, v)) → ℝ) :=
  continuous_iff_continuousAt.2 fun e => by
    obtain ⟨s, y, rfl⟩ := hβ.exists_toFan_eq hS e
    exact (hβ.isOpenEmbedding_toFan hS s).continuousAt_iff.1
      (hβ.continuous_sectionHeight s).continuousAt

/-- **The fan of a box.**  A box lifts to a space over `Y` that is the union of the universal covers
of the leaves through its axis. -/
theorem exists_isFan [T2Space Y] [FirstCountableTopology Y] (hS : IsCoorientation F S)
    (hF : NullLoopsClosed F) :
    ∃ (E : Type u) (_ : TopologicalSpace E) (_ : T2Space E) (q : E → Y) (h : E → ℝ)
      (B : EuclideanSpace ℝ (Fin 2) × ℝ → E), IsFan F S q h (fun v => B (0, v)) ∧ Continuous B ∧
        ∀ z, q (B z) = β z := by
  have hB : Continuous fun z : EuclideanSpace ℝ (Fin 2) × ℝ =>
      (Fan.mk' (hβ.segment z.1 0 z.2) (hβ.isLeafMap_segment hS _ _ _) :
        Fan F fun v => β (0, v)) := by
    refine hβ.continuous_mk' hS ?_ _
    refine hβ.isOpenEmbedding.continuous.comp ?_
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  refine ⟨Fan F fun v => β (0, v), inferInstance, hβ.t2Space_fan hS hF, Fan.base, Fan.height, _,
    ⟨hβ.isDevelopment_fan hS hF, hβ.isHeightAt_height hS, hβ.continuous_height hS,
      hB.comp (by fun_prop), fun v => rfl, fun e => ?_⟩, hB, fun z => rfl⟩
  · obtain ⟨s, y, rfl⟩ := hβ.exists_toFan_eq hS e
    have hb := (hβ.isLocalHomeomorph_base (F := F) hS).continuous
    have hU : ∀ x : range s.toFan, x.1.base ∈ s.dom := by
      rintro ⟨_, y, rfl⟩
      exact y.2
    refine ⟨range s.toFan, (hβ.isOpenEmbedding_toFan hS s).isOpen_range.mem_nhds (mem_range_self y),
      fun x => s.path ⟨x.1.base, hU x⟩, s.continuous_path.comp
        ((by fun_prop : Continuous fun x : range s.toFan =>
          (⟨x.1.base, hU x⟩ : s.dom)).prodMap continuous_id), ?_⟩
    rintro ⟨_, y, rfl⟩
    obtain ⟨c, hc⟩ := hβ.exists_path_fan hS (s.isLeafMap y) (s.isLeafMap y)
    refine ⟨s.isLeafMap _, c, c.source, c.target.trans (Fan.mk'_eq_mk'_iff.2 ?_), hc⟩
    have h0 : hβ.segment 0 0 (s.height y) = .refl _ := by
      ext t
      simp [segment]
    have hδ := s.isLeafMap y
    refine h0 ▸ ?_
    rw [Leafwise.isLeafHomotopic_iff (hδ.symm.trans hδ) (.refl F _), ← Path.Homotopic.Quotient.eq,
      Leafwise.path_trans hδ.symm hδ, Path.Homotopic.Quotient.mk_trans]
    exact Path.Homotopic.Quotient.symm_trans _

end IsBox

end FurtherProofs.GraphManifold
