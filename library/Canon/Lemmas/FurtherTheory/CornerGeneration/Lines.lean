/-
Straight lines across a surface with the coordinates of a strip.
-/
import Canon.Lemmas.FurtherTheory.CornerGeneration.HeightParts
import Canon.Lemmas.FurtherTheory.CornerGeneration.SpaceFrame
import Canon.Lemmas.Skein.SLnCut.Descent

/-!
# Straight lines are products of simple arcs

A web without points at some height is the product of its parts above and below.  So a web that
consists of straight lines at different heights is the product of the line at the top and of the
other lines; and a web that consists of one line is a simple arc.

## Main results

* `FurtherTheory.CornerGeneration.exists_mk_eq_mul`: a web cut at a height is a product.
* `FurtherTheory.CornerGeneration.exists_split_line`: the top line splits off.
* `FurtherTheory.CornerGeneration.isSimpleArc_of_frames_eq_line`: one line is a simple arc.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherTheory.CornerGeneration

open Skein

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {n : ℕ} {M : Set ℝ} {X Y : S → ℝ} {P : ℝ × ℝ → S}

/-- The place on a line at the time `t`, from the tail at `0` to the head at `1`. -/
def Line.place (a : Line) (t : ℝ) : ℝ :=
  bif a.rightward then t else 1 - t

/-- Reversing the time of a line twice changes nothing. -/
theorem Line.place_place (a : Line) (t : ℝ) : a.place (a.place t) = t := by
  unfold Line.place
  cases a.rightward <;> simp

/-- The places on a line lie between the edges. -/
theorem Line.place_mem_Icc (a : Line) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    a.place t ∈ Icc (0 : ℝ) 1 := by
  unfold Line.place
  cases a.rightward
  · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  · exact ht

/-- A line is passed smoothly. -/
theorem Line.contDiff_place (a : Line) : ContDiff ℝ ∞ a.place := by
  unfold Line.place
  cases a.rightward
  · exact contDiff_const.sub contDiff_id
  · exact contDiff_id

/-- A line is passed at the speed `1` in its direction. -/
theorem Line.hasDerivAt_place (a : Line) (t : ℝ) : HasDerivAt a.place a.sign t := by
  unfold Line.place Line.sign
  cases a.rightward
  · exact (hasDerivAt_id t).const_sub 1
  · exact hasDerivAt_id t

/-- A line across the surface with upward vertical framing. -/
def linePath (P : ℝ × ℝ → S) (a : Line) (t : ℝ) :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  ⟨(P (a.place t, a.pos), a.height), ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ))⟩

/-- The places on a line that avoids the missing points are in the region of the coordinates. -/
theorem Line.place_mem_region {a : Line} (ha : a.pos ∉ M) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (a.place t, a.pos) ∈ stripRegion M :=
  ⟨a.place_mem_Icc ht, fun _ => ha⟩

/-- A line is a smooth path in the thickened surface. -/
theorem IsStrip.contMDiffOn_linePath (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (linePath P a t).proj) (Icc 0 1) :=
  (h.contMDiffOn_point.comp (f := fun t => (a.place t, a.pos))
    (a.contDiff_place.prodMk contDiff_const).contMDiff.contMDiffOn
    fun _ ht => Line.place_mem_region ha ht).prodMk contMDiffOn_const

/-- The oriented framed points of a line in coordinates. -/
theorem IsStrip.tangentPairMap_linePath (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (α β c : ℝ) :
    tangentPairMap (J' := 𝓘(ℝ, ℝ × ℝ × ℝ)) (coord X Y) ⟨(linePath P a t).proj,
      α • curveVelocity (linePath P a) (Icc 0 1) t,
      β • (linePath P a t).2 + c • curveVelocity (linePath P a) (Icc 0 1) t⟩ =
      ⟨(a.place t, a.pos, a.height), ((α * a.sign, 0, 0) : ℝ × ℝ × ℝ),
        ((c * a.sign, 0, β) : ℝ × ℝ × ℝ)⟩ := by
  have hpt : ∀ r ∈ Icc (0 : ℝ) 1, coord X Y (linePath P a r).proj =
      (a.place r, a.pos, a.height) := fun r hr =>
    Prod.ext (h.fst_point _ (Line.place_mem_region ha hr))
      (Prod.ext (h.snd_point _ (Line.place_mem_region ha hr)) rfl)
  let G : ℝ → TangentBundle 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) := fun r =>
    ⟨(a.place r, a.pos, a.height), ((0, 0, 1) : ℝ × ℝ × ℝ)⟩
  have hv : @Eq (ℝ × ℝ × ℝ) (curveVelocity G (Icc 0 1) t)
      (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) (linePath P a t).proj
        (curveVelocity (linePath P a) (Icc 0 1) t)) :=
    curveVelocity_comp_map (fun p => (h.contMDiff_coord p).mdifferentiableAt (by simp))
      (uniqueDiffOn_Icc zero_lt_one t ht) ht
      ((h.contMDiffOn_linePath ha t ht).mdifferentiableWithinAt (by simp)) fun r hr =>
        (hpt r hr).symm
  have hG : @Eq (ℝ × ℝ × ℝ) (curveVelocity G (Icc 0 1) t) (a.sign, 0, 0) := by
    have h1 : HasDerivAt (fun r => (a.place r, a.pos, a.height)) (a.sign, (0 : ℝ), (0 : ℝ)) t :=
      (a.hasDerivAt_place t).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
    exact (congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ × ℝ => L 1) (mfderivWithin_eq_fderivWithin.trans
      (h1.hasFDerivAt.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc zero_lt_one t ht)))).trans
      (one_smul ℝ _)
  rw [hG] at hv
  refine tangentPair_ext (hpt t ht) ?_ ?_
  · rw [map_smul]
    refine (congrArg (α • · : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) hv.symm).trans ?_
    simp
  · rw [map_add, map_smul, map_smul]
    refine (congrArg₂ (fun x y : ℝ × ℝ × ℝ => β • x + c • y)
      (h.coordVector_vertical _ 1) hv.symm).trans ?_
    simp

/-- The coordinates determine a pair of tangent vectors. -/
theorem IsStrip.tangentPairMap_coord_injective (h : IsStrip M X Y P) :
    Injective (tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (coord X Y)) := by
  rintro ⟨p, v, w⟩ ⟨q, v', w'⟩ he
  have h1 : coord X Y p = coord X Y q := congrArg Sigma.fst he
  obtain rfl : p = q := Prod.ext ((h.point_coord p.1).symm.trans ((congrArg
    (fun y : ℝ × ℝ × ℝ => P (y.1, y.2.1)) h1).trans (h.point_coord q.1)))
    (congrArg (fun y : ℝ × ℝ × ℝ => y.2.2) h1)
  exact Skein.tangentPairMap_injective (h.injective_mfderiv_coord p) he

/-- The oriented framed points of a line as a path are those of the line. -/
theorem IsStrip.framedPoints_linePath (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M) :
    framedPoints (linePath P a) (Icc 0 1) = lineFrames X Y {a} := by
  have hsign : a.sign * a.sign = 1 := by
    unfold Line.sign
    cases a.rightward <;> norm_num
  ext x
  constructor
  · rintro ⟨t, ht, α, β, c, hα, hβ, rfl⟩
    exact ⟨a, rfl, a.place t, α, β, c * a.sign, hα, hβ, by
      rw [h.tangentPairMap_linePath ha ht, mul_comm α]⟩
  · rintro ⟨a', ha', s, r, b, c, hr, hb, hx⟩
    rw [mem_singleton_iff.1 ha'] at hx
    have hs : X x.1.1 = s := congrArg (fun y => y.1.1) hx
    have ht := a.place_mem_Icc (hs ▸ (h.mem_region x.1.1).1)
    refine ⟨a.place s, ht, r, b, c * a.sign, hr, hb, h.tangentPairMap_coord_injective ?_⟩
    rw [hx, h.tangentPairMap_linePath ha ht, a.place_place, mul_comm r, mul_assoc, hsign, mul_one]

/-- The first coordinate along a line. -/
theorem IsStrip.fst_linePath (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : X (linePath P a t).proj.1 = a.place t :=
  h.fst_point _ (Line.place_mem_region ha ht)

/-- The first coordinate determines the time on a line. -/
theorem IsStrip.eq_of_fst_linePath (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (heq : X (linePath P a t).proj.1 = X (linePath P a t').proj.1) : t = t' := by
  rw [h.fst_linePath ha ht, h.fst_linePath ha ht'] at heq
  rw [← a.place_place t, heq, a.place_place]

/-- Both ends of a line are over the boundary. -/
theorem IsStrip.endFrame_linePath_mem_boundary (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M)
    (x : Fin 1 × Bool) : (endFrame (fun _ => linePath P a) x).proj.1 ∈ (𝓡∂ 2).boundary S := by
  refine (h.boundary_iff _).2 ?_
  have h1 := h.fst_linePath ha (endTime_mem_Icc x.2)
  show X (linePath P a (endTime x.2)).proj.1 = 0 ∨ X (linePath P a (endTime x.2)).proj.1 = 1
  rw [h1]
  unfold Line.place endTime
  cases a.rightward <;> cases x.2 <;> simp

variable [IsManifold (𝓡∂ 2) ∞ S]

/-- **A line across the surface is a web.** -/
theorem IsStrip.isWebParam_linePath (h : IsStrip M X Y P) {a : Line} (ha : a.pos ∉ M) :
    IsWebParam n (Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (fun _ : Fin 1 => linePath P a) := by
  refine ⟨fun i => i.elim0, fun _ => ⟨⟨h.contMDiffOn_linePath ha, ?_, fun t ht => ?_⟩,
    fun t ht => ?_⟩, fun i => i.elim0, fun i => i.elim0, fun j j' t ht t' ht' heq =>
      .inl ⟨Subsingleton.elim _ _, h.eq_of_fst_linePath ha ht ht' (congrArg (X ·.1) heq)⟩,
    fun x _ => ⟨1, one_pos, rfl⟩, fun x y hx hy hc _ => ?_, fun x hx => ?_⟩
  · exact SLnCut.continuous_verticalField.comp_continuousOn (h.contMDiffOn_linePath ha).continuousOn
  · refine LinearIndependent.pair_iff.2 fun α β hαβ => ?_
    have h1 := congrArg (fun y : TangentPair 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) => (y.2.2 : ℝ × ℝ × ℝ))
      (h.tangentPairMap_linePath ha ht 1 β α)
    have h2 : (0 : ℝ × ℝ × ℝ) = (α * a.sign, 0, β) := (map_zero _).symm.trans
      ((congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ) (coord X Y) (linePath P a t).proj)
        ((add_comm _ _).trans hαβ).symm).trans h1)
    have h3 : α * a.sign = 0 := (congrArg Prod.fst h2).symm
    refine ⟨(mul_eq_zero.1 h3).resolve_right ?_, (congrArg (fun q => q.2.2) h2).symm⟩
    unfold Line.sign
    cases a.rightward <;> simp
  · rw [← (𝓡∂ 2).compl_boundary, mem_compl_iff, h.boundary_iff,
      h.fst_linePath ha (Ioo_subset_Icc_self ht)]
    unfold Line.place
    cases a.rightward <;> simp [sub_eq_zero, ht.1.ne', ht.2.ne, ht.2.ne']
  · have h1 : X (endFrame (fun _ => linePath P a) x).proj.1 =
        X (endFrame (fun _ => linePath P a) y).proj.1 :=
      isPreconnected_connectedComponentIn.constant_of_mapsTo (T := ({0, 1} : Set ℝ))
        (toFinite _).isDiscrete h.contMDiff_fst.continuous.continuousOn
        (fun z hz => (h.boundary_iff z).1 (connectedComponentIn_subset _ _ hz))
        (mem_connectedComponentIn hx) (hc ▸ mem_connectedComponentIn hy)
    have h2 := h.eq_of_fst_linePath ha (endTime_mem_Icc x.2) (endTime_mem_Icc y.2) h1
    refine Prod.ext (Subsingleton.elim _ _) ?_
    revert h2
    cases x.2 <;> cases y.2 <;> simp [endTime]
  · exact absurd (h.endFrame_linePath_mem_boundary ha x)
      (disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hx)

/-- An end point of a web has one state. -/
theorem eq_of_mem_states {V : FramedWeb (𝓡∂ 2) S n} {p : S × ℝ} {k l : Fin n}
    (hk : p ∈ V.states k) (hl : p ∈ V.states l) : k = l :=
  (V.existsUnique_states (V.states_subset hk).1 (V.states_subset hk).2).unique hk hl

/-- **A web that is one line across the surface is a simple arc** from the tail of the line to its
head. -/
theorem IsStrip.isSimpleArc (h : IsStrip M X Y P) {V : FramedWeb (𝓡∂ 2) S n} {a : Line}
    (ha : a.pos ∉ M) (hf : V.frames = lineFrames X Y {a}) (hv : V.vertices = ∅) {s t : Fin n}
    (hs : (P (a.place 0, a.pos), a.height) ∈ V.states s)
    (ht : (P (a.place 1, a.pos), a.height) ∈ V.states t) :
    V.IsSimpleArc {P (a.place 0, a.pos)} {P (a.place 1, a.pos)} s t := by
  refine ⟨linePath P a, h.isWebParam_linePath ha, ?_, ?_, ?_, rfl, rfl,
    fun r hr r' hr' heq => h.eq_of_fst_linePath ha hr hr' (congrArg X heq),
    fun r _ => ⟨1, one_pos, rfl⟩⟩
  · rw [hf, webFrames, ← h.framedPoints_linePath ha, iUnion_of_empty, empty_union, iUnion_const]
  · rw [hv]
    refine (eq_empty_iff_forall_notMem.2 ?_).symm
    rintro _ ⟨hp, x, rfl⟩
    exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary hp
      (h.endFrame_linePath_mem_boundary ha x)
  · funext k
    ext p
    constructor
    · intro hp
      obtain ⟨⟨x, hx, rfl⟩, hb⟩ := V.states_subset hp
      rw [hf, ← h.framedPoints_linePath ha] at hx
      obtain ⟨r, hr, α, β, c, -, -, rfl⟩ := hx
      have h01 := (h.boundary_iff _).1 hb
      rw [h.fst_linePath ha hr] at h01
      obtain ⟨b, rfl⟩ : ∃ b, r = endTime b := by
        unfold Line.place at h01
        generalize a.rightward = b at h01
        cases b <;> rcases h01 with h01 | h01
        exacts [⟨true, (sub_eq_zero.1 h01).symm⟩, ⟨false, sub_eq_self.1 h01⟩, ⟨false, h01⟩,
          ⟨true, h01⟩]
      refine ⟨hb, (0, b), rfl, ?_⟩
      cases b
      exacts [eq_of_mem_states hs hp, eq_of_mem_states ht hp]
    · rintro ⟨-, x, rfl, rfl⟩
      obtain ⟨x, b⟩ := x
      cases b
      exacts [hs, ht]

/-- **A web that is one line across the surface is a simple arc**, from the left to the right edge
or back. -/
theorem isSimpleArc_of_frames_eq_line (h : IsStrip M X Y P) {V : FramedWeb (𝓡∂ 2) S n} {a : Line}
    (ha : a.pos ∉ M) (hf : V.frames = lineFrames X Y {a}) (hv : V.vertices = ∅) {i j : Fin n}
    (hi : (P (0, a.pos), a.height) ∈ V.states i) (hj : (P (1, a.pos), a.height) ∈ V.states j) :
    (a.rightward = true → V.IsSimpleArc {P (0, a.pos)} {P (1, a.pos)} i j) ∧
      (a.rightward = false → V.IsSimpleArc {P (1, a.pos)} {P (0, a.pos)} j i) := by
  constructor <;> intro hr
  · have h0 : ∀ t, a.place t = t := fun t => by rw [Line.place, hr]; rfl
    simpa only [h0] using h.isSimpleArc ha hf hv (by rwa [h0]) (by rwa [h0])
  · have h0 : ∀ t, a.place t = 1 - t := fun t => by rw [Line.place, hr]; rfl
    simpa only [h0, sub_zero, sub_self] using h.isSimpleArc ha hf hv
      (by rwa [h0, sub_zero]) (by rwa [h0, sub_self])

/-- A set of points none of which is at the height `m` is cut at this height. -/
private theorem eq_above_union_below {X : Type*} {A : Set X} {f : X → ℝ} {m : ℝ}
    (h : ∀ x ∈ A, f x ≠ m) : A = {x ∈ A | m < f x} ∪ {x ∈ A | f x < m} := by
  ext x
  exact ⟨fun hx => (lt_or_gt_of_ne (h x hx)).symm.imp (⟨hx, ·⟩) (⟨hx, ·⟩),
    fun hx => hx.elim And.left And.left⟩

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {T : Type*} [TopologicalSpace T]
  [ChartedSpace H T] [IsManifold I ∞ T] {V : FramedWeb I T n}

/-- **A web without points at one height** is the product of the parts above and below it. -/
theorem exists_mk_eq_mul {R : Type*} [CommRing R] (o : Manifold.Orientation I T) (v : Rˣ) {m : ℝ}
    (hm : ∀ z ∈ V.carrier, z.2 ≠ m) :
    ∃ V₁ V₂ : FramedWeb I T n,
      (V₁.frames = {x ∈ V.frames | m < x.1.2} ∧ V₁.vertices = {p ∈ V.vertices | m < p.2} ∧
        ∀ k, V₁.states k = {p ∈ V.states k | m < p.2}) ∧
      (V₂.frames = {x ∈ V.frames | x.1.2 < m} ∧ V₂.vertices = {p ∈ V.vertices | p.2 < m} ∧
        ∀ k, V₂.states k = {p ∈ V.states k | p.2 < m}) ∧
      StatedSLnSkein.mk o R v V = StatedSLnSkein.mk o R v V₁ * StatedSLnSkein.mk o R v V₂ := by
  have hQ : IsOpen {z : T × ℝ | m < z.2} := isOpen_lt continuous_const continuous_snd
  have hQ' : IsOpen {z : T × ℝ | z.2 < m} := isOpen_lt continuous_snd continuous_const
  have hd : Disjoint {z : T × ℝ | m < z.2} {z | z.2 < m} :=
    disjoint_left.2 fun z (h1 : m < z.2) (h2 : z.2 < m) => lt_asymm h1 h2
  obtain ⟨V₁, hf₁, hv₁, hs₁⟩ := exists_part V hQ hQ' hd fun z hz =>
    (lt_or_gt_of_ne (hm z hz)).symm
  obtain ⟨V₂, hf₂, hv₂, hs₂⟩ := exists_part V hQ' hQ hd.symm fun z hz =>
    lt_or_gt_of_ne (hm z hz)
  refine ⟨V₁, V₂, ⟨hf₁, hv₁, hs₁⟩, ⟨hf₂, hv₂, hs₂⟩, ?_⟩
  have hg : ContDiff ℝ ∞ fun x : ℝ => x - m := contDiff_id.sub contDiff_const
  have hpos : ∀ x, 0 < deriv (fun x : ℝ => x - m) x := fun x => by simp
  have hU : FramedWeb.IsUnion V₁ V₂ V := by
    refine ⟨?_, ?_, fun k => ?_⟩
    · rw [hf₁, hf₂]
      exact eq_above_union_below fun x hx => hm _ ⟨x, hx, rfl⟩
    · rw [hv₁, hv₂]
      exact eq_above_union_below fun p hp => hm p (V.vertices_subset_carrier hp)
    · rw [hs₁, hs₂]
      exact eq_above_union_below fun p hp => hm p (V.states_subset_carrier k hp)
  have hstack : FramedWeb.IsStack V₁ V₂ (V.mapHeight _ hg hpos) := by
    refine FramedWeb.IsUnion.isStack (U₁ := V₁.mapHeight _ hg hpos) (U₂ := V₂.mapHeight _ hg hpos)
      ⟨?_, ?_, fun k => ?_⟩ (V₁.isotopic_mapHeight hg hpos) (V₂.isotopic_mapHeight hg hpos) ?_ ?_
    · exact (congrArg _ hU.1).trans (image_union _ _ _)
    · exact (congrArg _ hU.2.1).trans (image_union _ _ _)
    · exact (congrArg _ (hU.2.2 k)).trans (image_union _ _ _)
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hf₁] at hx
      exact sub_pos.2 hx.2
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      rw [hf₂] at hx
      exact sub_neg.2 hx.2
  rw [StatedSLnSkein.mk_eq_of_isotopic (V.isotopic_mapHeight hg hpos)]
  exact ((map_mul _ _ _).symm.trans (RingQuot.mkAlgHom_rel R (.inr (.inr (.inr
    ⟨V₁, V₂, _, hstack, rfl, rfl⟩))))).symm

end Product

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The oriented framed points of some of the lines are those at their heights. -/
theorem lineFrames_eq_of_height {A B : Set Line} (hB : B ⊆ A) {Q : ℝ → Prop}
    (hQ : ∀ a ∈ A, Q a.height ↔ a ∈ B) :
    lineFrames X Y B = {x ∈ lineFrames X Y A | Q x.1.2} := by
  ext x
  constructor
  · rintro ⟨a, ha, s, r, b, c, hr, hb, hx⟩
    refine ⟨⟨a, hB ha, s, r, b, c, hr, hb, hx⟩, ?_⟩
    have h1 : x.1.2 = a.height := congrArg (fun y => y.1.2.2) hx
    exact h1 ▸ (hQ a (hB ha)).2 ha
  · rintro ⟨⟨a, ha, s, r, b, c, hr, hb, hx⟩, h⟩
    have h1 : x.1.2 = a.height := congrArg (fun y => y.1.2.2) hx
    exact ⟨a, (hQ a ha).1 (h1 ▸ h), s, r, b, c, hr, hb, hx⟩

/-- **Straight lines are the product of the top one and the others.** -/
theorem exists_split_line {R : Type*} [CommRing R] (o : Manifold.Orientation (𝓡∂ 2) S) (v : Rˣ)
    {A : Set Line} {V : FramedWeb (𝓡∂ 2) S n}
    (hf : V.frames = lineFrames X Y A) (hv : V.vertices = ∅) {a : Line} (ha : a ∈ A)
    (htop : ∀ b ∈ A, b ≠ a → b.height < a.height) (hA : A.Finite) :
    ∃ V₁ V₂ : FramedWeb (𝓡∂ 2) S n, V₁.frames = lineFrames X Y {a} ∧ V₁.vertices = ∅ ∧
      (∀ k, V₁.states k = {p ∈ V.states k | p.2 = a.height}) ∧
      V₂.frames = lineFrames X Y (A \ {a}) ∧ V₂.vertices = ∅ ∧
      (∀ k, V₂.states k = {p ∈ V.states k | p.2 ≠ a.height}) ∧
      StatedSLnSkein.mk o R v V = StatedSLnSkein.mk o R v V₁ * StatedSLnSkein.mk o R v V₂ := by
  obtain ⟨m, hma, hm⟩ : ∃ m < a.height, ∀ b ∈ A, b ≠ a → b.height < m := by
    have h1 : ∀ᶠ m in 𝓝[<] a.height, ∀ b ∈ A, b ≠ a → b.height < m :=
      hA.eventually_all.2 fun b hb => by
        by_cases hba : b = a
        · exact .of_forall fun m h => absurd hba h
        · exact (eventually_nhdsWithin_of_eventually_nhds
            (lt_mem_nhds (htop b hb hba))).mono fun m h _ => h
    obtain ⟨m, hm, hma⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨m, hma, hm⟩
  have hheight : ∀ p ∈ V.carrier, ∃ b ∈ A, p.2 = b.height := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hf] at hx
    obtain ⟨b, hb, s, r, β, γ, -, -, h⟩ := hx
    exact ⟨b, hb, congrArg (fun y => y.1.2.2) h⟩
  have hiff : ∀ b ∈ A, (m < b.height ↔ b = a) ∧ (b.height < m ↔ b ≠ a) := fun b hb => by
    by_cases hba : b = a
    · subst hba
      exact ⟨iff_of_true hma rfl, iff_of_false hma.not_gt (not_not_intro rfl)⟩
    · exact ⟨iff_of_false (hm b hb hba).not_gt hba, iff_of_true (hm b hb hba) hba⟩
  have hinj : ∀ b ∈ A, b.height = a.height ↔ b = a := fun b hb =>
    ⟨fun h => (hiff b hb).1.1 (h ▸ hma), fun h => h ▸ rfl⟩
  obtain ⟨V₁, V₂, ⟨hf₁, hv₁, hs₁⟩, ⟨hf₂, hv₂, hs₂⟩, hmul⟩ :=
    exists_mk_eq_mul (V := V) (R := R) o v (m := m) fun p hp => by
      obtain ⟨b, hb, h⟩ := hheight p hp
      rw [h]
      by_cases hba : b = a
      · exact hba ▸ hma.ne'
      · exact (hm b hb hba).ne
  refine ⟨V₁, V₂, ?_, ?_, fun k => ?_, ?_, ?_, fun k => ?_, hmul⟩
  · rw [hf₁, hf]
    exact (lineFrames_eq_of_height (Q := (m < ·)) (singleton_subset_iff.2 ha) fun b hb =>
      (hiff b hb).1).symm
  · rw [hv₁, hv]
    exact sep_empty _
  · rw [hs₁]
    ext p
    refine and_congr_right fun hp => ?_
    obtain ⟨b, hb, h⟩ := hheight p (V.states_subset_carrier k hp)
    rw [h, (hiff b hb).1, hinj b hb]
  · rw [hf₂, hf]
    exact (lineFrames_eq_of_height (B := A \ {a}) (Q := (· < m)) sdiff_subset fun b hb =>
      (hiff b hb).2.trans ⟨fun h => ⟨hb, h⟩, fun h => h.2⟩).symm
  · rw [hv₂, hv]
    exact sep_empty _
  · rw [hs₂]
    ext p
    refine and_congr_right fun hp => ?_
    obtain ⟨b, hb, h⟩ := hheight p (V.states_subset_carrier k hp)
    rw [h, (hiff b hb).2, ne_eq, ne_eq, hinj b hb]

end FurtherTheory.CornerGeneration
