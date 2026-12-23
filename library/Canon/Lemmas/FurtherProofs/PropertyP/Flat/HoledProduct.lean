/-
Flat connections on the product of the line and a three-manifold without an odd torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CarriedFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.TorusFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.ColumnCover

/-!
# Flat connections on the product of the line and a three-manifold without an odd torus

On the product of the line and a three-manifold a flat connection is the pull-back of its slices.
If an odd torus is taken out of one slice, then this holds up to a sign, which changes behind the
torus.

## Main definitions

* `FurtherProofs.PropertyP.IsHoledProduct C κ`: the product without a torus of the column `C`.
* `FurtherProofs.PropertyP.visible C κ b`: the points which are not behind the torus.
* `FurtherProofs.PropertyP.region C κ Q`: parts of the column.

## Main results

* `FurtherProofs.PropertyP.IsHoledProduct.exists_carriesFrames_sides`: connections with equivalent
  slices.
* `FurtherProofs.PropertyP.IsHoledProduct.exists_carriesFrames_univ`: the signs agree if both
  connections are trivial near the torus.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {X : Type*} [TopologicalSpace X] [MulAction (Fin 2 → ℤˣ) X] {C : TorusColumn J N (Fin 2 → ℤˣ)}
  {κ : X → ℝ × N} {b : ℝ} {σ : N → X} {Q : Set (ℝ × ℝ)} {x : X}

/-- The space `X` is the product of the line and `N` without the torus in the middle of the column
`C` at the time `0`, with the coordinates `κ`. -/
structure IsHoledProduct (C : TorusColumn J N (Fin 2 → ℤˣ)) (κ : X → ℝ × N) : Prop where
  isOpenEmbedding : IsOpenEmbedding κ
  smul_eq (g : Fin 2 → ℤˣ) (x : X) : κ (g • x) = ((κ x).1, g • (κ x).2)
  notMem_range_iff (p : ℝ × N) : p ∉ range κ ↔ p.1 = 0 ∧ p.2 ∈ C.torus

/-- The points which are seen from the time `b`, as they are not behind the torus. -/
def visible (C : TorusColumn J N (Fin 2 → ℤˣ)) (κ : X → ℝ × N) (b : ℝ) : Set X :=
  {x | 0 < b * (κ x).1 ∨ (κ x).2 ∉ C.torus}

/-- The points of the column whose time and first coordinate are in `Q`. -/
def region (C : TorusColumn J N (Fin 2 → ℤˣ)) (κ : X → ℝ × N) (Q : Set (ℝ × ℝ)) : Set X :=
  {x | ∃ y, ((κ x).1, y 0) ∈ Q ∧ C.coord y = (κ x).2}

omit [TopologicalSpace X] [MulAction (Fin 2 → ℤˣ) X] in
theorem mem_region_iff {y : Fin 3 → ℝ} (hy : C.coord y = (κ x).2) :
    x ∈ region C κ Q ↔ ((κ x).1, y 0) ∈ Q := by
  refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun h => ⟨y, h, hy⟩⟩
  obtain ⟨m, n, rfl⟩ := C.exists_eq_add (hy.trans hzx.symm)
  simpa using hz

namespace IsHoledProduct

variable (h : IsHoledProduct C κ)
include h

/-- The points of the product which are not on the torus. -/
theorem exists_lift (x₀ : X) : ∃ k : ℝ × N → X, ContinuousOn k (range κ) ∧ (∀ x, k (κ x) = x) ∧
    ∀ p ∈ range κ, κ (k p) = p := by
  have : Nonempty X := ⟨x₀⟩
  refine ⟨(h.isOpenEmbedding.toOpenPartialHomeomorph κ).symm, ?_,
    fun _ => h.isOpenEmbedding.toOpenPartialHomeomorph_left_inv κ,
    fun _ hp => h.isOpenEmbedding.toOpenPartialHomeomorph_right_inv κ hp⟩
  rw [← h.isOpenEmbedding.toOpenPartialHomeomorph_target κ]
  exact (h.isOpenEmbedding.toOpenPartialHomeomorph κ).continuousOn_symm

theorem mem_range_iff (p : ℝ × N) : p ∈ range κ ↔ p.1 ≠ 0 ∨ p.2 ∉ C.torus := by
  rw [← not_iff_not, h.notMem_range_iff]
  tauto

theorem isOpen_visible : IsOpen (visible C κ b) := by
  have hκ := h.isOpenEmbedding.continuous
  have h1 : C.torusᶜ = (fun y => ((0 : ℝ), y)) ⁻¹' range κ := ext fun y => by
    simp [h.mem_range_iff (0, y)]
  have h2 : IsOpen C.torusᶜ := h1 ▸ h.isOpenEmbedding.isOpen_range.preimage (by fun_prop)
  exact (isOpen_lt continuous_const (continuous_const.mul hκ.fst)).union (h2.preimage hκ.snd)

theorem isOpen_region (hQ : IsOpen Q) : IsOpen (region C κ Q) := by
  have h1 : IsOpen ((Prod.map id C.coord) '' {p : ℝ × (Fin 3 → ℝ) | (p.1, p.2 0) ∈ Q}) :=
    (IsOpenMap.id.prodMap C.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap) _
      (hQ.preimage (by fun_prop))
  convert h1.preimage h.isOpenEmbedding.continuous using 1
  ext x
  exact ⟨fun ⟨y, hy, hyx⟩ => ⟨((κ x).1, y), hy, Prod.ext rfl hyx⟩, fun ⟨p, hp, hpx⟩ =>
    ⟨p.2, by rwa [← hpx], by rw [← hpx]; rfl⟩⟩

theorem smul_mem_region (g : Fin 2 → ℤˣ) (hx : x ∈ region C κ Q) : g • x ∈ region C κ Q := by
  obtain ⟨y, hy, hyx⟩ := hx
  obtain ⟨v, hv, h1⟩ := C.exists_smul_eq g
  exact ⟨y + v, by simpa [h.smul_eq, hv] using hy, by rw [← h1, hyx, h.smul_eq]⟩

theorem smul_mem_visible (g : Fin 2 → ℤˣ) (hx : x ∈ visible C κ b) : g • x ∈ visible C κ b := by
  rw [visible, mem_ofPred_eq, h.smul_eq]
  refine hx.imp_right fun hx hg => hx ?_
  obtain ⟨y, hy, hyx⟩ := hg
  obtain ⟨v, hv, h1⟩ := C.exists_smul_eq g⁻¹
  exact ⟨y + v, by simpa [hv] using hy, by rw [← h1, hyx, inv_smul_smul]⟩

/-- Parts of the column are connected if they belong to connected parts of the plane without the
origin. -/
theorem isPreconnected_region (hQ : IsPreconnected Q) (h0 : (0, 0) ∉ Q) :
    IsPreconnected (region C κ Q) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact (subsingleton_of_subsingleton).isPreconnected
  obtain ⟨k, hk, hkκ, hκk⟩ := h.exists_lift x₀
  have hC := C.isLocalDiffeomorph.contMDiff.continuous
  let F (p : (ℝ × ℝ) × (Fin 3 → ℝ)) : ℝ × N := (p.1.1, C.coord (Function.update p.2 0 p.1.2))
  have h1 : MapsTo F (Q ×ˢ univ) (range κ) := fun p hp => by
    rw [h.mem_range_iff, TorusColumn.coord_mem_torus_iff, Function.update_self]
    by_contra! h1
    exact h0 ((Prod.ext h1.1 h1.2 : p.1 = (0, 0)) ▸ hp.1)
  convert (hQ.prod isPreconnected_univ).image _ (hk.comp (f := F)
    (by fun_prop) h1) using 1
  ext x
  refine ⟨fun ⟨y, hy, hyx⟩ => ⟨(((κ x).1, y 0), y), ⟨hy, trivial⟩, ?_⟩, ?_⟩
  · simp [F, hyx, hkκ]
  · rintro ⟨p, hp, rfl⟩
    have h2 := hκk _ (h1 hp)
    exact ⟨Function.update p.2 0 p.1.2, by simpa [h2, F] using hp.1, by simp [h2, F]⟩

theorem mem_visible_or_mem_region (hb : b ≠ 0) (x : X) :
    x ∈ visible C κ b ∨ x ∈ region C κ {p | b * p.1 < 0} := by
  refine or_iff_not_imp_left.2 fun hx => ?_
  obtain ⟨h1, h2⟩ := not_or.1 hx
  obtain ⟨y, -, hy⟩ := not_not.1 h2
  refine ⟨y, lt_of_le_of_ne (not_lt.1 h1) (mul_ne_zero hb ?_), hy⟩
  exact ((h.mem_range_iff (κ x)).1 ⟨x, rfl⟩).resolve_right h2

end IsHoledProduct

omit [TopologicalSpace X] [MulAction (Fin 2 → ℤˣ) X] in
theorem exists_mem_region (hx : x ∈ visible C κ b) (hx' : x ∈ region C κ {p | b * p.1 < 0}) :
    ∃ s : ℤˣ, x ∈ region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2} := by
  obtain ⟨y, hy, hyx⟩ := hx'
  have h1 : y 0 ≠ 0 := fun h0 => (hx.resolve_left hy.not_gt) ⟨y, h0, hyx⟩
  rcases h1.lt_or_gt with h1 | h1
  · exact ⟨-1, y, ⟨hy, by simpa using h1⟩, hyx⟩
  · exact ⟨1, y, ⟨hy, by simpa using h1⟩, hyx⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {A B : ι → M → ℍ[ℝ]} {f f' : X → M}

/-- The connection `A` is flat, and `f` is an equivariant map to its domain. -/
structure IsFlatPullback (he : IsLocalFrameOn I E ∞ e univ) (A : ι → M → ℍ[ℝ]) (f : X → M) :
    Prop where
  isConnection : IsConnection I pairTwist A
  curvature_eq_zero (i j : ι) (x : M) : curvature he A i j x = 0
  continuous : Continuous f
  map_smul (g : Fin 2 → ℤˣ) (x : X) : f (g • x) = g • f x

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem IsFlatPullback.exists_isFlatFrameAt (hA : IsFlatPullback he A f) {Y : Type*}
    [TopologicalSpace Y]
    (k : Y → M) (y : Y) : ∃ v, IsFlatFrameAt I e A k y v :=
  IsFlatFrameAt.exists_of_flat hA.isConnection (.of_forall fun x i j => hA.curvature_eq_zero i j x)

namespace IsHoledProduct

variable [LocallyPathConnectedSpace X] [ContinuousConstSMul (Fin 2 → ℤˣ) X]
  (h : IsHoledProduct C κ) (hb : b ≠ 0) (hσ : ∀ y, κ (σ y) = (b, y)) (ht : IsTwist e pairTwist)
  (hA : IsFlatPullback he A f) (hB : IsFlatPullback he B f')

include h hb hσ ht hA in
/-- **Pull-backs of a slice**: at the points which are seen from the slice, a flat connection is the
pull-back of the slice. -/
theorem exists_carriesFrames_visible :
    ∃ c, CarriesFrames pairTwist (IsFlatFrameAt I e A fun x => f (σ (κ x).2))
      (IsFlatFrameAt I e A f) (visible C κ b) c := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
  obtain ⟨k, hk, hkκ, hκk⟩ := h.exists_lift x₀
  have hκ := h.isOpenEmbedding.continuous
  have hr {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : X} (hx : x ∈ visible C κ b) :
      ((1 - s) * (κ x).1 + s * b, (κ x).2) ∈ range κ := by
    rw [h.mem_range_iff]
    refine hx.imp_left fun hx h0 => ?_
    have h1 : 0 ≤ s * (b * b) := mul_nonneg hs.1 (mul_self_nonneg b)
    have h2 : 0 ≤ (1 - s) * (b * (κ x).1) := mul_nonneg (sub_nonneg.2 hs.2) hx.le
    have h3 : (1 - s) * (b * (κ x).1) + s * (b * b) = 0 := by linear_combination b * h0
    have h4 : s * (b * b) = 0 := by linarith
    have h5 : s = 0 := (mul_eq_zero.1 h4).resolve_right (mul_self_ne_zero.2 hb)
    rw [h5] at h3
    linarith
  obtain ⟨c, hc⟩ := exists_carriesFrames_of_homotopy (he := he)
    (F := fun p : ℝ × X => f (k ((1 - p.1) * (κ p.2).1 + p.1 * b, (κ p.2).2))) ht hA.isConnection
    (h.isOpen_visible (b := b)) (fun g x => h.smul_mem_visible g)
    (hA.continuous.comp_continuousOn (hk.comp (by fun_prop) fun p hp => hr hp.1 hp.2))
    (fun s hs g x hx => by
      rw [← hA.map_smul]
      refine congrArg f (h.isOpenEmbedding.injective ?_)
      rw [h.smul_eq g (k _), hκk _ (hr hs hx), hκk _ (hr hs (h.smul_mem_visible g hx)), h.smul_eq])
    fun s hs x hx => .of_forall fun y i j => hA.curvature_eq_zero i j y
  simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, Prod.mk.eta, hkκ,
    ← hσ] at hc
  exact ⟨c, hc⟩

variable [LocallyPathConnectedSpace N]

include h hb ht hA in
/-- Behind the torus flat connections have twisted frames. -/
theorem exists_isTwistedFrame :
    ∃ a, IsTwistedFrame I e pairTwist A f (region C κ {p | b * p.1 < 0}) a := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => isEmptyElim x, fun _ x => isEmptyElim x⟩
  obtain ⟨k, hk, hkκ, hκk⟩ := h.exists_lift x₀
  have hr (y : N) : (-b, y) ∈ range κ := (h.mem_range_iff _).2 (.inl (neg_ne_zero.2 hb))
  obtain ⟨c, hc⟩ := h.exists_carriesFrames_visible (σ := fun y => k (-b, y)) (neg_ne_zero.2 hb)
    (fun y => hκk _ (hr y)) ht hA
  obtain ⟨a, ha⟩ := C.hasTorusCover_range.exists_isTwistedFrame (he := he)
    (Ψ := fun y => f (k (-b, y))) (hA.continuous.comp_continuousOn
      (hk.comp (f := fun y => (-b, y)) (by fun_prop) fun y _ => hr y))
    (fun g y _ => by
      rw [← hA.map_smul]
      refine congrArg f (h.isOpenEmbedding.injective ?_)
      rw [h.smul_eq, hκk _ (hr _), hκk _ (hr _)]) ht hA.isConnection
    fun y _ => .of_forall fun x i j => hA.curvature_eq_zero i j x
  refine ⟨_, (ha.comp (k := fun x => (κ x).2) (fun x _ =>
    h.isOpenEmbedding.continuous.snd.continuousAt) ?_ fun g x _ => by rw [h.smul_eq]).mul
      (hc.mono ?_)⟩
  · rintro x ⟨y, -, hy⟩
    exact ⟨y, hy⟩
  · rintro x ⟨y, hx, -⟩
    exact .inl (by simpa using hx)

omit [LocallyPathConnectedSpace X] [LocallyPathConnectedSpace N]
  [ContinuousConstSMul (Fin 2 → ℤˣ) X] in
include h ht hA in
/-- Frames on connected parts of the column are unique up to sign. -/
theorem eq_or_eq_neg (hQ : IsPreconnected Q) (h0 : (0, 0) ∉ Q) {a a' : X → unitary ℍ[ℝ]}
    (ha : IsTwistedFrame I e pairTwist A f (region C κ Q) a)
    (ha' : IsTwistedFrame I e pairTwist A f (region C κ Q) a') :
    EqOn a' a (region C κ Q) ∨ EqOn a' (fun x => -a x) (region C κ Q) :=
  ha.eq_or_eq_neg he (fun i => (hA.isConnection i).2.1) (isUnitPair_of_anticommute
    (c := fun k => pairTwist (![C.first, C.second] k)) (fun _ => ht.norm_eq_one _)
      (pairTwist_mul_of_exists_eq_pow C.exists_eq_pow)) ha' hA.continuous.continuousOn
        (h.isPreconnected_region hQ h0) fun g _ => h.smul_mem_region g

include h hb hσ ht hA hB in
/-- **Connections with equivalent slices**: on the visible points and behind the torus they are
equivalent, and on each of the two sides of the torus the functions agree up to sign. -/
theorem exists_carriesFrames_sides {v : N → unitary ℍ[ℝ]}
    (hv : CarriesFrames pairTwist (IsFlatFrameAt I e A fun y => f (σ y))
      (IsFlatFrameAt I e B fun y => f' (σ y)) univ v) :
    ∃ w u, CarriesFrames pairTwist (IsFlatFrameAt I e A f) (IsFlatFrameAt I e B f')
        (visible C κ b) w ∧
      CarriesFrames pairTwist (IsFlatFrameAt I e A f) (IsFlatFrameAt I e B f')
        (region C κ {p | b * p.1 < 0}) u ∧
      ∀ s : ℤˣ, EqOn u w (region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2}) ∨
        EqOn u (fun x => -w x) (region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2}) := by
  have hre : ∀ i x, (A i x).re = 0 := fun i => (hA.isConnection i).2.1
  obtain ⟨c, hc⟩ := h.exists_carriesFrames_visible hb hσ ht hA
  obtain ⟨c', hc'⟩ := h.exists_carriesFrames_visible hb hσ ht hB
  obtain ⟨a, ha⟩ := h.exists_isTwistedFrame hb ht hA
  obtain ⟨a', ha'⟩ := h.exists_isTwistedFrame hb ht hB
  have hw := (hc.symm he hre (fun x _ => hA.continuous.continuousAt) fun x _ =>
    hA.exists_isFlatFrameAt _ x).trans ((hv.comp (k := fun x => (κ x).2) (fun x _ =>
      h.isOpenEmbedding.continuous.snd.continuousAt) (fun _ _ => trivial) fun g x _ => by
        rw [h.smul_eq]).trans hc')
  refine ⟨_, _, hw, ha.carriesFrames ha' he hre fun x _ => hA.continuous.continuousAt, fun s => ?_⟩
  have h1 : region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2} ⊆ region C κ {p | b * p.1 < 0} :=
    fun x ⟨y, hy, hyx⟩ => ⟨y, hy.1, hyx⟩
  have h2 : region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2} ⊆ visible C κ b :=
    fun x ⟨y, hy, hyx⟩ => .inr fun h0 => by
      rw [← hyx, TorusColumn.coord_mem_torus_iff] at h0
      simpa [h0] using hy.2
  have h3 : Convex ℝ {p : ℝ × ℝ | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2} :=
    (convex_halfSpace_lt (b • LinearMap.fst ℝ ℝ ℝ).isLinear 0).inter
      (convex_halfSpace_gt (((s : ℤ) : ℝ) • LinearMap.snd ℝ ℝ ℝ).isLinear 0)
  exact (h.eq_or_eq_neg ht hB h3.isPreconnected (by simp) ((ha.mono h1).mul (hw.mono h2))
    (ha'.mono h1)).imp (fun h4 x hx => inv_mul_eq_iff_eq_mul.2 (h4 hx)) fun h4 x hx =>
      inv_mul_eq_iff_eq_mul.2 ((h4 hx).trans (mul_neg _ _).symm)

include h hb hσ ht hA hB in
/-- **Connections with equivalent slices which are trivial near the torus** are equivalent. -/
theorem exists_carriesFrames_univ {v : N → unitary ℍ[ℝ]}
    (hv : CarriesFrames pairTwist (IsFlatFrameAt I e A fun y => f (σ y))
      (IsFlatFrameAt I e B fun y => f' (σ y)) univ v) {δ : ℝ} (hδ : 0 < δ)
    (hA' : ∃ a, IsTwistedFrame I e pairTwist A f (region C κ (Metric.ball 0 δ)) a)
    (hB' : ∃ a, IsTwistedFrame I e pairTwist B f' (region C κ (Metric.ball 0 δ)) a) :
    ∃ w, CarriesFrames pairTwist (IsFlatFrameAt I e A f) (IsFlatFrameAt I e B f') univ w := by
  classical
  obtain ⟨w, u, hw, hu, hs⟩ := h.exists_carriesFrames_sides hb hσ ht hA hB hv
  obtain ⟨a, ha⟩ := hA'
  obtain ⟨a', ha'⟩ := hB'
  obtain ⟨t, htδ, hbt⟩ : ∃ t, |t| < δ ∧ 0 < b * t := by
    have h1 : |δ / 2| < δ := by rw [abs_of_pos (half_pos hδ)]; exact half_lt_self hδ
    rcases hb.lt_or_gt with hb | hb
    · exact ⟨-(δ / 2), by rwa [abs_neg], mul_pos_of_neg_of_neg hb (neg_neg_of_pos (half_pos hδ))⟩
    · exact ⟨δ / 2, h1, mul_pos hb (half_pos hδ)⟩
  let R : Set (ℝ × ℝ) := Metric.ball 0 δ ∩ {p | 0 < b * p.1 ∨ p.2 ≠ 0}
  let R' : Set (ℝ × ℝ) := Metric.ball 0 δ ∩ {p | b * p.1 < 0}
  have hmono {Q Q' : Set (ℝ × ℝ)} (hQ : Q ⊆ Q') : region C κ Q ⊆ region C κ Q' :=
    fun x ⟨y, hy, hyx⟩ => ⟨y, hQ hy, hyx⟩
  have hRv : region C κ R ⊆ visible C κ b := fun x ⟨y, hy, hyx⟩ => hy.2.imp_right fun h1 => by
    rwa [← hyx, TorusColumn.coord_mem_torus_iff]
  have ht0 : (t, (0 : ℝ)) ∈ Metric.ball (0 : ℝ × ℝ) δ := by simpa [Prod.norm_def] using htδ
  have hR : StarConvex ℝ (t, 0) R := fun p hp c d hc hd hcd => by
    refine ⟨convex_ball 0 δ ht0 hp.1 hc hd hcd, ?_⟩
    rcases hd.eq_or_lt with rfl | hd
    · obtain rfl : c = 1 := by simpa using hcd
      exact .inl (by simpa using hbt)
    · refine hp.2.imp (fun h1 => ?_) fun h1 => by simp [hd.ne', h1]
      have h2 := add_pos_of_nonneg_of_pos (mul_nonneg hc hbt.le) (mul_pos hd h1)
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      linarith
  have hR' : IsPreconnected R' := ((convex_ball 0 δ).inter
    (convex_halfSpace_lt (b • LinearMap.fst ℝ ℝ ℝ).isLinear 0)).isPreconnected
  have h1 := h.eq_or_eq_neg ht hB
    (hR.isPathConnected ⟨ht0, .inl hbt⟩).isConnected.isPreconnected (by simp [R])
    ((ha.mono (hmono inter_subset_left)).mul
    (hw.mono hRv)) (ha'.mono (hmono inter_subset_left))
  have h2 := h.eq_or_eq_neg ht hB hR' (by simp [R']) ((ha.mono (hmono inter_subset_left)).mul
    (hu.mono (hmono inter_subset_right))) (ha'.mono (hmono inter_subset_left))
  have h3 : EqOn u w (region C κ R ∩ region C κ R') ∨
      EqOn u (fun x => -w x) (region C κ R ∩ region C κ R') := by
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact .inl fun x hx => mul_left_cancel ((h2 hx.2).symm.trans (h1 hx.1))
    · exact .inr fun x hx => neg_eq_iff_eq_neg.1 (mul_left_cancel
        ((mul_neg _ _).trans ((h2 hx.2).symm.trans (h1 hx.1))))
    · exact .inr fun x hx => mul_left_cancel ((h2 hx.2).symm.trans ((h1 hx.1).trans
        (mul_neg _ _).symm))
    · exact .inl fun x hx => mul_left_cancel (neg_injective ((h2 hx.2).symm.trans (h1 hx.1)))
  obtain ⟨u', hu', hs', h4⟩ : ∃ u', CarriesFrames pairTwist (IsFlatFrameAt I e A f)
      (IsFlatFrameAt I e B f') (region C κ {p | b * p.1 < 0}) u' ∧
      (∀ s : ℤˣ, EqOn u' w (region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2}) ∨
        EqOn u' (fun x => -w x) (region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2})) ∧
      EqOn u' w (region C κ R ∩ region C κ R') := by
    rcases h3 with h3 | h3
    · exact ⟨u, hu, hs, h3⟩
    · exact ⟨_, hu.neg, fun s => (hs s).symm.imp (fun h x hx => neg_eq_iff_eq_neg.2 (h hx))
        fun h x hx => congrArg _ (h hx), fun x hx => neg_eq_iff_eq_neg.2 (h3 hx)⟩
  have h5 (s : ℤˣ) : EqOn u' w (region C κ {p | b * p.1 < 0 ∧ 0 < (s : ℤ) * p.2}) := by
    refine (hs' s).resolve_right fun h5 => ?_
    have h0 : -t ≠ 0 := neg_ne_zero.2 (right_ne_zero_of_mul hbt.ne')
    obtain ⟨x, hx⟩ := (h.mem_range_iff (-t, C.coord (Pi.single 0 ((s : ℤ) * (δ / 2))))).2 (.inl h0)
    have h6 : ((κ x).1, (Pi.single 0 ((s : ℤ) * (δ / 2)) : Fin 3 → ℝ) 0) =
        (-t, (s : ℤ) * (δ / 2)) := by simp [hx]
    have h7 {Q : Set (ℝ × ℝ)} : x ∈ region C κ Q ↔ (-t, (s : ℤ) * (δ / 2)) ∈ Q := by
      rw [← h6]
      exact mem_region_iff (by rw [hx])
    have h8 : 0 < ((s : ℤ) : ℝ) * ((s : ℤ) * (δ / 2)) := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simpa using hδ
    have h9 : (-t, ((s : ℤ) : ℝ) * (δ / 2)) ∈ Metric.ball (0 : ℝ × ℝ) δ := by
      have h9 : |δ| / 2 < δ := by rw [abs_of_pos hδ]; exact half_lt_self hδ
      rcases Int.units_eq_one_or s with rfl | rfl <;> simpa [Prod.norm_def, htδ] using h9
    have h10 : b * -t < 0 := by linarith
    have h11 := (h4 ⟨h7.2 ⟨h9, .inr (right_ne_zero_of_mul h8.ne')⟩, h7.2 ⟨h9, h10⟩⟩).symm.trans
      (h5 (h7.2 ⟨h10, h8⟩))
    have := IsAddTorsionFree.of_isTorsionFree ℝ ℍ[ℝ]
    exact norm_ne_zero_iff.1 (by simp) (self_eq_neg.1 (congrArg Subtype.val h11))
  refine ⟨fun x => if x ∈ visible C κ b then w x else u' x,
    ((hw.congr h.isOpen_visible (fun g x => h.smul_mem_visible g) fun x hx => if_pos hx).union
      (hu'.congr (h.isOpen_region (isOpen_lt (by fun_prop) continuous_const))
        (fun g x => h.smul_mem_region g) fun x hx => ?_)).mono fun x _ =>
          h.mem_visible_or_mem_region hb x⟩
  split_ifs with h6
  · obtain ⟨s, hs⟩ := exists_mem_region h6 hx
    exact (h5 s hs).symm
  · rfl

end IsHoledProduct

end FurtherProofs.PropertyP
