/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.FaceThick
import Canon.Lemmas.FurtherTheorems.SLnInjective.PictureLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.UpCurve
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallPort
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallShear
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallStrip
import Canon.Lemmas.Skein.SLnCounit.WallBox
import Canon.Lemmas.Skein.SLnCut.FanTangle
import Canon.Lemmas.Skein.SLnCut.Lifts
import Canon.Lemmas.Skein.SLnCut.WallPictures
import Canon.Lemmas.Skein.SLnSkein.VertexCount
import Canon.Lemmas.Skein.SLnWebs.Parametrisation

/-!
# The picture of neighbouring ends at a wall

In standard position at the boundary edges neighbouring strands at a port have heights that
increase or decrease with their places.  A vertical shear along a strip moves them to one height
away from the wall, and then they are a standard picture at the wall.

## Main definitions

* `FurtherTheorems.SLnInjective.HasWallLegs`: a web which shows such a picture.
* `FurtherTheorems.SLnInjective.Strip.disc`, `Strip.height`: the coordinates of the picture.

## Main results

* `FurtherTheorems.SLnInjective.HasBoundaryPorts.hasWallLegs`: the picture.
-/

open scoped Manifold ContDiff Topology
open Set Skein Skein.WebPicture Surface Real

noncomputable section

namespace FurtherTheorems.SLnInjective

section Vertices

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ}

/-- A point at which an `n`-web has only one direction is no vertex, for `2 ≤ n`. -/
theorem notMem_vertices (W : FramedWeb I S n) (hn : 2 ≤ n) {p : S × ℝ}
    (h : ∀ x ∈ W.frames, ∀ y ∈ W.frames, x.1 = p → y.1 = p →
      ∃ a : ℝ, 0 < a ∧ @Eq (E × ℝ) y.2.1 (a • (show E × ℝ from x.2.1))) : p ∉ W.vertices := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hv, -⟩ := W.exists_param
  rw [hv]
  rintro ⟨hint, x, rfl⟩
  obtain ⟨hcard, hall⟩ := hp.2.2.2.2.2.2.2 x hint
  obtain ⟨y, hy, hyx⟩ := exists_ne_of_one_lt_ncard (hn.trans_eq hcard.symm) x
  have hmem : ∀ z : Fin nE × Bool, (⟨(endFrame e z).proj, endVelocity e z, endFraming e z⟩ :
      TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ W.frames := fun z =>
    hf ▸ Or.inr (mem_iUnion.2 ⟨z.1, self_mem_framedPoints (e z.1) (WallTangle.endTime_mem z.2)⟩)
  obtain ⟨a, ha, he⟩ := h _ (hmem x) _ (hmem y) rfl hy
  refine ((hall y hy).2.2.resolve_left hyx) a 0 ha ?_
  rw [zero_smul, add_zero]
  exact he

end Vertices

/-- Orientations and restriction to a region commute. -/
theorem oriented_inter_pairsOver {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (b : Bool) (A : Set (TangentPair J M)) (B : Set M) :
    oriented b A ∩ pairsOver B = oriented b (A ∩ pairsOver B) := by
  cases b <;> rfl

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {n : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}

/-- The web `W` shows a standard picture of strands that end at a wall, in coordinates `ψ` of a
half-disc and `φ` of the heights: strands along the lines `y i`, with the directions `w i`, whose
ends have the heights `h i` and the states `st i`.  Its other ends at this wall have heights which
`φ` does not take. -/
structure HasWallLegs (o : Manifold.Orientation (𝓡∂ 2) S) (ψ : EuclideanHalfSpace 2 → S)
    (φ : ℝ → ℝ) {m : ℕ} (y h : Fin m → ℝ) (w : Fin m → Bool) (st : Fin m → Fin n)
    (W : FramedWeb (𝓡∂ 2) S n) : Prop where
  /-- The half-disc. -/
  halfDisc : IsOrientedHalfDisc o ψ
  /-- It is injective. -/
  injective : Function.Injective ψ
  /-- The heights. -/
  height : IsHeightChange φ
  /-- The picture. -/
  picture : W.HasPicture (Prod.map ψ φ) {p | p.1.1 0 < 5}
    (⋃ i, oriented (w i) (wallStrand (y i) (y i) (h i))) ∅
    fun l => {p | ∃ i, st i = l ∧ p = (halfPoint 0 (y i), h i)}
  /-- The other ends. -/
  heights : ∀ p ∈ W.carrier, p ∉ Prod.map ψ φ '' {p | p.1.1 0 < 5} → p.1 ∈ (𝓡∂ 2).boundary S →
    connectedComponentIn ((𝓡∂ 2).boundary S) p.1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) → p.2 ∉ range φ

namespace Strip

variable {N j m : ℕ} (T : Strip N j m) (f : F) (k : Fin 3) (e r : ℝ)

/-- The place in the window of the port. -/
def place (y : ℝ) : ℝ :=
  portPlace k + (T.mid + T.scale * T.squeeze y)

/-- The half-disc of the strip. -/
def disc (c : EuclideanSpace ℝ (Fin 2) → S) : EuclideanHalfSpace 2 → S :=
  portDisc c r (T.place k)

/-- The heights at the strip, for the slope `e`. -/
def height (h : ℝ) : ℝ :=
  e * T.mid + T.scale * T.squeeze h

/-- The function `u` of the surface is the shear of the strip near the edge: it moves strands at the
slope `e` away from the wall to the height of the middle of the strip. -/
def IsShear (κ : F → EuclideanSpace ℝ (Fin 2) → S) (u : S → ℝ) : Prop :=
  (∀ p : EuclideanSpace ℝ (Fin 2), 0 < p 0 → p 0 < 5 * r → u (κ f p) =
    (smoothTransition (5 / 2 - p 0 / r) - 1) * (e * (p 1 - portPlace k - T.mid))) ∧
  ∀ s ∉ κ f '' {p | 0 < p 0}, u s = 0

end Strip

section Strands

variable {f : F} {k : Fin 3} {ε : Fin 3 → ℝ}

/-- A curve of the thickened half-plane is differentiable if its coordinates are. -/
theorem mdifferentiableWithinAt_halfPoint {x y h : ℝ → ℝ} {s : Set ℝ} (hx : ContDiffOn ℝ ∞ x s)
    (hy : ContDiffOn ℝ ∞ y s) (hh : ContDiffOn ℝ ∞ h s) (hx0 : ∀ t ∈ s, 0 ≤ x t) :
    ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun t => (halfPoint (x t) (y t), h t)) s t := by
  have h1 : ContDiffOn ℝ ∞ (fun t => ((!₂[x t, y t], h t) : ModelVec)) s := by
    refine ContDiffOn.prodMk (contDiffOn_euclidean.2 fun i => ?_) hh
    fin_cases i
    exacts [hx, hy]
  exact fun t ht => (contMDiffOn_modelPoint_comp h1 hx0 t ht).mdifferentiableWithinAt (by simp)

/-- The coordinates of a half-plane point. -/
theorem coe_halfPoint {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : (halfPoint x y).1 = !₂[x, y] :=
  congrArg Prod.fst (coe_modelPoint (x := (!₂[x, y], 0)) hx)

/-- The coordinates of a thickened face near a boundary edge are smooth. -/
theorem contMDiffAt_halfThickChart (hk : IsFaceCharts o lam κ)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {p : EuclideanHalfSpace 2 × ℝ}
    (hp : |p.1.1 1 - portPlace k| < 1 / 2) :
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (halfThickChart (κ f) ε) p := by
  refine ((hk.contMDiffAt_half hb hp).1.comp p contMDiffAt_fst).prodMk ?_
  have h1 : ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : EuclideanHalfSpace 2 × ℝ => heightTilt ε (p.1.1 1)) p := by
    have h2 : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => heightTilt ε (x.1 1) :=
      ((contDiff_heightTilt ε).comp (contDiff_euclidean.1 contDiff_id 1)).contMDiff.comp
        (HalfPlanes.contMDiff_incl 2)
    exact h2.contMDiffAt.comp p contMDiffAt_fst
  exact contMDiffAt_snd.add h1

/-- A straight strand at a port as a curve of the sheared surface. -/
theorem image_strand (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k))
    {u : S → ℝ} (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) {a δ : ℝ} (ha : |a - portPlace k| < 3 / 8) :
    tangentPairMap (J := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (heightShear hu) ''
      (tangentPairMap (halfThickChart (κ f) ε) ''
        (framedPoints (halfCurve (fun t => t) (fun _ => a) fun _ => 0) (Ici 0) ∩
          pairsOver {p | p.1.1 ∈ portWindow k δ})) =
      framedPoints (upCurve (𝓡∂ 2) fun t =>
        heightShear hu (halfThickChart (κ f) ε (halfPoint t a, 0))) (Ico 0 δ) := by
  have hd := mdifferentiableWithinAt_halfPoint (s := Ici (0 : ℝ)) (x := fun t => t)
    (y := fun _ => a) (h := fun _ => 0) contDiffOn_id contDiffOn_const contDiffOn_const
    fun t ht => ht
  have hI : UniqueDiffOn ℝ (Ico 0 δ) := uniqueDiffOn_Ico 0 δ
  have hc : ∀ t ∈ Ico 0 δ, (halfPoint t a).1 = !₂[t, a] := fun t ht => coe_halfPoint ht.1 a
  have hΦ : ∀ t ∈ Ico 0 δ, MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (halfThickChart (κ f) ε) (halfPoint t a, 0) := fun t ht =>
    (contMDiffAt_halfThickChart hk hb (by rw [hc t ht]; exact ha.trans (by norm_num)))
      |>.mdifferentiableAt (by simp)
  have hd' : ∀ t ∈ Ico 0 δ, MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun t => (halfPoint t a, (0 : ℝ))) (Ico 0 δ) t := fun t ht =>
    (hd t ht.1).mono Ico_subset_Ici_self
  have h1 : framedPoints (halfCurve (fun t => t) (fun _ => a) fun _ => 0) (Ici 0) ∩
      pairsOver {p | p.1.1 ∈ portWindow k δ} =
      framedPoints (upCurve (𝓡∂ 2) fun t => (halfPoint t a, 0)) (Ico 0 δ) := by
    refine framedPoints_inter_pairsOver hI (fun t ht => hd t ht.1) fun t => ?_
    constructor
    · intro ht
      refine ⟨ht.1, ?_⟩
      show (halfPoint t a).1 ∈ portWindow k δ
      rw [hc t ht]
      exact ⟨by simpa [abs_of_nonneg ht.1] using ht.2, ha⟩
    · rintro ⟨ht, h⟩
      have h2 : (halfPoint t a).1 ∈ portWindow k δ := h
      rw [coe_halfPoint ht] at h2
      exact ⟨ht, (le_abs_self t).trans_lt h2.1⟩
  rw [h1, image_framedPoints_upCurve hI hd' hΦ fun t ht =>
    ⟨κ f (halfPoint t a).1, fun h => h + heightTilt ε ((halfPoint t a).1 1), 1, one_pos,
      (hasDerivAt_id _).add_const _, fun h => rfl⟩]
  exact image_framedPoints_upCurve hI
    (fun t ht => (hΦ t ht).comp_mdifferentiableWithinAt t (hd' t ht))
    (fun t ht => (heightShear hu).mdifferentiable (by simp) _) fun t ht =>
      ⟨_, fun h => h + u (κ f (halfPoint t a).1), 1, one_pos, (hasDerivAt_id _).add_const _,
        fun h => rfl⟩

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A standard strand at a wall as a curve of the surface. -/
theorem image_wallStrand {ψ : EuclideanHalfSpace 2 → S} (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ)
    {φ : ℝ → ℝ} (hφ : IsHeightChange φ) (y h : ℝ) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) ''
      (wallStrand y y h ∩ pairsOver {p | p.1.1 0 < 5}) =
      framedPoints (upCurve (𝓡∂ 2) fun t =>
        (ψ (halfPoint t y), φ (h * smoothTransition (5 / 2 - t)))) (Ico 0 5) := by
  have hI : UniqueDiffOn ℝ (Ico (0 : ℝ) 5) := uniqueDiffOn_Ico 0 5
  have hd := mdifferentiableWithinAt_halfPoint (s := Ici (0 : ℝ)) (x := fun t => t)
    (y := fun t => y + (y - y) * smoothTransition (t - 1))
    (h := fun t => h * smoothTransition (5 / 2 - t)) contDiffOn_id
    (by simpa using contDiffOn_const) (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).contDiffOn fun t ht => ht
  have h1 : wallStrand y y h ∩ pairsOver {p | p.1.1 0 < 5} = framedPoints (upCurve (𝓡∂ 2)
      fun t => (halfPoint t (y + (y - y) * smoothTransition (t - 1)),
        h * smoothTransition (5 / 2 - t))) (Ico 0 5) := by
    refine framedPoints_inter_pairsOver hI (fun t ht => hd t ht.1) fun t => ?_
    constructor
    · intro ht
      refine ⟨ht.1, ?_⟩
      show (halfPoint t _).1 0 < 5
      rw [coe_halfPoint ht.1]
      exact ht.2
    · rintro ⟨ht, h⟩
      have h2 : (halfPoint t _).1 0 < 5 := h
      rw [coe_halfPoint ht] at h2
      exact ⟨ht, h2⟩
  have hP : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (Prod.map ψ φ) :=
    hψ.prodMap hφ.1.contMDiff
  rw [h1, image_framedPoints_upCurve hI (fun t ht => (hd t ht.1).mono Ico_subset_Ici_self)
    (fun t _ => hP.mdifferentiableAt (by simp)) fun t _ => ⟨_, φ, _, hφ.2 _,
      (hφ.1.differentiable (by simp) _).hasDerivAt, fun _ => rfl⟩]
  simp only [sub_self, zero_mul, add_zero, Function.comp_def, Prod.map_apply]

end Strands

/-- The points of a picture of a curve. -/
theorem exists_of_mem_oriented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {b : Bool} {G : ℝ → TangentBundle J M} {s : Set ℝ} {x : TangentPair J M}
    (hx : x ∈ oriented b (framedPoints G s)) : ∃ t ∈ s, x.1 = (G t).proj ∧ ∃ a : ℝ, 0 < a ∧
      @Eq E x.2.1 ((bif b then a else -a) • (show E from curveVelocity G s t)) := by
  cases b
  · obtain ⟨t, ht, a, b, c, ha, hb, h⟩ := hx
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    refine ⟨t, ht, h1, a, ha, ?_⟩
    have h3 : @Eq E (-x.2.1) (a • (show E from curveVelocity G s t)) := by
      obtain ⟨q, v, z⟩ := x
      obtain rfl : q = (G t).proj := h1
      exact congrArg Prod.fst (eq_of_heq h2)
    rw [cond_false, neg_smul, ← h3]
    exact (neg_neg (show E from x.2.1)).symm
  · obtain ⟨t, ht, a, b, c, ha, hb, rfl⟩ := hx
    exact ⟨t, ht, rfl, a, ha, rfl⟩

/-- The points of a straight strand at a wall. -/
theorem exists_of_mem_wallStrand {b : Bool} {y h : ℝ}
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)}
    (hx : x ∈ oriented b (wallStrand y y h)) : ∃ t : ℝ, 0 ≤ t ∧
      x.1 = (halfPoint t y, h * smoothTransition (5 / 2 - t)) ∧ ∃ a : ℝ, 0 < a ∧
        @Eq ModelVec x.2.1
          (a • (bif b then (1 : ℝ) else -1) • deriv (wallStrandPoint y y h) t) := by
  rw [oriented_wallStrand] at hx
  obtain ⟨t, ht, a, b', c, ha, -, rfl⟩ := mem_iUnion₂.1 hx
  refine ⟨t, ht, ?_, a, ha, rfl⟩
  simp only [wallStrandPoint, sub_self, zero_mul, add_zero]
  rfl

namespace Strip

variable {N j m : ℕ} (T : Strip N j m) {f : F} {k : Fin 3} {e r : ℝ} {u : S → ℝ}

/-- The heights at a strip are a change of heights. -/
theorem isHeightChange_height (e : ℝ) : IsHeightChange (T.height e) := by
  refine ⟨contDiff_const.add (contDiff_const.mul T.contDiff_squeeze), fun h => ?_⟩
  have h1 := (((T.contDiff_squeeze.differentiable (by simp) h).hasDerivAt.const_mul
    T.scale).const_add (e * T.mid)).deriv
  exact lt_of_lt_of_eq (mul_pos T.scale_pos (T.deriv_squeeze_pos h)) h1.symm

/-- The places at a strip are in the window of the port. -/
theorem abs_place_sub_lt (k : Fin 3) (y : ℝ) : |T.place k y - portPlace k| < 3 / 8 := by
  rw [place, add_sub_cancel_left]
  exact T.abs_lt y

/-- The line is squeezed to places smoothly and with positive speed. -/
theorem contDiff_place (k : Fin 3) : ContDiff ℝ ∞ (T.place k) ∧ ∀ y, 0 < deriv (T.place k) y := by
  refine ⟨contDiff_const.add (contDiff_const.add (contDiff_const.mul T.contDiff_squeeze)),
    fun y => ?_⟩
  have h1 := ((((T.contDiff_squeeze.differentiable (by simp) y).hasDerivAt.const_mul
    T.scale).const_add T.mid).const_add (portPlace k)).deriv
  exact lt_of_lt_of_eq (mul_pos T.scale_pos (T.deriv_squeeze_pos y)) h1.symm

/-- **The shear of a strip exists.** -/
theorem exists_isShear (hk : IsFaceCharts o lam κ) (f : F) (k : Fin 3) (e : ℝ) (hr : 0 < r) :
    ∃ u : S → ℝ, ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u ∧ T.IsShear f k e r κ u := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 2) => p i := fun i =>
    contDiff_euclidean.1 contDiff_id i
  refine (hk.exists_contMDiff_eq f (v := fun p => (smoothTransition (5 / 2 - p 0 / r) - 1) *
    (e * (p 1 - portPlace k - T.mid))) (d := r) ?_ hr fun p hpr => ?_).imp
      fun u hu => ⟨hu.1, fun p hp _ => hu.2.1 p hp, hu.2.2⟩
  · exact ((smoothTransition.contDiff.comp (contDiff_const.sub ((hp 0).div_const r))).sub
      contDiff_const).mul (contDiff_const.mul (((hp 1).sub contDiff_const).sub contDiff_const))
  · have h1 : p 0 / r < 1 := (div_lt_one hr).2 hpr
    rw [smoothTransition.one_of_one_le (by linarith), sub_self, zero_mul]

variable (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k)) (hr : 0 < r)
include hk hb hr

/-- The half-disc of a strip. -/
theorem isOrientedHalfDisc_disc : IsOrientedHalfDisc o (T.disc k r (κ f)) ∧
    Function.Injective (T.disc k r (κ f)) := by
  have h1 : ∀ y, |T.place k y - portPlace k| < 1 / 2 := fun y =>
    (T.abs_place_sub_lt k y).trans (by norm_num)
  obtain ⟨h2, h3⟩ := T.contDiff_place k
  exact ⟨hk.isOrientedHalfDisc_portDisc hb hr h2 h3 h1,
    hk.injective_portDisc hb hr (strictMono_of_deriv_pos h3).injective h1⟩

/-- **The sheared strands of a strip** are standard strands in its coordinates. -/
theorem heightShear_strand (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hT : T.IsShear f k e r κ u)
    (he : |e| = 1) {ε : Fin 3 → ℝ} (hε : ε k = e) {i : Fin m} {l : Fin N} (hl : (l : ℕ) = j + i)
    {t : ℝ} (ht : 0 ≤ t) (ht5 : t < 5) :
    heightShear hu (halfThickChart (κ f) ε (halfPoint (r * t) (strandPlace k N l), 0)) =
      (T.disc k r (κ f) (halfPoint t (strandPos m i)),
        T.height e (e * strandPos m i * smoothTransition (5 / 2 - t))) := by
  have hi := (abs_strandPos_lt_one i).le
  have hl1 : |strandPos N l / 4| ≤ 1 / 4 := by
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
    exact div_le_div_of_nonneg_right (abs_strandPos_lt_one l).le (by norm_num)
  have hp := T.strand i l hl
  have hs : T.squeeze (strandPos m i) = strandPos m i := T.squeeze_eq _ (abs_le.1 hi)
  have hq : (halfPoint (r * t) (strandPlace k N l)).1 = !₂[r * t, strandPlace k N l] :=
    coe_halfPoint (mul_nonneg hr.le ht) _
  have hh : T.squeeze (e * strandPos m i * smoothTransition (5 / 2 - t)) =
      e * strandPos m i * smoothTransition (5 / 2 - t) := by
    refine T.squeeze_eq _ (abs_le.1 ?_)
    rw [abs_mul, abs_mul, he, one_mul, abs_of_nonneg (smoothTransition.nonneg _)]
    exact mul_le_one₀ hi (smoothTransition.nonneg _) (smoothTransition.le_one _)
  have hut : u (κ f !₂[r * t, strandPlace k N l]) =
      (smoothTransition (5 / 2 - t) - 1) * (e * (T.scale * strandPos m i)) := by
    rcases eq_or_lt_of_le ht with h0 | h0
    · have h1 : κ f !₂[r * t, strandPlace k N l] ∈ (𝓡∂ 2).boundary S := by
        refine (hk.mem_boundary_iff hb (by simp [← h0]) ?_).2 (by simp [← h0])
        simp only [strandPlace, Matrix.cons_val_one, Matrix.cons_val_fin_one,
          add_sub_cancel_left]
        exact hl1.trans_lt (by norm_num)
      rw [hT.2 _ fun ⟨q, hq, he⟩ => hk.notMem_boundary hq (he ▸ h1), ← h0,
        smoothTransition.one_of_one_le (by norm_num), sub_self, zero_mul]
    · rw [hT.1 _ (mul_pos hr h0) ((mul_comm r t).trans_lt (mul_lt_mul_of_pos_right ht5 hr))]
      simp only [strandPlace, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      rw [mul_div_cancel_left₀ _ hr.ne', hp]
      ring
  refine Prod.ext ?_ ?_
  · show κ f (halfPoint (r * t) (strandPlace k N l)).1 = _
    rw [hq, disc, portDisc, coe_halfPoint ht, place]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hs, ← hp, strandPlace]
  · show 0 + heightTilt ε ((halfPoint (r * t) (strandPlace k N l)).1 1) +
      u (κ f (halfPoint (r * t) (strandPlace k N l)).1) = _
    rw [hq, hut, height, hh]
    simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [strandPlace, heightTilt_port_of_le ε k hl1, hε, hp]
    ring

end Strip

section Picture

variable {N j m : ℕ} {T : Strip N j m} {f : F} {k : Fin 3} {e r : ℝ} {u : S → ℝ}
  {ε : F → Fin 3 → ℝ} {w : F → Fin 3 → List Bool} {W W' : FramedWeb (𝓡∂ 2) S n}

/-- The sheared strand at the place of the `l`-th of `N` strands through a port. -/
def shearedStrand (κ : F → EuclideanSpace ℝ (Fin 2) → S) (f : F) (k : Fin 3) (ε : Fin 3 → ℝ) {N : ℕ}
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (l : Fin N) :
    ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  upCurve (𝓡∂ 2) fun t =>
    heightShear hu (halfThickChart (κ f) ε (halfPoint t (strandPlace k N l), 0))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The places of the strands through a port are in its window. -/
theorem abs_strandPlace_sub_lt (k : Fin 3) {N : ℕ} (l : Fin N) :
    |strandPlace k N l - portPlace k| < 3 / 8 := by
  rw [strandPlace, add_sub_cancel_left, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
  linarith [abs_strandPos_lt_one l]

/-- The coordinates of a thickened face are injective at the port of a boundary edge. -/
theorem eq_of_halfThickChart_eq (hk : IsFaceCharts o lam κ)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {ε : Fin 3 → ℝ} {p q : EuclideanHalfSpace 2 × ℝ}
    (hp : |p.1.1 1 - portPlace k| < 1 / 2) (hq : |q.1.1 1 - portPlace k| < 1 / 2)
    (h : halfThickChart (κ f) ε p = halfThickChart (κ f) ε q) : p = q := by
  have h1 := hk.eq_of_apply_eq_port hb p.1.2 q.1.2 hp hq (congrArg Prod.fst h)
  have h2 : p.2 + heightTilt ε (p.1.1 1) = q.2 + heightTilt ε (q.1.1 1) := congrArg Prod.snd h
  rw [h1] at h2
  exact Prod.ext (Subtype.ext h1) (add_right_cancel h2)

/-- A web in standard position at the boundary edges is so nearer to these edges. -/
theorem HasBoundaryPorts.mono {δ δ' : ℝ} (hW : HasBoundaryPorts lam κ ε w δ W)
    (hk : IsFaceCharts o lam κ) (h : δ' ≤ δ) : HasBoundaryPorts lam κ ε w δ' W := by
  refine ⟨fun f k hb => ?_, hW.ends⟩
  have hsub : ∀ p, p ∈ portWindow k δ' → p ∈ portWindow k δ := fun p hp => ⟨hp.1.trans_le h, hp.2⟩
  have hlt : ∀ {δ p}, p ∈ portWindow k δ → |p 1 - portPlace k| < 1 / 2 := fun hp =>
    hp.2.trans (by norm_num)
  ext x
  constructor
  · rintro ⟨hx, p, hp, hpx⟩
    obtain ⟨z, ⟨hz, hzw⟩, rfl⟩ := (hW.picture f k hb).subset ⟨hx, p, hsub _ hp, hpx⟩
    obtain rfl := eq_of_halfThickChart_eq hk hb (hlt hp) (hlt hzw) hpx
    exact ⟨z, ⟨hz, hp⟩, rfl⟩
  · rintro ⟨z, ⟨hz, hzw⟩, rfl⟩
    exact ⟨((hW.picture f k hb).superset ⟨z, ⟨hz, hsub _ hzw⟩, rfl⟩).1, z.1, hzw, rfl⟩

/-- **The sheared web at a port** consists of the sheared strands. -/
theorem HasBoundaryPorts.exists_mem_shearedStrand {δ : ℝ} (hW : HasBoundaryPorts lam κ ε w δ W)
    (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k))
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hf : W'.frames = tangentPairMap (heightShear hu) '' W.frames)
    {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} (hx : x ∈ W'.frames)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : κ f q = x.1.1) (hq0 : 0 ≤ q 0) (hqw : q ∈ portWindow k δ) :
    ∃ l : Fin (w f k).length, x ∈ oriented ((w f k).get l)
      (framedPoints (shearedStrand κ f k (ε f) hu l) (Ico 0 δ)) := by
  obtain ⟨z, hz, rfl⟩ := hf.subset hx
  have hzq : z.1 = halfThickChart (κ f) (ε f) (⟨q, hq0⟩, z.1.2 - heightTilt (ε f) (q 1)) :=
    Prod.ext hq.symm (by simp [halfThickChart])
  obtain ⟨z', ⟨hz', hzw⟩, rfl⟩ := (hW.picture f k hb).subset ⟨hz, _, hqw, hzq.symm⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 hz'
  refine ⟨l, ?_⟩
  rw [shearedStrand, ← image_strand hk hb hu (abs_strandPlace_sub_lt k l), ← image_oriented,
    ← image_oriented, ← oriented_inter_pairsOver]
  exact ⟨_, ⟨z', ⟨hl, hzw⟩, rfl⟩, rfl⟩

/-- The sheared strands are in the sheared web. -/
theorem HasBoundaryPorts.shearedStrand_subset {δ : ℝ} (hW : HasBoundaryPorts lam κ ε w δ W)
    (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k))
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hf : W'.frames = tangentPairMap (heightShear hu) '' W.frames)
    (l : Fin (w f k).length) : oriented ((w f k).get l)
      (framedPoints (shearedStrand κ f k (ε f) hu l) (Ico 0 δ)) ⊆ W'.frames := by
  rw [shearedStrand, ← image_strand hk hb hu (abs_strandPlace_sub_lt k l), ← image_oriented,
    ← image_oriented, ← oriented_inter_pairsOver, hf]
  refine image_mono ?_
  rintro _ ⟨z, ⟨hz, hzw⟩, rfl⟩
  exact ((hW.picture f k hb).superset ⟨z, ⟨mem_iUnion.2 ⟨l, hz⟩, hzw⟩, rfl⟩).1

/-- The sheared strands of a strip as standard strands in its coordinates. -/
theorem Strip.framedPoints_shearedStrand (T : Strip N j m) (hk : IsFaceCharts o lam κ)
    (hb : lam.IsBoundaryEdge (lam.side f k)) (hr : 0 < r) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hT : T.IsShear f k (ε f k) r κ u) (he : |ε f k| = 1) {i : Fin m} {l : Fin N}
    (hl : (l : ℕ) = j + i) :
    framedPoints (shearedStrand κ f k (ε f) hu l) (Ico 0 (5 * r)) =
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (Prod.map (T.disc k r (κ f)) (T.height (ε f k))) ''
        (wallStrand (strandPos m i) (strandPos m i) (ε f k * strandPos m i) ∩
          pairsOver {p | p.1.1 0 < 5}) := by
  have hψ := (T.isOrientedHalfDisc_disc hk hb hr).1.1
  have hφ := T.isHeightChange_height (ε f k)
  rw [image_wallStrand hψ hφ]
  have hd := mdifferentiableWithinAt_halfPoint (s := Ico (0 : ℝ) 5) (x := fun t => t)
    (y := fun _ => strandPos m i)
    (h := fun t => ε f k * strandPos m i * smoothTransition (5 / 2 - t)) contDiffOn_id
    contDiffOn_const (contDiff_const.mul (smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_id))).contDiffOn fun t ht => ht.1
  have hP : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (T.disc k r (κ f)) (T.height (ε f k))) := hψ.prodMap hφ.1.contMDiff
  have hI : UniqueDiffOn ℝ (Ico 0 (5 * r)) := uniqueDiffOn_Ico 0 _
  refine framedPoints_eq_of_reparam (φ := fun t => t / r) hI
    (fun t ht => (hP.mdifferentiableAt (by simp)).comp_mdifferentiableWithinAt t (hd t ht))
    (differentiableOn_id.div_const r) (fun t ht => ?_) ?_ (fun t ht => ?_)
    fun t ht => ⟨1, one_pos, (one_smul ℝ _).symm⟩
  · rw [derivWithin_div_const, derivWithin_id' _ _ (hI t ht)]
    positivity
  · ext t
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨div_nonneg ht.1 hr.le, (div_lt_iff₀ hr).2 ht.2⟩
    · intro ht
      exact ⟨r * t, ⟨mul_nonneg hr.le ht.1, by nlinarith [ht.2]⟩, mul_div_cancel_left₀ t hr.ne'⟩
  · have h1 := T.heightShear_strand hk hb hr hu hT he rfl hl (div_nonneg ht.1 hr.le)
      ((div_lt_iff₀ hr).2 ht.2)
    rw [mul_div_cancel₀ t hr.ne'] at h1
    exact h1.symm

/-- **The picture of neighbouring ends.**  The shear of a strip moves a web in standard position at
the boundary edges to one which shows a standard picture of the strands of the strip. -/
theorem HasBoundaryPorts.hasWallLegs (hW : HasBoundaryPorts lam κ ε w (5 * r) W)
    (hk : IsFaceCharts o lam κ) (hb : lam.IsBoundaryEdge (lam.side f k)) (hr : 0 < r) (hn : 2 ≤ n)
    (T : Strip (w f k).length j m) (hjm : j + m ≤ (w f k).length) (he : |ε f k| = 1)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u) (hT : T.IsShear f k (ε f k) r κ u)
    (hf : W'.frames = tangentPairMap (heightShear hu) '' W.frames) :
    ∃ st : Fin m → Fin n, HasWallLegs o (T.disc k r (κ f)) (T.height (ε f k)) (strandPos m)
      (fun i => ε f k * strandPos m i) (fun i => (w f k).get ⟨j + i, by omega⟩) st W' := by
  obtain ⟨hdisc, hinj⟩ := T.isOrientedHalfDisc_disc hk hb hr
  have hφ := T.isHeightChange_height (ε f k)
  have hplace : ∀ x : EuclideanHalfSpace 2, (!₂[r * x.1 0, T.place k (x.1 1)] :
      EuclideanSpace ℝ (Fin 2)) ∈ portWindow k (5 * r) ↔ x.1 0 < 5 := fun x => by
    have h0 : (0 : ℝ) ≤ x.1 0 := x.2
    simp only [portWindow, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, T.abs_place_sub_lt, and_true]
    rw [abs_of_nonneg (mul_nonneg hr.le h0), mul_comm, mul_lt_mul_iff_left₀ hr]
  set ψ := T.disc k r (κ f) with hψ
  set φ := T.height (ε f k)
  set P := Prod.map ψ φ with hP
  set D : Set (EuclideanHalfSpace 2 × ℝ) := {p | p.1.1 0 < 5}
  have hPinj : Function.Injective P := hinj.prodMap (strictMono_of_deriv_pos hφ.2).injective
  set A : Fin m → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)) := fun i =>
    wallStrand (strandPos m i) (strandPos m i) (ε f k * strandPos m i) with hA
  set b : Fin m → Bool := fun i => (w f k).get ⟨j + i, by omega⟩ with hbdef
  have hL : ∀ i : Fin m, j + (i : ℕ) < (w f k).length := fun i => by omega
  have hstrand : ∀ i : Fin m, oriented (b i) (framedPoints
      (shearedStrand κ f k (ε f) hu ⟨j + i, hL i⟩) (Ico 0 (5 * r))) =
      tangentPairMap P '' (oriented (b i) (A i) ∩ pairsOver D) := fun i => by
    rw [T.framedPoints_shearedStrand hk hb hr hu hT he (i := i) (l := ⟨j + i, hL i⟩) rfl,
      oriented_inter_pairsOver, image_oriented]
  have hpoint : ∀ {l : Fin (w f k).length} {x : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)},
      x ∈ oriented ((w f k).get l) (framedPoints (shearedStrand κ f k (ε f) hu l)
        (Ico 0 (5 * r))) → ∃ t ∈ Ico 0 (5 * r), x.1.1 = κ f !₂[t, strandPlace k _ l] := by
    intro l x hx
    obtain ⟨t, ht, hxt, -⟩ := exists_of_mem_oriented hx
    refine ⟨t, ht, (congrArg Prod.fst hxt).trans ?_⟩
    show κ f (halfPoint t _).1 = _
    rw [coe_halfPoint ht.1]
  -- the framed points of the web in the region
  have hin : ∀ x ∈ W'.frames, x.1 ∈ P '' D →
      ∃ i, x ∈ tangentPairMap P '' (oriented (b i) (A i) ∩ pairsOver D) := by
    rintro x hx ⟨p, hp, hpx⟩
    have hq : κ f !₂[r * p.1.1 0, T.place k (p.1.1 1)] = x.1.1 := congrArg Prod.fst hpx
    have hq0 : 0 ≤ (!₂[r * p.1.1 0, T.place k (p.1.1 1)] : EuclideanSpace ℝ (Fin 2)) 0 :=
      mul_nonneg hr.le p.1.2
    have hqw := (hplace p.1).2 hp
    obtain ⟨l, hl⟩ := hW.exists_mem_shearedStrand hk hb hu hf hx hq hq0 hqw
    by_cases h : ∃ i : Fin m, (l : ℕ) = j + i
    · obtain ⟨i, hi⟩ := h
      obtain rfl : l = ⟨j + i, hL i⟩ := Fin.ext hi
      exact ⟨i, hstrand i ▸ hl⟩
    · exfalso
      push Not at h
      obtain ⟨t, ht, hxt⟩ := hpoint hl
      have h1 := hk.eq_of_apply_eq_port hb hq0 (q := !₂[t, strandPlace k _ l]) ht.1
        (hqw.2.trans (by norm_num)) ((abs_strandPlace_sub_lt k l).trans (by norm_num))
        (hq.trans hxt)
      have h2 : T.place k (p.1.1 1) = strandPlace k _ l :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
      exact (T.other l h (p.1.1 1)).1 (add_left_cancel h2.symm)
  have hout : ∀ i, tangentPairMap P '' (oriented (b i) (A i) ∩ pairsOver D) ⊆ W'.frames :=
    fun i => hstrand i ▸ hW.shearedStrand_subset hk hb hu hf _
  have hray := fun i x (hx : x ∈ oriented (b i) (A i)) => exists_of_mem_wallStrand hx
  have hD : ∀ {t : ℝ} (y h : ℝ), 0 ≤ t → ((halfPoint t y, h) ∈ D ↔ t < 5) := fun y h ht => by
    show (halfPoint _ y).1 0 < 5 ↔ _
    rw [coe_halfPoint ht]
    rfl
  have hend : ∀ i, P (halfPoint 0 (strandPos m i), ε f k * strandPos m i) ∈ W'.carrier := by
    intro i
    obtain ⟨x, hx⟩ := upPairs_nonempty
      (wallStrandPoint (strandPos m i) (strandPos m i) (ε f k * strandPos m i) 0)
      ((bif b i then (1 : ℝ) else -1) • deriv
        (wallStrandPoint (strandPos m i) (strandPos m i) (ε f k * strandPos m i)) 0)
    have h1 : x.1 = (halfPoint 0 (strandPos m i), ε f k * strandPos m i) := by
      rw [fst_of_mem_upPairs hx]
      simp only [wallStrandPoint, sub_self, zero_mul, add_zero, sub_zero,
        smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 / 2 by norm_num), mul_one]
      rfl
    refine ⟨_, hout i ⟨x, ⟨?_, ?_⟩, rfl⟩, congrArg P h1⟩
    · rw [hA, oriented_wallStrand]
      exact mem_iUnion₂.2 ⟨0, self_mem_Ici, hx⟩
    · show x.1 ∈ D
      rw [h1]
      exact (hD _ _ le_rfl).2 (by norm_num)
  have hcar : ∀ q ∈ W'.carrier, q ∈ P '' D → ∃ i t, 0 ≤ t ∧ t < 5 ∧ q =
      P (halfPoint t (strandPos m i), ε f k * strandPos m i * smoothTransition (5 / 2 - t)) := by
    rintro _ ⟨x, hx, rfl⟩ hxD
    obtain ⟨i, x', ⟨hx', hx'D⟩, rfl⟩ := hin x hx hxD
    obtain ⟨t, ht, hxt, -⟩ := hray i x' hx'
    exact ⟨i, t, ht, (hD _ _ ht).1 (hxt ▸ show x'.1 ∈ D from hx'D), congrArg P hxt⟩
  have hbdry : ∀ {t : ℝ} (y h : ℝ), 0 ≤ t →
      ((P (halfPoint t y, h)).1 ∈ (𝓡∂ 2).boundary S ↔ t = 0) :=
    fun y h ht => (hdisc.2.2.2 _).trans (by rw [coe_halfPoint ht]; rfl)
  choose st hst hstu using fun i =>
    W'.existsUnique_states (hend i) ((hbdry (strandPos m i) _ le_rfl).2 rfl)
  refine ⟨st, hdisc, hinj, hφ, ⟨?_, ?_, fun l => ?_⟩, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, hxD⟩
      obtain ⟨i, x', ⟨h1, h2⟩, rfl⟩ := hin x hx hxD
      exact ⟨x', ⟨mem_iUnion.2 ⟨i, h1⟩, h2⟩, rfl⟩
    · rintro ⟨x', ⟨h1, h2⟩, rfl⟩
      obtain ⟨i, h1⟩ := mem_iUnion.1 h1
      exact ⟨hout i ⟨x', ⟨h1, h2⟩, rfl⟩, x'.1, h2, rfl⟩
  · rw [empty_inter, image_empty]
    refine eq_empty_of_forall_notMem fun p hp => notMem_vertices W' hn (fun x hx y hy hxp hyp => ?_)
      hp.1
    obtain ⟨i, x', ⟨hx', -⟩, rfl⟩ := hin x hx (hxp ▸ hp.2)
    obtain ⟨i', y', ⟨hy', -⟩, rfl⟩ := hin y hy (hyp ▸ hp.2)
    have hxy : x'.1 = y'.1 := hPinj (hxp.trans hyp.symm)
    obtain ⟨t, ht, hxt, a, ha, hxa⟩ := hray i x' hx'
    obtain ⟨t', ht', hyt, a', ha', hya⟩ := hray i' y' hy'
    have h1 := congrArg (fun q : EuclideanHalfSpace 2 × ℝ => q.1.1) (hxt.symm.trans (hxy.trans hyt))
    simp only [coe_halfPoint ht, coe_halfPoint ht'] at h1
    obtain rfl : t = t' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
    obtain rfl : i = i' := strandPos_injective m
      (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1)
    refine ⟨a' / a, div_pos ha' ha, ?_⟩
    obtain ⟨q, v, z⟩ := x'
    obtain ⟨q', v', z'⟩ := y'
    obtain rfl : q = q' := hxy
    have h2 : @Eq ModelVec v' ((a' / a) • (show ModelVec from v)) := by
      rw [show (show ModelVec from v) = _ from hxa, smul_smul, div_mul_cancel₀ _ ha.ne']
      exact hya
    exact (congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P q) h2).trans
      ((mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P q).map_smul _ _)
  · ext q
    constructor
    · rintro ⟨hq, hqD⟩
      obtain ⟨hqW, hqb⟩ := W'.states_subset hq
      obtain ⟨i, t, ht, -, rfl⟩ := hcar q hqW hqD
      obtain rfl := (hbdry _ _ ht).1 hqb
      rw [sub_zero, smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 5 / 2 by norm_num),
        mul_one] at hq ⊢
      exact ⟨_, ⟨⟨i, (hstu i l hq).symm, rfl⟩, (hD _ _ le_rfl).2 (by norm_num)⟩, rfl⟩
    · rintro ⟨_, ⟨⟨i, rfl, rfl⟩, hqD⟩, rfl⟩
      exact ⟨hst i, _, hqD, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩ hxD hxb hcomp ⟨h, hh⟩
    obtain ⟨z, hz, rfl⟩ := hf.subset hx
    obtain ⟨f', k', hb', a, ha, hza⟩ := hW.ends z.1 ⟨z, hz, rfl⟩ hxb
    have ha' : |a| < 3 / 8 := abs_lt.2 ha
    have h1 : z.1.1 ∈ lam.edgeSet (lam.side f' k') := hza ▸ hk.mem_edgeSet rfl
      (by simpa using ha'.trans (by norm_num))
    have h2 : ψ 0 ∈ lam.edgeSet (lam.side f k) := hk.mem_edgeSet (mul_zero r)
      ((T.abs_place_sub_lt k _).trans (by norm_num))
    have h3 := IdealTriangulation.connectedComponentIn_boundary_eq hb' h1
    rw [show connectedComponentIn ((𝓡∂ 2).boundary S) z.1.1 = _ from hcomp,
      IdealTriangulation.connectedComponentIn_boundary_eq hb h2] at h3
    have h4 : lam.side f' k' = lam.side f k := by
      by_contra hne
      exact Set.disjoint_left.1 (lam.edgeSet_disjoint hne) (h3 ▸ h2) h2
    obtain ⟨rfl, rfl⟩ : f' = f ∧ k' = k := by
      have := hb.unique (y₁ := (f', k')) (y₂ := (f, k)) h4 rfl
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    obtain ⟨l, hl⟩ := hW.exists_mem_shearedStrand hk hb hu hf hx
      (q := !₂[0, portPlace k' + a]) hza.symm le_rfl ⟨by simpa using hr, by simpa using ha'⟩
    by_cases hi : ∃ i : Fin m, (l : ℕ) = j + i
    · obtain ⟨i, hi⟩ := hi
      obtain rfl : l = ⟨j + i, hL i⟩ := Fin.ext hi
      obtain ⟨x', ⟨-, hx'⟩, hxx⟩ := (hstrand i).subset hl
      exact hxD ⟨x'.1, hx', congrArg Sigma.fst hxx⟩
    · push Not at hi
      obtain ⟨t, ht, hxt, -⟩ := exists_of_mem_oriented hl
      have hc := coe_halfPoint ht.1 (strandPlace k' (w f' k').length l)
      have h5 : κ f' (halfPoint t (strandPlace k' (w f' k').length l)).1 ∈ (𝓡∂ 2).boundary S :=
        (congrArg Prod.fst hxt).subst (motive := (· ∈ (𝓡∂ 2).boundary S)) hxb
      have h6 : φ h =
          0 + heightTilt (ε f') ((halfPoint t (strandPlace k' (w f' k').length l)).1 1) +
            u (κ f' (halfPoint t (strandPlace k' (w f' k').length l)).1) :=
        hh.trans (congrArg Prod.snd hxt)
      have h7 : |strandPos (w f' k').length l / 4| ≤ 1 / 4 := by
        rw [abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)]
        exact div_le_div_of_nonneg_right (abs_strandPos_lt_one l).le (by norm_num)
      rw [hT.2 _ fun ⟨q, hq, he⟩ => hk.notMem_boundary hq (he ▸ h5), hc, zero_add, add_zero] at h6
      have h8 : ε f' k' * T.mid + T.scale * T.squeeze h =
          ε f' k' * (strandPos (w f' k').length l / 4) :=
        h6.trans (heightTilt_port_of_le (ε f') k' h7)
      rcases (abs_eq zero_le_one).1 he with h9 | h9 <;> rw [h9] at h8
      · exact (T.other l hi h).1 (by linarith)
      · exact (T.other l hi h).2 (by linarith)

end Picture

/-! ### The pictures of the relations at a wall -/

/-- A web which shows strands at a wall whose heights increase with their places shows them in the
standard half-ball, and their ends are consecutive. -/
theorem HasWallLegs.hasPicture {ψ : EuclideanHalfSpace 2 → S} {φ : ℝ → ℝ} {m : ℕ} {w : Fin m → Bool}
    {st : Fin m → Fin n} {W : FramedWeb (𝓡∂ 2) S n}
    (h : HasWallLegs o ψ φ (strandPos m) (strandPos m) w st W) :
    W.HasPicture (Prod.map ψ φ) standardHalfBall
      (⋃ i, oriented (w i) (wallStrand (strandPos m i) (strandPos m i) (strandPos m i))) ∅
      (wallStates st) ∧
    NoEndBetween (𝓡∂ 2) (W.carrier \ Prod.map ψ φ '' standardHalfBall) (ψ 0) {(ψ 0, φ (-1))}
      {(ψ 0, φ 1)} := by
  have hsub : standardHalfBall ⊆ {p : EuclideanHalfSpace 2 × ℝ | p.1.1 0 < 5} := fun p hp =>
    (le_abs_self _).trans_lt ((hp.1 0).trans_lt (by norm_num))
  have hinj : Function.Injective (Prod.map ψ φ) :=
    h.injective.prodMap (strictMono_of_deriv_pos h.height.2).injective
  refine ⟨h.picture.mono hinj.injOn hsub, ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, hxB⟩ hb hc _ rfl _ rfl hI
  by_cases hxD : x.1 ∈ Prod.map ψ φ '' {p | p.1.1 0 < 5}
  · obtain ⟨x', ⟨hx', -⟩, rfl⟩ := h.picture.1.subset ⟨hx, hxD⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
    obtain ⟨t, ht, hxt, -⟩ := exists_of_mem_wallStrand hi
    refine hxB ⟨x'.1, ?_, rfl⟩
    have h1 : x'.1.1.1 0 = 0 := (h.halfDisc.2.2.2 _).1 hb
    have hi1 := abs_strandPos_lt_one i
    have hc0 := coe_halfPoint ht (strandPos m i)
    rw [hxt] at h1 ⊢
    simp only [hc0] at h1
    obtain rfl : t = 0 := h1
    refine ⟨fun l => ?_, ?_⟩
    · simp only [hc0]
      fin_cases l
      · simp
      · exact hi1.le.trans (by norm_num)
    · rw [sub_zero, smoothTransition.one_of_one_le (by norm_num), mul_one]
      exact abs_le.1 (hi1.le.trans (by norm_num))
  · exact h.heights _ ⟨x, hx, rfl⟩ hxD hb hc (image_subset_range _ _
      (intermediate_value_Icc (by norm_num) h.height.1.continuous.continuousOn hI))

/-- The picture of two strands at a wall. -/
theorem twoAtWall_eq (b : Fin 2 → Bool) : twoAtWall (b 0) (b 1) =
    ⋃ i, oriented (b i) (wallStrand (strandPos 2 i) (strandPos 2 i) (strandPos 2 i)) := by
  have h0 : strandPos 2 0 = -1 / 2 := by norm_num [strandPos]
  have h1 : strandPos 2 1 = 1 / 2 := by norm_num [strandPos]
  ext x
  simp only [twoAtWall, mem_union, mem_iUnion, Fin.exists_fin_two, h0, h1]

end FurtherTheorems.SLnInjective
