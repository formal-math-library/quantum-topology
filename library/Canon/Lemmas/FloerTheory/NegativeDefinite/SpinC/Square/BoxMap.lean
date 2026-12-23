/-
A box in the bidisc: its sides, and the value of a cup product on it.
-/
import Canon.Lemmas.AlgebraicTopology.CupLocal
import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.HandleOrientation
import Canon.Lemmas.Manifold.LocalSignBox
import Canon.Lemmas.Manifold.Orientation.LocalSign

/-!
# The box of the handle

The box is the product of a parallelogram round the origin of the first disc and of a square
round the origin of the second one, pushed into the discs.  Read through a map of the bidisc into a
four-manifold it is a chain with its sides off the middle disc `0 × D²` or in the outer part of the
second disc.  The cup product of a cochain which vanishes off the middle disc with another one is,
on the box, the product of the value of the first one on a triangle round the origin of the first
disc and of the value of the second one on the two triangles of a square in the second disc.

## Main results

* `FloerTheory.NegativeDefinite.TraceSquare.exists_boxRegion`: the sides of the box.
* `FloerTheory.NegativeDefinite.TraceSquare.linearCombination_cochainCup_boxMap`: the value.
-/

open Set Metric Filter Topology Module AlgebraicTopology CategoryTheory Simplicial Opposite
open SingularSimplex (affine affineSimplex)
open Manifold.FlatTorus (cubeVertex cubeCentre)

noncomputable section

namespace FloerTheory.NegativeDefinite.TraceSquare

/-! ### The box -/

/-- A vector shortened to norm at most `s`, along its ray. -/
def clip (s : ℝ) (w : Plane) : Plane := (s / max s ‖w‖) • w

theorem continuous_clip {s : ℝ} (hs : 0 < s) : Continuous (clip s) :=
  (continuous_const.div (continuous_const.max continuous_norm) fun _ =>
    (lt_of_lt_of_le hs (le_max_left _ _)).ne').smul continuous_id

theorem clip_of_le {s : ℝ} (hs : 0 < s) {w : Plane} (h : ‖w‖ ≤ s) : clip s w = w := by
  rw [clip, max_eq_left h, div_self hs.ne', one_smul]

theorem norm_clip_of_ge {s : ℝ} (hs : 0 < s) {w : Plane} (h : s ≤ ‖w‖) : ‖clip s w‖ = s := by
  rw [clip, max_eq_right h, norm_smul, Real.norm_of_nonneg (div_nonneg hs.le (norm_nonneg _)),
    div_mul_cancel₀ _ (hs.trans_le h).ne']

theorem norm_clip_le {s : ℝ} (hs : 0 < s) (w : Plane) : ‖clip s w‖ ≤ s := by
  rcases le_total ‖w‖ s with h | h
  · rwa [clip_of_le hs h]
  · exact (norm_clip_of_ge hs h).le

theorem eq_of_clip_eq {s : ℝ} (hs : 0 < s) {w v : Plane} (h : clip s w = v) (hv : ‖v‖ < s) :
    w = v := by
  rcases le_total ‖w‖ s with hw | hw
  · rwa [clip_of_le hs hw] at h
  · exact absurd (h ▸ norm_clip_of_ge hs hw) hv.ne

theorem clip_eq_zero_iff {s : ℝ} (hs : 0 < s) {w : Plane} : clip s w = 0 ↔ w = 0 :=
  ⟨fun h => eq_of_clip_eq hs h (by simpa using hs), fun h => by simp [clip, h]⟩

/-- The affine map taking the triangle `(0, 0), (1, 0), (1, 1)` to the equilateral triangle
round the origin with first vertex `(1/4, 0)`. -/
def frontTriangle (w : Plane) : Plane :=
  !₂[(1 - 3 / 2 * w 0) / 4, (Real.sqrt 3 / 2 * w 0 - Real.sqrt 3 * w 1) / 4]

theorem continuous_frontTriangle : Continuous frontTriangle := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem frontTriangle_injective : Function.Injective frontTriangle := by
  intro w w' h
  have h0 := congrArg (fun u : Plane => u 0) h
  have h1 := congrArg (fun u : Plane => u 1) h
  simp [frontTriangle] at h0 h1
  have e0 : w 0 = w' 0 := by linarith
  have e1 : w 1 = w' 1 := by
    rw [e0] at h1
    have h3 : Real.sqrt 3 * w 1 = Real.sqrt 3 * w' 1 := by linarith
    exact mul_left_cancel₀ (by positivity) h3
  ext i
  fin_cases i
  · exact e0
  · exact e1

theorem frontTriangle_eq_zero_iff {w : Plane} :
    frontTriangle w = 0 ↔ w = !₂[2 / 3, 1 / 3] := by
  have hz : frontTriangle !₂[2 / 3, 1 / 3] = 0 := by
    ext i
    fin_cases i <;> simp [frontTriangle]; ring
  exact ⟨fun h => frontTriangle_injective (h.trans hz.symm), fun h => h ▸ hz⟩

/-- The affine map taking the unit square to the square round the origin. -/
def backSquare (w : Plane) : Plane := !₂[2 * w 0 - 1, 2 * w 1 - 1]

theorem continuous_backSquare : Continuous backSquare := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem backSquare_injective : Function.Injective backSquare := by
  intro w w' h
  ext i
  have h0 := congrArg (fun u : Plane => u i) h
  fin_cases i <;> simp [backSquare] at h0 ⊢ <;> linarith

theorem norm_backSquare_of_side {w : Plane}
    (h : w 0 = 0 ∨ w 0 = 1 ∨ w 1 = 0 ∨ w 1 = 1) : 1 ≤ ‖backSquare w‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.one_le_sqrt]
  simp only [backSquare, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  rcases h with h | h | h | h <;> rw [h] <;>
    nlinarith [sq_nonneg (2 * w 0 - 1), sq_nonneg (2 * w 1 - 1)]

variable {r : ℝ}

theorem mk_mem_fullHandle (hr : r ∈ Ioo (3 / 4 : ℝ) 1) (u v : Plane) :
    (clip (1 / 2) u, clip r v) ∈ fullHandle :=
  ⟨mem_closedBall_zero_iff.2 ((norm_clip_le (by norm_num) _).trans (by norm_num)),
    mem_closedBall_zero_iff.2 ((norm_clip_le (by linarith [hr.1]) _).trans hr.2.le)⟩

/-- The box of the handle. -/
def boxMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(EuclideanSpace ℝ (Fin 4), ↥fullHandle) :=
  ⟨fun q => ⟨(clip (1 / 2) (frontTriangle !₂[q 0, q 1]), clip r (backSquare !₂[q 2, q 3])),
    mk_mem_fullHandle hr _ _⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact (continuous_clip (by norm_num)).comp (continuous_frontTriangle.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop)))
    · exact (continuous_clip (by linarith [hr.1])).comp (continuous_backSquare.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop)))⟩

/-- The first factor of the box, at a corner of the second one. -/
def frontMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(Plane, ↥fullHandle) :=
  ⟨fun w => ⟨(clip (1 / 2) (frontTriangle w), clip r !₂[-1, -1]), mk_mem_fullHandle hr _ _⟩,
    Continuous.subtype_mk (((continuous_clip (by norm_num)).comp continuous_frontTriangle).prodMk
      continuous_const) _⟩

/-- The second factor of the box, at a corner of the first one. -/
def backMap (hr : r ∈ Ioo (3 / 4 : ℝ) 1) : C(Plane, ↥fullHandle) :=
  ⟨fun w => ⟨(clip (1 / 2) (frontTriangle !₂[1, 1]), clip r (backSquare w)),
    mk_mem_fullHandle hr _ _⟩,
    Continuous.subtype_mk (continuous_const.prodMk
      ((continuous_clip (by linarith [hr.1])).comp continuous_backSquare)) _⟩

/-! ### Its class at a point -/

/-- The linear part of the box near its centre. -/
def boxLinear : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := !₂[-(3 / 8) * q 0, Real.sqrt 3 / 8 * q 0 - Real.sqrt 3 / 4 * q 1, 2 * q 2, 2 * q 3]
  invFun u := !₂[-(8 / 3) * u 0, -(4 / 3) * u 0 - 4 / Real.sqrt 3 * u 1, u 2 / 2, u 3 / 2]
  map_add' a b := by ext k; fin_cases k <;> simp <;> ring
  map_smul' t a := by ext k; fin_cases k <;> simp <;> ring
  left_inv q := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    ext k; fin_cases k <;> simp <;> field_simp; ring
  right_inv u := by
    have : Real.sqrt 3 ≠ 0 := by positivity
    ext k; fin_cases k <;> simp <;> field_simp; ring

theorem orientation_map_boxLinear :
    ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map boxLinear).orientation =
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation := by
  refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
  rw [Basis.det_apply]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Basis.toMatrix_apply, Fin.succAbove,
    boxLinear]

theorem backSquare_cubeCentre : backSquare !₂[cubeCentre 4 2, cubeCentre 4 3] =
    !₂[-(1 / 5 : ℝ), -(3 / 5)] := by
  ext i
  fin_cases i <;> simp [backSquare, Manifold.FlatTorus.cubeCentre_apply] <;> norm_num

theorem frontTriangle_cubeCentre : frontTriangle !₂[cubeCentre 4 0, cubeCentre 4 1] =
    !₂[-(1 / 20 : ℝ), -(Real.sqrt 3 / 20)] := by
  ext i
  fin_cases i <;> simp [frontTriangle, Manifold.FlatTorus.cubeCentre_apply] <;> ring

theorem norm_centre_lt (hr : r ∈ Ioo (3 / 4 : ℝ) 1) :
    ‖frontTriangle !₂[cubeCentre 4 0, cubeCentre 4 1]‖ < 1 / 2 ∧
      ‖backSquare !₂[cubeCentre 4 2, cubeCentre 4 3]‖ < r := by
  rw [frontTriangle_cubeCentre, backSquare_cubeCentre]
  refine ⟨?_, lt_trans ?_ hr.1⟩ <;>
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' (by norm_num)] <;>
    simp <;> norm_num [div_pow]

/-- **The box represents the orientation** at the image of its centre, up to the sign of the map
through which it is read. -/
theorem isLocalCycleAt_boxChain_boxMap {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} {M : Type} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M}
    (hr : r ∈ Ioo (3 / 4 : ℝ) 1) {e : C(↥fullHandle, M)} (he : Function.Injective e)
    {G : EuclideanSpace ℝ (Fin 4) → M} (hG : ∀ q : ↥fullHandle, G (planes.symm q) = e q) {s : ℤ}
    (hs : ∀ x, planes x ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1 → o.HasLocalSign G x s) :
    Manifold.IsLocalCycleAt o (s • boxChain (e.comp (boxMap hr)))
      (e (boxMap hr (cubeCentre 4))) := by
  obtain ⟨hn₁, hn₂⟩ := norm_centre_lt hr
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  set p := cubeCentre 4
  set c₀ : EuclideanSpace ℝ (Fin 4) := !₂[1 / 4, 0, -1, -1]
  have hT : ∀ q, planes (boxLinear q + c₀) =
      (frontTriangle !₂[q 0, q 1], backSquare !₂[q 2, q 3]) := fun q => by
    rw [planes_apply]
    refine Prod.ext ?_ ?_ <;> ext k <;> fin_cases k <;>
      simp [c₀, boxLinear, frontTriangle, backSquare] <;> ring
  have hc₁ : Continuous fun q : EuclideanSpace ℝ (Fin 4) => frontTriangle !₂[q 0, q 1] :=
    continuous_frontTriangle.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))
  have hc₂ : Continuous fun q : EuclideanSpace ℝ (Fin 4) => backSquare !₂[q 2, q 3] :=
    continuous_backSquare.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      fin_cases i <;> simp <;> fun_prop))
  let D : Set (EuclideanSpace ℝ (Fin 4)) :=
    {q | ‖frontTriangle !₂[q 0, q 1]‖ < 1 / 2 ∧ ‖backSquare !₂[q 2, q 3]‖ < r}
  have hD : IsOpen D := (isOpen_lt hc₁.norm continuous_const).inter
    (isOpen_lt hc₂.norm continuous_const)
  have hinj : ∀ q, ∀ q' ∈ D, e (boxMap hr q) = e (boxMap hr q') → q = q' := fun q q' hq' e' => by
    have e₀ := congrArg Subtype.val (he e')
    have e₁ := frontTriangle_injective (eq_of_clip_eq h2
      ((congrArg Prod.fst e₀).trans (clip_of_le h2 hq'.1.le)) hq'.1)
    have e₂ := backSquare_injective (eq_of_clip_eq hr0
      ((congrArg Prod.snd e₀).trans (clip_of_le hr0 hq'.2.le)) hq'.2)
    ext i
    fin_cases i
    · simpa using congrArg (fun w : Plane => w 0) e₁
    · simpa using congrArg (fun w : Plane => w 1) e₁
    · simpa using congrArg (fun w : Plane => w 0) e₂
    · simpa using congrArg (fun w : Plane => w 1) e₂
  have hdet : 0 < LinearMap.det boxLinear.toLinearMap :=
    (_root_.Orientation.map_eq_iff_det_pos
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation boxLinear (by simp)).1
        (by rw [← Basis.orientation_map, orientation_map_boxLinear])
  refine Manifold.Orientation.HasLocalSign.isLocalCycleAt_boxChain (f := e.comp (boxMap hr)) hD
    ⟨hn₁, hn₂⟩ (fun q _ q' hq' => hinj q q' hq') (fun q => hinj q p ⟨hn₁, hn₂⟩) ?_
  have h1 := Manifold.Orientation.HasLocalSign.comp_linear_add (y := p)
    boxLinear.toContinuousLinearEquiv c₀ (Or.inl ⟨rfl, hdet⟩) (hs (boxLinear p + c₀) (by
      rw [hT]
      exact ⟨mem_ball_zero_iff.2 (hn₁.trans (by norm_num)),
        mem_ball_zero_iff.2 (hn₂.trans hr.2)⟩))
  rw [one_mul] at h1
  refine h1.congr ?_
  filter_upwards [hD.mem_nhds ⟨hn₁, hn₂⟩] with q hq
  show G (boxLinear q + c₀) = e (boxMap hr q)
  rw [← hG, show planes.symm (boxMap hr q) = boxLinear q + c₀ from planes.symm_apply_eq.2 (by
    rw [hT]
    exact Prod.ext (clip_of_le h2 hq.1.le) (clip_of_le hr0 hq.2.le))]

/-! ### The sides -/

/-- The first factor of the box round the origin. -/
private def frontRegion : Set Plane :=
  frontTriangle '' {w | w 0 ∈ Ioo (0 : ℝ) 1 ∧ w 1 ∈ Ioo (0 : ℝ) 1}

private theorem norm_lt_of_mem_frontRegion {u : Plane} (hu : u ∈ frontRegion) : ‖u‖ < 1 / 2 := by
  obtain ⟨w, ⟨⟨a₀, a₁⟩, b₀, b₁⟩, rfl⟩ := hu
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_lt' (by norm_num)]
  simp only [frontTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have e : ((Real.sqrt 3 / 2 * w 0 - Real.sqrt 3 * w 1) / 4) ^ 2 =
      3 * (w 0 / 2 - w 1) ^ 2 / 16 := by
    linear_combination ((w 0 / 2 - w 1) ^ 2 / 16) * h3
  rw [e]
  nlinarith [mul_pos a₀ (sub_pos.2 a₁), mul_pos b₀ (sub_pos.2 b₁), mul_pos a₀ b₀,
    mul_pos (sub_pos.2 a₁) (sub_pos.2 b₁)]

private theorem isOpen_frontRegion : IsOpen frontRegion := by
  let inv : Plane → Plane := fun u =>
    !₂[2 / 3 * (1 - 4 * u 0), 1 / 3 * (1 - 4 * u 0) - 4 / Real.sqrt 3 * u 1]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  have hleft : ∀ w, inv (frontTriangle w) = w := fun w => by
    ext i; fin_cases i <;> simp [inv, frontTriangle] <;> field_simp <;> ring
  have hright : ∀ u, frontTriangle (inv u) = u := fun u => by
    ext i; fin_cases i <;> simp [inv, frontTriangle] <;> field_simp <;> ring
  have e : frontRegion = inv ⁻¹' {w | w 0 ∈ Ioo (0 : ℝ) 1 ∧ w 1 ∈ Ioo (0 : ℝ) 1} :=
    Set.ext fun u => ⟨fun ⟨w, hw', hwu⟩ => by rw [mem_preimage, ← hwu, hleft]; exact hw',
      fun hu => ⟨inv u, hu, hright u⟩⟩
  have hinv : Continuous inv := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i <;> simp <;> fun_prop)
  rw [e]
  exact ((isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).inter
    (isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous)).preimage hinv

private theorem isPreconnected_frontRegion : IsPreconnected frontRegion := by
  have hc : Convex ℝ ({w | w 0 ∈ Ioo (0 : ℝ) 1 ∧ w 1 ∈ Ioo (0 : ℝ) 1} : Set Plane) :=
    ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toLinearMap).inter
      ((convex_Ioo (0 : ℝ) 1).linear_preimage (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toLinearMap)
  exact hc.isPreconnected.image _ continuous_frontTriangle.continuousOn

variable {Y : Type} [TopologicalSpace Y]

/-- **The sides of the box.**  Let `e` embed the bidisc, the open one as an open set, and let `Z`
contain the points off the middle disc and `O` those far out in the second disc.  The inner part of
the box is open and connected, contains the rest of the middle disc, and misses the sides of the
box, which lie in `Z` and in `O`. -/
theorem exists_boxRegion (hr : r ∈ Ioo (3 / 4 : ℝ) 1) {e : C(↥fullHandle, Y)}
    (he : Function.Injective e) (hopen : ∀ U : Set (Plane × Plane), IsOpen U →
      U ⊆ ball 0 1 ×ˢ ball 0 1 → IsOpen (e '' (Subtype.val ⁻¹' U)))
    {Z O : Set Y} (hZ : ∀ q : ↥fullHandle, (q : Plane × Plane).1 ≠ 0 → e q ∈ Z)
    (hO : ∀ q : ↥fullHandle, r ≤ ‖(q : Plane × Plane).2‖ → e q ∈ O) :
    ∃ Ω : Set Y, IsOpen Ω ∧ IsPreconnected Ω ∧
      Ω ⊆ e '' (Subtype.val ⁻¹' (ball 0 1 ×ˢ ball 0 1)) ∧ e (boxMap hr (cubeCentre 4)) ∈ Ω ∧
      (∀ q : ↥fullHandle, (q : Plane × Plane).1 = 0 → ‖(q : Plane × Plane).2‖ < r → e q ∈ Ω) ∧
      singularChainBoundary Y 4 (boxChain (e.comp (boxMap hr))) ∈
        singularChainsIn Y (Z ∩ Ωᶜ) 3 ⊔ singularChainsIn Y (O ∩ Ωᶜ) 3 := by
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  have hr0 : (0 : ℝ) < r := by linarith [hr.1]
  let U : Set (Plane × Plane) := frontRegion ×ˢ ball 0 r
  have hUsub : U ⊆ ball 0 1 ×ˢ ball 0 1 := fun q hq =>
    ⟨mem_ball_zero_iff.2 ((norm_lt_of_mem_frontRegion hq.1).trans (by norm_num)),
      ball_subset_ball hr.2.le hq.2⟩
  have hUfull : U ⊆ fullHandle :=
    hUsub.trans (prod_mono ball_subset_closedBall ball_subset_closedBall)
  obtain ⟨hn₁, hn₂⟩ := norm_centre_lt hr
  have hout : ∀ q, e (boxMap hr q) ∈ e '' (Subtype.val ⁻¹' U) →
      ∃ w : Plane, (w 0 ∈ Ioo (0 : ℝ) 1 ∧ w 1 ∈ Ioo (0 : ℝ) 1) ∧
        frontTriangle w = clip (1 / 2) (frontTriangle !₂[q 0, q 1]) ∧
        ‖clip r (backSquare !₂[q 2, q 3])‖ < r := by
    rintro q ⟨p, hp, hpq⟩
    obtain rfl := he hpq
    obtain ⟨w, hw', e'⟩ := hp.1
    exact ⟨w, hw', e', mem_ball_zero_iff.1 hp.2⟩
  refine ⟨e '' (Subtype.val ⁻¹' U), hopen U (isOpen_frontRegion.prod isOpen_ball) hUsub, ?_,
    image_mono (preimage_mono hUsub), ?_, fun q h0 hq => ⟨q, ⟨⟨!₂[2 / 3, 1 / 3], ?_, ?_⟩,
      mem_ball_zero_iff.2 hq⟩, rfl⟩, singularChainBoundary_boxChain_mem _ (fun q hq => ?_)
        fun q hq => ?_⟩
  · refine IsPreconnected.image ?_ _ e.continuous.continuousOn
    refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
    rw [Subtype.image_preimage_coe, inter_eq_right.2 hUfull]
    exact isPreconnected_frontRegion.prod (convex_ball _ _).isPreconnected
  · refine ⟨boxMap hr (cubeCentre 4), ⟨⟨!₂[cubeCentre 4 0, cubeCentre 4 1], ?_, ?_⟩, ?_⟩, rfl⟩
    · constructor <;> simp [Manifold.FlatTorus.cubeCentre_apply] <;> norm_num
    · exact (clip_of_le hs hn₁.le).symm
    · rw [mem_ball_zero_iff]
      show ‖clip r _‖ < r
      rwa [clip_of_le hr0 hn₂.le]
  · constructor <;> simp <;> norm_num
  · rw [h0]; exact frontTriangle_eq_zero_iff.2 rfl
  · refine ⟨hZ _ fun h0 => ?_, fun hΩq => ?_⟩
    · have := frontTriangle_eq_zero_iff.1 ((clip_eq_zero_iff hs).1 h0)
      have a0 := congrArg (fun u : Plane => u 0) this
      have a1 := congrArg (fun u : Plane => u 1) this
      simp at a0 a1
      rcases hq with e | e | e | e <;> linarith
    · obtain ⟨w, hw', e', -⟩ := hout q hΩq
      have := frontTriangle_injective (eq_of_clip_eq hs e'.symm
        (norm_lt_of_mem_frontRegion ⟨w, hw', rfl⟩))
      rw [← this] at hw'
      obtain ⟨⟨a, b⟩, c', d⟩ := hw'
      simp at a b c' d
      rcases hq with e' | e' | e' | e' <;> linarith
  · have hn : ‖clip r (backSquare !₂[q 2, q 3])‖ = r :=
      norm_clip_of_ge hr0 (hr.2.le.trans (norm_backSquare_of_side (by simpa using hq)))
    refine ⟨hO _ hn.ge, fun hΩq => ?_⟩
    obtain ⟨-, -, -, hlt⟩ := hout q hΩq
    exact hlt.ne hn

/-! ### The value -/

/-- Only two simplices of the box meet the middle disc in their front triangle. -/
theorem perm_eq_one_or_swap {π : Equiv.Perm (Fin 4)} (h0 : π.symm 0 = 0) (h1 : π.symm 1 = 1) :
    π = 1 ∨ π = Equiv.swap 2 3 := by
  have e0 : π 0 = 0 := by rw [← h0, Equiv.apply_symm_apply, h0]
  have e1 : π 1 = 1 := by rw [← h1, Equiv.apply_symm_apply, h1]
  have hne : ∀ j, j ≠ 0 → j ≠ 1 → π j = 2 ∨ π j = 3 := fun j hj0 hj1 => by
    have : π j ≠ 0 := fun hh => hj0 (π.injective (hh.trans e0.symm))
    have : π j ≠ 1 := fun hh => hj1 (π.injective (hh.trans e1.symm))
    omega
  have h23 : π 2 ≠ π 3 := fun hh => absurd (π.injective hh) (by decide)
  rcases hne 2 (by decide) (by decide) with h2 | h2 <;>
    rcases hne 3 (by decide) (by decide) with h3 | h3
  · exact absurd (h2.trans h3.symm) h23
  · exact Or.inl (Equiv.ext fun j => by fin_cases j <;> simp [e0, e1, h2, h3])
  · exact Or.inr (Equiv.ext fun j => by
      fin_cases j <;> simp [e0, e1, h2, h3, Equiv.swap_apply_def])
  · exact absurd (h2.trans h3.symm) h23

/-- The cup product on the box with a cochain which vanishes off the middle disc. -/
private theorem linearCombination_cochainCup_boxMap_aux {R : Type*} [CommRing R] (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    {w x : singularCochain ↥fullHandle R 2}
    (hw : IsVanishingOn w {q | (q : Plane × Plane).1 ≠ 0}) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w x) (boxChain (boxMap hr)) =
      w (affineSimplex (frontMap hr) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
        (x (affineSimplex (backMap hr) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
          x (affineSimplex (backMap hr) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]])) := by
  classical
  have hs : (0 : ℝ) < 1 / 2 := by norm_num
  set g := boxMap hr with hgdef
  have hterm : ∀ π : Equiv.Perm (Fin 4),
      cochainCup (LinearMap.mul R R) 2 2 w x (affineSimplex g (cubeVertex π)) =
        w (affineSimplex g ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) *
          x (affineSimplex g ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4]) := fun π => by
    rw [cochainCup_apply, SingularSimplex.map_affineSimplex, SingularSimplex.map_affineSimplex,
      LinearMap.mul_apply']
    congr 3 <;> funext i <;> fin_cases i <;> rfl
  have hzero : ∀ π : Equiv.Perm (Fin 4), ¬(π.symm 0 = 0 ∧ π.symm 1 = 1) →
      w (affineSimplex g ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2]) = 0 := fun π hπ => by
    refine hw _ fun t => ?_
    rw [affineSimplex, SingularSimplex.toMap_ofMap]
    refine fun h0 => hπ ?_
    have := frontTriangle_eq_zero_iff.1 ((clip_eq_zero_iff hs).1 h0)
    have a0 := congrArg (fun u : Plane => u 0) this
    have a1 := congrArg (fun u : Plane => u 1) this
    simp at a0 a1
    exact symm_eq_of_affine_cubeVertex_front π (by norm_num) (by norm_num) a0 a1
  have hfront : ∀ π : Equiv.Perm (Fin 4), π = 1 ∨ π = Equiv.swap 2 3 →
      affineSimplex g ![cubeVertex π 0, cubeVertex π 1, cubeVertex π 2] =
        affineSimplex (frontMap hr) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]] := by
    intro π hπ
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [affineSimplex, SingularSimplex.toMap_ofMap, affineSimplex, SingularSimplex.toMap_ofMap]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show clip (1 / 2) (frontTriangle _) = clip (1 / 2) (frontTriangle _)
      rw [← affine_pair_apply]
      congr 4
      funext k
      rcases hπ with rfl | rfl <;> fin_cases k <;> ext l <;> fin_cases l <;>
        simp [Manifold.FlatTorus.cubeVertex_apply, Equiv.swap_apply_def, ← Equiv.Perm.inv_def]
    · show clip r (backSquare _) = clip r _
      refine congrArg (clip r) ?_
      ext l
      rcases hπ with rfl | rfl <;> fin_cases l <;>
        simp [backSquare, affine_cubeVertex_front_apply, ← Equiv.Perm.inv_def]
  have hback : ∀ π : Equiv.Perm (Fin 4), π = 1 ∨ π = Equiv.swap 2 3 →
      affineSimplex g ![cubeVertex π 2, cubeVertex π 3, cubeVertex π 4] =
        affineSimplex (backMap hr)
          (if π = 1 then ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]
            else ![!₂[0, 0], !₂[0, 1], !₂[1, 1]]) := by
    intro π hπ
    refine SingularSimplex.ext_toMap fun s => ?_
    rw [affineSimplex, SingularSimplex.toMap_ofMap, affineSimplex, SingularSimplex.toMap_ofMap]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show clip (1 / 2) (frontTriangle _) = clip (1 / 2) (frontTriangle _)
      refine congrArg (clip (1 / 2) ∘ frontTriangle) ?_
      have hsum : (s : Fin 3 → ℝ) 0 + (s : Fin 3 → ℝ) 1 + (s : Fin 3 → ℝ) 2 = 1 := by
        have := s.2.2
        rwa [Fin.sum_univ_three] at this
      ext l
      rcases hπ with rfl | rfl <;> fin_cases l <;>
        simp [affine_cubeVertex_back_apply, Equiv.swap_apply_def, hsum, ← Equiv.Perm.inv_def]
    · show clip r (backSquare _) = clip r (backSquare _)
      rw [← affine_pair_apply]
      congr 4
      funext k
      rcases hπ with rfl | rfl <;> fin_cases k <;> ext l <;> fin_cases l <;>
        simp [Manifold.FlatTorus.cubeVertex_apply, ← Equiv.Perm.inv_def]
  have hne : (1 : Equiv.Perm (Fin 4)) ≠ Equiv.swap 2 3 := fun e => by
    have := congrArg (fun π : Equiv.Perm (Fin 4) => π 2) e
    simp at this
  rw [boxChain, map_sum, ← Finset.sum_subset (Finset.subset_univ {1, Equiv.swap 2 3})]
  · rw [Finset.sum_pair hne]
    simp only [affineChain, Finsupp.linearCombination_single, one_smul,
      Equiv.Perm.sign_one, Equiv.Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide), Units.val_one,
      Units.val_neg, neg_smul, map_neg]
    erw [hterm, hterm]
    rw [hfront _ (Or.inl rfl), hfront _ (Or.inr rfl), hback _ (Or.inl rfl), hback _ (Or.inr rfl),
      if_pos rfl, if_neg hne.symm]
    ring
  · intro π _ hπ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hπ
    rw [map_zsmul, affineChain, Finsupp.linearCombination_single, one_smul, hterm,
      hzero π fun h01 => hπ (perm_eq_one_or_swap h01.1 h01.2), zero_mul, smul_zero]

/-- **The cup product on the box**, read through a map of the bidisc, with a cochain which vanishes
off the middle disc. -/
theorem linearCombination_cochainCup_boxMap {R : Type*} [CommRing R] (hr : r ∈ Ioo (3 / 4 : ℝ) 1)
    (e : C(↥fullHandle, Y)) {Z : Set Y} (hZ : ∀ q : ↥fullHandle, (q : Plane × Plane).1 ≠ 0 → e q ∈ Z)
    {w x : singularCochain Y R 2} (hw : IsVanishingOn w Z) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul R R) 2 2 w x)
        (boxChain (e.comp (boxMap hr))) =
      w (affineSimplex (e.comp (frontMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) *
        (x (affineSimplex (e.comp (backMap hr)) ![!₂[0, 0], !₂[1, 0], !₂[1, 1]]) -
          x (affineSimplex (e.comp (backMap hr)) ![!₂[0, 0], !₂[0, 1], !₂[1, 1]])) := by
  rw [← Manifold.singularChainPush_boxChain, ← linearCombination_singularCochainMap_eq (R := R),
    singularCochainMap_cochainCup]
  exact linearCombination_cochainCup_boxMap_aux hr fun σ hσ => hw _ fun t => hZ _ (hσ t)

end FloerTheory.NegativeDefinite.TraceSquare

end
