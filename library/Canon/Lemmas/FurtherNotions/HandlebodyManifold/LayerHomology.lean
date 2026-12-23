/-
The homology of a layer of standard 1-handles.
-/
import Canon.Lemmas.FurtherNotions.HandlebodyManifold.Layer
import Canon.Lemmas.SingularHomology.SheetSquare
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Mul

/-!
# The homology of a layer

The 4-manifold of a layer with `t` standard handles between two heights `a ≤ 0 ≤ b` is a thickened
3-dimensional handlebody of genus `t`.  It is the union of the part outside the half-balls of radius
`1` in the feet, which is contractible, and of the shells of the `t` handles, which are contractible
and meet that part in two contractible pieces each.  So it has no homology from the second degree
on, and its first homology is seen on the handles, in the same way for all heights.

A shell is contractible because it is star-shaped in the coordinates `(‖x‖², p)` of the half-space,
where `p` is the projection to the boundary: in them the half-space is the convex set above a
paraboloid, and the inversion, which identifies the shells of the two feet of a handle, carries
planes to planes.

## Main results

* `FurtherNotions.RelativeHandlebody.Layer.subsingleton_homology`: the homology vanishes from the second
  degree on.
* `FurtherNotions.RelativeHandlebody.Layer.exists_injective_homology`: the first homology embeds in the
  functions on the set of handles.
* `FurtherNotions.RelativeHandlebody.Layer.injective_homology_layerMap`: the inclusion of a thin layer
  in the thick layer is injective on the first homology.
-/

open Set Function Metric Topology AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.Layer

/-! ### Contractible subsets of the half-space -/

/-- The point at the depth `|w|` behind `p` depends continuously on `p` and `w`. -/
theorem continuous_behind : Continuous fun q : Space × ℝ => behind q.1 q.2 :=
  continuous_induced_rng.2 (split.symm.continuous.comp (continuous_snd.abs.prodMk continuous_fst))

/-- The square of the norm and the projection to the boundary.  In these coordinates the half-space
is the convex set above a paraboloid, and the inversion carries planes to planes. -/
def parabolic (x : EuclideanHalfSpace 4) : ℝ × Space :=
  (‖x.1‖ ^ 2, face x)

/-- A subset of the half-space that is star-shaped in the coordinates `parabolic` is
contractible. -/
theorem contractibleSpace_parabolic {K : Set (ℝ × Space)} {k : ℝ × Space} (h : StarConvex ℝ k K)
    (hk : k ∈ K) (hK : ∀ q ∈ K, ‖q.2‖ ^ 2 ≤ q.1) : ContractibleSpace (parabolic ⁻¹' K) := by
  have hr : ∀ q ∈ K, parabolic (behind q.2 (√(q.1 - ‖q.2‖ ^ 2))) = q := fun q hq =>
    Prod.ext (by
      rw [parabolic, norm_behind_sq, Real.sq_sqrt (sub_nonneg.2 (hK q hq)), sub_add_cancel])
      (face_behind _ _)
  have := StarConvex.contractibleSpace h ⟨k, hk⟩
  let e : parabolic ⁻¹' K ≃ₜ K :=
    { toFun := fun x => ⟨parabolic x, x.2⟩
      invFun := fun q => ⟨behind q.1.2 (√(q.1.1 - ‖q.1.2‖ ^ 2)), by
        rw [mem_preimage, hr q.1 q.2]
        exact q.2⟩
      left_inv := fun x => Subtype.ext <| ext_face (face_behind _ _) <| by
        have h0 : ‖x.1.1‖ ^ 2 - ‖face x.1‖ ^ 2 = (x.1.1 0) ^ 2 :=
          sub_eq_iff_eq_add.2 (norm_sq_eq_split x.1.1)
        refine (congrArg (fun r => |√r|) h0).trans ?_
        rw [Real.sqrt_sq x.1.2, abs_of_nonneg x.1.2]
      right_inv := fun q => Subtype.ext (hr q.1 q.2)
      continuous_toFun := ((continuous_subtype_val.norm.pow 2).prodMk
        continuous_face).comp continuous_subtype_val |>.subtype_mk _
      continuous_invFun := continuous_induced_rng.2 (continuous_behind.comp
        (f := fun q : K => (q.1.2, √(q.1.1 - ‖q.1.2‖ ^ 2))) (by fun_prop)) }
  exact e.contractibleSpace

/-- The points of the half-space, in the coordinates `parabolic`, between two half-spheres and
between two planes. -/
def cell (r a a' b b' : ℝ) : Set (ℝ × Space) :=
  {q | ‖q.2‖ ^ 2 ≤ q.1 ∧ (r < q.1 ∧ q.1 < 4) ∧ a * q.1 + a' < q.2 2 ∧ q.2 2 < b * q.1 + b'}

/-- These sets are convex. -/
theorem convex_cell (r a a' b b' : ℝ) : Convex ℝ (cell r a a' b b') := by
  intro x hx y hy s t hs ht hst
  have key (u v : ℝ) (hu : 0 < u) (hv : 0 < v) : 0 < s * u + t * v :=
    convex_Ioi (0 : ℝ) hu hv hs ht hst
  have hn : ‖s • x.2 + t • y.2‖ ^ 2 ≤ s * ‖x.2‖ ^ 2 + t * ‖y.2‖ ^ 2 :=
    ((convexOn_univ_norm (E := Space)).pow (fun _ _ => norm_nonneg _) 2).2 trivial trivial hs ht hst
  obtain ⟨hx1, ⟨hx2, hx3⟩, hx4, hx5⟩ := hx
  obtain ⟨hy1, ⟨hy2, hy3⟩, hy4, hy5⟩ := hy
  have h1 := key _ _ (sub_pos.2 hx2) (sub_pos.2 hy2)
  have h2 := key _ _ (sub_pos.2 hx3) (sub_pos.2 hy3)
  have h3 := key _ _ (sub_pos.2 hx4) (sub_pos.2 hy4)
  have h4 := key _ _ (sub_pos.2 hx5) (sub_pos.2 hy5)
  have h5 := mul_le_mul_of_nonneg_left hx1 hs
  have h6 := mul_le_mul_of_nonneg_left hy1 ht
  obtain rfl : t = 1 - s := by linarith
  refine ⟨hn.trans (add_le_add h5 h6), ⟨?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul] <;> linarith

/-- The points of the half-space whose coordinates lie in such a set. -/
theorem parabolic_mem_cell {r a a' b b' : ℝ} {x : EuclideanHalfSpace 4} :
    parabolic x ∈ cell r a a' b b' ↔ (r < ‖x.1‖ ^ 2 ∧ ‖x.1‖ ^ 2 < 4) ∧
      a * ‖x.1‖ ^ 2 + a' < face x 2 ∧ face x 2 < b * ‖x.1‖ ^ 2 + b' :=
  and_iff_right (pow_le_pow_left₀ (norm_nonneg _) (norm_face_le x) 2)

/-- The inversion exchanges the slopes and the heights of the planes. -/
theorem parabolic_halfInvert_mem_cell {a a' b b' : ℝ} {x : EuclideanHalfSpace 4}
    (h : parabolic x ∈ cell (1 / 4) a a' b b') :
    parabolic (halfInvert x) ∈ cell (1 / 4) a' a b' b := by
  rw [parabolic_mem_cell] at h ⊢
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have h0 : 0 < ‖x.1‖ ^ 2 := by linarith
  rw [norm_halfInvert, inv_pow, face_halfInvert, PiLp.smul_apply, smul_eq_mul]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rwa [lt_inv_comm₀ (by norm_num) h0, one_div, inv_inv]
  · rwa [inv_lt_comm₀ h0 (by norm_num), ← one_div]
  · have h5 := mul_lt_mul_of_pos_left h3 (inv_pos.2 h0)
    rwa [mul_add, mul_left_comm, inv_mul_cancel₀ h0.ne', mul_one, add_comm, mul_comm _ a'] at h5
  · have h5 := mul_lt_mul_of_pos_left h4 (inv_pos.2 h0)
    rwa [mul_add, mul_left_comm, inv_mul_cancel₀ h0.ne', mul_one, add_comm, mul_comm _ b'] at h5

/-- These points form an open subset of the half-space. -/
theorem isOpen_parabolic_cell (r a a' b b' : ℝ) : IsOpen (parabolic ⁻¹' cell r a a' b b') := by
  have h : parabolic ⁻¹' cell r a a' b b' = {x | (r < ‖x.1‖ ^ 2 ∧ ‖x.1‖ ^ 2 < 4) ∧
      a * ‖x.1‖ ^ 2 + a' < face x 2 ∧ face x 2 < b * ‖x.1‖ ^ 2 + b'} :=
    Set.ext fun x => parabolic_mem_cell
  have h1 : Continuous fun x : EuclideanHalfSpace 4 => ‖x.1‖ ^ 2 := by fun_prop
  have h2 : Continuous fun x : EuclideanHalfSpace 4 => face x 2 :=
    (EuclideanSpace.proj 2).continuous.comp continuous_face
  rw [h]
  exact ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)).inter
    ((isOpen_lt (by fun_prop) h2).inter (isOpen_lt h2 (by fun_prop)))

/-- A number that lies between `8 a` and `8 b` and is not too large. -/
theorem exists_height {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    ∃ c, (8 * a < c ∧ c < 8 * b) ∧ c ^ 2 ≤ 1 := by
  obtain ⟨c, h1, h2⟩ := exists_between (show max (8 * a) (-1) < min (8 * b) 1 by
    refine max_lt (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith)
  rw [max_lt_iff] at h1
  rw [lt_min_iff] at h2
  exact ⟨c, ⟨h1.1, h2.1⟩, by nlinarith⟩

/-- The points of the shell of a foot that lie between the heights `a` and `b` in one of the two
feet of the handle. -/
def shellPart (a b : ℝ) : Set (EuclideanHalfSpace 4) :=
  parabolic ⁻¹' (cell (1 / 4) 0 (8 * a) 0 (8 * b) ∪ cell (1 / 4) (8 * a) 0 (8 * b) 0)

/-- The points of the outer half of the shell of a foot that lie between the heights `a` and `b`. -/
def collarPart (a b : ℝ) : Set (EuclideanHalfSpace 4) :=
  parabolic ⁻¹' cell 1 0 (8 * a) 0 (8 * b)

variable {t : ℕ} {a b : ℝ}

/-- The square of the norm of a point on the vertical axis. -/
theorem norm_axis_sq (c : ℝ) : ‖(!₂[0, 0, c] : Space)‖ ^ 2 = c ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]

/-- The shell of a handle is contractible. -/
theorem contractibleSpace_shellPart (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    ContractibleSpace (shellPart a b) := by
  obtain ⟨c, ⟨h1, h2⟩, h3⟩ := exists_height ha hb hab
  have hc : ‖(!₂[0, 0, c] : Space)‖ ^ 2 ≤ 1 := (norm_axis_sq c).trans_le h3
  have hc1 : ((1, !₂[0, 0, c]) : ℝ × Space) ∈ cell (1 / 4) 0 (8 * a) 0 (8 * b) :=
    ⟨hc, by norm_num, by simpa using h1, by simpa using h2⟩
  have hc2 : ((1, !₂[0, 0, c]) : ℝ × Space) ∈ cell (1 / 4) (8 * a) 0 (8 * b) 0 :=
    ⟨hc, by norm_num, by simpa using h1, by simpa using h2⟩
  exact contractibleSpace_parabolic (((convex_cell _ _ _ _ _).starConvex hc1).union
    ((convex_cell _ _ _ _ _).starConvex hc2)) (Or.inl hc1) fun q hq => hq.elim And.left And.left

/-- The outer half of the shell of a foot is contractible. -/
theorem contractibleSpace_collarPart (ha : a ≤ 0) (hb : 0 ≤ b) (hab : a < b) :
    ContractibleSpace (collarPart a b) := by
  obtain ⟨c, ⟨h1, h2⟩, h3⟩ := exists_height ha hb hab
  have hc : ((2, !₂[0, 0, c]) : ℝ × Space) ∈ cell 1 0 (8 * a) 0 (8 * b) :=
    ⟨((norm_axis_sq c).trans_le h3).trans (by norm_num), by norm_num, by simpa using h1,
      by simpa using h2⟩
  exact contractibleSpace_parabolic ((convex_cell _ _ _ _ _).starConvex hc) hc fun q hq => hq.1

/-- The points behind a layer outside the half-balls of radius `1` in the feet. -/
def outerPart (t : ℕ) (a b : ℝ) : Set (EuclideanHalfSpace 4) :=
  {x | (a < face x 2 ∧ face x 2 < b) ∧
    ∀ i < t, ∀ c v, thicken (standardFoot i 0 c) v = x → 1 < ‖v.1‖}

/-- The part outside the feet is contractible: push it into the depth, then to a point. -/
theorem contractibleSpace_outerPart (hab : a < b) : ContractibleSpace (outerPart t a b) := by
  obtain ⟨c, h1, h2⟩ := exists_between hab
  have hdeep : ∀ x : EuclideanHalfSpace 4, (a < face x 2 ∧ face x 2 < b) → 1 < x.1 0 →
      x ∈ outerPart t a b := fun x hx h0 => ⟨hx, fun i _ d v hv => by
    rw [← hv, thicken_apply_zero] at h0
    exact h0.trans_le ((le_abs_self _).trans (PiLp.norm_apply_le v.1 0))⟩
  let r (s : unitInterval) : ℝ := max 0 (2 * (s : ℝ) - 1)
  let F (s : unitInterval) (x : EuclideanHalfSpace 4) : EuclideanHalfSpace 4 :=
    behind ((1 - r s) • face x + r s • !₂[0, 0, c]) ((1 - r s) * x.1 0 + 2 * min 1 (2 * (s : ℝ)))
  have hF (s : unitInterval) (x : outerPart t a b) : F s x ∈ outerPart t a b := by
    obtain hs | hs := le_total (2 * (s : ℝ)) 1
    · have hr : r s = 0 := max_eq_left (by linarith)
      have hFs : F s x = behind (face x.1) (x.1.1 0 + 4 * s) := by
        simp only [F, hr, sub_zero, one_smul, zero_smul, add_zero, one_mul, min_eq_right hs]
        ring_nf
      have hd : 0 ≤ 4 * (s : ℝ) := by linarith [s.2.1]
      rw [hFs]
      refine ⟨by simpa using x.2.1, fun i hi d v hv => ?_⟩
      have hw : 1 < ‖(behind (face v) (x.1.1 0)).1‖ := by
        refine x.2.2 i hi d _ (ext_face ?_ ?_)
        · have h := congrArg face hv
          rw [face_thicken, face_behind] at h
          rw [face_thicken, face_behind, h]
        · rw [thicken_apply_zero, behind_apply_zero, abs_of_nonneg x.1.2]
      have h0 : v.1 0 = x.1.1 0 + 4 * s := by
        rw [← thicken_apply_zero (standardFoot i 0 d), hv, behind_apply_zero,
          abs_of_nonneg (add_nonneg x.1.2 hd)]
      refine hw.trans_le ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
      rw [norm_behind_sq, ← behind_face v, norm_behind_sq, face_behind, h0]
      gcongr
      · exact x.1.2
      · exact le_add_of_nonneg_right hd
    · have hr : r s = 2 * s - 1 := max_eq_right (by linarith)
      have hr0 : 0 ≤ r s := le_max_left _ _
      have hr1 : 0 ≤ 1 - r s := by linarith [s.2.2]
      refine hdeep _ ?_ ?_
      · rw [face_behind]
        exact (convex_Ioo a b) x.2.1 ⟨h1, h2⟩ hr1 hr0 (sub_add_cancel _ _)
      · rw [behind_apply_zero, min_eq_left hs]
        have := mul_nonneg hr1 x.1.2
        exact lt_of_lt_of_le (by linarith) (le_abs_self _)
  have hc : Continuous fun q : unitInterval × outerPart t a b => F q.1 q.2 :=
    continuous_behind.comp (f := fun q : unitInterval × outerPart t a b =>
      ((1 - r q.1) • face q.2 + r q.1 • (!₂[0, 0, c] : Space),
        (1 - r q.1) * q.2.1.1 0 + 2 * min 1 (2 * (q.1 : ℝ)))) (by
      have := continuous_face
      fun_prop)
  refine contractible_iff_id_nullhomotopic _ |>.2 ⟨⟨behind !₂[0, 0, c] 2, ?_⟩, ⟨?_⟩⟩
  · refine hdeep _ ?_ ?_
    · rw [face_behind]
      exact ⟨h1, h2⟩
    · rw [behind_apply_zero]
      norm_num
  · exact
      { toFun := fun q => ⟨F q.1 q.2, hF q.1 q.2⟩
        continuous_toFun := hc.subtype_mk _
        map_zero_left := fun x => Subtype.ext (by simp [F, r])
        map_one_left := fun x => Subtype.ext (by
          have : r 1 = 1 := by norm_num [r]
          simp [F, this]) }

/-! ### The pieces of a layer -/

/-- The thickened attaching maps of the standard handles are open. -/
theorem isOpenMap_thicken_standardFoot (i : ℕ) (c : Bool) :
    IsOpenMap (thicken (standardFoot i 0 c)) := by
  refine IsLocalDiffeomorph.isOpenMap (I := 𝓡∂ 4) (J := 𝓡∂ 4) (n := ∞) fun x => ?_
  refine isLocalDiffeomorphAt_thicken (Manifold.isLocalDiffeomorphAt_of_hasFDerivAt_bijective
    (.of_forall fun _ => (contDiff_standardFoot i 0 c).contDiffAt)
    (((contDiff_standardFoot i 0 c).differentiable (by simp)) (face x)).hasFDerivAt
    ((fderiv ℝ (standardFoot i 0 c) (face x)).toContinuousLinearEquivOfDetNeZero ?_).bijective)
  rw [fderiv_standardFoot, LinearMap.det_toContinuousLinearMap, det_footLinear]
  cases c <;> norm_num

/-- The thickened attaching maps embed the half-balls of radius `2` disjointly. -/
theorem thicken_standardFoot_injective {i j : ℕ} {c d : Bool} {v w : EuclideanHalfSpace 4}
    (hv : ‖v.1‖ ≤ 2) (hw : ‖w.1‖ ≤ 2)
    (h : thicken (standardFoot i 0 c) v = thicken (standardFoot j 0 d) w) :
    i = j ∧ c = d ∧ v = w := by
  have h1 := congrArg face h
  rw [face_thicken, face_thicken] at h1
  obtain ⟨rfl, rfl⟩ := eq_of_standardFoot_apply_zero
    ((abs_apply_le (face_mem_closedBall hv) 0).trans (by norm_num))
    ((abs_apply_le (face_mem_closedBall hw) 0).trans_lt (by norm_num))
    (congrArg (fun p : Space => p 0) h1)
  refine ⟨rfl, rfl, ext_face (standardFoot_injective i 0 c h1) ?_⟩
  rw [← thicken_apply_zero (standardFoot i 0 c) v, h, thicken_apply_zero]

/-- The height of a point in a foot. -/
theorem face_thicken_standardFoot (i : ℕ) (c : Bool) (v : EuclideanHalfSpace 4) :
    face (thicken (standardFoot i 0 c) v) 2 = face v 2 / 8 := by
  rw [face_thicken]
  cases c <;> simp [standardFoot]

/-- Different feet, each on the same open subset of the half-ball of radius `2`. -/
theorem isOpenEmbedding_feet {K : Type*} [TopologicalSpace K] [DiscreteTopology K]
    {σ : K → ℕ × Bool} (hσ : Injective σ) {D : Set (EuclideanHalfSpace 4)} (hD : IsOpen D)
    (h : ∀ v ∈ D, ‖v.1‖ ≤ 2) : IsOpenEmbedding fun q : K × D =>
      thicken (standardFoot (σ q.1).1 0 (σ q.1).2) q.2 := by
  refine .of_continuous_injective_isOpenMap (continuous_prod_of_discrete_left.2 fun q =>
    (continuous_thicken (contDiff_standardFoot (σ q).1 0 (σ q).2).continuous).comp
      continuous_subtype_val) ?_
    (isOpenMap_prod_of_discrete_left.2 fun q =>
      (isOpenMap_thicken_standardFoot (σ q).1 (σ q).2).comp hD.isOpenMap_subtype_val)
  rintro ⟨k, v⟩ ⟨l, w⟩ e
  obtain ⟨h1, h2, h3⟩ := thicken_standardFoot_injective (h _ v.2) (h _ w.2) e
  exact Prod.ext (hσ (Prod.ext h1 h2)) (Subtype.ext h3)

/-- The pieces of the shells of the feet lie in the half-shell. -/
theorem shellPart_subset : shellPart a b ⊆ halfShell := by
  intro v hv
  have h : 1 / 4 < ‖v.1‖ ^ 2 ∧ ‖v.1‖ ^ 2 < 4 :=
    hv.elim (fun h => (parabolic_mem_cell.1 h).1) fun h => (parabolic_mem_cell.1 h).1
  exact ⟨by nlinarith [norm_nonneg v.1], by nlinarith [norm_nonneg v.1]⟩

/-- The points of the outer halves of the shells have norm between `1` and `2`. -/
theorem norm_of_mem_collarPart {v : EuclideanHalfSpace 4} (hv : v ∈ collarPart a b) :
    1 < ‖v.1‖ ∧ ‖v.1‖ < 2 := by
  have h := (parabolic_mem_cell.1 hv).1
  exact ⟨by nlinarith [norm_nonneg v.1], by nlinarith [norm_nonneg v.1]⟩

/-- The part outside the feet is open. -/
theorem isOpen_outerPart : IsOpen (outerPart t a b) := by
  have : T2Space (EuclideanHalfSpace 4) := IsEmbedding.subtypeVal.t2Space
  have h : outerPart t a b = {x | a < face x 2 ∧ face x 2 < b} \
      ⋃ i : Fin t, ⋃ c, thicken (standardFoot i 0 c) '' {v | ‖v.1‖ ≤ 1} := by
    ext x
    simp only [outerPart, mem_sdiff, mem_iUnion, mem_image, not_exists, not_and, mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h i c v hv e => (h i i.2 c v e).not_ge hv,
      fun h i hi c v e => ?_⟩
    by_contra hv
    exact h ⟨i, hi⟩ c v (not_lt.1 hv) e
  have h2 : Continuous fun x : EuclideanHalfSpace 4 => face x 2 :=
    (EuclideanSpace.proj 2).continuous.comp continuous_face
  rw [h]
  exact ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)).sdiff <|
    isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun c =>
      ((isCompact_halfBall 1).image
        (continuous_thicken (contDiff_standardFoot i 0 c).continuous)).isClosed

/-- The part outside the feet of a thin layer lies behind the thick layer. -/
theorem outerPart_subset_back (ha : -1 ≤ a) (hb : b ≤ 1) :
    outerPart t a b ⊆ (layer t (-1) 1).back := by
  rintro x ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨ha.trans_lt h1, h2.trans_le hb⟩, fun hx => ?_⟩
  simp only [mem_iUnion] at hx
  obtain ⟨_, ⟨i, hi, rfl⟩, c, v, hv, e⟩ := hx
  have h4 := h3 i hi c v e
  have h5 : ‖v.1‖ ≤ 1 / 2 := hv
  linarith

/-- The shells of the feet lie behind the thick layer. -/
theorem foot_mem_back (i : ℕ) (c : Bool) {v : EuclideanHalfSpace 4} (hv : v ∈ halfShell) :
    thicken (standardFoot i 0 c) v ∈ (layer t (-1) 1).back := by
  refine ⟨?_, fun hx => ?_⟩
  · have h1 := abs_le.1 (abs_apply_le (face_mem_closedBall hv.2.le) 2)
    change -1 < face (thicken (standardFoot i 0 c) v) 2 ∧ _ < (1 : ℝ)
    rw [face_thicken_standardFoot]
    constructor <;> linarith
  · simp only [mem_iUnion] at hx
    obtain ⟨_, ⟨j, hj, rfl⟩, d, w, hw, e⟩ := hx
    have h5 : ‖w.1‖ ≤ 1 / 2 := hw
    obtain ⟨-, -, rfl⟩ := thicken_standardFoot_injective (h5.trans (by norm_num)) hv.2.le e
    exact hv.1.not_ge h5

/-- The two points of the shells of a handle that are identified. -/
theorem toBody_foot {i : ℕ} (hi : i < t) (c : Bool) {v : EuclideanHalfSpace 4}
    (hv : v ∈ halfShell) :
    (layer t (-1) 1).toBody ⟨thicken (standardFoot i 0 c) v, foot_mem_back i c hv⟩ =
      (layer t (-1) 1).toBody ⟨thicken (standardFoot i 0 !c) (halfInvert v),
        foot_mem_back i (!c) (halfInvert_mem_halfShell hv)⟩ :=
  Region.toBody_eq_toBody_iff.2 (Or.inr ⟨_, ⟨i, hi, rfl⟩, c, v, hv, rfl, rfl⟩)

/-- The part outside the feet in the 4-manifold of the thick layer. -/
def outerMap (ha : -1 ≤ a) (hb : b ≤ 1) : C(outerPart t a b, (layer t (-1) 1).Body) :=
  ⟨fun x => (layer t (-1) 1).toBody ⟨x, outerPart_subset_back ha hb x.2⟩,
    Region.isOpenQuotientMap_toBody.continuous.comp (continuous_subtype_val.subtype_mk _)⟩

/-- The part outside the feet is an open subset of the 4-manifold. -/
theorem isOpenEmbedding_outerMap (ha : -1 ≤ a) (hb : b ≤ 1) :
    IsOpenEmbedding (outerMap (t := t) ha hb) := by
  have h : IsOpenEmbedding fun x : outerPart t a b =>
      (⟨x, outerPart_subset_back ha hb x.2⟩ : (layer t (-1) 1).back) :=
    .of_comp _ (layer t (-1) 1).back.isOpenEmbedding' isOpen_outerPart.isOpenEmbedding_subtypeVal
  refine .of_continuous_injective_isOpenMap (outerMap ha hb).continuous (fun x y hxy => ?_)
    (Region.isOpenQuotientMap_toBody.isOpenMap.comp h.isOpenMap)
  obtain e | ⟨_, ⟨i, hi, rfl⟩, c, v, -, e, e'⟩ := Region.toBody_eq_toBody_iff.1 hxy
  · exact Subtype.ext e
  · have h1 := x.2.2 i hi c v e.symm
    have h2 := y.2.2 i hi _ _ e'.symm
    rw [norm_halfInvert] at h2
    exact absurd h2 (inv_le_one_of_one_le₀ h1.le).not_gt

/-- The shells of the first feet of the handles are disjoint. -/
theorem isOpenEmbedding_shell : IsOpenEmbedding fun q : Fin t × shellPart a b =>
    thicken (standardFoot q.1 0 false) q.2 :=
  isOpenEmbedding_feet (σ := fun i : Fin t => (i.1, false))
    (fun _ _ h => Fin.ext (Prod.ext_iff.1 h).1)
    ((isOpen_parabolic_cell _ _ _ _ _).union (isOpen_parabolic_cell _ _ _ _ _))
    fun _ hv => (shellPart_subset hv).2.le

/-- The shells of the handles in the 4-manifold of the thick layer. -/
def shellMap (t : ℕ) (a b : ℝ) : C(Fin t × shellPart a b, (layer t (-1) 1).Body) :=
  ⟨fun q => (layer t (-1) 1).toBody
      ⟨thicken (standardFoot q.1 0 false) q.2, foot_mem_back _ _ (shellPart_subset q.2.2)⟩,
    Region.isOpenQuotientMap_toBody.continuous.comp (isOpenEmbedding_shell.continuous.subtype_mk _)⟩

/-- The shells of the handles form an open subset of the 4-manifold. -/
theorem isOpenEmbedding_shellMap : IsOpenEmbedding (shellMap t a b) := by
  have h : IsOpenEmbedding fun q : Fin t × shellPart a b =>
      (⟨thicken (standardFoot q.1 0 false) q.2, foot_mem_back _ _ (shellPart_subset q.2.2)⟩ :
        (layer t (-1) 1).back) :=
    .of_comp _ (layer t (-1) 1).back.isOpenEmbedding' isOpenEmbedding_shell
  refine .of_continuous_injective_isOpenMap (shellMap t a b).continuous (fun x y hxy => ?_)
    (Region.isOpenQuotientMap_toBody.isOpenMap.comp h.isOpenMap)
  obtain e | ⟨_, ⟨i, hi, rfl⟩, c, v, hv, e, e'⟩ := Region.toBody_eq_toBody_iff.1 hxy
  · exact isOpenEmbedding_shell.injective e
  · have h1 := (thicken_standardFoot_injective (shellPart_subset x.2.2).2.le hv.2.le e).2.1
    have h2 := (thicken_standardFoot_injective (shellPart_subset y.2.2).2.le
      (halfInvert_mem_halfShell hv).2.le e').2.1
    cases h1
    cases h2

/-- The points of the outer halves of the shells lie outside the feet. -/
theorem foot_mem_outerPart (i : ℕ) (c : Bool) {v : EuclideanHalfSpace 4} (hv : v ∈ collarPart a b) :
    thicken (standardFoot i 0 c) v ∈ outerPart t a b := by
  have h := parabolic_mem_cell.1 hv
  have h1 := norm_of_mem_collarPart hv
  refine ⟨?_, fun j _ d w e => ?_⟩
  · rw [face_thicken_standardFoot]
    constructor <;> linarith [h.2.1, h.2.2]
  · by_contra hw
    obtain ⟨-, -, rfl⟩ := thicken_standardFoot_injective
      ((not_lt.1 hw).trans (by norm_num)) h1.2.le e
    exact hw h1.1

/-- The outer halves of the shells of different feet are disjoint. -/
theorem isOpenEmbedding_collar : IsOpenEmbedding fun q : (Fin t × Bool) × collarPart a b =>
    thicken (standardFoot q.1.1 0 q.1.2) q.2 :=
  isOpenEmbedding_feet (σ := fun k : Fin t × Bool => (k.1.1, k.2))
    (fun _ _ h => Prod.ext (Fin.ext (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2)
    (isOpen_parabolic_cell _ _ _ _ _) fun _ hv => (norm_of_mem_collarPart hv).2.le

/-- A point of the outer half of a shell, seen from the first foot of the handle. -/
theorem cond_mem_shellPart {v : EuclideanHalfSpace 4} (hv : v ∈ collarPart a b) (c : Bool) :
    cond c (halfInvert v) v ∈ shellPart a b := by
  have h := parabolic_mem_cell.1 hv
  have h1 : parabolic v ∈ cell (1 / 4) 0 (8 * a) 0 (8 * b) :=
    parabolic_mem_cell.2 ⟨⟨by linarith [h.1.1], h.1.2⟩, h.2⟩
  cases c
  · exact Or.inl h1
  · exact Or.inr (parabolic_halfInvert_mem_cell h1)

/-- The outer halves of the shells as a subset of the part outside the feet. -/
def collarOuter (t : ℕ) (a b : ℝ) : C((Fin t × Bool) × collarPart a b, outerPart t a b) :=
  ⟨fun q => ⟨thicken (standardFoot q.1.1 0 q.1.2) q.2, foot_mem_outerPart _ _ q.2.2⟩,
    isOpenEmbedding_collar.continuous.subtype_mk _⟩

/-- The outer halves of the shells as a subset of the shells. -/
def collarShell (t : ℕ) (a b : ℝ) : C((Fin t × Bool) × collarPart a b, Fin t × shellPart a b) where
  toFun q := (q.1.1, ⟨cond q.1.2 (halfInvert q.2) q.2, cond_mem_shellPart q.2.2 q.1.2⟩)
  continuous_toFun := continuous_prod_of_discrete_left.2 fun k => by
    have h : Continuous fun v : collarPart a b => cond k.2 (halfInvert v) v := by
      obtain ⟨i, _ | _⟩ := k
      · exact continuous_subtype_val
      · exact continuous_iff_continuousAt.2 fun v => (continuousAt_halfInvert fun h0 => by
          have := (norm_of_mem_collarPart v.2).1
          rw [h0, norm_zero] at this
          linarith).comp continuous_subtype_val.continuousAt
    exact (continuous_const (y := k.1)).prodMk (h.subtype_mk fun v => cond_mem_shellPart v.2 k.2)

/-- The outer halves of the shells lie in both pieces of the 4-manifold. -/
theorem outerMap_collarOuter (ha : -1 ≤ a) (hb : b ≤ 1) (q : (Fin t × Bool) × collarPart a b) :
    outerMap ha hb (collarOuter t a b q) = shellMap t a b (collarShell t a b q) := by
  obtain ⟨⟨i, _ | _⟩, v⟩ := q
  · rfl
  · have h := norm_of_mem_collarPart v.2
    exact toBody_foot i.2 true ⟨by linarith, h.2⟩

/-- The pieces of the 4-manifold meet in the outer halves of the shells. -/
theorem exists_collar_of_eq (ha : -1 ≤ a) (hb : b ≤ 1) (x : outerPart t a b)
    (y : Fin t × shellPart a b) (h : outerMap ha hb x = shellMap t a b y) :
    ∃ q, collarOuter t a b q = x ∧ collarShell t a b q = y := by
  obtain ⟨i, y⟩ := y
  have key (c : Bool) (v : EuclideanHalfSpace 4) (hv : v ∈ halfShell)
      (e : x.1 = thicken (standardFoot i 0 c) v) : v ∈ collarPart a b := by
    have h1 := x.2.1
    rw [e, face_thicken_standardFoot] at h1
    have h2 := x.2.2 i i.2 c v e.symm
    exact parabolic_mem_cell.2 ⟨⟨by nlinarith, by nlinarith [hv.2, norm_nonneg v.1]⟩,
      by linarith [h1.1], by linarith [h1.2]⟩
  obtain e | ⟨_, ⟨j, hj, rfl⟩, c, v, hv, e, e'⟩ := Region.toBody_eq_toBody_iff.1 h
  · exact ⟨((i, false), ⟨y, key _ _ (shellPart_subset y.2) e⟩), Subtype.ext e.symm, rfl⟩
  · obtain ⟨rfl, h1, h2⟩ := thicken_standardFoot_injective (shellPart_subset y.2).2.le
      (halfInvert_mem_halfShell hv).2.le e'
    cases c
    · cases h1
    · exact ⟨((i, true), ⟨v, key _ _ hv e⟩), Subtype.ext e.symm,
        Prod.ext rfl (Subtype.ext h2.symm)⟩

/-- The thickened identity is the identity. -/
theorem thicken_id (x : EuclideanHalfSpace 4) : thicken id x = x :=
  ext_face (by simp) (by simp)

/-- The image of the 4-manifold of a thin layer in that of the thick layer. -/
theorem range_layerMap (ha : -1 ≤ a) (hb : b ≤ 1) : range (layerMap t ha hb) =
    (layer t (-1) 1).toBody '' {x | a < face x 2 ∧ face x 2 < b} := by
  have h (x : (layer t a b).back) : layerMap t ha hb ((layer t a b).toBody x) =
      (layer t (-1) 1).toBody ((isBodyEmbedding_layer ha hb).mapBack x) := rfl
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := Region.surjective_toBody _ z
    refine ⟨_, ?_, (h x).symm⟩
    change a < face (thicken id x) 2 ∧ face (thicken id x) 2 < b
    rw [thicken_id]
    exact x.2.1
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨(layer t a b).toBody ⟨x, hx, x.2.2⟩,
      (h _).trans (congrArg _ (Subtype.ext (thicken_id x)))⟩

/-- The two pieces cover the 4-manifold of the thin layer. -/
theorem range_outerMap_union (ha : -1 ≤ a) (hb : b ≤ 1) :
    range (outerMap ha hb) ∪ range (shellMap t a b) = range (layerMap t ha hb) := by
  rw [range_layerMap]
  refine subset_antisymm (union_subset ?_ ?_) ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, x.2.1, rfl⟩
  · rintro _ ⟨⟨i, v⟩, rfl⟩
    obtain h | h := v.2
    · have h1 := (parabolic_mem_cell.1 h).2
      refine ⟨_, ?_, rfl⟩
      rw [mem_ofPred_eq, face_thicken_standardFoot]
      constructor <;> linarith [h1.1, h1.2]
    · have h1 := parabolic_mem_cell.1 h
      have h0 : 0 < ‖v.1.1‖ ^ 2 := by linarith [h1.1.1]
      refine ⟨_, ?_, (toBody_foot i.2 false (shellPart_subset v.2)).symm⟩
      rw [mem_ofPred_eq, face_thicken_standardFoot, face_halfInvert, PiLp.smul_apply, smul_eq_mul,
        inv_mul_eq_div, div_div, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
      constructor <;> linarith [h1.2.1, h1.2.2]
  · rintro _ ⟨x, hx, rfl⟩
    by_cases h : x.1 ∈ outerPart t a b
    · exact Or.inl ⟨⟨x, h⟩, rfl⟩
    obtain ⟨x, hb⟩ := x
    have h1 : ∃ i < t, ∃ c v, thicken (standardFoot i 0 c) v = x ∧ ‖v.1‖ ≤ 1 := by
      by_contra! h1
      exact h ⟨hx, h1⟩
    obtain ⟨i, hi, c, v, rfl, hv⟩ := h1
    have hs : v ∈ halfShell := by
      refine ⟨not_le.1 fun hv' => hb.2 ?_, by linarith⟩
      exact mem_biUnion (show standardFoot i 0 ∈ standardFeet t 0 from ⟨i, hi, rfl⟩)
        (mem_iUnion.2 ⟨c, v, hv', rfl⟩)
    rw [mem_ofPred_eq, face_thicken_standardFoot] at hx
    have h1 : parabolic v ∈ cell (1 / 4) 0 (8 * a) 0 (8 * b) :=
      parabolic_mem_cell.2 ⟨⟨by nlinarith [hs.1], by nlinarith [norm_nonneg v.1]⟩,
        by linarith, by linarith⟩
    cases c
    · exact Or.inr ⟨(⟨i, hi⟩, ⟨v, Or.inl h1⟩), rfl⟩
    · exact Or.inr ⟨(⟨i, hi⟩, ⟨halfInvert v, Or.inr (parabolic_halfInvert_mem_cell h1)⟩),
        (toBody_foot hi true hs).symm⟩

/-! ### The homology of a layer -/

/-- The sheets of a product with a contractible space are contractible. -/
theorem contractibleSpace_preimage_fst {J D : Type*} [TopologicalSpace J] [TopologicalSpace D]
    [ContractibleSpace D] (j : J) : ContractibleSpace (Prod.fst ⁻¹' {j} : Set (J × D)) := by
  let e : (Prod.fst ⁻¹' {j} : Set (J × D)) ≃ₜ D :=
    { toFun := fun x => x.1.2
      invFun := fun d => ⟨(j, d), rfl⟩
      left_inv := fun x => Subtype.ext (Prod.ext x.2.symm rfl)
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact e.contractibleSpace

/-- The 4-manifold of a layer is the union of the part outside the feet and of the shells. -/
theorem exists_isMayerVietorisSquare (ha : -1 ≤ a) (hb : b ≤ 1) :
    ∃ (ja : C(outerPart t a b, (layer t a b).Body))
      (jb : C(Fin t × shellPart a b, (layer t a b).Body)),
      (layerMap t ha hb).comp ja = outerMap ha hb ∧ (layerMap t ha hb).comp jb = shellMap t a b ∧
      SingularHomology.IsMayerVietorisSquare (TopCat.ofHom (collarOuter t a b))
        (TopCat.ofHom (collarShell t a b)) (TopCat.ofHom ja) (TopCat.ofHom jb) := by
  refine SingularHomology.IsMayerVietorisSquare.exists_of_isOpenEmbedding
    (isOpenEmbedding_layerMap ha hb).isEmbedding ?_ (isOpenEmbedding_outerMap ha hb)
    isOpenEmbedding_shellMap (outerMap_collarOuter ha hb) (exists_collar_of_eq ha hb)
    (range_outerMap_union ha hb)
  exact .of_comp (collarOuter t a b).continuous continuous_subtype_val
    isOpenEmbedding_collar.isEmbedding

universe v

variable {R : Type v} [CommRing R] (M : ModuleCat.{v} R)

/-- The 4-manifold of a layer has no homology from the second degree on. -/
theorem subsingleton_homology (ha : -1 ≤ a) (ha' : a ≤ 0) (hb' : 0 ≤ b) (hb : b ≤ 1)
    (hab : a < b) (n : ℕ) : Subsingleton
      (((singularHomologyFunctor (ModuleCat.{v} R) (n + 2)).obj M).obj
        (TopCat.of (layer t a b).Body)) := by
  obtain ⟨ja, jb, -, -, h⟩ := exists_isMayerVietorisSquare (t := t) ha hb
  have := contractibleSpace_outerPart (t := t) hab
  have := contractibleSpace_shellPart ha' hb' hab
  have := contractibleSpace_collarPart ha' hb' hab
  exact h.subsingleton_of_sheets M (ℓB := Prod.fst) (ℓ := Prod.fst) continuous_fst
    contractibleSpace_preimage_fst continuous_fst contractibleSpace_preimage_fst n

/-- The first homology of the 4-manifold of a layer with `t` handles embeds in the functions on the
set of handles. -/
theorem exists_injective_homology (ha : -1 ≤ a) (ha' : a ≤ 0) (hb' : 0 ≤ b) (hb : b ≤ 1)
    (hab : a < b) : ∃ f : ((singularHomologyFunctor (ModuleCat.{v} R) 1).obj M).obj
        (TopCat.of (layer t a b).Body) →ₗ[R] (Fin t → M), Injective f := by
  obtain ⟨ja, jb, -, -, h⟩ := exists_isMayerVietorisSquare (t := t) ha hb
  have := contractibleSpace_outerPart (t := t) hab
  have := contractibleSpace_shellPart ha' hb' hab
  have := contractibleSpace_collarPart ha' hb' hab
  exact h.exists_injective_of_sheets M (ℓB := Prod.fst) (ℓ := Prod.fst) continuous_fst
    contractibleSpace_preimage_fst continuous_fst contractibleSpace_preimage_fst fun _ => rfl

/-- The inclusion of the 4-manifold of a thin layer in that of the thick layer is injective on the
first homology. -/
theorem injective_homology_layerMap (ha : -1 ≤ a) (ha' : a ≤ 0) (hb' : 0 ≤ b) (hb : b ≤ 1)
    (hab : a < b) : Injective (((singularHomologyFunctor (ModuleCat.{v} R) 1).obj M).map
      (TopCat.ofHom (layerMap t ha hb))).hom := by
  obtain ⟨ja, jb, hja, hjb, h⟩ := exists_isMayerVietorisSquare (t := t) ha hb
  obtain ⟨ja', jb', hja', hjb', h'⟩ :=
    exists_isMayerVietorisSquare (t := t) (a := -1) (b := 1) le_rfl le_rfl
  have hid : layerMap t (a := -1) (b := 1) le_rfl le_rfl = ContinuousMap.id _ := by
    ext x
    obtain ⟨x, rfl⟩ := Region.surjective_toBody _ x
    exact congrArg _ (Subtype.ext (thicken_id x.1))
  rw [hid, ContinuousMap.id_comp] at hja' hjb'
  subst hja' hjb'
  have := contractibleSpace_outerPart (t := t) hab
  have := contractibleSpace_shellPart ha' hb' hab
  have := contractibleSpace_collarPart ha' hb' hab
  have := contractibleSpace_collarPart (a := -1) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  have hA : outerPart t a b ⊆ outerPart t (-1) 1 := fun x hx =>
    ⟨⟨ha.trans_lt hx.1.1, hx.1.2.trans_le hb⟩, hx.2⟩
  have hP : collarPart a b ⊆ collarPart (-1) 1 := fun x hx => by
    have h1 := parabolic_mem_cell.1 hx
    exact parabolic_mem_cell.2 ⟨h1.1, by linarith [h1.2.1], by linarith [h1.2.2]⟩
  have hB : shellPart a b ⊆ shellPart (-1) 1 := fun x hx => by
    refine hx.imp (fun hx => ?_) fun hx => ?_ <;> have h1 := parabolic_mem_cell.1 hx <;>
    exact parabolic_mem_cell.2 ⟨h1.1, by nlinarith [h1.2.1, h1.1.1], by nlinarith [h1.2.2, h1.1.1]⟩
  refine h.injective_map M h' (h.δ_injective M 0
    (subsingleton_singularHomology_of_contractibleSpace M one_ne_zero _)
    (subsingleton_singularHomology_of_contractibleSpace_fibres M (ℓ := Prod.fst) continuous_fst
      contractibleSpace_preimage_fst one_ne_zero))
    (TopCat.ofHom ((ContinuousMap.id _).prodMap ⟨inclusion hP, continuous_inclusion hP⟩))
    (TopCat.ofHom ⟨inclusion hA, continuous_inclusion hA⟩)
    (TopCat.ofHom ((ContinuousMap.id _).prodMap ⟨inclusion hB, continuous_inclusion hB⟩)) _
    rfl rfl (congrArg TopCat.ofHom hja) (congrArg TopCat.ofHom hjb)
    (injective_map_of_pathConnectedSpace_fibres M (ℓ := Prod.fst) (ℓ' := Prod.fst) continuous_fst
      (fun j => have := contractibleSpace_preimage_fst (D := collarPart a b) j; inferInstance)
      continuous_fst
      (fun j => have := contractibleSpace_preimage_fst (D := collarPart (-1) 1) j; inferInstance)
      injective_id fun _ => rfl)

end FurtherNotions.RelativeHandlebody.Layer

end
