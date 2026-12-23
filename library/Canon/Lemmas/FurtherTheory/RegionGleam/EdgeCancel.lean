/-
The difference of the turnings of two line fields on a side of a triangle, in two charts.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.LiftProduct
import Canon.Lemmas.FurtherTheory.RegionGleam.SideLabels
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Two line fields on a side of a triangle

Read in two sheet charts round a triangle, the turnings of two line fields along one side, closed
up by bridges to common points, have the same difference when multiplied by the sign of the
triangle in the chart.

## Main results

* `FurtherTheory.RegionGleam.IsSheetChart.exists_side_interior`: sides off the boundary.
* `FurtherTheory.RegionGleam.IsSheetChart.exists_side_boundary`: sides from a boundary point.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex
open Complex (triangleDet segTurn)

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

section Triangles

open Complex

/-- The affine map with given values at the standard triangle. -/
theorem exists_affineMap_zero_one_I (u v w : ℂ) :
    ∃ b : ℂ →ᵃ[ℝ] ℂ, b 0 = u ∧ b 1 = v ∧ b I = w ∧ LinearMap.det b.linear = triangleDet u v w := by
  let L : ℂ →ₗ[ℝ] ℂ :=
    reLm.smulRight (v - u) + imLm.smulRight (w - u)
  let b : ℂ →ᵃ[ℝ] ℂ := L.toAffineMap + AffineMap.const ℝ ℂ u
  have h0 : b 0 = u ∧ b 1 = v ∧ b I = w := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [b, L]
  refine ⟨b, h0.1, h0.2.1, h0.2.2, ?_⟩
  have h := triangleDet_map b 0 1 I
  rw [h0.1, h0.2.1, h0.2.2] at h
  rw [h]
  simp [triangleDet]

/-- The centroid of a triangle with area is an inner point. -/
theorem centroid_mem_interior {u v w : ℂ} (h : triangleDet u v w ≠ 0) :
    (1 / 3 : ℝ) • u + (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w ∈ interior (convexHull ℝ {u, v, w}) := by
  obtain ⟨b, h0, h1, hI, hdet⟩ := exists_affineMap_zero_one_I u v w
  have hb : Function.Surjective b.linear :=
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (hdet ▸ h)))).2
  have hbo : IsOpenMap b := b.isOpenMap_linear_iff.1
    (b.linear.isOpenMap_of_finiteDimensional hb)
  set S : Set ℂ := {z | 0 < z.re} ∩ {z | 0 < z.im} ∩ {z | z.re + z.im < 1}
  have hS : IsOpen S :=
    ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_const continuous_im)).inter
        (isOpen_lt (continuous_re.add continuous_im) continuous_const)
  have hdec : ∀ z : ℂ, b z = (1 - z.re - z.im) • u + z.re • v + z.im • w := fun z => by
    have e : z = z.re • (1 - 0 : ℂ) + z.im • (I - 0) + 0 := by apply Complex.ext <;> simp
    conv_lhs => rw [e]
    rw [← vadd_eq_add (_ + _) (0 : ℂ), b.map_vadd, map_add, map_smul, map_smul]
    simp only [← vsub_eq_sub, b.linearMap_vsub, h0, h1, hI]
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  refine mem_interior.2 ⟨b '' S, ?_, hbo S hS, ⟨⟨1 / 3, 1 / 3⟩, by norm_num [S], ?_⟩⟩
  · rintro _ ⟨z, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    simp only [mem_ofPred_eq] at h1 h2 h3
    have := (convex_convexHull ℝ ({u, v, w} : Set ℂ)).sum_mem (t := Finset.univ)
      (w := ![1 - z.re - z.im, z.re, z.im]) (z := ![u, v, w])
      (fun i _ => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_three]; ring)
      fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp)
    simpa [hdec, Fin.sum_univ_three] using this
  · rw [hdec]
    norm_num

/-- Triangles with area correspond by affine maps. -/
theorem exists_affineMap_of_det {u v w : ℂ} (h : triangleDet u v w ≠ 0) (u' v' w' : ℂ) :
    ∃ b : ℂ →ᵃ[ℝ] ℂ, b u = u' ∧ b v = v' ∧ b w = w' := by
  obtain ⟨b, h0, h1, hI, hdet⟩ := exists_affineMap_zero_one_I u v w
  obtain ⟨b', h0', h1', hI', -⟩ := exists_affineMap_zero_one_I u' v' w'
  have hb : Function.Bijective b := b.linear_bijective_iff.1
    ((Module.End.isUnit_iff _).1 ((LinearMap.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 (hdet ▸ h))))
  let e := AffineEquiv.ofBijective hb
  have he : ∀ z, e.symm (b z) = z := fun z => e.symm_apply_apply z
  refine ⟨b'.comp e.symm.toAffineMap, ?_, ?_, ?_⟩
  · rw [← h0, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, he, h0']
  · rw [← h1, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, he, h1']
  · rw [← hI, AffineMap.comp_apply, AffineEquiv.coe_toAffineMap, he, hI']

end Triangles

/-- The sign of a number is multiplicative against a unit. -/
theorem sign_det_mul {d D : ℝ} (hd : d ≠ 0) :
    Real.sign (d * D) = (if 0 < d then 1 else -1) * Real.sign D := by
  rcases hd.lt_or_gt with h | h
  · rw [if_neg h.not_gt]
    rcases lt_trichotomy D 0 with h' | h' | h'
    · rw [Real.sign_of_pos (mul_pos_of_neg_of_neg h h'), Real.sign_of_neg h']; norm_num
    · simp [h']
    · rw [Real.sign_of_neg (mul_neg_of_neg_of_pos h h'), Real.sign_of_pos h']; norm_num
  · rw [if_pos h]
    rcases lt_trichotomy D 0 with h' | h' | h'
    · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg h h'), Real.sign_of_neg h']; norm_num
    · simp [h']
    · rw [Real.sign_of_pos (mul_pos h h'), Real.sign_of_pos h']; norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] {k : ℕ}
  {W : SimplicialComplex ℝ E} {ω : W.Orientation 4} {X : Set E} {x₀ : E}
  {C : SimplicialComplex ℝ (Fin k → ℝ)} {f : (Fin k → ℝ) → E}
  {g g' : (Fin 4 → ℝ) → E} {κ κ' : Fin 3} {O O' : Set E} {N N' : Set (Fin k → ℝ)}
  {v w x : Fin k → ℝ} {a a' : (Fin k → ℝ) →ᴬ[ℝ] ℂ}

/-- The signed area of a triangle of the surface in a chart. -/
def paramDet {E : Type*} {k : ℕ} (g : (Fin 4 → ℝ) → E) (f : (Fin k → ℝ) → E)
    (v w x : Fin k → ℝ) : ℝ :=
  triangleDet (sheetParam g f v) (sheetParam g f w) (sheetParam g f x)

/-- The part of a triangle next to a side. -/
def sidePart {k : ℕ} (v w x : Fin k → ℝ) : Set (Fin k → ℝ) :=
  convexHull ℝ {v, w, (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w + (1 / 3 : ℝ) • x}

/-- Bridges stay bridges in a larger set. -/
theorem IsBridge.mono {F : Type*} [TopologicalSpace F] {U V Y : Set F} {π : Sym2 F} {c : F}
    {p q : unitInterval → F} (h : IsBridge U Y π c p q) (hUV : U ⊆ V) : IsBridge V Y π c p q :=
  { h with mem := fun t => ⟨⟨hUV (h.mem t).1.1, (h.mem t).1.2⟩, hUV (h.mem t).2.1, (h.mem t).2.2⟩ }

/-- The part lies in the triangle. -/
theorem sidePart_subset : sidePart v w x ⊆ convexHull ℝ {v, w, x} := by
  refine convexHull_min ?_ (convex_convexHull ℝ _)
  rintro z (rfl | rfl | rfl)
  · exact subset_convexHull ℝ _ (by simp)
  · exact subset_convexHull ℝ _ (by simp)
  · have := (convex_convexHull ℝ ({v, w, x} : Set (Fin k → ℝ))).sum_mem (t := Finset.univ)
      (w := ![(1 / 3 : ℝ), 1 / 3, 1 / 3]) (z := ![v, w, x])
      (fun i _ => by fin_cases i <;> simp) (by simp [Fin.sum_univ_three]; norm_num)
      fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simp)
    simpa [Fin.sum_univ_three] using this

/-- The side lies in the part. -/
theorem segment_subset_sidePart : segment ℝ v w ⊆ sidePart v w x :=
  segment_subset_convexHull (by simp) (by simp)

/-- Affine maps equal at the corners are equal on the triangle. -/
theorem eqOn_triangle {b b' : (Fin k → ℝ) →ᵃ[ℝ] ℂ} (hv : b v = b' v) (hw : b w = b' w)
    (hx : b x = b' x) : EqOn b b' (convexHull ℝ {v, w, x}) := by
  refine convexHull_min (t := {z | b z = b' z}) ?_ fun p hp q hq s t _ _ hst => ?_
  · rintro z (rfl | rfl | rfl) <;> assumption
  · show b _ = b' _
    rw [Convex.combo_affine_apply hst, Convex.combo_affine_apply hst, hp, hq]

/-- **A side part in two charts.**  It has a convex image with a given inner point, and the
charts differ on it by an affine map that multiplies the signs of the triangle. -/
theorem IsSheetChart.exists_sidePart (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (hind : AffineIndependent ℝ ![v, w, x])
    (hsub : convexHull ℝ {v, w, x} ⊆ N ∩ N')
    (ha : EqOn (sheetParam g f) a (convexHull ℝ {v, w, x}))
    (ha' : EqOn (sheetParam g' f) a' (convexHull ℝ {v, w, x})) :
    IsCompact (sidePart v w x) ∧ Convex ℝ (sheetParam g f '' sidePart v w x) ∧
      (∃ z₀ ∈ sidePart v w x, z₀ ≠ v ∧
        sheetParam g f z₀ ∈ interior (sheetParam g f '' sidePart v w x)) ∧
      ∃ b : ℂ →ᵃ[ℝ] ℂ, LinearMap.det b.linear ≠ 0 ∧
        (∀ z ∈ sidePart v w x, sheetParam g' f z = b (sheetParam g f z)) ∧
        paramDet g' f v w x = LinearMap.det b.linear * paramDet g f v w x := by
  classical
  set c : Fin k → ℝ := (1 / 3 : ℝ) • v + (1 / 3 : ℝ) • w + (1 / 3 : ℝ) • x with hcdef
  set T := convexHull ℝ ({v, w, x} : Set (Fin k → ℝ))
  have hmem : v ∈ T ∧ w ∈ T ∧ x ∈ T ∧ c ∈ T :=
    ⟨subset_convexHull ℝ _ (by simp), subset_convexHull ℝ _ (by simp),
      subset_convexHull ℝ _ (by simp), sidePart_subset (subset_convexHull ℝ _ (by simp [c]))⟩
  have hdet : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {N : Set (Fin k → ℝ)}
      {a : (Fin k → ℝ) →ᴬ[ℝ] ℂ}, IsSheetChart ω X C f g κ O N → T ⊆ N →
      EqOn (sheetParam g f) a T → paramDet g f v w x ≠ 0 := fun {g κ O N a} hc hT ha => by
    rw [paramDet, ha hmem.1, ha hmem.2.1, ha hmem.2.2.1]
    exact Complex.triangleDet_ne_zero_of_injOn (a := (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ)) hind
      ((hc.injOn_param.mono hT).congr ha)
  have hD := hdet hc (hsub.trans inter_subset_left) ha
  have hD' := hdet hc' (hsub.trans inter_subset_right) ha'
  obtain ⟨b, hbv, hbw, hbx⟩ := exists_affineMap_of_det hD
    (sheetParam g' f v) (sheetParam g' f w) (sheetParam g' f x)
  have heq : ∀ z ∈ T, sheetParam g' f z = b (sheetParam g f z) := fun z hz => by
    rw [ha' hz, ha hz]
    exact (eqOn_triangle (b := (a' : (Fin k → ℝ) →ᵃ[ℝ] ℂ))
      (b' := b.comp (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ))
      (by simp [← ha hmem.1, hbv, ← ha' hmem.1]) (by simp [← ha hmem.2.1, hbw, ← ha' hmem.2.1])
      (by simp [← ha hmem.2.2.1, hbx, ← ha' hmem.2.2.1])) hz
  have himg : sheetParam g f '' sidePart v w x = convexHull ℝ {a v, a w, a c} := by
    rw [image_congr fun z hz => ha (sidePart_subset hz), sidePart,
      show (a : (Fin k → ℝ) → ℂ) = (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ) from rfl, AffineMap.image_convexHull]
    simp [image_insert_eq, c]
  have hac : a c = (1 / 3 : ℝ) • a v + (1 / 3 : ℝ) • a w + (1 / 3 : ℝ) • a x := by
    have e : c = (1 / 3 : ℝ) • ((w - v) + (x - v)) + v := by rw [hcdef]; module
    rw [e, ← vadd_eq_add ((1 / 3 : ℝ) • _) v, show a ((1 / 3 : ℝ) • ((w - v) + (x - v)) +ᵥ v) =
      (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ).linear ((1 / 3 : ℝ) • ((w - v) + (x - v))) +ᵥ a v from
        (a : (Fin k → ℝ) →ᵃ[ℝ] ℂ).map_vadd v _, map_smul, map_add]
    simp only [← vsub_eq_sub, AffineMap.linearMap_vsub]
    simp only [vsub_eq_sub, vadd_eq_add, ContinuousAffineMap.coe_toAffineMap]
    module
  have hDc : triangleDet (a v) (a w) (a c) ≠ 0 := by
    have e : triangleDet (a v) (a w) (a c) = (1 / 3) * triangleDet (a v) (a w) (a x) := by
      simp [Complex.triangleDet_eq, hac]
      ring
    rw [e, ← ha hmem.1, ← ha hmem.2.1, ← ha hmem.2.2.1]
    exact mul_ne_zero (by norm_num) hD
  refine ⟨(((finite_singleton _).insert _).insert _).isCompact_convexHull (𝕜 := ℝ),
    himg ▸ convex_convexHull ℝ _, ?_, b, fun hb0 => hD' ?_,
    fun z hz => heq z (sidePart_subset hz), ?_⟩
  · have hint := centroid_mem_interior hDc
    rw [← himg] at hint
    obtain ⟨z₀, hz₀, he₀⟩ := interior_subset hint
    refine ⟨z₀, hz₀, fun hzv => hDc ?_, he₀ ▸ hint⟩
    subst hzv
    rw [ha (sidePart_subset hz₀)] at he₀
    have h1 := congrArg Complex.re he₀
    have h2 := congrArg Complex.im he₀
    simp at h1 h2
    rw [Complex.triangleDet_eq]
    linear_combination 3 * ((a c).re - (a z₀).re) * h2 - 3 * ((a c).im - (a z₀).im) * h1
  · rw [paramDet, ← hbv, ← hbw, ← hbx, Complex.triangleDet_map, hb0, zero_mul]
  · rw [paramDet, ← hbv, ← hbw, ← hbx, Complex.triangleDet_map, paramDet]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E] in
/-- The turning of a segment is that of a lift. -/
theorem segTurn_pairProduct_eq {P : (Fin k → ℝ) → ℝ → Sym2 E} {s : ℝ}
    {α β : unitInterval → E}
    (h : ∀ t : unitInterval, P ((1 - (t : ℝ)) • v + (t : ℝ) • w) s = s(α t, β t)) :
    segTurn (fun z => pairProduct g (P z s)) v w = bridgeTurn g α β := by
  rw [Complex.segTurn, bridgeTurn]
  congr 2
  funext t
  simp only [AffineMap.lineMap_apply_module, h t, pairProduct_mk]

variable {P : Bool → (Fin k → ℝ) → ℝ → Sym2 E}

/-- The difference of the turnings of two line fields on a side, closed up by bridges. -/
def bridgedTurn {E : Type*} (g : (Fin 4 → ℝ) → E) (T : Bool → ℝ)
    (p q p' q' : Bool → unitInterval → E) : ℝ :=
  T true + bridgeTurn g (p' true) (q' true) - bridgeTurn g (p true) (q true) -
    (T false + bridgeTurn g (p' false) (q' false) - bridgeTurn g (p false) (q false))

/-- **A side off the boundary in two charts.** -/
theorem IsSheetChart.exists_side_interior (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hind : AffineIndependent ℝ ![v, w, x]) (hsub : convexHull ℝ {v, w, x} ⊆ N ∩ N')
    (ha : EqOn (sheetParam g f) a (convexHull ℝ {v, w, x}))
    (ha' : EqOn (sheetParam g' f) a' (convexHull ℝ {v, w, x}))
    (hAB : Disjoint (sidePart v w x) (C.boundary 2).space)
    (hP : ∀ j, ∀ z ∈ segment ℝ v w,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z) :
    ∃ U : Set E, U ∈ 𝓝[W.space] f v ∧ U ∈ 𝓝[W.space] f w ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ (cv cw : E) (p q p' q' : Bool → unitInterval → E),
        (∀ j, IsBridge U X (P j v s) cv (p j) (q j)) →
        (∀ j, IsBridge U X (P j w s) cw (p' j) (q' j)) →
        Real.sign (paramDet g' f v w x) *
            bridgedTurn g' (fun j => segTurn (fun z => pairProduct g' (P j z s)) v w) p q p' q' =
          Real.sign (paramDet g f v w x) *
            bridgedTurn g (fun j => segTurn (fun z => pairProduct g (P j z s)) v w) p q p' q' := by
  classical
  obtain ⟨hA, hAc, ⟨z₀, hz₀, -, hint⟩, b, hb, hparam, hdet⟩ :=
    hc.exists_sidePart hc' hind hsub ha ha'
  obtain ⟨U, R, hU, hlaw⟩ := hc.exists_edge_interior hc' h hA (sidePart_subset.trans hsub) hAc hAB
    hz₀ hint b hb hparam
  have hseg : segment ℝ v w ⊆ sidePart v w x := segment_subset_sidePart
  have hvs : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hsC : segment ℝ v w ⊆ C.space :=
    (hseg.trans (sidePart_subset.trans hsub)).trans (inter_subset_left.trans hc.subset)
  refine ⟨U, hU v (hseg (left_mem_segment ℝ v w)), hU w (hseg (right_mem_segment ℝ v w)), ?_⟩
  filter_upwards [eventually_lifts hvs hsC (hP true), eventually_lifts hvs hsC (hP false),
    eventually_pair_forall hvs hsC (hP true) (p := fun _ e => e ∈ U)
      fun z hz => tendsto_snd.eventually (hU z (hseg hz)),
    eventually_pair_forall hvs hsC (hP false) (p := fun _ e => e ∈ U)
      fun z hz => tendsto_snd.eventually (hU z (hseg hz))]
    with s hl₁ hl₀ hm₁ hm₀ cv cw p q p' q' hp hp'
  have hkey : ∀ j, segTurn (fun z => pairProduct g' (P j z s)) v w +
      bridgeTurn g' (p' j) (q' j) - bridgeTurn g' (p j) (q j) =
      (if 0 < LinearMap.det b.linear then 1 else -1 : ℝ) *
        (segTurn (fun z => pairProduct g (P j z s)) v w +
          bridgeTurn g (p' j) (q' j) - bridgeTurn g (p j) (q j)) + R cv cw := by
    intro j
    obtain ⟨α, β, hα, hβ, he⟩ := exists_lift_segment (P := P j) (subset_rfl : segment ℝ v w ⊆ _)
      (by cases j <;> assumption)
    rw [segTurn_pairProduct_eq he, segTurn_pairProduct_eq he]
    refine hlaw α β hα hβ (fun t => ?_) cv cw _ _ _ _
      (by rw [← he 0]; simpa using hp j) (by rw [← he 1]; simpa using hp' j)
    have hz : (1 - (t : ℝ)) • v + (t : ℝ) • w ∈ segment ℝ v w :=
      ⟨1 - (t : ℝ), t, sub_nonneg.2 t.2.2, t.2.1, by ring, rfl⟩
    have hm : ∀ e ∈ P j ((1 - (t : ℝ)) • v + (t : ℝ) • w) s, e ∈ U ∧ e ∉ X := fun e he' => by
      have := (show ∀ z ∈ segment ℝ v w, ∀ e ∈ P j z s,
        e ∈ U ∧ e ∈ W.space ∧ (e ∈ X ↔ z ∈ (C.boundary 2).space) by
          cases j <;> assumption) _ hz e he'
      exact ⟨this.1, fun hX => disjoint_left.1 hAB (hseg hz) (this.2.2.1 hX)⟩
    exact ⟨hm _ (he t ▸ Sym2.mem_mk_left _ _), hm _ (he t ▸ Sym2.mem_mk_right _ _)⟩
  have hsq : ∀ {d : ℝ}, (if 0 < d then 1 else -1 : ℝ) * (if 0 < d then 1 else -1) = 1 :=
    fun {d} => by split <;> norm_num
  rw [bridgedTurn, bridgedTurn, hkey true, hkey false, hdet, sign_det_mul hb]
  linear_combination (Real.sign (paramDet g f v w x) *
    (segTurn (fun z => pairProduct g (P true z s)) v w + bridgeTurn g (p' true) (q' true) -
      bridgeTurn g (p true) (q true) - (segTurn (fun z => pairProduct g (P false z s)) v w +
        bridgeTurn g (p' false) (q' false) - bridgeTurn g (p false) (q false)))) *
    (hsq (d := LinearMap.det b.linear))

/-- **A side from a boundary point in two charts.** -/
theorem IsSheetChart.exists_side_boundary (hc : IsSheetChart ω X C f g κ O N)
    (hc' : IsSheetChart ω X C f g' κ' O' N') (h : IsCutSurface X (regionAt X x₀) C f)
    (hind : AffineIndependent ℝ ![v, w, x]) (hsub : convexHull ℝ {v, w, x} ⊆ N ∩ N')
    (ha : EqOn (sheetParam g f) a (convexHull ℝ {v, w, x}))
    (ha' : EqOn (sheetParam g' f) a' (convexHull ℝ {v, w, x}))
    (hv : v ∈ (C.boundary 2).space) (hAB : sidePart v w x ∩ (C.boundary 2).space ⊆ {v})
    (hwv : w ≠ v)
    (hP : ∀ j, ∀ z ∈ segment ℝ v w,
      IsPushOffAt W.space X C.space (C.boundary 2).space f (P j) z)
    {M M' : Set (Fin k → ℝ)} (hM : M ∈ 𝓝[C.space] v) (hM' : M' ∈ 𝓝[C.space] v)
    (hsM : segment ℝ v w ⊆ M) (hsM' : segment ℝ v w ⊆ M') {ε ε' : ℝ}
    {l₁ l₂ l₁' l₂' : Bool → (Fin k → ℝ) × ℝ → Fin 4 → ℝ}
    (hl : ∀ j, IsSideLift C f (P j) g κ M ε (l₁ j) (l₂ j))
    (hl' : ∀ j, IsSideLift C f (P j) g' κ' M' ε' (l₁' j) (l₂' j)) :
    ∃ U : Set E, U ∈ 𝓝[W.space] f w ∧ ∀ᶠ s in 𝓝[>] (0 : ℝ),
      ∀ (c : E) (p q : Bool → unitInterval → E), (∀ j, IsBridge U X (P j w s) c (p j) (q j)) →
        Real.sign (paramDet g' f v w x) *
            (segTurn (liftProduct κ' (l₁' true) (l₂' true) s) v w +
                bridgeTurn g' (p true) (q true) -
              (segTurn (liftProduct κ' (l₁' false) (l₂' false) s) v w +
                bridgeTurn g' (p false) (q false))) =
          Real.sign (paramDet g f v w x) *
            (segTurn (liftProduct κ (l₁ true) (l₂ true) s) v w + bridgeTurn g (p true) (q true) -
              (segTurn (liftProduct κ (l₁ false) (l₂ false) s) v w +
                bridgeTurn g (p false) (q false))) := by
  classical
  obtain ⟨hA, hAc, ⟨z₀, hz₀, hz₀v, hint⟩, b, hb, hparam, hdet⟩ :=
    hc.exists_sidePart hc' hind hsub ha ha'
  have hAN := (sidePart_subset (v := v) (w := w) (x := x)).trans hsub
  have hseg : segment ℝ v w ⊆ sidePart v w x := segment_subset_sidePart
  have hvA := hseg (left_mem_segment ℝ v w)
  have hwA := hseg (right_mem_segment ℝ v w)
  have hnotB : ∀ {z}, z ∈ sidePart v w x → z ≠ v → z ∉ (C.boundary 2).space :=
    fun hz hne hzB => hne (hAB ⟨hz, hzB⟩)
  obtain ⟨η, hη, hmatch⟩ := hc.exists_sidesMatch hc' h (hAN hvA).1 (hAN hvA).2 hv
  have hη' : η = 1 ∨ η = -1 := abs_eq (zero_le_one (α := ℝ)) |>.1 hη
  obtain ⟨U, V₁, V₂, hU, hV₁, hV₂, hlaw⟩ := hc.exists_edge_boundary hc' h hη' hA hAN hAc
    (fun z hz => by
      by_cases hzv : z = v
      · exact hzv ▸ hmatch
      · exact hc.sidesMatch_of_notMem_boundary hc' h (hAN hz).1 (hAN hz).2 (hnotB hz hzv) η)
    hz₀ hvA hwA (hnotB hz₀ hz₀v) hv (hnotB hwA hwv) hint b hb hparam
  have hvs : IsCompact (segment ℝ v w) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  have hsC : segment ℝ v w ⊆ C.space :=
    (hseg.trans hAN).trans (inter_subset_left.trans hc.subset)
  have hall : ∀ j, ∀ᶠ s in 𝓝[>] (0 : ℝ), (∀ z ∈ segment ℝ v w, ∀ e ∈ P j z s,
      e ∈ U ∧ e ∈ O ∧ e ∈ O') ∧ (∀ z ∈ ({v} : Set (Fin k → ℝ)), ∀ e ∈ P j z s,
        e ∈ V₁ ∧ e ∈ W.space ∧ e ∈ X) ∧ (∀ z ∈ segment ℝ v w, ∀ e ∈ P j z s, e ∈ W.space) ∧
      (∀ z ∈ segment ℝ v w, ¬(P j z s).IsDiag) ∧ s ∈ Ioc 0 ε ∧ s ∈ Ioc 0 ε' ∧
      ((η = 1 ∧ g' (l₁' j (v, s)) = g (l₁ j (v, s)) ∧ g' (l₂' j (v, s)) = g (l₂ j (v, s))) ∨
        (η = -1 ∧ g' (l₁' j (v, s)) = g (l₂ j (v, s)) ∧
          g' (l₂' j (v, s)) = g (l₁ j (v, s)))) := by
    intro j
    obtain ⟨δ₀, hδ₀, hd⟩ := exists_not_isDiag_near (hP j v (left_mem_segment ℝ v w))
    obtain ⟨δ, hδ, hlab⟩ := hc.exists_labels hc' h (hl j) (hl' j) hM hM' (hAN hvA).1 (hAN hvA).2
      hv hη' hmatch hδ₀ hd
    filter_upwards [eventually_pair_forall hvs hsC (hP j)
        (p := fun _ e => e ∈ U ∧ e ∈ O ∧ e ∈ O') fun z hz => tendsto_snd.eventually
          (Eventually.and (hU z (hseg hz)) (Eventually.and
            (mem_nhdsWithin_of_mem_nhds
              (hc.patch.isOpen.mem_nhds (hc.mem z (hAN (hseg hz)).1).1.1))
            (mem_nhdsWithin_of_mem_nhds
              (hc'.patch.isOpen.mem_nhds (hc'.mem z (hAN (hseg hz)).2).1.1)))),
      eventually_pair_forall (isCompact_singleton (x := v))
        (singleton_subset_iff.2 (hsC (left_mem_segment ℝ v w)))
        (fun z hz => hP j z (mem_singleton_iff.1 hz ▸ left_mem_segment ℝ v w))
        (p := fun _ e => e ∈ V₁)
        (fun z hz => tendsto_snd.eventually (mem_singleton_iff.1 hz ▸ hV₁)),
      eventually_not_isDiag hvs hsC (hP j), Ioc_mem_nhdsGT (hl j).pos, Ioc_mem_nhdsGT (hl' j).pos,
      Ioc_mem_nhdsGT hδ] with s h1 h2 h3 h4 h5 h6
    exact ⟨fun z hz e he => (h1 z hz e he).1, fun z hz e he => ⟨(h2 z hz e he).1,
      (h2 z hz e he).2.1, (h2 z hz e he).2.2.2 (mem_singleton_iff.1 hz ▸ hv)⟩,
      fun z hz e he => (h1 z hz e he).2.1, h3, h4, h5, hlab s h6⟩
  refine ⟨V₂, hV₂, ?_⟩
  filter_upwards [eventually_all.2 hall] with s hs c p q hpq
  let γ : unitInterval → Fin k → ℝ := fun t => AffineMap.lineMap v w (t : ℝ)
  have hγ : ∀ t, γ t ∈ segment ℝ v w := fun t => by
    rw [segment_eq_image_lineMap]; exact mem_image_of_mem _ t.2
  have hγc : Continuous γ := AffineMap.lineMap_continuous.comp continuous_subtype_val
  have hγ0 : γ 0 = v := by simp [γ]
  have hγ1 : γ 1 = w := by simp [γ]
  let π : Bool → unitInterval → E := fun j t => g (l₁ j (γ t, s))
  let π' : Bool → unitInterval → E := fun j t => g (l₂ j (γ t, s))
  let α' : Bool → unitInterval → E := fun j t => g' (l₁' j (γ t, s))
  let β' : Bool → unitInterval → E := fun j t => g' (l₂' j (γ t, s))
  have hcont : ∀ {g : (Fin 4 → ℝ) → E} {κ : Fin 3} {O : Set E} {M : Set (Fin k → ℝ)} {ε : ℝ}
      {j : Bool} {a b : (Fin k → ℝ) × ℝ → Fin 4 → ℝ}, IsSidePatch ω X g κ O →
      IsSideLift C f (P j) g κ M ε a b → segment ℝ v w ⊆ M → s ∈ Ioc 0 ε →
      (Continuous fun t => g (a (γ t, s))) ∧ Continuous fun t => g (b (γ t, s)) :=
    fun hp hl hsM hs' =>
      ⟨hp.isPositive.1.continuousOn.comp_continuous (hl.continuousOn_fst.comp_continuous
        (hγc.prodMk continuous_const) fun t => ⟨hsM (hγ t), hs'.1.le, hs'.2⟩)
        fun t => (hl.mem_cube (hsM (hγ t)) ⟨hs'.1.le, hs'.2⟩).1,
      hp.isPositive.1.continuousOn.comp_continuous (hl.continuousOn_snd.comp_continuous
        (hγc.prodMk continuous_const) fun t => ⟨hsM (hγ t), hs'.1.le, hs'.2⟩)
        fun t => (hl.mem_cube (hsM (hγ t)) ⟨hs'.1.le, hs'.2⟩).2⟩
  have hπ : ∀ j t, P j (γ t) s = s(π j t, π' j t) ∧ P j (γ t) s = s(α' j t, β' j t) := fun j t =>
    ⟨(hl j).eq _ (hsM (hγ t)) s (hs j).2.2.2.2.1, (hl' j).eq _ (hsM' (hγ t)) s (hs j).2.2.2.2.2.1⟩
  have hO : ∀ j t, (π j t ∈ U ∧ π j t ∈ O ∩ W.space ∧ π' j t ∈ U ∧ π' j t ∈ O ∩ W.space) ∧
      α' j t ∈ O' ∩ W.space ∧ β' j t ∈ O' ∩ W.space := fun j t => by
    have hm : ∀ e ∈ P j (γ t) s, e ∈ U ∧ e ∈ O ∩ W.space ∧ e ∈ O' ∩ W.space := fun e he =>
      ⟨((hs j).1 _ (hγ t) e he).1, ⟨((hs j).1 _ (hγ t) e he).2.1, (hs j).2.2.1 _ (hγ t) e he⟩,
        ((hs j).1 _ (hγ t) e he).2.2, (hs j).2.2.1 _ (hγ t) e he⟩
    have e1 := hm _ ((hπ j t).1 ▸ Sym2.mem_mk_left (π j t) (π' j t))
    have e2 := hm _ ((hπ j t).1 ▸ Sym2.mem_mk_right (π j t) (π' j t))
    exact ⟨⟨e1.1, e1.2.1, e2.1, e2.2.1⟩, (hm _ ((hπ j t).2 ▸ Sym2.mem_mk_left _ _)).2.2,
      (hm _ ((hπ j t).2 ▸ Sym2.mem_mk_right _ _)).2.2⟩
  have hlab : ∀ j, η = 1 ∧ α' j = π j ∧ β' j = π' j ∨ η = -1 ∧ α' j = π' j ∧ β' j = π j := by
    intro j
    obtain ⟨c1, c2⟩ := hcont hc.patch (hl j) hsM (hs j).2.2.2.2.1
    obtain ⟨c3, -⟩ := hcont hc'.patch (hl' j) hsM' (hs j).2.2.2.2.2.1
    rcases eq_or_swap (S := (univ : Set unitInterval)) isPreconnected_univ
      c1.continuousOn c2.continuousOn c3.continuousOn
      (fun t _ => (hπ j t).2.symm.trans (hπ j t).1)
      (fun t _ e => (hs j).2.2.2.1 _ (hγ t) ((hπ j t).1 ▸ Sym2.mk_isDiag_iff.2 e))
      with e | e
    all_goals
      have hd : g (l₁ j (v, s)) ≠ g (l₂ j (v, s)) := fun e' => (hs j).2.2.2.1 _
        (left_mem_segment ℝ v w)
        ((hl j).eq v (hsM (left_mem_segment ℝ v w)) s (hs j).2.2.2.2.1 ▸ Sym2.mk_isDiag_iff.2 e')
      have e0 := e 0 (mem_univ _)
      simp only [hγ0] at e0
      rcases (hs j).2.2.2.2.2.2 with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, funext fun t => (e t trivial).1, funext fun t => (e t trivial).2⟩
    · exact absurd (e0.1.symm.trans h2) hd
    · exact absurd (h2.symm.trans e0.1) hd
    · exact Or.inr ⟨h1, funext fun t => (e t trivial).1, funext fun t => (e t trivial).2⟩
  have hval : ∀ j t, sideValue g κ 1 (π j t) ≠ 0 ∧ sideValue g κ (-1) (π' j t) ≠ 0 := fun j t => by
    have hm := hsM (hγ t)
    have hs' := (hs j).2.2.2.2.1
    exact ⟨((hl j).sideValue_lift hc.patch hm ⟨hs'.1.le, hs'.2⟩ 1).1 ▸ ((hl j).ne _ hm s hs').1,
      ((hl j).sideValue_lift hc.patch hm ⟨hs'.1.le, hs'.2⟩ (-1)).2 ▸ ((hl j).ne _ hm s hs').2⟩
  have e := hlaw π π' p q c α' β'
    (fun j t => ⟨(hO j t).1.1, (hval j t).1, (hO j t).1.2.2.1, (hval j t).2⟩)
    (fun j => hcont hc.patch (hl j) hsM (hs j).2.2.2.2.1)
    (fun j => by
      have hm := (hs j).2.1 v (mem_singleton v)
      have he : P j v s = s(π j 0, π' j 0) := hγ0 ▸ (hπ j 0).1
      exact ⟨⟨(hm _ (he ▸ Sym2.mem_mk_left _ _)).1, (hm _ (he ▸ Sym2.mem_mk_left _ _)).2.2⟩,
        (hm _ (he ▸ Sym2.mem_mk_right _ _)).1, (hm _ (he ▸ Sym2.mem_mk_right _ _)).2.2⟩)
    (fun j => (show P j w s = s(π j 1, π' j 1) from hγ1 ▸ (hπ j 1).1) ▸ hpq j) hlab
  have ht : ∀ j, pairTurn g κ (π j) (π' j) = segTurn (liftProduct κ (l₁ j) (l₂ j) s) v w ∧
      pairTurn g' κ' (α' j) (β' j) = segTurn (liftProduct κ' (l₁' j) (l₂' j) s) v w := fun j =>
    ⟨(hl j).pairTurn_segment hc.patch hsM (hs j).2.2.2.2.1
        (hcont hc.patch (hl j) hsM (hs j).2.2.2.2.1).1
        (hcont hc.patch (hl j) hsM (hs j).2.2.2.2.1).2
        (fun t => (hO j t).1.2.1) (fun t => (hO j t).1.2.2.2) (fun t => rfl) fun t => rfl,
      (hl' j).pairTurn_segment hc'.patch hsM' (hs j).2.2.2.2.2.1
        (hcont hc'.patch (hl' j) hsM' (hs j).2.2.2.2.2.1).1
        (hcont hc'.patch (hl' j) hsM' (hs j).2.2.2.2.2.1).2
        (fun t => (hO j t).2.1) (fun t => (hO j t).2.2) (fun t => rfl) fun t => rfl⟩
  rw [(ht true).1, (ht false).1, (ht true).2, (ht false).2] at e
  have hsq : ∀ {d : ℝ}, (if 0 < d then 1 else -1 : ℝ) * (if 0 < d then 1 else -1) = 1 :=
    fun {d} => by split <;> norm_num
  rw [hdet, sign_det_mul hb, e]
  linear_combination (Real.sign (paramDet g f v w x) *
    (segTurn (liftProduct κ (l₁ true) (l₂ true) s) v w + bridgeTurn g (p true) (q true) -
      (segTurn (liftProduct κ (l₁ false) (l₂ false) s) v w + bridgeTurn g (p false) (q false)))) *
    (hsq (d := LinearMap.det b.linear))

end FurtherTheory.RegionGleam

end
