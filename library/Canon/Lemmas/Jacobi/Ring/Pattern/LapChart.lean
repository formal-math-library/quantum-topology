/-
The form of an admissible pattern on the laps of a thin ring.
-/
import Canon.Lemmas.Jacobi.Ring.Limit
import Canon.Lemmas.Jacobi.Ring.Pattern.Reflect

/-!
# Patterns in the coordinates of the laps

The lap `k` over the parameter `u` of the base is the line through `R.shift ((u + 2 π k) / n)`
with the direction of the tangent of the base at `u`.  With laps for the legs that fit a pattern
its coordinates become a parameter on the base for each anchor, heights on the lines for the other
legs and points for the trivalent vertices.  For an admissible pattern its form becomes the form
of the diagram on the points where the lone vertices are on the base and each cluster is on the
lines at the parameter of its anchor.

## Main definitions

* `Jacobi.ThinRing.lapLine`: the lines.
* `Jacobi.ThinRing.Pattern.Clustered`: admissible up to the laps.
* `Jacobi.ThinRing.Pattern.linePoint`: the points of the vertices.
* `Jacobi.ThinRing.Pattern.lapChart`: the coordinates.
* `Jacobi.ThinRing.Pattern.lineDensity`: the form.

## Main results

* `Jacobi.ThinRing.Pattern.edgeValue_lapChart`
* `Jacobi.ThinRing.Pattern.density_lapChart`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter MeasureTheory
open scoped ContDiff Topology

noncomputable section

namespace Jacobi.ThinRing

open Convergence (Config configBasis pairForm pair_involutive mem_iff_pair_notMem)

/-- The lap `k` over the parameter `u` of the base. -/
def lapLine (R : RingData) (k : Fin R.laps) (u : ℝ) : Space :=
  R.shift ((u + 2 * Real.pi * k) / R.laps)

theorem contDiff_lapLine (R : RingData) (k : Fin R.laps) : ContDiff ℝ ∞ (lapLine R k) :=
  R.shift_smooth.comp ((contDiff_id.add contDiff_const).div_const _)

theorem base_add_lap (R : RingData) (u : ℝ) (k : ℕ) :
    R.base (u + 2 * Real.pi * k) = R.base u := by
  rw [mul_comm]
  exact R.base_periodic.nat_mul k u

theorem deriv_base_add_lap (R : RingData) (u : ℝ) (k : ℕ) :
    deriv R.base (u + 2 * Real.pi * k) = deriv R.base u := by
  have h : (fun x => R.base (x + 2 * Real.pi * k)) = R.base := funext fun x => base_add_lap R x k
  conv_rhs => rw [← h, deriv_comp_add_const]

namespace Pattern

variable {R : RingData} {t s : ℕ} (P : Pattern t s R.laps) (col : Fin s → Fin R.laps)

/-- A vertex alone in its cluster. -/
def IsLone (v : Fin t ⊕ Fin s) : Prop := ∀ w, P.anchor w = P.anchor v → w = v

instance (v : Fin t ⊕ Fin s) : Decidable (P.IsLone v) :=
  inferInstanceAs (Decidable (∀ w, P.anchor w = P.anchor v → w = v))

/-- Laps of the legs with the windings of the pattern. -/
def Fits : Prop :=
  ∀ l a, P.anchor (Sum.inr l) = Sum.inr a → P.winding l = ((col l : ℕ) : ℤ) - (col a : ℕ)

/-- The line of the anchor of a vertex. -/
def anchorLine (z : Config t s) (v : Fin t ⊕ Fin s) : Space :=
  Sum.elim (fun _ => 0) (fun a => lapLine R (col a) (z.1 a)) (P.anchor v)

/-- The points of the vertices: lone ones on the base, clusters on the lines at their anchor. -/
def linePoint (z : Config t s) (v : Fin t ⊕ Fin s) : Space :=
  if P.IsLone v then Diagram.knotPosition R.base z v
  else Sum.elim z.2 (fun l => lapLine R (col l) (P.anchorParam z l) +
    P.offset z l • deriv R.base (P.anchorParam z l)) v

/-- The coordinates of the pattern from the parameters, heights and points on the lines. -/
def lapChart (z : Config t s) : Config t s :=
  (fun l => if P.IsAnchor (Sum.inr l) then (z.1 l + 2 * Real.pi * (col l : ℕ)) / R.laps
    else z.1 l / R.laps,
  fun i => if P.IsAnchor (Sum.inl i) then z.2 i else z.2 i - P.anchorLine col z (Sum.inl i))

/-- The form of the diagram on the points on the lines. -/
def lineDensity (D : Diagram (Fin t) (Fin s)) (z : Config t s) : ℝ :=
  D.directionFormValue D.edgeTails (P.linePoint col z)
    fun a => fderiv ℝ (P.linePoint col) z (configBasis a)

variable {P col}

variable (P) in
/-- Every cluster of several vertices has a leg for its anchor, sends no edge outside and is
connected by edges. -/
structure Clustered (D : Diagram (Fin t) (Fin s)) : Prop where
  leg : ∀ v, ¬P.IsLone v → ∃ a, P.anchor v = Sum.inr a
  closed : ∀ h v, ¬P.IsAnchor v → P.anchor (Diagram.vertexOf h) = P.anchor v →
    P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor v
  linked : ∀ v, Relation.ReflTransGen (fun a b => P.anchor a = P.anchor b ∧
    ∃ h, Diagram.vertexOf h = a ∧ Diagram.vertexOf (D.pair h) = b) v (P.anchor v)

theorem anchorParam_lapChart (hP : P.Valid) (z : Config t s) {l a : Fin s}
    (ha : P.anchor (Sum.inr l) = Sum.inr a) :
    P.anchorParam (P.lapChart col z) l = (z.1 a + 2 * Real.pi * (col a : ℕ)) / R.laps := by
  have h : P.IsAnchor (Sum.inr a) := ha ▸ hP.idem _
  simp [anchorParam, ha, lapChart, h]

/-- A vertex that is not lone has a leg for its anchor. -/
theorem exists_leg_of_not_isLone (hP : P.Valid) {D : Diagram (Fin t) (Fin s)}
    (hA : P.Admissible D) {v : Fin t ⊕ Fin s} (hv : ¬P.IsLone v) :
    ∃ a, P.anchor v = Sum.inr a := by
  unfold IsLone at hv
  push Not at hv
  obtain ⟨w, hw, hne⟩ := hv
  obtain ⟨u, hu, huv⟩ : ∃ u, ¬P.IsAnchor u ∧ P.anchor u = P.anchor v := by
    by_cases h : P.IsAnchor v
    · exact ⟨w, fun h' => hne (h'.symm.trans (hw.trans h)), hw⟩
    · exact ⟨v, h, rfl⟩
  obtain ⟨l, hl, -⟩ := hA.exists_lap u hu
  rw [← huv, ← hl]
  exact exists_anchor_leg hP l

theorem Admissible.clustered (hP : P.Valid) {D : Diagram (Fin t) (Fin s)} (hA : P.Admissible D) :
    P.Clustered D :=
  ⟨fun _ hv => exists_leg_of_not_isLone hP hA hv, hA.closed, hA.linked⟩

/-- Vertices of different clusters joined by an edge are lone. -/
theorem isLone_of_outer {D : Diagram (Fin t) (Fin s)} (hA : P.Clustered D)
    {h : HalfEdge (Fin t) (Fin s)}
    (he : P.anchor (Diagram.vertexOf (D.pair h)) ≠ P.anchor (Diagram.vertexOf h)) :
    P.IsLone (Diagram.vertexOf h) := fun w hw => by
  by_contra hne
  obtain ⟨u, hu, huv⟩ : ∃ u, ¬P.IsAnchor u ∧ P.anchor u = P.anchor (Diagram.vertexOf h) := by
    by_cases h' : P.IsAnchor (Diagram.vertexOf h)
    · exact ⟨w, fun h'' => hne (h''.symm.trans (hw.trans h')), hw⟩
    · exact ⟨_, h', rfl⟩
  exact he ((hA.closed h u hu huv.symm).trans huv)

/-- The anchor of a lone vertex is itself. -/
theorem isAnchor_of_isLone (hP : P.Valid) {v : Fin t ⊕ Fin s} (hv : P.IsLone v) : P.IsAnchor v :=
  hv _ (hP.idem v)

theorem basePoint_lapChart_of_isLone (hP : P.Valid) (z : Config t s) {v : Fin t ⊕ Fin s}
    (hv : P.IsLone v) :
    basePoint R 0 (P.lapChart col z) (P.anchor v) = P.linePoint col z v := by
  have ha := isAnchor_of_isLone hP hv
  rw [linePoint, if_pos hv, show P.anchor v = v from ha]
  rcases v with i | l
  · simp [basePoint, lapChart, ha, Diagram.knotPosition]
  · simp only [basePoint, lapChart, Sum.elim_inr, if_pos ha, Diagram.knotPosition, ringCurve,
      zero_smul, add_zero]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 R.laps_pos.ne')]
    exact base_add_lap R _ _

theorem shape_lapChart (hP : P.Valid) (hcol : P.Fits col) {D : Diagram (Fin t) (Fin s)}
    (hA : P.Clustered D) (z : Config t s) {v : Fin t ⊕ Fin s} (hv : ¬P.IsLone v) :
    P.shape 0 (P.lapChart col z) v = P.linePoint col z v - P.anchorLine col z v := by
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  obtain ⟨a, ha⟩ := hA.leg v hv
  rw [linePoint, if_neg hv]
  rcases v with i | l
  · have hna : ¬P.IsAnchor (Sum.inl i) := fun h => by
      rw [show P.anchor (Sum.inl i) = Sum.inl i from h] at ha
      simp at ha
    simp [shape_vertex 0 _ hna, lapChart, hna]
  · by_cases hl : P.IsAnchor (Sum.inr l)
    · obtain rfl : a = l := by simpa using ha.symm.trans hl
      simp [shape_anchor 0 _ hl, offset, hl, anchorLine, anchorParam, ha]
    · rw [shape_zero_leg _ hl, anchorParam_lapChart hP z ha]
      simp only [lapChart, if_neg hl, Sum.elim_inr, offset, anchorLine, ha, anchorParam, lapLine]
      rw [mul_div_cancel₀ _ hn, div_mul_cancel₀ _ hn, deriv_base_add_lap,
        show (z.1 a + 2 * Real.pi * (col a : ℕ)) / (R.laps : ℝ) +
          (P.winding l : ℝ) * (2 * Real.pi / R.laps) =
            (z.1 a + 2 * Real.pi * (col l : ℕ)) / R.laps by
          rw [hcol l a ha]; push_cast; field_simp; ring]
      abel

/-- **The functions of the edges on the lines.** -/
theorem edgeValue_lapChart (hP : P.Valid) (hcol : P.Fits col) {D : Diagram (Fin t) (Fin s)}
    (hD : D.IsLoopFree) (hA : P.Clustered D) (z : Config t s) (h : HalfEdge (Fin t) (Fin s)) :
    P.edgeValue D 0 (P.lapChart col z) h =
      P.linePoint col z (Diagram.vertexOf (D.pair h)) -
        P.linePoint col z (Diagram.vertexOf h) := by
  rw [edgeValue_zero]
  by_cases e : P.anchor (Diagram.vertexOf (D.pair h)) = P.anchor (Diagram.vertexOf h)
  · rw [if_pos e, shape_lapChart hP hcol hA z fun hl => hD h (hl _ e.symm).symm,
      shape_lapChart hP hcol hA z fun hl => hD h (hl _ e)]
    simp only [anchorLine, e]
    abel
  · rw [if_neg e, basePoint_lapChart_of_isLone hP z (isLone_of_outer hA e),
      basePoint_lapChart_of_isLone hP z
        (isLone_of_outer (h := D.pair h) hA (by rwa [D.pair_pair, ne_comm]))]

theorem differentiable_fst_apply (l : Fin s) :
    Differentiable ℝ fun z : Config t s => z.1 l :=
  ((ContinuousLinearMap.proj l).comp
    (ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin t → Space))).differentiable

theorem differentiable_snd_apply (i : Fin t) :
    Differentiable ℝ fun z : Config t s => z.2 i :=
  ((ContinuousLinearMap.proj i).comp
    (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space))).differentiable

theorem differentiable_linePoint : Differentiable ℝ (P.linePoint col) := by
  have hp : ∀ l, Differentiable ℝ fun z : Config t s => P.anchorParam z l := fun l =>
    ((contDiff_anchorParam P l).differentiable one_ne_zero).comp
      ((differentiable_const (0 : ℝ)).prodMk differentiable_id)
  have hT : Differentiable ℝ (deriv R.base) :=
    (contDiff_infty_iff_deriv.1 R.base_smooth).2.differentiable (by simp)
  refine differentiable_pi.2 fun v => ?_
  unfold linePoint
  split_ifs
  · rcases v with i | l
    · exact differentiable_snd_apply i
    · exact (R.base_smooth.differentiable (by simp)).comp
        (differentiable_fst_apply l)
  · rcases v with i | l
    · exact differentiable_snd_apply i
    · have ho : Differentiable ℝ fun z : Config t s => P.offset z l := by
        unfold offset
        split_ifs
        · exact differentiable_const _
        · exact differentiable_fst_apply l
      exact (((contDiff_lapLine R (col l)).differentiable (by simp)).comp (hp l)).add
        (ho.smul (hT.comp (hp l)))

theorem differentiable_anchorLine (v : Fin t ⊕ Fin s) :
    Differentiable ℝ fun z : Config t s => P.anchorLine col z v := by
  unfold anchorLine
  rcases P.anchor v with i | a
  · exact differentiable_const _
  · exact ((contDiff_lapLine R (col a)).differentiable (by simp)).comp
      (differentiable_fst_apply a)

theorem differentiable_lapChart : Differentiable ℝ (P.lapChart col) := by
  refine Differentiable.prodMk (differentiable_pi.2 fun l => ?_) (differentiable_pi.2 fun i => ?_)
  · split_ifs
    · simp only [div_eq_mul_inv]
      exact ((differentiable_fst_apply l).add_const _).mul_const _
    · simp only [div_eq_mul_inv]
      exact (differentiable_fst_apply l).mul_const _
  · split_ifs
    · exact differentiable_snd_apply i
    · exact (differentiable_snd_apply i).sub (differentiable_anchorLine _)

/-- A change of the vertices off the anchors that depends on the anchors has determinant one. -/
theorem det_id_add_shear {N : Config t s →ₗ[ℝ] Config t s}
    (hr : ∀ u, N (anchorPart P u) = N u) (hl : ∀ u, anchorPart P (N u) = 0) :
    LinearMap.det (LinearMap.id + N) = 1 := by
  set U : ℝ → (Config t s →ₗ[ℝ] Config t s) := fun r => LinearMap.id + r • N
  set M : Config t s →ₗ[ℝ] Config t s := (scaling P 2).toLinearMap
  have hNN : ∀ u, N (N u) = 0 := fun u => by rw [← hr, hl, map_zero]
  have hU : ∀ a b, LinearMap.det (U a) * LinearMap.det (U b) = LinearMap.det (U (a + b)) :=
    fun a b => by
      rw [← LinearMap.det_comp]
      refine congrArg LinearMap.det (LinearMap.ext fun x => ?_)
      simp [U, hNN, add_smul]
      abel
  have hc : M.comp (U 1) = (U 2).comp M := LinearMap.ext fun x => by
    have e : N (scaling P 2 x) = N x := by rw [← hr, anchorPart_scaling, hr]
    simp [U, M, e, scaling_apply P 2 (N x), hl]
  have hM : LinearMap.det M ≠ 0 := left_ne_zero_of_mul (b := LinearMap.det
    (scaling P (1 / 2)).toLinearMap) (by
      rw [← LinearMap.det_comp, show M.comp (scaling P (1 / 2)).toLinearMap = LinearMap.id from
        LinearMap.ext fun x => by simp [M, scaling_scaling, scaling_one]]
      simp)
  have hne : LinearMap.det (U 1) ≠ 0 := left_ne_zero_of_mul (b := LinearMap.det (U (-1)))
    (by rw [hU, add_neg_cancel]; simp [U])
  have h2 : LinearMap.det (U 2) = LinearMap.det (U 1) := by
    have h := congrArg LinearMap.det hc
    rw [LinearMap.det_comp, LinearMap.det_comp, mul_comm] at h
    exact (mul_right_cancel₀ hM h).symm
  have h1 : LinearMap.det (U 1) = 1 :=
    mul_left_cancel₀ hne (by rw [hU, one_add_one_eq_two, h2, mul_one])
  simpa [U] using h1

/-- The scaling of the parameters of the legs to the laps. -/
def legScale (R : RingData) (t s : ℕ) : Config t s →L[ℝ] Config t s :=
  (((R.laps : ℝ)⁻¹ • ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin t → Space)).prod
    (ContinuousLinearMap.snd ℝ (Fin s → ℝ) (Fin t → Space)))

theorem det_legScale : (legScale R t s).det = ((R.laps : ℝ) ^ s)⁻¹ := by
  have hb : (legScale R t s : Config t s →ₗ[ℝ] Config t s) ∘ configBasis = fun b =>
      (Sum.elim (fun _ => 1) (fun _ => (R.laps : ℝ)⁻¹) b : ℝ) • configBasis b := by
    funext b
    rcases b with ⟨k, j⟩ | l <;> simp [legScale, configBasis, Module.Basis.prod_apply]
  have h := configBasis.det_comp (legScale R t s : Config t s →ₗ[ℝ] Config t s) configBasis
  rw [configBasis.det_self, mul_one, hb, AlternatingMap.map_smul_univ, configBasis.det_self,
    smul_eq_mul, mul_one] at h
  rw [ContinuousLinearMap.det, ← h, Fintype.prod_sum_type]
  simp

/-- What the anchors add to the coordinates on the lines. -/
def lapShear (P : Pattern t s R.laps) (col : Fin s → Fin R.laps) (z : Config t s) : Config t s :=
  P.lapChart col z - legScale R t s z

theorem lapShear_anchorPart (hP : P.Valid) (z : Config t s) :
    P.lapShear col (anchorPart P z) - P.lapShear col 0 = P.lapShear col z - P.lapShear col 0 := by
  rw [sub_left_inj]
  unfold lapShear lapChart legScale anchorLine
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · simp [anchorPart_fst]
    split_ifs <;> field_simp <;> ring
  · simp [anchorPart_snd]
    split_ifs with h
    · simp
    · have ha := isAnchor_anchor hP (Sum.inl i)
      cases hv : P.anchor (Sum.inl i) with
      | inl j => simp
      | inr a => rw [hv] at ha; simp [anchorPart_fst, ha]

/-- The Jacobian of the coordinates on the lines. -/
theorem det_fderiv_lapChart (hP : P.Valid) (z : Config t s) :
    (fderiv ℝ (P.lapChart col) z).det = ((R.laps : ℝ) ^ s)⁻¹ := by
  have hd : Differentiable ℝ (P.lapShear col) :=
    differentiable_lapChart.sub (legScale R t s).differentiable
  set N := fderiv ℝ (P.lapShear col) z with hN
  have hchart : fderiv ℝ (P.lapChart col) z = legScale R t s + N := by
    have h : HasFDerivAt (P.lapChart col) (legScale R t s + N) z :=
      ((legScale R t s).hasFDerivAt.add (hd z).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun x => by simp [lapShear])
    exact h.fderiv
  have hNr : ∀ u, N (anchorPart P u) = N u := by
    have h1 : HasFDerivAt (P.lapShear col)
        ((fderiv ℝ (P.lapShear col) (anchorPart P z)).comp (anchorPart P)) z :=
      ((hd _).hasFDerivAt.comp z (anchorPart P).hasFDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun x => (sub_left_inj.1 (lapShear_anchorPart hP x)).symm)
    intro u
    rw [hN, h1.fderiv]
    simp [anchorPart_anchorPart]
  have hNl : ∀ u, anchorPart P (N u) = 0 := by
    have h1 : HasFDerivAt (fun x => anchorPart P (P.lapShear col x)) ((anchorPart P).comp N) z :=
      (anchorPart P).hasFDerivAt.comp z (hd z).hasFDerivAt
    have e : (fun x => anchorPart P (P.lapShear col x)) =
        fun _ => anchorPart P (P.lapShear col 0) := funext fun x => by
      unfold lapShear lapChart legScale
      refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
      · simp [anchorPart_fst]
        split_ifs <;> field_simp <;> ring
      · simp [anchorPart_snd]
        split_ifs <;> simp
    have h2 : HasFDerivAt (fun x => anchorPart P (P.lapShear col x))
        (0 : Config t s →L[ℝ] Config t s) z := by
      rw [e]
      exact hasFDerivAt_const _ z
    exact fun u => DFunLike.congr_fun (h1.unique h2) u
  set S : Config t s →ₗ[ℝ] Config t s := (legScale R t s).toLinearMap with hS
  have hn : (R.laps : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  have hlegs : ∀ u, (N u).1 = 0 := fun u => by
    have h1 : HasFDerivAt (fun x => (P.lapShear col x).1)
        ((ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin t → Space)).comp N) z :=
      (ContinuousLinearMap.fst ℝ (Fin s → ℝ) (Fin t → Space)).hasFDerivAt.comp z (hd z).hasFDerivAt
    have e : (fun x => (P.lapShear col x).1) = fun _ => (P.lapShear col 0).1 := funext fun x => by
      funext l
      simp [lapShear, lapChart, legScale]
      split_ifs <;> field_simp <;> ring
    rw [e] at h1
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_const _ z)) u
  have hfac : (fderiv ℝ (P.lapChart col) z).toLinearMap =
      S.comp (LinearMap.id + N.toLinearMap) := LinearMap.ext fun u => by
    have e : legScale R t s (N u) = N u := Prod.ext (by simp [legScale, hlegs u]) rfl
    simp [hchart, hS, e]
  rw [ContinuousLinearMap.det, hfac, LinearMap.det_comp,
    det_id_add_shear (N := N.toLinearMap) hNr hNl, mul_one, hS]
  exact det_legScale

/-- **The form on the lines.** -/
theorem density_lapChart (hP : P.Valid) (hcol : P.Fits col) {D : Diagram (Fin t) (Fin s)}
    (hD : D.IsLoopFree) (hA : P.Clustered D) (z : Config t s) :
    ((R.laps : ℝ) ^ s)⁻¹ * P.density D 0 (P.lapChart col z) = P.lineDensity col D z := by
  have hpI := pair_involutive D
  have hT := mem_iff_pair_notMem (Invariance.isEdgeDirection_edgeTails D)
  set F := fderiv ℝ (P.linePoint col) z
  have hd : ∀ h, (fderiv ℝ (fun y => P.edgeValue D 0 y h) (P.lapChart col z) :
      Config t s →ₗ[ℝ] Space).comp (fderiv ℝ (P.lapChart col) z : Config t s →ₗ[ℝ] Config t s) =
        (Convergence.edgeVelocity D h).comp (F : Config t s →ₗ[ℝ] Fin t ⊕ Fin s → Space) :=
    fun h => by
      have h1 := (differentiable_edgeValue P D 0 h _).hasFDerivAt.comp z
        (differentiable_lapChart (P := P) (col := col) z).hasFDerivAt
      have hv : ∀ v, HasFDerivAt (fun y => P.linePoint col y v)
          ((ContinuousLinearMap.proj v).comp F) z := fun v =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin t ⊕ Fin s => Space) v).hasFDerivAt.comp
          z (differentiable_linePoint z).hasFDerivAt
      have h2 := (hv (Diagram.vertexOf (D.pair h))).sub (hv (Diagram.vertexOf h))
      have e := h1.unique (h2.congr_of_eventuallyEq
        (Eventually.of_forall fun y => edgeValue_lapChart hP hcol hD hA y h))
      exact LinearMap.ext fun u => DFunLike.congr_fun e u
  have h := Convergence.pairForm_comp hpI hT
    (fun h => P.edgeValue D 0 (P.lapChart col z) h)
    (fun h => (fderiv ℝ (fun y => P.edgeValue D 0 y h) (P.lapChart col z) :
      Config t s →ₗ[ℝ] Space))
    configBasis (fderiv ℝ (P.lapChart col) z : Config t s →ₗ[ℝ] Config t s)
  rw [show LinearMap.det (fderiv ℝ (P.lapChart col) z : Config t s →ₗ[ℝ] Config t s) =
    ((R.laps : ℝ) ^ s)⁻¹ from det_fderiv_lapChart hP z] at h
  simp only [hd, edgeValue_lapChart hP hcol hD hA] at h
  rw [density, mul_left_comm, lineDensity,
    Convergence.directionFormValue_eq_pairForm D (Invariance.isEdgeDirection_edgeTails D)]
  refine congrArg (((2 : ℝ) ^ D.edgeTails.card)⁻¹ * ·) ?_
  simp only [edgeValue_lapChart hP hcol hD hA]
  rw [← h]
  simp only [Convergence.pairForm_apply, LinearMap.comp_apply]
  rfl

end Pattern

end Jacobi.ThinRing

end
