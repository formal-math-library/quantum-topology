/-
Framed links over link diagrams that show the pictures of the skein relations.
-/
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Homfly.DiagramSkein.SquareHeight
import Canon.Lemmas.Links3.Knot.SpaceCharts
import Canon.Lemmas.Manifold.Orientation.EuclideanDet

/-!
# Links over the diagrams of a skein relation

Diagrams in a plane surface that show the pictures of a skein relation in one coordinate square, and
are the same outside, are the projections of links over the surface that show the pictures in one
coordinate cube and are the same outside. The heights of the links are functions of the strands of
the diagrams: those of the pictures over the square, and bumps about the other crossings outside.

## Main definitions

* `Homfly.columnChart g`: the coordinates of space over the coordinates `g` of the plane.

## Main results

* `Homfly.isSurfaceTangle_of_isProjectionOf`: a link over a diagram, with the vertical field.
* `Homfly.exists_liesOver_of_showsFromAbove`: the links over the diagrams of a skein relation.
-/

open Diagram Set Filter Topology
open Published3.SpaceCharts (planeAndHeight planeDet_map)
open scoped ContDiff Manifold

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {U : Set R2} {g : R2 → R2} {F : Set ℂ}

/-- The coordinates of space over the coordinates `g` of the plane. -/
def columnChart (g : R2 → R2) (p : R3) : R3 :=
  planeAndHeight.symm (g (vertProj p), p 2)

/-- The differential of the coordinates of space over a coordinate square. -/
theorem IsSquareIn.hasFDerivAt_columnChart (hg : IsSquareIn U g) (p : R3) :
    HasFDerivAt (columnChart g)
      ((planeAndHeight.symm : R2 × ℝ →L[ℝ] R3) ∘L ((fderiv ℝ g (vertProj p)).prodMap
        (ContinuousLinearMap.id ℝ ℝ)) ∘L (planeAndHeight : R3 →L[ℝ] R2 × ℝ)) p := by
  refine (planeAndHeight.symm : R2 × ℝ →L[ℝ] R3).hasFDerivAt.comp p ?_
  exact (((hg.1.differentiable (by simp) (vertProj p)).hasFDerivAt).prodMap
    (planeAndHeight p) (hasFDerivAt_id (p 2))).comp p planeAndHeight.hasFDerivAt

/-- The differential of the coordinates of space over a coordinate square, applied to a vector. -/
theorem IsSquareIn.fderiv_columnChart (hg : IsSquareIn U g) (p v : R3) :
    fderiv ℝ (columnChart g) p v =
      planeAndHeight.symm (fderiv ℝ g (vertProj p) (vertProj v), v 2) := by
  rw [(hg.hasFDerivAt_columnChart p).fderiv]
  rfl

/-- The standard cube lies over the standard square. -/
theorem vertProj_mem {p : R3} (hp : p ∈ Skein.standardBall) : vertProj p ∈ standardSquare := by
  intro k
  fin_cases k
  · exact hp 0
  · exact hp 1

/-- The coordinates of space over a coordinate square in the surface are a coordinate cube over the
surface. -/
theorem isChartIn_columnChart (hg : IsSquareIn (planeInterior F) g) :
    IsChartIn (thickening F) (columnChart g) := by
  refine ⟨⟨?_, fun p => ?_, ?_⟩, ?_⟩
  · have h : ContDiff ℝ ∞ (columnChart g) := planeAndHeight.symm.contDiff.comp
      ((hg.1.comp contDiff_fst).comp planeAndHeight.contDiff |>.prodMk
        (contDiff_snd.comp planeAndHeight.contDiff))
    exact h.contMDiff
  · rw [Manifold.Orientation.euclidean_preservesAt_iff_fderiv_det_pos,
      (hg.hasFDerivAt_columnChart p).fderiv]
    have h := LinearMap.det_conj ((fderiv ℝ g (vertProj p)).toLinearMap.prodMap
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) planeAndHeight.symm.toLinearEquiv
    rw [LinearMap.det_prodMap, LinearMap.det_id, mul_one] at h
    exact (hg.2.1 (vertProj p)).trans_eq h.symm
  · intro p hp q hq h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (planeAndHeight.symm.injective h)
    exact planeAndHeight.injective (Prod.ext (hg.2.2.1 (vertProj_mem hp) (vertProj_mem hq) h1) h2)
  · rintro _ ⟨p, hp, rfl⟩
    exact hg.2.2.2 (mem_image_of_mem g (vertProj_mem hp))

/-- The vertical vector projects to zero. -/
theorem vertProj_vertical : vertProj vertical = 0 := by
  ext k
  fin_cases k <;> simp [vertProj, vertical]

/-- The projection of a point given by its projection and its height. -/
theorem vertProj_symm (q : R2 × ℝ) : vertProj (planeAndHeight.symm q) = q.1 :=
  congrArg Prod.fst (planeAndHeight.apply_symm_apply q)

variable {n : ℕ} {D : PlaneDiagram n} {K : Knot.Link (𝓡 3) R3 n}

/-- The velocity of a link over a diagram. -/
theorem hasDerivAt_of_isProjectionOf (h : D.IsProjectionOf K) (i : Fin n) (t : ℝ) :
    HasDerivAt (K i) (planeAndHeight.symm (deriv (D i) t, deriv (fun t => K i t 2) t)) t := by
  have h1 : (fun t => planeAndHeight.symm (D i t, K i t 2)) = K i := funext fun t => by
    rw [h.1 i t]
    exact planeAndHeight.symm_apply_apply (K i t)
  have h2 : Differentiable ℝ fun t => K i t 2 := fun t =>
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt.comp t
      ((K.contDiff i).differentiable (by simp) t)
  have h3 := (planeAndHeight.symm : R2 × ℝ →L[ℝ] R3).hasFDerivAt.comp_hasDerivAt t
    (((D.contDiff i).differentiable (by simp) t).hasDerivAt.prodMk (h2 t).hasDerivAt)
  exact h1 ▸ h3

/-- A link over a diagram in the surface, with the vertical field, is a framed link over the
surface. -/
theorem isSurfaceTangle_of_isProjectionOf (h : D.IsProjectionOf K)
    (hD : ∀ i t, D i t ∈ planeInterior F) :
    IsSurfaceTangle F ∅ ∅ ⟨0, n, Fin.elim0,
      fun j => (fun t => K j (2 * Real.pi * t), fun _ => vertical)⟩ := by
  have hd : ∀ j t, deriv (fun t => K j (2 * Real.pi * t)) t =
      (2 * Real.pi) • deriv (K j) (2 * Real.pi * t) := fun j t =>
    deriv_comp_mul_left (2 * Real.pi) (fun t => K j t) t
  have hv : ∀ j t, vertProj (deriv (K j) t) ≠ 0 := fun j t => by
    rw [(hasDerivAt_of_isProjectionOf h j t).deriv, vertProj_symm]
    exact D.deriv_ne_zero j t
  refine ⟨fun i => i.elim0, fun j => ⟨(K.contDiff j).comp (contDiff_const.mul contDiff_id),
    contDiff_const, fun t => ?_, fun t => rfl, fun t => ⟨fun h0 => ?_, fun a h0 => ?_⟩⟩,
    fun i => i.elim0, fun i j s hs t ht e => ?_, fun i => i.elim0, fun i => i.elim0,
    fun j t => ?_, by simp, by simp, fun i => i.elim0⟩
  · simp only [mul_add, mul_one]
    exact K.periodic j _
  · rw [hd] at h0
    refine hv j (2 * Real.pi * t) ?_
    rw [(smul_eq_zero.1 h0).resolve_left (by positivity)]
    simp [vertProj]
  · have h1 := congrArg vertProj h0
    simp only [hd, smul_smul, ← vertProjL_apply, map_smul] at h1
    rw [vertProjL_apply, vertProj_vertical] at h1
    have h2 : a = 0 := by
      have := (smul_eq_zero.1 h1.symm).resolve_right (hv j _)
      exact (mul_eq_zero.1 this).resolve_right (by positivity)
    rw [h2, zero_smul] at h0
    simpa [vertical] using congrArg (fun v : R3 => v 2) h0
  · obtain ⟨rfl, k, hk⟩ := K.injective e
    refine ⟨rfl, ?_⟩
    have h1 : s - t = k := by
      have h2 : (s - t - k) * (2 * Real.pi) = 0 := by linear_combination hk
      have := (mul_eq_zero.1 h2).resolve_right (by positivity)
      linarith
    have h2 : (-1 : ℝ) < k := by linarith [hs.1, ht.2]
    have h3 : (k : ℝ) < 1 := by linarith [hs.2, ht.1]
    have h4 : k = 0 := by
      have h5 : -1 < k := by exact_mod_cast h2
      have h6 : k < 1 := by exact_mod_cast h3
      lia
    rw [h4, Int.cast_zero] at h1
    linarith
  · have h1 := hD j (2 * Real.pi * t)
    rw [h.1] at h1
    exact h1

/-- The strands of a diagram in a coordinate square in which it shows a picture. -/
theorem ShowsFromAbove.exists_mem {P : Set (R3 × R3 × R3)} (h : ShowsFromAbove g P D) {i : Fin n}
    {t : ℝ} (ht : D i t ∈ g '' standardSquare) :
    ∃ q ∈ P, vertProj q.1 ∈ standardSquare ∧ D i t = g (vertProj q.1) ∧
      deriv (D i) t = fderiv ℝ g (vertProj q.1) (vertProj q.2.1) ∧
      (D.IsOver i t ↔ ∃ q' ∈ P, vertProj q'.1 = vertProj q.1 ∧ q'.1 2 < q.1 2) := by
  obtain ⟨_, ⟨⟨q, hq, rfl⟩, hs⟩, he⟩ := h.subset (show (D i t, deriv (D i) t, D.IsOver i t) ∈ _ from
    ⟨⟨i, t, 1, one_pos, by rw [one_smul]⟩, ht⟩)
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  obtain ⟨h2, h3⟩ := Prod.mk.inj h2
  exact ⟨q, hq, hs, h1.symm, h2.symm, iff_of_eq h3.symm⟩

/-- A link over a diagram that shows a picture in a coordinate square, with given heights outside:
over the square it runs as the picture. -/
theorem exists_isProjectionOf_of_showsFromAbove (hg : IsSquareIn U g) {P : Set (R3 × R3 × R3)}
    {c : ℝ} (hc : |c| ≤ 1) (hP : IsHillPicture P c) (hD : ShowsFromAbove g P D)
    {Z Z' : R2 × R2 → ℝ} (h0 : ∀ q, q.1 ∈ g '' standardSquare → Z q = 0 ∧ Z' q = 0)
    (h1 : ∀ i, ContDiff ℝ ∞ fun t => Z (D i t, deriv (D i) t))
    (h2 : ∀ i t, deriv (fun t => Z (D i t, deriv (D i) t)) t = Z' (D i t, deriv (D i) t))
    (h3 : ∀ i j s t, D i s = D j t → D i s ∉ g '' standardSquare → ¬ SameParam i j s t →
      (D.IsOver i s ↔ Z (D j t, deriv (D j) t) < Z (D i s, deriv (D i) s))) :
    ∃ K : Knot.Link (𝓡 3) R3 n, D.IsProjectionOf K ∧
      (∀ i t, D i t ∈ g '' standardSquare → ∃ q ∈ P, q.1 ∈ Skein.standardBall ∧
        K i t = columnChart g q.1 ∧ deriv (K i) t = fderiv ℝ (columnChart g) q.1 q.2.1) ∧
      (∀ q ∈ P, q.1 ∈ Skein.standardBall → ∃ i t, ∃ a > (0 : ℝ), K i t = columnChart g q.1 ∧
        a • deriv (K i) t = fderiv ℝ (columnChart g) q.1 q.2.1) ∧
      ∀ i t, D i t ∉ g '' standardSquare →
        K i t = planeAndHeight.symm (D i t, Z (D i t, deriv (D i) t)) ∧
        deriv (K i) t = planeAndHeight.symm (deriv (D i) t, Z' (D i t, deriv (D i) t)) := by
  let H : R2 → ℝ := fun p => c * hillIn g p
  let Y : R2 × R2 → ℝ := fun q => bumpHeight H (strandsAlong g 1) (-1) q + Z q
  let Y' : R2 × R2 → ℝ := fun q => bumpSlope H (strandsAlong g 1) (-1) q + Z' q
  -- the heights over the square are those of the picture
  have hin : ∀ q ∈ P, vertProj q.1 ∈ standardSquare →
      Y (g (vertProj q.1), fderiv ℝ g (vertProj q.1) (vertProj q.2.1)) = q.1 2 ∧
      Y' (g (vertProj q.1), fderiv ℝ g (vertProj q.1) (vertProj q.2.1)) = q.2.1 2 := by
    intro q hq hx
    obtain ⟨e1, e2⟩ := hg.bumpHeight_hillIn c hx (vertProj q.2.1)
    obtain ⟨e3, e4⟩ := h0 (g (vertProj q.1), fderiv ℝ g (vertProj q.1) (vertProj q.2.1))
      (mem_image_of_mem g hx)
    simp only [Y, Y', H]
    rw [e1, e2, e3, e4, add_zero, add_zero]
    exact ⟨(hP.height q hq).symm, (hP.slope q hq).symm⟩
  have hout : ∀ q : R2 × R2, q.1 ∉ g '' standardSquare → Y q = Z q ∧ Y' q = Z' q := by
    intro q hq
    have h4 : q.1 ∉ g '' {x | ∀ k, |x k| ≤ 1} := fun ⟨x, hx, hxq⟩ =>
      hq ⟨x, fun k => (hx k).trans (by norm_num), hxq⟩
    have h5 : H =ᶠ[𝓝 q.1] 0 := by
      filter_upwards [hg.eventually_hillIn_eq_zero h4] with p hp
      simp [H, hp]
    have h6 : H q.1 = 0 := h5.eq_of_nhds
    simp [Y, Y', bumpHeight, bumpSlope, h5.fderiv_eq, h6]
  have hsm : ∀ i, ContDiff ℝ ∞ (fun t => Y (D i t, deriv (D i) t)) ∧
      ∀ t, deriv (fun t => Y (D i t, deriv (D i) t)) t = Y' (D i t, deriv (D i) t) := by
    intro i
    have h4 := contDiff_bumpHeight (H := H) (contDiff_const.mul hg.contDiff_hillIn)
      (hg.isOpen_strandsAlong 1) (hg.isOpen_strandsAlong (-1)) hg.disjoint_strandsAlong (-1)
      (D.contDiff i) fun t ht => by
        have hc0 : c ≠ 0 := fun hc0 => by
          have : H = 0 := funext fun p => by simp [H, hc0]
          simp [this] at ht
        obtain ⟨y, hy, hyt⟩ := hg.tsupport_hillIn_subset (tsupport_mul_subset_right ht)
        obtain ⟨q, hq, hx, e1, e2, -⟩ := hD.exists_mem
          ⟨y, fun k => (hy k).trans (by norm_num), hyt⟩
        have hxy : y = vertProj q.1 :=
          hg.2.2.1 (fun k => (hy k).trans (by norm_num)) hx (hyt.trans e1)
        have hx3 : ∀ k, |vertProj q.1 k| < 3 := fun k => hxy ▸ (hy k).trans_lt (by norm_num)
        have hw : vertProj q.2.1 ≠ 0 := fun hw => D.deriv_ne_zero i t (by rw [e2, hw, map_zero])
        rw [e1, e2]
        rcases hP.axis hc0 q hq with h | h
        · refine Or.inr ((hg.mem_strandsAlong hx3).2 ?_)
          have h5 : vertProj q.2.1 0 = 0 := h
          have h6 : vertProj q.2.1 1 ≠ 0 := fun h6 => hw (by ext k; fin_cases k; exacts [h5, h6])
          simpa [h5] using h6
        · refine Or.inl ((hg.mem_strandsAlong hx3).2 ?_)
          have h5 : vertProj q.2.1 1 = 0 := h
          have h6 : vertProj q.2.1 0 ≠ 0 := fun h6 => hw (by ext k; fin_cases k; exacts [h6, h5])
          simpa [h5] using h6
    refine ⟨h4.1.add (h1 i), fun t => ?_⟩
    have h5 := deriv_fun_add (h4.1.differentiable (by simp) t) ((h1 i).differentiable (by simp) t)
    rw [h4.2, h2] at h5
    exact h5
  have hcross : ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
      (D.IsOver i s ↔ Y (D j t, deriv (D j) t) < Y (D i s, deriv (D i) s)) := by
    intro i j s t h hne
    by_cases hs : D i s ∈ g '' standardSquare
    · obtain ⟨q, hq, hx, e1, e2, e3⟩ := hD.exists_mem hs
      obtain ⟨q', hq', hx', e1', e2', -⟩ := hD.exists_mem (h ▸ hs)
      have hxx : vertProj q'.1 = vertProj q.1 := hg.2.2.1 hx' hx (e1'.symm.trans (h.symm.trans e1))
      rw [e3, e1, e1', e2, e2', (hin q hq hx).1, (hin q' hq' hx').1]
      refine ⟨fun ⟨q₂, hq₂, hxx₂, hlt⟩ => ?_, fun hlt => ⟨q', hq', hxx, hlt⟩⟩
      have hdet : planeDet (vertProj q.2.1) (vertProj q'.2.1) ≠ 0 := fun h0 => by
        refine D.planeDet_deriv_ne_zero h hne ?_
        rw [e2, e2', hxx, planeDet_map, h0, mul_zero]
      rw [hP.height q hq, hP.height q₂ hq₂, hxx₂] at hlt
      rw [hP.height q hq, hP.height q' hq', hxx]
      have hc0 : c ≠ 0 := fun h0 => by simp [h0] at hlt
      rw [axisSign_eq_neg hdet (hP.axis hc0 q hq) (hP.axis hc0 q' hq')]
      rcases axisSign_eq (vertProj q.2.1) with h4 | h4 <;>
        rcases axisSign_eq (vertProj q₂.2.1) with h5 | h5 <;> rw [h4, h5] at hlt <;> rw [h4] <;>
        linarith
    · have ht : D j t ∉ g '' standardSquare := h ▸ hs
      rw [(hout (D i s, deriv (D i) s) hs).1, (hout (D j t, deriv (D j) t) ht).1]
      exact h3 i j s t h hs hne
  obtain ⟨K, hK, hKh⟩ := D.exists_isProjectionOf_of_height (fun i t => Y (D i t, deriv (D i) t))
    (fun i => (hsm i).1) (fun i t => by
      have h4 : SameParam i i (t + 2 * Real.pi) t := ⟨rfl, 1, by simp⟩
      beta_reduce
      rw [D.apply_eq_of_sameParam h4, D.deriv_eq_of_sameParam h4]) hcross
  have hK1 : ∀ i t, K i t = planeAndHeight.symm (D i t, Y (D i t, deriv (D i) t)) := fun i t =>
    (planeAndHeight.symm_apply_apply (K i t)).symm.trans
      (congrArg _ (Prod.ext (hK.1 i t).symm (hKh i t)))
  have hK2 : ∀ i t, deriv (K i) t =
      planeAndHeight.symm (deriv (D i) t, Y' (D i t, deriv (D i) t)) := fun i t => by
    rw [(hasDerivAt_of_isProjectionOf hK i t).deriv, funext (hKh i), (hsm i).2]
  refine ⟨K, hK, ?_, ?_, ?_⟩
  · intro i t ht
    obtain ⟨q, hq, hx, e1, e2, -⟩ := hD.exists_mem ht
    obtain ⟨e3, e4⟩ := hin q hq hx
    refine ⟨q, hq, fun k => ?_, ?_, ?_⟩
    · fin_cases k
      · exact hx 0
      · exact hx 1
      · show |q.1 2| ≤ 3
        rw [hP.height q hq, abs_mul, abs_mul, abs_axisSign, one_mul]
        have h4 := abs_squareHill_le (vertProj q.1)
        nlinarith [abs_nonneg c, abs_nonneg (squareHill (vertProj q.1))]
    · rw [hK1, e1, e2, e3]
      rfl
    · rw [hK2, e1, e2, e4, hg.fderiv_columnChart]
  · intro q hq hx
    obtain ⟨⟨i, t, a, ha, he⟩, -⟩ := hD.superset (mem_image_of_mem _ (show _ ∈ fromAbove P ∩ _ from
      ⟨mem_image_of_mem _ hq, vertProj_mem hx⟩))
    obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain ⟨e2, -⟩ := Prod.mk.inj e2
    obtain ⟨e3, e4⟩ := hin _ (hP.mem q hq a⁻¹ 1 0 (inv_pos.2 ha) one_pos) (vertProj_mem hx)
    have hs : vertProj (a⁻¹ • q.2.1) = a⁻¹ • vertProj q.2.1 := vertProjL.map_smul _ _
    simp only [hs, map_smul] at e1 e2 e3 e4
    rw [e2, inv_smul_smul₀ ha.ne'] at e3 e4
    refine ⟨i, t, a, ha, ?_, ?_⟩
    · rw [hK1, ← e1, e3]
      rfl
    · rw [hK2, ← e1, e4, hg.fderiv_columnChart, e2, ← map_smul]
      simp [ha.ne']
  · intro i t ht
    obtain ⟨e1, e2⟩ := hout (D i t, deriv (D i) t) ht
    rw [hK1, hK2, e1, e2]
    exact ⟨rfl, rfl⟩

/-- Diagrams in a surface that show pictures of the skein relations in one coordinate square, and
are the same outside, are projections of links over the surface, with the vertical framing, that
show the pictures in one coordinate cube and are the same outside. -/
theorem exists_liesOver_of_showsFromAbove (hg : IsSquareIn (planeInterior F) g)
    {ι : Type*} {P : ι → Set (R3 × R3 × R3)}
    (hP : ∀ k, P k ∈ ({positiveCrossing, negativeCrossing, orientedSmoothing, ∅, trivialCircle} :
      Set (Set (R3 × R3 × R3))))
    {D : ι → DiagramIn (planeInterior F)} (hD : ∀ k, ShowsFromAbove g (P k) (D k).1.2)
    (hoff : ∀ k l, SameOff g (D k).1.2 (D l).1.2) :
    ∃ (φ : R3 → R3) (L : ι → ClosedLink F), IsChartIn (thickening F) φ ∧
      (∀ k, LiesOver (L k) (D k).1.2) ∧ (∀ k, ShowsPicture φ (P k) (L k)) ∧
      ∀ k l, AgreeOff φ (L k) (L l) := by
  refine ⟨columnChart g, ?_⟩
  rcases isEmpty_or_nonempty ι with h | ⟨⟨k₀⟩⟩
  · exact ⟨fun k => isEmptyElim k, isChartIn_columnChart hg, fun k => isEmptyElim k,
      fun k => isEmptyElim k, fun k => isEmptyElim k⟩
  choose c hc hpic using fun k => exists_isHillPicture (hP k)
  have hK : IsClosed (g '' standardSquare) := ((isCompact_square 3).image hg.1.continuous).isClosed
  obtain ⟨Z, Z', hhom, h0, hZ⟩ := exists_outerHeight hK (D k₀).1.2
  choose K hK1 hK2 hK3 hK4 using fun k => exists_isProjectionOf_of_showsFromAbove hg (hc k) (hpic k)
    (hD k) h0 (hZ (D k).1.2 ((hoff k k₀).subset.trans sdiff_subset)).1
    (hZ (D k).1.2 ((hoff k k₀).subset.trans sdiff_subset)).2.1
    (hZ (D k).1.2 ((hoff k k₀).subset.trans sdiff_subset)).2.2
  let L : ι → ClosedLink F := fun k => ⟨_, isSurfaceTangle_of_isProjectionOf (hK1 k) (D k).2⟩
  have hpt : ∀ k q, q ∈ (L k).1.points ↔ ∃ j t, ∃ a e b : ℝ, 0 < a ∧ 0 < e ∧
      q = (K k j t, a • deriv (K k j) t, e • vertical + b • deriv (K k j) t) := by
    intro k q
    have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
    have hd : ∀ j t, deriv (fun t => K k j (2 * Real.pi * t)) t =
        (2 * Real.pi) • deriv (K k j) (2 * Real.pi * t) := fun j t =>
      deriv_comp_mul_left (2 * Real.pi) (fun t => K k j t) t
    rw [(L k).2.mem_points_iff]
    constructor
    · rintro ⟨j, t, a, e, b, ha, he, rfl⟩
      exact ⟨j, 2 * Real.pi * t, a * (2 * Real.pi), e, b * (2 * Real.pi), mul_pos ha hπ, he, by
        simp only [L, hd, smul_smul]⟩
    · rintro ⟨j, t, a, e, b, ha, he, rfl⟩
      refine ⟨j, t / (2 * Real.pi), a / (2 * Real.pi), e, b / (2 * Real.pi), div_pos ha hπ, he, ?_⟩
      simp only [L, hd, smul_smul, div_mul_cancel₀ _ hπ.ne', mul_div_cancel₀ t hπ.ne']
  have hmem : ∀ k i t, K k i t ∈ columnChart g '' Skein.standardBall ↔
      (D k).1.2 i t ∈ g '' standardSquare := by
    refine fun k i t => ⟨fun ⟨y, hy, hyt⟩ => ⟨vertProj y, vertProj_mem hy, ?_⟩, fun h => ?_⟩
    · rw [(hK1 k).1, ← hyt, columnChart, vertProj_symm]
    · obtain ⟨q, -, hq, e, -⟩ := hK2 k i t h
      exact ⟨q.1, hq, e.symm⟩
  refine ⟨L, isChartIn_columnChart hg, fun k => ⟨K k, hK1 k, rfl⟩, fun k => ?_, ?_⟩
  · have hv : ∀ p, fderiv ℝ (columnChart g) p vertical = vertical := fun p => by
      rw [hg.fderiv_columnChart, vertProj_vertical, map_zero]
      ext k
      fin_cases k <;> rfl
    refine Set.Subset.antisymm ?_ ?_
    · rintro q ⟨hq, hm⟩
      obtain ⟨j, t, a, e, b, ha, he, rfl⟩ := (hpt k q).1 hq
      obtain ⟨q, hq, hb, e1, e2⟩ := hK2 k j t ((hmem k j t).1 hm)
      exact ⟨_, ⟨(hpic k).mem q hq a e b ha he, hb⟩, by simp [e1, e2, hv]⟩
    · rintro _ ⟨q, ⟨hq, hb⟩, rfl⟩
      obtain ⟨i, t, a, ha, e1, e2⟩ := hK3 k q hq hb
      obtain ⟨e, b, he, e3⟩ := (hpic k).frame q hq
      refine ⟨(hpt k _).2 ⟨i, t, a, e, b * a, ha, he, ?_⟩, mem_image_of_mem _ hb⟩
      beta_reduce
      rw [mul_smul, e1, e2, e3, map_add, map_smul, map_smul, hv]
  · have hsub : ∀ k l, (L k).1.points \ Prod.fst ⁻¹' (columnChart g '' Skein.standardBall) ⊆
        (L l).1.points \ Prod.fst ⁻¹' (columnChart g '' Skein.standardBall) := by
      rintro k l q ⟨hq, hm⟩
      obtain ⟨j, t, a, e, b, ha, he, rfl⟩ := (hpt k q).1 hq
      have ht : (D k).1.2 j t ∉ g '' standardSquare := fun h => hm ((hmem k j t).2 h)
      obtain ⟨i, s, a', ha', e1, e2, -⟩ := exists_strand ((hoff k l).subset.trans sdiff_subset) ht
      obtain ⟨e3, e4⟩ := hK4 k j t ht
      obtain ⟨e5, e6⟩ := hK4 l i s (e1 ▸ ht)
      obtain ⟨e7, e8⟩ := hhom ((D l).1.2 i s) (deriv ((D l).1.2 i) s) a' ha'
      refine ⟨(hpt l _).2 ⟨i, s, a * a', e, b * a', mul_pos ha ha', he, ?_⟩, hm⟩
      have e9 : K k j t = K l i s := by rw [e3, e5, e1, e2, e7]
      have e10 : deriv (K k j) t = a' • deriv (K l i) s := by
        rw [e4, e6, e1, e2, e8, ← map_smul]
        rfl
      rw [e9, e10, smul_smul, smul_smul]
    exact fun k l => (hsub k l).antisymm (hsub l k)

end Homfly
