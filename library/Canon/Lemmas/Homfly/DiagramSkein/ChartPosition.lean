/-
Framed links that show pictures of the Homfly relations, in standard position over the plane.
-/
import Canon.Lemmas.Homfly.DiagramSkein.CurveGerm
import Canon.Lemmas.Homfly.DiagramSkein.Pictures
import Canon.Lemmas.Homfly.Writhe.Normal
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.Fibred.GermPosition
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.Fibred.OverPlane

/-!
# Standard position over the plane

Framed links over an open subset of the plane show pictures of the framed Homfly relations in one
coordinate cube.  An ambient isotopy carries the cube to a chart that respects the vertical
projection, frees the square under the chart from the other strands, and makes the projections of
all the links regular.

## Main results

* `Homfly.exists_diffeomorph_family_standard_position`: the isotopy.
-/

open Diagram Function Set Skein Skein.Fibred TopologicalSpace
open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

namespace Homfly

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The box in the standard cube in which the pictures are kept. -/
def keptBox : Set R3 :=
  {q | |q 0| ≤ 13 / 5 ∧ |q 1| ≤ 13 / 5 ∧ |q 2| ≤ 14 / 5}

/-- Vectors with parallel projections differ by a vertical vector. -/
private theorem exists_smul_add_of_planeDet {v u : R3} (hv : vertProj v ≠ 0)
    (h : planeDet (Reidemeister.shadowL v) (Reidemeister.shadowL u) = 0) :
    ∃ a b : ℝ, u = a • v + b • vertical := by
  have h' : v 0 * u 1 - v 1 * u 0 = 0 := h
  have hne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun h0 => hv (by
    have h0' := sq_nonneg (v 0)
    have h1' := sq_nonneg (v 1)
    have e0 : v 0 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    have e1 : v 1 = 0 := (pow_eq_zero_iff two_ne_zero).1 (by linarith)
    ext i
    fin_cases i
    exacts [e0, e1])
  set a := (v 0 * u 0 + v 1 * u 1) / (v 0 ^ 2 + v 1 ^ 2) with ha
  refine ⟨a, u 2 - a * v 2, ?_⟩
  ext i
  fin_cases i
  · simp [vertical, ha]
    field_simp
    linear_combination -v 1 * h'
  · simp [vertical, ha]
    field_simp
    linear_combination v 0 * h'
  · simp [vertical]

variable {U : Opens R2} {φ : R3 → R3}

/-- **A band germ read in a chart.**  A diffeomorphism `Ξ` carries the coordinates `φ` to the fibre
chart `ψ` near `x`.  Then the first derivatives of a smooth map `g` at a point over `x`, read in the
chart after `Ξ`, are carried by the differential of `φ` to those of `g`. -/
private theorem fderiv_fibreInv_comp {e : OpenPartialHomeomorph U R2} {ψ : R3 → spaceOver U}
    (h : IsFibreChart (orientationOver U) (projOver U) e ψ) (hφ : ContDiff ℝ ∞ φ)
    {Ξ : spaceOver U ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ spaceOver U} {x : R3}
    (hΞ : ∀ᶠ y in 𝓝 x, ∀ z : spaceOver U, Ξ z = ψ y → (z : R3) = φ y)
    {g : ℝ × ℝ → spaceOver U} (hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, R3) ∞ g) {r : ℝ × ℝ}
    (hx : Ξ (g r) = ψ x) (w : ℝ × ℝ) :
    fderiv ℝ φ x (fderiv ℝ (fun y => fibreInv ψ (Ξ (g y))) r w) =
      fderiv ℝ (fun y => (g y : R3)) r w := by
  have hr : Ξ (g r) ∈ range ψ := ⟨x, hx.symm⟩
  have hβ := h.contDiffAt_fibreInv_comp (Ξ.contMDiff.comp hg) hr
  have hβx : fibreInv ψ (Ξ (g r)) = x := by rw [hx, h.fibreInv_apply]
  have hev : (fun y => (g y : R3)) =ᶠ[𝓝 r] fun y => φ (fibreInv ψ (Ξ (g y))) := by
    have h1 : ContinuousAt (fun y => fibreInv ψ (Ξ (g y))) r := hβ.continuousAt
    rw [← hβx] at hΞ
    filter_upwards [h1.eventually hΞ, (Ξ.continuous.comp
      hg.continuous).continuousAt.preimage_mem_nhds (h.isOpen_range.mem_nhds hr)] with y hy hy'
    exact hy _ (h.apply_fibreInv hy').symm
  have h1 : HasFDerivAt (fun y => fibreInv ψ (Ξ (g y)))
      (fderiv ℝ (fun y => fibreInv ψ (Ξ (g y))) r) r :=
    (hβ.differentiableAt (by simp)).hasFDerivAt
  have h2 := (hφ.differentiable (by simp) (fibreInv ψ (Ξ (g r)))).hasFDerivAt.comp r h1
  rw [hβx] at h2
  rw [hev.fderiv_eq]
  exact (congrArg (fun A : ℝ × ℝ →L[ℝ] R3 => A w) h2.fderiv).symm

/-- The band germ along the side normal of a framed link is regular over a set over which the link
shows, in a chart, a picture that is regular from above. -/
private theorem isRegularGermOver_of_picture {e : OpenPartialHomeomorph U R2} {ψ : R3 → spaceOver U}
    (h : IsFibreChart (orientationOver U) (projOver U) e ψ)
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hφU : φ '' standardBall ⊆ spaceOver U)
    {Ξ : spaceOver U ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ spaceOver U}
    (hΞ : ∀ x, (∀ k, |x k| ≤ 14 / 5) → ∀ z : spaceOver U, (z : R3) = φ x → Ξ z = ψ x)
    {P : Set (R3 × R3 × R3)} (hP : IsPlanePicture P) {n : ℕ} {c v : Fin n → ℝ → R3}
    (hc : Writhe.IsFramed c v) {g : Fin n → ℝ × ℝ → spaceOver U} {δ : ℝ} (hδ : 0 < δ)
    (hg : IsBandGerm 𝓘(ℝ, R3) g) (hgc : ∀ i s, (g i (s, 0) : R3) = c i s)
    (hgd : ∀ i s a b, fderiv ℝ (fun q => (g i q : R3)) (s, 0) (a, b) =
      a • deriv (c i) s + (b * δ) • Writhe.sideNormal c v i s)
    {W : Set U} (hW : W ⊆ e.source)
    (hpt : ∀ i s, projOver U (Ξ (g i (s, 0))) ∈ W → ∃ q ∈ P, (∀ k, |q.1 k| < 14 / 5) ∧
      c i s = φ q.1 ∧ deriv (c i) s = fderiv ℝ φ q.1 q.2.1 ∧ v i s = fderiv ℝ φ q.1 q.2.2) :
    IsRegularGermOver (orientationOver U) (projOver U) (fun i q => Ξ (g i q)) W := by
  have hφs : ContDiff ℝ ∞ φ := hφ.contDiff
  have hg' := hg.comp_diffeomorph Ξ
  -- the point, the velocity and the twist at a parameter over `W`
  have key : ∀ i s, projOver U (Ξ (g i (s, 0))) ∈ W → ∃ q ∈ P, c i s = φ q.1 ∧
      Ξ (g i (s, 0)) = ψ q.1 ∧
      deriv (fun s => e (projOver U (Ξ (g i (s, 0))))) s = vertProj q.2.1 ∧
      twistDet (projOver U) e (fun i q => Ξ (g i q)) i s ≠ 0 := fun i s hs => by
    obtain ⟨q, hq, hbox, hcq, hcd, hvd⟩ := hpt i s hs
    have hΞx : Ξ (g i (s, 0)) = ψ q.1 := hΞ q.1 (fun k => (hbox k).le) _ ((hgc i s).trans hcq)
    have hnear : ∀ᶠ y in 𝓝 q.1, ∀ z : spaceOver U, Ξ z = ψ y → (z : R3) = φ y := by
      have ho : IsOpen {y : R3 | ∀ k, |y k| < 14 / 5} := by
        simp only [ofPred_forall]
        exact isOpen_iInter_of_finite fun k => isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhds hbox] with y hy z hz
      have hyU : φ y ∈ spaceOver U := hφU ⟨y, fun k => (hy k).le.trans (by norm_num), rfl⟩
      exact congrArg Subtype.val (Ξ.injective
        (hz.trans (hΞ y (fun k => (hy k).le) ⟨φ y, hyU⟩ rfl).symm))
    have hD := fderiv_fibreInv_comp h hφs hnear (hg.1 i) hΞx
    have hr : Ξ (g i (s, 0)) ∈ range ψ := ⟨q.1, hΞx.symm⟩
    have hD1 : fderiv ℝ (fun y => fibreInv ψ (Ξ (g i y))) (s, 0) (1, 0) = q.2.1 := by
      refine hφ.injective_fderiv q.1 ((hD (1, 0)).trans ?_)
      rw [hgd, one_smul, zero_mul, zero_smul, add_zero, hcd]
    refine ⟨q, hq, hcq, hΞx, ?_, ?_⟩
    · have hγ : HasDerivAt (fun s' : ℝ => (s', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))
      have h1 := (h.deriv_comp_curve (hg'.1 i) hγ hr).1
      rw [hD1] at h1
      exact h1
    · rw [h.twistDet_eq hg'.1 i hr, hD1]
      intro h0
      obtain ⟨a, b, hu⟩ := exists_smul_add_of_planeDet (hP.ne_zero q hq) h0
      obtain ⟨e', b', he', hv⟩ := hP.vertical q hq
      have h1 := hD (0, 1)
      rw [hgd, hu, map_add, map_smul, map_smul, ← hcd, zero_smul, zero_add, one_mul] at h1
      rw [hv, map_add, map_smul, map_smul, ← hcd] at hvd
      have hX := Writhe.cross_ne_zero_of_indep (hc.indep i s)
      have h2 := congrArg (fun w => ⟪Knot.cross (deriv (c i) s) (v i s), w⟫_ℝ) hvd
      have h3 := congrArg (fun w => ⟪Knot.cross (deriv (c i) s) (v i s), w⟫_ℝ) h1
      simp only [inner_add_right, inner_smul_right, Knot.inner_cross_left, Knot.inner_cross_right,
        mul_zero, add_zero, zero_add, Writhe.sideNormal, Writhe.unitNormal] at h2 h3
      rw [(mul_eq_zero.1 h2.symm).resolve_left he'.ne', mul_zero] at h3
      exact mul_ne_zero hδ.ne' (mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hX))
        (inner_self_ne_zero.2 hX)) h3.symm
  have hproj : ∀ q q' : R3, projOver U (ψ q) = projOver U (ψ q') → vertProj q = vertProj q' :=
    fun q q' hqq => by
      have h1 := congrArg e hqq
      rw [h.proj, h.proj] at h1
      have htgt : ∀ v : R2, v ∈ e.target := fun v => h.target_eq ▸ mem_univ v
      rwa [e.right_inv (htgt _), e.right_inv (htgt _)] at h1
  have hsep : ∀ (i j : Fin n) (s s' : ℝ), c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k :=
    fun i j s s' hcc => hg.2.2.2.1 i j s s' (Subtype.ext (by rw [hgc, hgc, hcc]))
  refine isRegularGermOver_of_exists_isFibreChart isFibred_projOver hg'
    (isRegularOver_of_exists_isFibreChart hg'.isCoreSystem (fun i s hs => ?_)
      (fun i j s s' hs hp hne => ?_) fun i j k s s' s'' hs hp hp' => ?_) fun i s hs => ?_
  · obtain ⟨q, hq, -, -, h1, -⟩ := key i s hs
    exact ⟨e, ψ, h, hW hs, by rw [h1]; exact hP.ne_zero q hq⟩
  · have hs' : projOver U (Ξ (g j (s', 0))) ∈ W := hp ▸ hs
    obtain ⟨q, hq, hcq, hx, h1, -⟩ := key i s hs
    obtain ⟨q', hq', hcq', hx', h1', -⟩ := key j s' hs'
    refine ⟨e, ψ, h, hW hs, ?_⟩
    rw [h1, h1']
    exact hP.transversal q hq q' hq' (hproj _ _ (by rw [← hx, ← hx']; exact hp)) fun hqq =>
      hne (hsep i j s s' (by rw [hcq, hcq', hqq]))
  · have hs' : projOver U (Ξ (g j (s', 0))) ∈ W := hp ▸ hs
    have hs'' : projOver U (Ξ (g k (s'', 0))) ∈ W := hp' ▸ hs'
    obtain ⟨q, hq, hcq, hx, -, -⟩ := key i s hs
    obtain ⟨q', hq', hcq', hx', -, -⟩ := key j s' hs'
    obtain ⟨q'', hq'', hcq'', hx'', -, -⟩ := key k s'' hs''
    exact (hP.no_triple q hq q' hq' q'' hq'' (hproj _ _ (by rw [← hx, ← hx']; exact hp))
      (hproj _ _ (by rw [← hx', ← hx'']; exact hp'))).imp
      (fun hqq => hsep i j s s' (by rw [hcq, hcq', hqq]))
      (Or.imp (fun hqq => hsep j k s' s'' (by rw [hcq', hcq'', hqq]))
        fun hqq => hsep i k s s'' (by rw [hcq, hcq'', hqq]))
  · obtain ⟨q, hq, -, -, -, h1⟩ := key i s hs
    exact ⟨e, ψ, h, hW hs, fun h0 => absurd h0 h1⟩

/-- A closed square of the plane is compact. -/
private theorem isCompact_square (r : ℝ) : IsCompact {p : R2 | ∀ i, |p i| ≤ r} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_closedBall (x := 0)
    (r := |r| + |r|)).subset fun p hp => ?_)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  · rw [mem_closedBall_zero_iff]
    have h1 : ‖p‖ ^ 2 ≤ (|r| + |r|) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h2 : ∀ i, p i ^ 2 ≤ |r| ^ 2 := fun i =>
        sq_le_sq.2 (by rw [abs_abs]; exact (hp i).trans (le_abs_self r))
      nlinarith [h2 0, h2 1, sq_nonneg |r|]
    exact (pow_le_pow_iff_left₀ (norm_nonneg p) (by positivity) two_ne_zero).1 h1

/-- **Standard position over the plane.**  Finitely many framed links `c k`, with the fields `v k`,
over the open subset `U` of the plane show the pictures `P k` in the coordinate cube `φ`.  A smooth
family of diffeomorphisms of the space over `U` carries the cube, on a smaller box, to a fibre chart
that keeps the orientation of the plane, such that over the closed square of half side `13 / 5` the
links have only points that come from this box, and the projections of all the links are regular. -/
theorem exists_diffeomorph_family_standard_position {ι : Type*} [Finite ι]
    (hφ : IsOrientedBall (Manifold.Orientation.euclidean 3) φ)
    (hφU : φ '' standardBall ⊆ spaceOver U) {P : ι → Set (R3 × R3 × R3)}
    (hP : ∀ k, IsPlanePicture (P k)) {n : ι → ℕ} {c v : ∀ k, Fin (n k) → ℝ → R3}
    (hc : ∀ k, Writhe.IsFramed (c k) (v k)) (hcU : ∀ k j t, c k j t ∈ spaceOver U)
    (hpt : ∀ k j t, c k j t ∈ φ '' standardBall → ∃ q ∈ P k, q.1 ∈ standardBall ∧
      c k j t = φ q.1 ∧ deriv (c k j) t = fderiv ℝ φ q.1 q.2.1 ∧
      v k j t = fderiv ℝ φ q.1 q.2.2) :
    ∃ (Θ : ℝ → spaceOver U ≃ₘ⟮𝓘(ℝ, R3), 𝓘(ℝ, R3)⟯ spaceOver U)
      (e : OpenPartialHomeomorph U R2) (ψ : R3 → spaceOver U),
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, R3)) 𝓘(ℝ, R3) ∞ (fun z : ℝ × spaceOver U => Θ z.1 z.2) ∧
      (∀ x, Θ 0 x = x) ∧ IsFibreChart (orientationOver U) (projOver U) e ψ ∧ IsPositive e ∧
      (∀ q ∈ keptBox, ∀ z : spaceOver U, (z : R3) = φ q → Θ 1 z = ψ q) ∧
      (∀ k j t, ∀ p : R2, (∀ i, |p i| ≤ 13 / 5) →
        projOver U (Θ 1 ⟨c k j t, hcU k j t⟩) = e.symm p → ∃ q ∈ keptBox, c k j t = φ q) ∧
      ∀ k, IsRegularOver (orientationOver U) (projOver U)
        (fun j t => Θ 1 ⟨c k j t, hcU k j t⟩) univ := by
  obtain ⟨φ', hφ', hφφ⟩ := hφ.exists_opens (U := spaceOver U) hφU
  have hstd : ∀ x : R3, (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall := fun x hx k =>
    (hx k).trans (by norm_num)
  have hflat : ∀ k j t x, x ∈ standardBall → c k j t = φ x → x 2 = 0 ∨ ∀ k, |x k| ≤ 1 :=
    fun k j t x hx hcx => by
      obtain ⟨q, hq, hqs, hcq, -⟩ := hpt k j t ⟨x, hx, hcx.symm⟩
      rw [hφ.2.2 hx hqs (hcx.symm.trans hcq)]
      exact (hP k).flat q hq
  -- the cube is moved to a chart
  obtain ⟨Ξ, e, ψ, hΞ, hΞ0, h, he, hΞφ, hfree⟩ := exists_diffeomorph_family_positive_position hφ'
    (ι := Σ k, Fin (n k)) (c := fun x t => ⟨c x.1 x.2 t, hcU x.1 x.2 t⟩)
    (fun x => (ContMDiff.subtypeVal_comp_iff (spaceOver U) _).1 ((hc x.1).contDiff x.2).contMDiff)
    (fun x t => Subtype.ext ((hc x.1).periodic x.2 t))
    fun x t y hy hxy => hflat x.1 x.2 t y hy
      ((congrArg Subtype.val hxy).trans (hφφ y hy))
  have hΞφ' : ∀ x, (∀ k, |x k| ≤ 14 / 5) → ∀ z : spaceOver U, (z : R3) = φ x → Ξ 1 z = ψ x :=
    fun x hx z hz => by
      rw [← hΞφ x hx]
      exact congrArg (Ξ 1) (Subtype.ext (hz.trans (hφφ x (hstd x hx)).symm))
  have htgt : ∀ p : R2, p ∈ e.target := fun p => h.target_eq ▸ mem_univ p
  -- the points over the open square
  have hover : ∀ k j t, ∀ p : R2, (∀ i, |p i| < 27 / 10) →
      projOver U (Ξ 1 ⟨c k j t, hcU k j t⟩) = e.symm p →
        ∃ x : R3, (∀ k, |x k| ≤ 14 / 5) ∧ vertProj x = p ∧ c k j t = φ x := fun k j t p hp hpe => by
    obtain ⟨q, hq⟩ := h.mem_range _ BoundarylessManifold.isInteriorPoint
      (hpe ▸ e.map_target (htgt p) : projOver U (Ξ 1 ⟨c k j t, hcU k j t⟩) ∈ e.source)
    have hqp : vertProj q = p := by
      have h1 := congrArg e (((h.proj q).symm.trans (congrArg (projOver U) hq)).trans hpe)
      rwa [e.right_inv (htgt _), e.right_inv (htgt _)] at h1
    obtain ⟨x, hx, hcx⟩ := hfree ⟨k, j⟩ t q hq.symm (by rw [← hqp] at hp; exact hp 0)
      (by rw [← hqp] at hp; exact hp 1)
    have hxq : x = q := h.injective (by rw [hq, ← hΞφ x hx, ← hcx])
    exact ⟨x, hx, hxq ▸ hqp, (congrArg Subtype.val hcx).trans (hφφ x (hstd x hx))⟩
  -- band germs along the links, regular over the open square
  choose g δ hδ hg hgc hgd using fun k => (hc k).sideNormal.exists_isBandGerm (hcU k)
  have hgV : ∀ k i s, g k i (s, 0) = ⟨c k i s, hcU k i s⟩ := fun k i s => Subtype.ext (hgc k i s)
  have hQ : IsClosed (e.symm '' {p | ∀ i, |p i| ≤ 13 / 5}) :=
    ((isCompact_square _).image_of_continuousOn (e.continuousOn_symm.mono
      fun p _ => htgt p)).isClosed
  have hreg : ∀ k, IsRegularGermOver (orientationOver U) (projOver U) (fun i q => Ξ 1 (g k i q))
      (e.symm '' {p | ∀ i, |p i| < 27 / 10}) := fun k =>
    isRegularGermOver_of_picture h hφ hφU hΞφ' (hP k) (hc k) (hδ k) (hg k) (hgc k) (hgd k)
      (image_subset_iff.2 fun p _ => e.map_target (htgt p)) fun i s hs => by
        obtain ⟨p, hp, hpe⟩ := hs
        rw [hgV] at hpe
        obtain ⟨x, hx, hxp, hcx⟩ := hover k i s p hp hpe.symm
        obtain ⟨q, hq, hqs, hcq, hd⟩ := hpt k i s ⟨x, hstd x hx, hcx.symm⟩
        obtain rfl : x = q.1 := hφ.2.2 (hstd x hx) hqs (hcx.symm.trans hcq)
        refine ⟨q, hq, fun j => ?_, hcq, hd⟩
        have h2 : |q.1 2| < 14 / 5 := by
          rcases (hP k).flat q hq with h2 | h2
          · rw [h2]
            norm_num
          · exact (h2 2).trans_lt (by norm_num)
        have h01 : ∀ i, |vertProj q.1 i| < 27 / 10 := fun i => by
          rw [hxp]
          exact hp i
        fin_cases j
        exacts [(h01 0).trans (by norm_num), (h01 1).trans (by norm_num), h2]
  have hQW : e.symm '' {p | ∀ i, |p i| ≤ 13 / 5} ⊆ e.symm '' {p | ∀ i, |p i| < 27 / 10} :=
    image_mono fun p hp i => (hp i).trans_lt (by norm_num)
  -- general position away from the closed square
  obtain ⟨N, Θ, hΘ0, hstep, -, hΘreg, -⟩ := exists_chain_diffeomorph_isRegularGerm isFibred_projOver
    (fun k => (hg k).comp_diffeomorph (Ξ 1)) hQ hQW hreg (κ := Empty) (K := fun k => k.elim)
    (U := fun k => k.elim) (fun k => k.elim) (fun k => k.elim) fun k => k.elim
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨQ, -⟩ := exists_family_of_isBoxStep (fun k => k.elim) hΘ0 N hstep
  refine ⟨fun u => (Ξ u).trans (Ψ u), e, ψ, hΨ.comp (contMDiff_fst.prodMk hΞ), fun x => ?_, h, he,
    fun q hq z hz => ?_, fun k j t p hp hpe => ?_, fun k => ?_⟩
  · change Ψ 0 (Ξ 0 x) = x
    rw [hΞ0, hΨ0 0 le_rfl]
  · change Ψ 1 (Ξ 1 z) = ψ q
    have hq' : ∀ k, |q k| ≤ 14 / 5 := fun k => by
      fin_cases k
      exacts [hq.1.trans (by norm_num), hq.2.1.trans (by norm_num), hq.2.2]
    rw [hΞφ' q hq' z hz]
    refine hΨQ 1 _ ⟨vertProj q, fun i => ?_, (h.proj q).symm⟩
    fin_cases i
    exacts [hq.1, hq.2.1]
  · have h1 := (Ψ 1).injective (hΨQ 1 _ ⟨p, hp, hpe.symm⟩)
    obtain ⟨x, hx, hxp, hcx⟩ := hover k j t p (fun i => (hp i).trans_lt (by norm_num))
      ((congrArg (projOver U) h1).symm.trans hpe)
    have h01 : ∀ i, |vertProj x i| ≤ 13 / 5 := fun i => by
      rw [hxp]
      exact hp i
    exact ⟨x, ⟨h01 0, h01 1, hx 2⟩, hcx⟩
  · have h1 := (hΘreg k).2.1
    have h2 : (fun j t => Ψ 1 (Ξ 1 ⟨c k j t, hcU k j t⟩)) =
        fun j t => Θ N (Ξ 1 (g k j (t, 0))) := by
      funext j t
      rw [hΨ1 1 le_rfl, hgV]
    exact h2 ▸ h1

end Homfly
