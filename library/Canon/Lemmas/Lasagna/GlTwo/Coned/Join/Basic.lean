/-
Moving diffeomorphisms of a neighbourhood of the closed four-ball that keep the ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.DirDiffeo

/-!
# Changes of the ball

A change over parameters `P` is a smooth family of diffeomorphisms between neighbourhoods of the
closed unit ball of `ℝ⁴` that carry the ball onto itself and keep its orientation.  Changes compose
and invert, and restrict to positive diffeomorphisms of the sphere.

## Main definitions and results

* `Lasagna.GlTwo.BallChange P`: the structure, with `trans`, `symm` and `comap`.
* `Lasagna.GlTwo.det_fderiv_pos_of_family`: positive Jacobians along a path from the identity.
* `BallChange.ofMaps`, `BallChange.ofIsometry`: changes from maps inverse to each other on open
  sets, and from moving positive isometries.
* `BallChange.det_pos`: positive Jacobians on the whole ball.
* `BallChange.sphereDiffeo`, `BallChange.preserves_sphereDiffeo`: the sphere.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Function Metric Module

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

attribute [local instance] fact_finrank_four

/-- A family over `ℝ` that starts at the identity and has left inverses has positive Jacobians
at the centre. -/
theorem det_fderiv_pos_of_family {f g : ℝ × E4 → E4} (hf : ∀ s : ℝ, ContDiffAt ℝ ∞ f (s, 0))
    (hg : ∀ s : ℝ, ContDiffAt ℝ ∞ g (s, f (s, 0)))
    (hinv : ∀ s : ℝ, ∀ᶠ y in 𝓝 (0 : E4), g (s, f (s, y)) = y)
    (h0 : ∀ y, f (0, y) = y) (s : ℝ) : 0 < (fderiv ℝ (fun y => f (s, y)) 0).det := by
  set δ : ℝ → ℝ := fun u => (fderiv ℝ (fun y => f (u, y)) 0).det
  have hne : ∀ u, δ u ≠ 0 := fun u h => by
    have h1 := fderiv_comp (0 : E4)
      (((hg u).comp (f (u, 0)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      (((hf u).comp (0 : E4) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
    rw [show fderiv ℝ ((g ∘ fun y => (u, y)) ∘ f ∘ fun y => (u, y)) 0 = fderiv ℝ id 0 from
      Filter.EventuallyEq.fderiv_eq (hinv u), fderiv_id] at h1
    have h2 := congrArg (fun L : E4 →L[ℝ] E4 => LinearMap.det L.toLinearMap) h1
    simp only [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp] at h2
    rw [show LinearMap.det (fderiv ℝ (f ∘ fun y => (u, y)) 0).toLinearMap = δ u from rfl, h,
      mul_zero] at h2
    simp at h2
  have hc : Continuous δ := ContinuousLinearMap.continuous_det.comp <|
    continuous_iff_continuousAt.2 fun u =>
      (ContDiffAt.fderiv (f := fun v y => f (v, y)) (g := fun _ : ℝ => (0 : E4))
        (n := ∞) (m := ∞) (hf u) contDiffAt_const le_rfl).continuousAt
  have h1 : δ 0 = 1 := by
    simp only [δ, h0]
    rw [show (fun y : E4 => y) = id from rfl, fderiv_id]
    simp [ContinuousLinearMap.det]
  by_contra hle
  obtain ⟨u, -, hu⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ (0 : ℝ))
    hc.continuousOn
    (show (0 : ℝ) ∈ Icc (δ s) (δ 0) from ⟨not_lt.1 hle, by rw [h1]; exact zero_le_one⟩)
  exact hne u hu

/-- A smooth family of positive diffeomorphisms of neighbourhoods of the closed ball keeping it. -/
structure BallChange (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  /-- The maps, over the parameters. -/
  chart : OpenPartialHomeomorph (P × E4) (P × E4)
  /-- They are smooth. -/
  chart_contDiffOn' : ContDiffOn ℝ ∞ chart chart.source
  /-- So are their inverses. -/
  chart_symm_contDiffOn' : ContDiffOn ℝ ∞ chart.symm chart.target
  /-- They keep the parameters. -/
  chart_fst' : ∀ x ∈ chart.source, (chart x).1 = x.1
  /-- They are defined on the closed ball. -/
  mem_source' : ∀ p (y : E4), ‖y‖ ≤ 1 → (p, y) ∈ chart.source
  /-- They carry it onto itself. -/
  image_ball' : ∀ p, (fun y => (chart (p, y)).2) '' closedBall 0 1 = closedBall 0 1
  /-- They keep the orientation at the centre. -/
  positive' : ∀ p, 0 < (fderiv ℝ (fun y => (chart (p, y)).2) 0).det

namespace BallChange

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] (A B : BallChange P)

/-- The moved point. -/
def coord (x : P × E4) : E4 := (A.chart x).2

/-- The point moved backwards. -/
def coordInv (x : P × E4) : E4 := (A.chart.symm x).2

theorem chart_symm_fst {x : P × E4} (hx : x ∈ A.chart.target) : (A.chart.symm x).1 = x.1 := by
  have h := A.chart_fst' _ (A.chart.map_target hx)
  rwa [A.chart.right_inv hx, eq_comm] at h

theorem chart_eq {p : P} {y : E4} (h : (p, y) ∈ A.chart.source) :
    A.chart (p, y) = (p, A.coord (p, y)) :=
  Prod.ext (A.chart_fst' _ h) rfl

theorem chart_symm_eq {p : P} {y : E4} (h : (p, y) ∈ A.chart.target) :
    A.chart.symm (p, y) = (p, A.coordInv (p, y)) :=
  Prod.ext (A.chart_symm_fst h) rfl

theorem coordInv_coord {p : P} {y : E4} (h : (p, y) ∈ A.chart.source) :
    A.coordInv (p, A.coord (p, y)) = y := by
  rw [coordInv, ← A.chart_eq h, A.chart.left_inv h]

theorem coord_coordInv {p : P} {y : E4} (h : (p, y) ∈ A.chart.target) :
    A.coord (p, A.coordInv (p, y)) = y := by
  rw [coord, ← A.chart_symm_eq h, A.chart.right_inv h]

theorem norm_coord_le (p : P) {y : E4} (hy : ‖y‖ ≤ 1) : ‖A.coord (p, y)‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 ((A.image_ball' p).subset ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩)

theorem exists_coord_eq (p : P) {y : E4} (hy : ‖y‖ ≤ 1) :
    ∃ z, ‖z‖ ≤ 1 ∧ A.coord (p, z) = y := by
  obtain ⟨z, hz, e⟩ := (A.image_ball' p).symm.subset (mem_closedBall_zero_iff.2 hy)
  exact ⟨z, mem_closedBall_zero_iff.1 hz, e⟩

theorem mem_target (p : P) {y : E4} (hy : ‖y‖ ≤ 1) : (p, y) ∈ A.chart.target := by
  obtain ⟨z, hz, rfl⟩ := A.exists_coord_eq p hy
  exact A.chart_eq (A.mem_source' p z hz) ▸ A.chart.map_source (A.mem_source' p z hz)

theorem norm_coordInv_le (p : P) {y : E4} (hy : ‖y‖ ≤ 1) : ‖A.coordInv (p, y)‖ ≤ 1 := by
  obtain ⟨z, hz, rfl⟩ := A.exists_coord_eq p hy
  rwa [A.coordInv_coord (A.mem_source' p z hz)]

theorem contDiffAt_coord {x : P × E4} (hx : x ∈ A.chart.source) :
    ContDiffAt ℝ ∞ A.coord x :=
  contDiffAt_snd.comp x (A.chart_contDiffOn'.contDiffAt (A.chart.open_source.mem_nhds hx))

theorem contDiffAt_coordInv {x : P × E4} (hx : x ∈ A.chart.target) :
    ContDiffAt ℝ ∞ A.coordInv x :=
  contDiffAt_snd.comp x
    (A.chart_symm_contDiffOn'.contDiffAt (A.chart.open_target.mem_nhds hx))

theorem hasFDerivAt_coord {p : P} {y : E4} (h : (p, y) ∈ A.chart.source) :
    HasFDerivAt (fun z => A.coord (p, z)) (fderiv ℝ (fun z => A.coord (p, z)) y) y :=
  (((A.contDiffAt_coord h).differentiableAt (by simp)).comp (f := fun z => (p, z)) y
    ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt

theorem hasFDerivAt_coordInv {p : P} {y : E4} (h : (p, y) ∈ A.chart.target) :
    HasFDerivAt (fun z => A.coordInv (p, z)) (fderiv ℝ (fun z => A.coordInv (p, z)) y) y :=
  (((A.contDiffAt_coordInv h).differentiableAt (by simp)).comp (f := fun z => (p, z)) y
    ((differentiableAt_const p).prodMk differentiableAt_id)).hasFDerivAt

/-- The differential of the inverse is inverse to the differential. -/
theorem fderiv_coordInv_comp {p : P} {y : E4} (h : (p, y) ∈ A.chart.source) :
    (fderiv ℝ (fun z => A.coordInv (p, z)) (A.coord (p, y))).comp
      (fderiv ℝ (fun z => A.coord (p, z)) y) = ContinuousLinearMap.id ℝ E4 :=
  ((A.hasFDerivAt_coordInv (A.chart_eq h ▸ A.chart.map_source h)).comp y
    (A.hasFDerivAt_coord h)).unique ((hasFDerivAt_id y).congr_of_eventuallyEq
      (eventually_of_mem ((A.chart.open_source.preimage
        (continuous_const.prodMk continuous_id)).mem_nhds h) fun _ hz => A.coordInv_coord hz))

theorem det_fderiv_coordInv_mul {p : P} {y : E4} (h : (p, y) ∈ A.chart.source) :
    (fderiv ℝ (fun z => A.coordInv (p, z)) (A.coord (p, y))).det *
      (fderiv ℝ (fun z => A.coord (p, z)) y).det = 1 := by
  have e := congrArg ContinuousLinearMap.det (A.fderiv_coordInv_comp h)
  simp only [ContinuousLinearMap.det] at e ⊢
  rw [← LinearMap.det_comp]
  exact e.trans LinearMap.det_id

/-- **The Jacobian is positive on the whole ball.** -/
theorem det_pos (p : P) {y : E4} (hy : ‖y‖ ≤ 1) :
    0 < (fderiv ℝ (fun z => A.coord (p, z)) y).det := by
  have hne : ∀ z ∈ closedBall (0 : E4) 1, (fderiv ℝ (fun w => A.coord (p, w)) z).det ≠ 0 :=
    fun z hz h0 => by
      have e := A.det_fderiv_coordInv_mul (A.mem_source' p z (mem_closedBall_zero_iff.1 hz))
      rw [h0, mul_zero] at e
      exact zero_ne_one e
  have hc : ContinuousOn (fun z => (fderiv ℝ (fun w => A.coord (p, w)) z).det)
      (closedBall (0 : E4) 1) := fun z hz => by
    have h1 : ContDiffAt ℝ 0 (fun x => fderiv ℝ (fun w => A.coord (p, w)) x) z :=
      ((A.contDiffAt_coord (A.mem_source' p z (mem_closedBall_zero_iff.1 hz))).comp z
        (contDiffAt_const.prodMk contDiffAt_id)).fderiv_right (by simp)
    exact (ContinuousLinearMap.continuous_det.continuousAt.comp
      h1.continuousAt).continuousWithinAt
  by_contra hle
  obtain ⟨z, hz, e⟩ := (isPreconnected_closedBall (x := (0 : E4)) (r := 1)).intermediate_value
    (mem_closedBall_zero_iff.2 hy) (mem_closedBall_self zero_le_one) hc
    ⟨not_lt.1 hle, (A.positive' p).le⟩
  exact hne z hz e

theorem bijective_fderiv (p : P) {y : E4} (hy : ‖y‖ ≤ 1) :
    Bijective (fderiv ℝ (fun z => A.coord (p, z)) y) :=
  ((fderiv ℝ (fun z => A.coord (p, z)) y).toContinuousLinearEquivOfDetNeZero
    (A.det_pos p hy).ne').bijective

/-- A change from families of maps that are inverse to each other on open sets. -/
def ofMaps (f g : P × E4 → E4) {U V : Set (P × E4)} (hU : IsOpen U) (hV : IsOpen V)
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V)
    (hl : ∀ x ∈ U, (x.1, f x) ∈ V ∧ g (x.1, f x) = x.2)
    (hr : ∀ x ∈ V, (x.1, g x) ∈ U ∧ f (x.1, g x) = x.2)
    (hball : ∀ p (y : E4), ‖y‖ ≤ 1 → (p, y) ∈ U ∧ ‖f (p, y)‖ ≤ 1)
    (hball' : ∀ p (y : E4), ‖y‖ ≤ 1 → (p, y) ∈ V ∧ ‖g (p, y)‖ ≤ 1)
    (hpos : ∀ p, 0 < (fderiv ℝ (fun y => f (p, y)) 0).det) : BallChange P where
  chart :=
    { toFun := fun x => (x.1, f x)
      invFun := fun x => (x.1, g x)
      source := U
      target := V
      map_source' := fun x hx => (hl x hx).1
      map_target' := fun x hx => (hr x hx).1
      left_inv' := fun x hx => Prod.ext rfl (hl x hx).2
      right_inv' := fun x hx => Prod.ext rfl (hr x hx).2
      open_source := hU
      open_target := hV
      continuousOn_toFun := continuousOn_fst.prodMk hf.continuousOn
      continuousOn_invFun := continuousOn_fst.prodMk hg.continuousOn }
  chart_contDiffOn' := contDiffOn_fst.prodMk hf
  chart_symm_contDiffOn' := contDiffOn_fst.prodMk hg
  chart_fst' _ _ := rfl
  mem_source' p y hy := (hball p y hy).1
  image_ball' p := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_closedBall_zero_iff.2 (hball p y (mem_closedBall_zero_iff.1 hy)).2
    · have h := hball' p z (mem_closedBall_zero_iff.1 hz)
      exact ⟨g (p, z), mem_closedBall_zero_iff.2 h.2, (hr _ h.1).2⟩
  positive' := hpos

/-- The inverse change. -/
def symm : BallChange P where
  chart := A.chart.symm
  chart_contDiffOn' := A.chart_symm_contDiffOn'
  chart_symm_contDiffOn' := by rw [OpenPartialHomeomorph.symm_symm]; exact A.chart_contDiffOn'
  chart_fst' _ hx := A.chart_symm_fst hx
  mem_source' p _ hy := A.mem_target p hy
  image_ball' p := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_closedBall_zero_iff.2 (A.norm_coordInv_le p (mem_closedBall_zero_iff.1 hy))
    · have hz' := mem_closedBall_zero_iff.1 hz
      exact ⟨A.coord (p, z), mem_closedBall_zero_iff.2 (A.norm_coord_le p hz'),
        A.coordInv_coord (A.mem_source' p z hz')⟩
  positive' p := by
    have hz := A.norm_coordInv_le p (y := 0) (by simp)
    have e := A.det_fderiv_coordInv_mul (A.mem_source' p _ hz)
    rw [A.coord_coordInv (A.mem_target p (y := 0) (by simp))] at e
    show 0 < (fderiv ℝ (fun z => A.coordInv (p, z)) 0).det
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos (e.symm ▸ zero_lt_one) with h | h
    · exact h.1
    · exact absurd (A.det_pos p hz) h.2.not_gt

theorem symm_coord (x : P × E4) : A.symm.coord x = A.coordInv x := rfl

/-- The composition: first `A`, then `B`. -/
def trans : BallChange P :=
  ofMaps (fun x => B.coord (x.1, A.coord x)) (fun x => A.coordInv (x.1, B.coordInv x))
    (U := A.chart.source ∩ (fun x => (x.1, A.coord x)) ⁻¹' B.chart.source)
    (V := B.chart.target ∩ (fun x => (x.1, B.coordInv x)) ⁻¹' A.chart.target)
    (ContinuousOn.isOpen_inter_preimage (fun x hx => (continuousAt_fst.prodMk
      (A.contDiffAt_coord hx).continuousAt).continuousWithinAt) A.chart.open_source
      B.chart.open_source)
    (ContinuousOn.isOpen_inter_preimage (fun x hx => (continuousAt_fst.prodMk
      (B.contDiffAt_coordInv hx).continuousAt).continuousWithinAt) B.chart.open_target
      A.chart.open_target)
    (fun x hx => ((B.contDiffAt_coord hx.2).comp x (f := fun x => (x.1, A.coord x))
      (contDiffAt_fst.prodMk (A.contDiffAt_coord hx.1))).contDiffWithinAt)
    (fun x hx => ((A.contDiffAt_coordInv hx.2).comp x (f := fun x => (x.1, B.coordInv x))
      (contDiffAt_fst.prodMk (B.contDiffAt_coordInv hx.1))).contDiffWithinAt)
    (fun ⟨p, y⟩ ⟨h1, h2⟩ => by
      have e := B.coordInv_coord h2
      refine ⟨⟨B.chart_eq h2 ▸ B.chart.map_source h2, ?_⟩, ?_⟩
      · show (p, B.coordInv (p, B.coord (p, A.coord (p, y)))) ∈ A.chart.target
        rw [e]
        exact A.chart_eq h1 ▸ A.chart.map_source h1
      · show A.coordInv (p, B.coordInv (p, B.coord (p, A.coord (p, y)))) = y
        rw [e, A.coordInv_coord h1])
    (fun ⟨p, y⟩ ⟨h1, h2⟩ => by
      have e := A.coord_coordInv h2
      refine ⟨⟨A.chart_symm_eq h2 ▸ A.chart.map_target h2, ?_⟩, ?_⟩
      · show (p, A.coord (p, A.coordInv (p, B.coordInv (p, y)))) ∈ B.chart.source
        rw [e]
        exact B.chart_symm_eq h1 ▸ B.chart.map_target h1
      · show B.coord (p, A.coord (p, A.coordInv (p, B.coordInv (p, y)))) = y
        rw [e, B.coord_coordInv h1])
    (fun p _ hy => ⟨⟨A.mem_source' p _ hy, B.mem_source' p _ (A.norm_coord_le p hy)⟩,
      B.norm_coord_le p (A.norm_coord_le p hy)⟩)
    (fun p _ hy => ⟨⟨B.mem_target p hy, A.mem_target p (B.norm_coordInv_le p hy)⟩,
      A.norm_coordInv_le p (B.norm_coordInv_le p hy)⟩)
    fun p => by
      have h1 := A.norm_coord_le p (y := 0) (by simp)
      show 0 < (fderiv ℝ ((fun y => B.coord (p, y)) ∘ fun y => A.coord (p, y)) 0).det
      rw [((B.hasFDerivAt_coord (B.mem_source' p _ h1)).comp (f := fun y => A.coord (p, y))
        (0 : E4) (A.hasFDerivAt_coord (A.mem_source' p 0 (by simp)))).fderiv,
        ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
      exact mul_pos (B.det_pos p h1) (A.positive' p)

theorem trans_coord (p : P) (y : E4) :
    (A.trans B).coord (p, y) = B.coord (p, A.coord (p, y)) := rfl

/-- A moving positive linear isometry. -/
def ofIsometry (R : P → E4 ≃ₗᵢ[ℝ] E4) (hR : ContDiff ℝ ∞ fun x : P × E4 => R x.1 x.2)
    (hR' : ContDiff ℝ ∞ fun x : P × E4 => (R x.1).symm x.2)
    (hdet : ∀ p, 0 < LinearMap.det ((R p).toLinearEquiv : E4 →ₗ[ℝ] E4)) : BallChange P :=
  ofMaps (fun x => R x.1 x.2) (fun x => (R x.1).symm x.2) isOpen_univ isOpen_univ
    hR.contDiffOn hR'.contDiffOn
    (fun x _ => ⟨mem_univ _, (R x.1).symm_apply_apply x.2⟩)
    (fun x _ => ⟨mem_univ _, (R x.1).apply_symm_apply x.2⟩)
    (fun p y hy => ⟨mem_univ _, by rw [LinearIsometryEquiv.norm_map]; exact hy⟩)
    (fun p y hy => ⟨mem_univ _, by rw [LinearIsometryEquiv.norm_map]; exact hy⟩)
    fun p => by
      rw [show fderiv ℝ (fun y => R p y) 0 = ((R p).toContinuousLinearEquiv : E4 →L[ℝ] E4) from
        (R p).toContinuousLinearEquiv.fderiv]
      exact hdet p

/-- A change pulled back along a smooth map of parameters. -/
def comap {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (a : Q → P)
    (ha : ContDiff ℝ ∞ a) : BallChange Q :=
  have hc : ContDiff ℝ ∞ fun x : Q × E4 => (a x.1, x.2) :=
    (ha.comp contDiff_fst).prodMk contDiff_snd
  ofMaps (fun x => A.coord (a x.1, x.2)) (fun x => A.coordInv (a x.1, x.2))
    (U := (fun x => (a x.1, x.2)) ⁻¹' A.chart.source)
    (V := (fun x => (a x.1, x.2)) ⁻¹' A.chart.target)
    (A.chart.open_source.preimage hc.continuous) (A.chart.open_target.preimage hc.continuous)
    (fun x hx => (ContDiffAt.comp (g := A.coord) x (A.contDiffAt_coord hx)
      hc.contDiffAt).contDiffWithinAt)
    (fun x hx => (ContDiffAt.comp (g := A.coordInv) x (A.contDiffAt_coordInv hx)
      hc.contDiffAt).contDiffWithinAt)
    (fun x hx => ⟨by
      show (a x.1, A.coord (a x.1, x.2)) ∈ A.chart.target
      rw [← A.chart_eq hx]
      exact A.chart.map_source hx, A.coordInv_coord hx⟩)
    (fun x hx => ⟨by
      show (a x.1, A.coordInv (a x.1, x.2)) ∈ A.chart.source
      rw [← A.chart_symm_eq hx]
      exact A.chart.map_target hx, A.coord_coordInv hx⟩)
    (fun p _ hy => ⟨A.mem_source' _ _ hy, A.norm_coord_le (a p) hy⟩)
    (fun p _ hy => ⟨A.mem_target _ hy, A.norm_coordInv_le (a p) hy⟩)
    fun p => A.positive' (a p)

theorem comap_coord {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] (a : Q → P)
    (ha : ContDiff ℝ ∞ a) (q : Q) (y : E4) : (A.comap a ha).coord (q, y) = A.coord (a q, y) :=
  rfl

/-- Points of the sphere go to points of the sphere. -/
theorem norm_coord_eq_one (p : P) {y : E4} (hy : ‖y‖ = 1) : ‖A.coord (p, y)‖ = 1 := by
  refine (A.norm_coord_le p hy.le).antisymm (not_lt.1 fun hlt => ?_)
  set z := A.coord (p, y)
  have hz : ‖z‖ ≤ 1 := hlt.le
  have hzt := A.mem_target p hz
  have hmax : IsLocalMax (fun w => ‖A.coordInv (p, w)‖ ^ 2) z := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hlt)] with w hw
    rw [A.coordInv_coord (A.mem_source' p y hy.le), hy]
    exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).2
      (A.norm_coordInv_le p (mem_ball_zero_iff.1 hw).le)
  have hd := hmax.hasFDerivAt_eq_zero (A.hasFDerivAt_coordInv hzt).norm_sq
  obtain ⟨v, hv⟩ := (A.symm.bijective_fderiv p hz).2 y
  change fderiv ℝ (fun w => A.coordInv (p, w)) z v = y at hv
  have e := congrArg (fun L : E4 →L[ℝ] ℝ => L v) hd
  rw [show A.coordInv (p, z) = y from A.coordInv_coord (A.mem_source' p y hy.le)] at e
  simp [hv, hy] at e

theorem norm_coordInv_eq_one (p : P) {y : E4} (hy : ‖y‖ = 1) : ‖A.coordInv (p, y)‖ = 1 :=
  A.symm.norm_coord_eq_one p hy

theorem norm_coord_lt_one (p : P) {y : E4} (hy : ‖y‖ < 1) : ‖A.coord (p, y)‖ < 1 := by
  refine (A.norm_coord_le p hy.le).lt_of_ne fun h => hy.ne ?_
  rw [← A.coordInv_coord (A.mem_source' p y hy.le)]
  exact A.norm_coordInv_eq_one p h

/-- A change on the sphere. -/
def sphereMap (p : P) (x : S3) : S3 :=
  ⟨A.coord (p, x), mem_sphere_zero_iff_norm.2
    (A.norm_coord_eq_one p (mem_sphere_zero_iff_norm.1 x.2))⟩

theorem contMDiff_sphereMap :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun x : P × S3 => A.sphereMap x.1 x.2 := by
  refine ContMDiff.codRestrict_sphere (f := fun x : P × S3 => A.coord (x.1, (x.2 : E4))) ?_
    fun x => (A.sphereMap x.1 x.2).2
  intro x
  exact (A.contDiffAt_coord (A.mem_source' x.1 _
    (mem_sphere_zero_iff_norm.1 x.2.2).le)).contMDiffAt.comp
      (f := fun x : P × S3 => (x.1, (x.2 : E4))) x
      ((contMDiff_fst.prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)) x)

/-- **The diffeomorphism of the sphere of a change.** -/
def sphereDiffeo (p : P) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 where
  toFun := A.sphereMap p
  invFun := A.symm.sphereMap p
  left_inv x := Subtype.ext
    (A.coordInv_coord (A.mem_source' p _ (mem_sphere_zero_iff_norm.1 x.2).le))
  right_inv x := Subtype.ext
    (A.coord_coordInv (A.mem_target p (mem_sphere_zero_iff_norm.1 x.2).le))
  contMDiff_toFun := A.contMDiff_sphereMap.comp (f := fun x : S3 => (p, x))
    (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := A.symm.contMDiff_sphereMap.comp (f := fun x : S3 => (p, x))
    (contMDiff_const.prodMk contMDiff_id)

theorem coe_sphereDiffeo (p : P) (x : S3) : (A.sphereDiffeo p x : E4) = A.coord (p, x) := rfl

theorem contMDiff_sphereDiffeo :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun x : P × S3 => A.sphereDiffeo x.1 x.2 :=
  A.contMDiff_sphereMap

theorem contMDiff_sphereDiffeo_symm :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 3)) (𝓡 3) ∞ fun x : P × S3 => (A.sphereDiffeo x.1).symm x.2 :=
  A.symm.contMDiff_sphereMap

/-- At the sphere a change does not turn the outward direction inwards. -/
theorem inner_fderiv_nonneg (p : P) {y : E4} (hy : ‖y‖ = 1) :
    0 ≤ ⟪A.coord (p, y), fderiv ℝ (fun z => A.coord (p, z)) y y⟫ := by
  have hl : HasDerivAt (fun s : ℝ => s • y) y 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
  have hd := ((A.hasFDerivAt_coord (A.mem_source' p y hy.le)).comp_hasDerivAt_of_eq 1 hl
    (one_smul ℝ y).symm).norm_sq
  refine nonneg_of_mul_nonneg_right (a := (2 : ℝ)) ?_ two_pos
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (1 : ℝ) (s := Iio (1 : ℝ)) fun s hs => hs.ne)
  simp only [comp_apply, one_smul] at hlim
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)] with s hs1 hs0
  have h : ‖A.coord (p, s • y)‖ ≤ 1 := A.norm_coord_le p (by
    rw [norm_smul, hy, mul_one, Real.norm_of_nonneg (le_of_lt hs0)]
    exact le_of_lt hs1)
  rw [slope_def_field]
  refine div_nonneg_of_nonpos ?_ (sub_nonpos.2 (le_of_lt hs1))
  simp only [one_smul, A.norm_coord_eq_one p hy]
  linarith [(sq_le_sq₀ (norm_nonneg _) zero_le_one).2 h]

/-- **A change keeps the orientation of the sphere.** -/
theorem preserves_sphereDiffeo (p : P) :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (A.sphereDiffeo p) := by
  rw [Manifold.Orientation.preserves_iff]
  intro x
  set y := A.sphereDiffeo p x
  have hx := mem_sphere_zero_iff_norm.1 x.2
  have hs := A.mem_source' p _ hx.le
  set D := fderiv ℝ (fun z => A.coord (p, z)) (x : E4)
  set w := fderiv ℝ (fun z => A.coordInv (p, z)) (y : E4) (y : E4)
  have hyx : A.coordInv (p, (y : E4)) = x := A.coordInv_coord hs
  have hw : D w = y := by
    have h := congrArg (fun L : E4 →L[ℝ] E4 => L (y : E4))
      (A.symm.fderiv_coordInv_comp (A.mem_target p (mem_sphere_zero_iff_norm.1 y.2).le))
    change fderiv ℝ (fun z => A.coord (p, z)) (A.coordInv (p, (y : E4))) w = y at h
    rwa [hyx] at h
  have hxw : 0 ≤ ⟪(x : E4), w⟫ := by
    have h := A.symm.inner_fderiv_nonneg p (mem_sphere_zero_iff_norm.1 y.2)
    rw [A.symm_coord, hyx] at h
    exact h
  set M : E4 →ₗ[ℝ] E4 :=
    D.toLinearMap ∘ₗ LinearMap.transvection (innerSL ℝ (x : E4)).toLinearMap (w - x)
  have hM : ∀ v, M v = D v + ⟪(x : E4), v⟫ • ((y : E4) - D x) := fun v => by
    simp [M, LinearMap.transvection.apply, hw]
  have hd := ((A.sphereDiffeo p).contMDiff x).mdifferentiableAt (by simp)
  have hlin : ∀ v, mvfderiv (𝓡 3) (Subtype.val : S3 → E4) y
      (mfderiv (𝓡 3) (𝓡 3) (A.sphereDiffeo p) x v) =
      M (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) x v) := fun v => by
    have h1 := Manifold.mvfderiv_comp_mfderiv
      ((contMDiff_coe_sphere (m := 1) y).mdifferentiableAt one_ne_zero) hd
    set u : E4 := mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) x v
    have hu : ⟪(x : E4), u⟫ = 0 := Submodule.mem_orthogonal_singleton_iff_inner_right.1 <| by
      rw [← range_mvfderiv_subtypeVal (n := 3) x]
      exact ⟨v, rfl⟩
    have h3 : (mfderiv (𝓡 3) 𝓘(ℝ, E4) (fun u : S3 => A.coord (p, (u : E4))) x v : E4) = M u := by
      rw [Manifold.mfderiv_comp_coe_sphere (n := 3) (fun z : E4 => A.coord (p, z)) x
        (A.hasFDerivAt_coord hs).differentiableAt, hM, hu, zero_smul, add_zero]
      rfl
    exact (congrArg (fun L => L v) h1).symm.trans h3
  have hMx : M x = y := by
    rw [hM, real_inner_self_eq_norm_sq, hx]
    simp
  have hD : ∀ u, ⟪(x : E4), u⟫ = 0 → M u = D u := fun u hu => by simp [hM, hu]
  have htan : ∀ u, ⟪(x : E4), u⟫ = 0 → ⟪(y : E4), D u⟫ = 0 := fun u hu => by
    obtain ⟨v, hv⟩ : u ∈ (mvfderiv (𝓡 3) (Subtype.val : S3 → E4) x).range := by
      rw [range_mvfderiv_subtypeVal (n := 3) x]
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 hu
    rw [← hD u hu]
    refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
    rw [← range_mvfderiv_subtypeVal (n := 3) y]
    exact ⟨_, (hlin v).trans (congrArg M hv)⟩
  have hMinj : Injective M := by
    refine (injective_iff_map_eq_zero M).2 fun v hv => ?_
    set c := ⟪(x : E4), v⟫
    have hvx : ⟪(x : E4), v - c • (x : E4)⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
      simp [c]
    have e : D (v - c • (x : E4)) = -(c • (y : E4)) := by
      rw [← hD _ hvx, map_sub, map_smul, hv, hMx, zero_sub]
    have hc : c = 0 := by
      have h := htan _ hvx
      rwa [e, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
        mem_sphere_zero_iff_norm.1 y.2, one_pow, mul_one, neg_eq_zero] at h
    rw [hc, zero_smul, zero_smul, sub_zero, neg_zero] at e
    exact (A.bijective_fderiv p hx.le).1 (e.trans (map_zero D).symm)
  have hMdet : 0 < LinearMap.det M := by
    have h0 : LinearMap.det M ≠ 0 := fun h => by
      obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
      exact hv0 (hMinj (hv.trans (map_zero M).symm))
    have he : LinearMap.det M = D.det * ⟪(x : E4), w⟫ := by
      rw [LinearMap.det_comp, LinearMap.transvection.det]
      simp [ContinuousLinearMap.det, inner_sub_right, hx]
    rw [he] at h0 ⊢
    exact mul_pos (A.det_pos p hx.le) (hxw.lt_of_ne (right_ne_zero_of_mul h0).symm)
  have hinj : Injective (mfderiv (𝓡 3) (𝓡 3) (A.sphereDiffeo p) x) := fun v v' h => by
    have h1 := hlin v
    rw [h, hlin v'] at h1
    exact injective_mvfderiv_subtypeVal_sphere x (hMinj h1.symm)
  let Df : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡 3) (𝓡 3) (A.sphereDiffeo p) x
  let A₀ : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    LinearEquiv.ofInjectiveEndo (Df : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) hinj
  let A' : TangentSpace (𝓡 3) x ≃ₗ[ℝ] TangentSpace (𝓡 3) y := A₀
  refine ⟨A', fun v => rfl, ?_⟩
  exact (Manifold.map_sphereOrientation_eq_iff 3 x y A' M hMx hlin).2 hMdet

end BallChange

end Lasagna.GlTwo

end
