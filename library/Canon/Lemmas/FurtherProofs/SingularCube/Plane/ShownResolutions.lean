/-
The resolutions of a diagram beside a Hopf link in the 3-sphere, over the plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Beside
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Slab

/-!
# The resolutions of a diagram beside a Hopf link, over the plane

In the 3-sphere the resolutions of a diagram beside a Hopf link lie in a chart off the Hopf link and
its arc.  There they are the zeros of functions on the plane, and so are the saddles at the
crossings.

## Main definitions

* `FurtherProofs.SingularCube.saddlePicture`: the functions.
* `FurtherProofs.SingularCube.SaddleCube.IsShownBy`: they show the resolutions and the saddles.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.IsPlanarAt.isShownBy`
* `FurtherProofs.SingularCube.SaddleCube.IsShownBy.mem_iff_of_saddle`
-/

open Set Filter Topology Diagram Metric SingularInstanton Jordan
open scoped ContDiff Manifold
open InstantonFloer.CubeExample

noncomputable section

namespace FurtherProofs.SingularCube

/-- A function on the plane that changes at each crossing `i` with the time `τ i`. -/
def saddlePicture {ι : Type*} [Fintype ι] (g : ℂ → ℝ) (b : ι → ℂ → ℝ) (τ : ι → ℝ) (z : ℂ) : ℝ :=
  g z + ∑ i, saddleTime (τ i) * b i z

/-- The times of a resolution: the saddles lead from the time `0` to the time `1`. -/
def resolutionTime {ι : Type*} (v : ι → Fin 2) (i : ι) : ℝ := if v i = 0 then 1 else 0

/-- The function changes linearly at a crossing, from the resolution `1` to the resolution `0`. -/
theorem saddlePicture_update {ι : Type*} [Fintype ι] [DecidableEq ι] (g : ℂ → ℝ) (b : ι → ℂ → ℝ)
    {u : ι → Fin 2} {i : ι} (hu : u i = 0) (t : ℝ) (z : ℂ) :
    saddlePicture g b (Function.update (resolutionTime u) i t) z =
      saddlePicture g b (resolutionTime (Function.update u i 1)) z + (saddleTime t + 1) / 2 *
        (saddlePicture g b (resolutionTime u) z -
          saddlePicture g b (resolutionTime (Function.update u i 1)) z) := by
  have h1 : resolutionTime (Function.update u i 1) = Function.update (resolutionTime u) i 0 := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp [resolutionTime]
    · simp [resolutionTime, hj]
  have h2 : Function.update (resolutionTime u) i 1 = resolutionTime u := by
    rw [Function.update_eq_self_iff, resolutionTime, if_pos hu]
  have h3 (t : ℝ) : saddlePicture g b (Function.update (resolutionTime u) i t) z = g z +
      (saddleTime t * b i z + ∑ j ∈ {i}ᶜ, saddleTime (resolutionTime u j) * b j z) := by
    rw [saddlePicture, Fintype.sum_eq_add_sum_compl i, Function.update_self]
    refine congrArg (fun x => g z + (saddleTime t * b i z + x))
      (Finset.sum_congr rfl fun j hj => ?_)
    rw [Function.update_of_ne (by simpa using hj)]
  have h4 := h3 1
  rw [h2, saddleTime_of_ge (t := 1) (by norm_num)] at h4
  rw [h1, h3, h3, h4, saddleTime_of_le (t := 0) (by norm_num)]
  ring

/-- The functions `saddlePicture g b` on the plane show the resolutions of the diagram `P` among the
links of the cube `X`, and the saddles at its crossings, in the chart `κ`.  Off the chart the links
are `L₀`. -/
structure SaddleCube.IsShownBy {N : ℕ} (X : SaddleCube N) {P : PD} (c : P.Crossing → Fin N)
    (w : (P.Crossing → Fin 3) → Fin N → Fin 3)
    (L₀ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (g : ℂ → ℝ) (b : P.Crossing → ℂ → ℝ)
    (κ : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop where
  mem_iff (v : P.Crossing → Fin 2) (p : ℂ × ℝ) : κ p ∈ (X.link (w (raise _ v))).link.carrier ↔
    saddlePicture g b (resolutionTime v) p.1 = 0 ∧ p.2 = 0
  mem_iff_of_notMem (v : P.Crossing → Fin 2) {y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} :
    y ∉ range κ → (y ∈ (X.link (w (raise _ v))).link.carrier ↔ y ∈ L₀)
  turnEquation_iff (τ : P.Crossing → ℝ) (i : P.Crossing) {q : EuclideanSpace ℝ (Fin 3)} : ‖q‖ ≤ 2 →
    (turnEquation 1 (τ i, q) = 0 ↔ ∃ z, saddlePicture g b τ z = 0 ∧ κ (z, 0) = X.ball (c i) q)
  exists_apply_eq {i : P.Crossing} {z : ℂ} : b i z ≠ 0 → ∃ q, ‖q‖ < 1 ∧ X.ball (c i) q = κ (z, 0)

/-- **The saddle at a crossing** lies over the zeros of the functions on the plane: here `S` is its
part at the time `t`. -/
theorem SaddleCube.IsShownBy.mem_iff_of_saddle {N : ℕ} {X : SaddleCube N} {P : PD}
    {c : P.Crossing → Fin N} {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {L₀ g b κ}
    (h : X.IsShownBy c w L₀ g b κ) (hκ : Function.Injective κ) (u : P.Crossing → Fin 2)
    (i : P.Crossing) {t : ℝ} {S : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hS : ∀ y ∉ X.ball (c i) '' closedBall 0 1, y ∈ S ↔ y ∈ (X.link (w (raise _ u))).link.carrier)
    (hS' : ∀ q, ‖q‖ ≤ 1 → (X.ball (c i) q ∈ S ↔ turnEquation 1 (t, q) = 0)) (p : ℂ × ℝ) :
    κ p ∈ S ↔ saddlePicture g b (Function.update (resolutionTime u) i t) p.1 = 0 ∧ p.2 = 0 := by
  by_cases hp : κ p ∈ X.ball (c i) '' closedBall 0 1
  · obtain ⟨q, hq, hqp⟩ := hp
    have hq := mem_closedBall_zero_iff.1 hq
    have h1 := h.turnEquation_iff (Function.update (resolutionTime u) i t) i
      (hq.trans one_le_two)
    rw [Function.update_self] at h1
    rw [← hqp, hS' q hq, h1, hqp]
    constructor
    · rintro ⟨z, hz, h2⟩
      exact hκ h2 ▸ ⟨hz, rfl⟩
    · exact fun h2 => ⟨p.1, h2.1, congrArg κ (Prod.ext rfl h2.2.symm)⟩
  · rw [hS _ hp, h.mem_iff]
    refine and_congr_left fun h2 => ?_
    have h3 : b i p.1 = 0 := by
      by_contra h3
      obtain ⟨q, hq, h4⟩ := h.exists_apply_eq h3
      exact hp ⟨q, mem_closedBall_zero_iff.2 hq.le, h4.trans (congrArg κ (Prod.ext rfl h2.symm))⟩
    have h4 : saddlePicture g b (Function.update (resolutionTime u) i t) p.1 =
        saddlePicture g b (resolutionTime u) p.1 := by
      refine congrArg (g p.1 + ·) (Finset.sum_congr rfl fun j _ => ?_)
      by_cases hj : j = i
      · rw [hj, h3, mul_zero, mul_zero]
      · rw [Function.update_of_ne hj]
    rw [h4]

/-- The resolutions have the times of the vertices. -/
theorem edgeTime_vertexIndex {n : ℕ} (v : Fin n → Fin 2) :
    edgeTime (vertexIndex v) (vertexIndex v) 0 = resolutionTime v := funext fun i => by
  have h1 : ∀ j : Fin 2, ((j : ℕ) : ZMod 3) = 1 ↔ j ≠ 0 := by decide
  rw [edgeTime, if_pos rfl, resolutionTime]
  by_cases hi : v i = 0
  · rw [if_neg fun h2 => (h1 (v i)).1 h2 hi, if_pos hi]
  · rw [if_pos ((h1 (v i)).2 hi), if_neg hi]

/-- **The resolutions of a diagram beside a Hopf link**, over the plane.  The Hopf link consists of
the loop `L₁` and of the circle around it, and it does not meet a slab around the graph of `H`.  The
resolutions lie on this graph. -/
theorem SaddleCube.IsPlanarAt.isShownBy {N : ℕ} {X : SaddleCube N} {P : PD}
    {C : PlanarCube P.addLoop (Sum.inr (Fin.last _))} {c : P.Crossing → Fin N}
    {w : (P.Crossing → Fin 3) → Fin N → Fin 3} {Φ} (hX : X.IsPlanarAt C c w Φ)
    {L₁ : Set (EuclideanSpace ℝ (Fin 3))} {m : ℕ}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {D : PlaneDiagram m}
    {c' : EuclideanSpace ℝ (Fin 2) → Bool} {σ : P.Crossing → ℝ}
    (h : IsColouredSystem D K c' C.chart σ)
    (hL : ∀ v : P.Crossing → ZMod 3, (C.link v).carrier = smoothing K C.chart v ∪ L₁)
    {U H : EuclideanSpace ℝ (Fin 2) → ℝ} (hU : IsPlaneBase D K c' C.chart σ U H) {ε : ℝ}
    (hε : ε ≠ 0) (hκ : ∀ p, slab H ε p ∉ L₁ ∪ crossDisk C.strand '' sphere 0 1) :
    X.IsShownBy c w (Φ ∘ Knot.stereoInv '' (L₁ ∪ crossDisk C.strand '' sphere 0 1))
      (fun z => U (Complex.orthonormalBasisOneI.repr z))
      (fun i z => planeBend (C.chart i) (σ i) (Complex.orthonormalBasisOneI.repr z))
      (Φ ∘ Knot.stereoInv ∘ slab H ε) := by
  set Ψ : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := Φ ∘ Knot.stereoInv
  have hi : Function.Injective Ψ := Φ.injective.comp Knot.stereoInv_injective
  set ρ := Complex.orthonormalBasisOneI.repr
  have h01 (v : P.Crossing → Fin 2) (i) : vertexIndex v i ≠ 2 := by
    have h1 : ∀ j : Fin 2, ((j : ℕ) : ZMod 3) ≠ 2 := by decide
    exact h1 (v i)
  have hκQ := hκ
  set κ := slab H ε
  have hκ : ∀ p, shadow (κ p) = p.1 := shadow_slab
  have hκ0 (p) : κ p 2 = H (vertProj (κ p)) ↔ p.2 = 0 := by
    have h1 : κ p 2 = H (vertProj (κ p)) + ε * Real.arctan p.2 := overGraph_apply_two _
    rw [h1, add_eq_left]
    simp [hε]
  have hκ1 {q} (hq : q 2 = H (vertProj q)) : κ (shadow q, 0) = q := by
    have h1 := shadow_eq_iff.1 (hκ (shadow q, 0))
    exact eq_of_vertProj_eq_of_apply_two_eq h1 (((hκ0 _).2 rfl).trans (h1 ▸ hq.symm))
  have hsm (v : P.Crossing → Fin 2) (q) : q ∈ smoothing K C.chart (vertexIndex v) ↔
      (planeCurve C.chart σ U H).picture (resolutionTime v) (shadow q) = 0 ∧
        q 2 = H (vertProj q) := edgeTime_vertexIndex v ▸ hU.mem_smoothing_iff h (h01 v) q
  have hlink (v : P.Crossing → Fin 2) : (X.link (w (raise _ v))).link.carrier =
      Ψ '' (smoothing K C.chart (vertexIndex v) ∪ (L₁ ∪ crossDisk C.strand '' sphere 0 1)) := by
    refine (hX.carrier_link (raise _ v)).trans ?_
    rw [image_image, ← union_assoc]
    exact congrArg (fun S => Ψ '' (S ∪ _)) (hL (vertexIndex v))
  refine ⟨fun v p => ?_, fun v y hy => ?_, fun τ i q hq => ?_, fun {i z} hz => ?_⟩
  · rw [hlink]
    refine hi.mem_set_image.trans ?_
    rw [mem_union, or_iff_left (hκQ p), hsm, hκ, hκ0]
    exact Iff.rfl
  · rw [hlink, image_union, mem_union, or_iff_right]
    rintro ⟨q, hq, rfl⟩
    exact hy ⟨_, congrArg Ψ (hκ1 ((hsm v q).1 hq).2)⟩
  · rw [hX.ball_apply i q hq]
    refine (hU.iff_turnEquation h τ i ?_).symm.trans ⟨fun h1 => ?_, ?_⟩
    · exact mem_closedBall_zero_iff.2 (norm_prod_le_iff.2
        ⟨(PiLp.norm_apply_le q 1).trans hq, (PiLp.norm_apply_le q 2).trans hq⟩)
    · refine ⟨shadow (C.chart i q), ?_, congrArg Ψ (hκ1 h1.2)⟩
      exact (PlaneCurve.picture_shadow _ _ _).trans h1.1
    · rintro ⟨z, hz, h1⟩
      have h1 : κ (z, 0) = C.chart i q := hi h1
      have h2 := hκ (z, 0)
      have h3 := (hκ0 (z, 0)).2 rfl
      rw [h1] at h2 h3
      exact ⟨(PlaneCurve.picture_shadow _ _ _).symm.trans (h2 ▸ hz), h3⟩
  · have hφ := h.isChartSystem.isCrossingChart i
    obtain ⟨p, hp, hpz⟩ := hφ.exists_of_mem_tsupport _ (subset_tsupport _ hz)
    set q : EuclideanSpace ℝ (Fin 3) := !₂[chartHeight p, p.1, p.2]
    have hq : ‖q‖ < 1 := by
      have h1 := chartHeight_sq_le p
      rw [← abs_norm, ← sq_lt_one_iff_abs_lt_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      show chartHeight p ^ 2 + p.1 ^ 2 + p.2 ^ 2 < 1
      linarith
    have h1 : vertProj (C.chart i q) = ρ z := (hφ.vertProj_apply q).trans hpz
    have h2 : shadow (C.chart i q) = z := by
      rw [shadow, h1]
      exact ρ.symm_apply_apply z
    refine ⟨q, hq, (hX.ball_apply i q (hq.le.trans one_le_two)).trans (congrArg Ψ ?_)⟩
    rw [← h2, hκ1]
    rw [h1, ← hpz]
    exact (hU.height_planeChart i p (ball_subset_closedBall (mem_ball_of_le hp))).symm

end FurtherProofs.SingularCube
