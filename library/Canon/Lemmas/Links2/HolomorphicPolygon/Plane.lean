/-
Regular holomorphic polygons in the complex plane.
-/
import Canon.Lemmas.Links2.HolomorphicPolygon.Model
import Canon.Lemmas.Links2.HolomorphicPolygon.SmoothlyRegular
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Regular polygons in the plane

For the complex structure of the plane the linearised equation at a holomorphic polygon is the
inhomogeneous Cauchy-Riemann equation, whatever the polygon; only the tangent lines along the sides
depend on it.

## Main results

* `Published2.HolomorphicPolygon.isSmoothlyRegular_plane_iff`: regularity in the plane.
-/

open scoped Manifold ContDiff Topology

open FloerAnalysis HeegaardFloer Metric

noncomputable section

namespace Published2.HolomorphicPolygon

variable {d m : ℕ}

theorem diskExtension_of_mem {X : Type*} [TopologicalSpace X] (u : C(closedBall (0 : ℂ) 1, X))
    {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) : diskExtension u z = u ⟨z, hz⟩ :=
  dif_pos hz

theorem continuousOn_diskExtension {X : Type*} [TopologicalSpace X]
    (u : C(closedBall (0 : ℂ) 1, X)) : ContinuousOn (diskExtension u) (closedBall 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u.continuous.congr fun z => (diskExtension_of_mem u z.2).symm

/-- The disk does not contain the vertices. -/
theorem ball_subset_sdiff_vertices (P : PolygonVertices m) : ball (0 : ℂ) 1 ⊆
    closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I) := by
  refine fun z hz => ⟨ball_subset_closedBall hz, ?_⟩
  rintro ⟨j, rfl⟩
  simp [Complex.norm_exp_ofReal_mul_I] at hz

/-- A point of the circle that is no vertex lies inside a side. -/
theorem exists_mem_side (P : PolygonVertices m) {z : ℂ} (hz : ‖z‖ = 1)
    (hv : ∀ j : Fin (m + 1), z ≠ Complex.exp (P.angle j.castSucc * Complex.I)) :
    ∃ j : Fin (m + 1), ∃ t ∈ Set.Ioo (P.angle j.succ) (P.angle j.castSucc),
      z = Complex.exp (t * Complex.I) := by
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ioc Real.two_pi_pos z.arg
    (P.angle (Fin.last (m + 1)))
  set t := z.arg + n • (2 * Real.pi) with ht
  have hzt : z = Complex.exp (t * Complex.I) := by
    have h1 : ((t : ℝ) : ℂ) * Complex.I = z.arg * Complex.I + n * (2 * Real.pi * Complex.I) := by
      rw [ht]
      push_cast [zsmul_eq_mul]
      ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have h2 := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h2
    exact h2.symm
  by_contra hcon
  push Not at hcon
  have key : ∀ k : Fin (m + 2), t ≤ P.angle k := fun k => by
    induction k using Fin.induction with
    | zero =>
      have := hn.2
      rwa [P.angle_last, sub_add_cancel] at this
    | succ i ih =>
      by_contra h
      exact hcon i t ⟨not_le.1 h, lt_of_le_of_ne ih fun h' => hv i (by rw [← h', ← hzt])⟩ hzt
  exact absurd (key (Fin.last _)) (not_le.2 hn.1)

/-- A holomorphic polygon is smooth away from its vertices. -/
theorem _root_.Published2.IsHolomorphicPolygon.contMDiffOn_diskExtension {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X] {J : ℂ → ∀ p : X, TangentSpace I p →L[ℝ] TangentSpace I p}
    {P : PolygonVertices m} {T : Fin (m + 1) → Set X} {x : Fin m → X} {y : X}
    {u : C(closedBall (0 : ℂ) 1, X)} (h : IsHolomorphicPolygon I J P T x y u) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u)
      (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) := by
  obtain ⟨-, -, f, hf, hs, -⟩ := h
  exact hs.congr fun z hz => (diskExtension_of_mem u hz.1).trans (hf ⟨z, _⟩).symm

/-- The complex structure of `ℂ^d`. -/
def standardStructure (d : ℕ) : ℂ → (Fin d → ℂ) → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  fun _ _ => Complex.I • ContinuousLinearMap.id ℝ (Fin d → ℂ)

/-- The complex structure of `ℂ^d` has square `-1`. -/
theorem standardStructure_apply_apply {d : ℕ} (z : ℂ) (p v : Fin d → ℂ) :
    standardStructure d z p (standardStructure d z p v) = -v := by
  change Complex.I • Complex.I • v = -v
  rw [smul_smul, Complex.I_mul_I, neg_one_smul]

theorem linearization_standardStructure (u ξ : ℂ → Fin d → ℂ) (z : ℂ) :
    linearization (X := Fin d → ℂ) (standardStructure d) u ξ z =
      fderiv ℝ ξ z 1 + Complex.I • fderiv ℝ ξ z Complex.I := by
  rw [linearization_model]
  have h : fderiv ℝ (standardStructure d z) (u z) = 0 := fderiv_const_apply _
  rw [h]
  exact add_zero _

/-- In the plane the linearised equation is the Cauchy-Riemann equation. -/
theorem linearization_plane (u : ℂ → Fin 1 → ℂ) {g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℝ g z) :
    linearization (X := Fin 1 → ℂ) (standardStructure 1) u (fun z => (fun _ => g z : Fin 1 → ℂ)) z =
      (fun _ => fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I : Fin 1 → ℂ) := by
  rw [linearization_standardStructure]
  have h : fderiv ℝ (fun z => (fun _ => g z : Fin 1 → ℂ)) z =
      ContinuousLinearMap.pi fun _ => fderiv ℝ g z := fderiv_pi fun _ => hg
  rw [h]
  rfl

/-- A function smooth in the disk and zero near and beyond its boundary is smooth. -/
theorem contDiff_of_eq_zero {φ : ℂ → ℂ} (hφ : ContDiffOn ℝ ∞ φ (ball 0 1)) {r : ℝ} (hr : r < 1)
    (h0 : ∀ z, r < ‖z‖ → φ z = 0) : ContDiff ℝ ∞ φ := by
  rw [contDiff_iff_contDiffAt]
  intro z
  rcases lt_or_ge ‖z‖ 1 with h | h
  · exact hφ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 h))
  · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (hr.trans_le h)] with v hv
    exact h0 v hv

/-- A function decays at a point of the circle with its first derivatives when it is differentiable
with continuous derivative near this point and zero there. -/
theorem decaysAt_of_contDiffAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : ℂ → F}
    {v : ℂ} (h : ContDiffAt ℝ 1 ν v) (h0 : ν v = 0) : DecaysAt ν v := by
  obtain ⟨C, hC⟩ := ((h.differentiableAt one_ne_zero).hasFDerivAt.isBigO_sub).bound
  have h2 : ∀ᶠ z in 𝓝 v, ‖fderiv ℝ ν z‖ < ‖fderiv ℝ ν v‖ + 1 :=
    ((h.continuousAt_fderiv one_ne_zero).norm).eventually_lt_const (lt_add_one _)
  refine ⟨1, one_pos, max C (‖fderiv ℝ ν v‖ + 1), nhdsWithin_le_nhds ?_⟩
  filter_upwards [hC, h2] with z hz hz'
  rw [h0, sub_zero] at hz
  rw [Real.rpow_one, sub_self, Real.rpow_zero, mul_one]
  exact ⟨hz.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    hz'.le.trans (le_max_right _ _)⟩

/-- A field with one component decays where this component does. -/
theorem decaysAt_single_iff {g : ℂ → ℂ} {v : ℂ} (hg : DifferentiableOn ℝ g (ball 0 1)) :
    DecaysAt (fun z => (fun _ => g z : Fin 1 → ℂ)) v ↔ DecaysAt g v := by
  refine exists_congr fun δ => and_congr_right fun _ => exists_congr fun C => ?_
  refine Filter.eventually_congr ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h1 : fderiv ℝ (fun z => (fun _ => g z : Fin 1 → ℂ)) z =
      ContinuousLinearMap.pi fun _ => fderiv ℝ g z :=
    fderiv_pi fun _ => (hg z hz).differentiableAt (isOpen_ball.mem_nhds hz)
  have h2 : ‖(ContinuousLinearMap.pi fun _ => fderiv ℝ g z : ℂ →L[ℝ] Fin 1 → ℂ)‖ =
      ‖fderiv ℝ g z‖ := by
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
      (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
    · exact (pi_norm_const (ι := Fin 1) (fderiv ℝ g z v)).le.trans
        (ContinuousLinearMap.le_opNorm _ _)
    · exact (pi_norm_const (ι := Fin 1) (fderiv ℝ g z v)).ge.trans
        (ContinuousLinearMap.le_opNorm (ContinuousLinearMap.pi fun _ => fderiv ℝ g z :
          ℂ →L[ℝ] Fin 1 → ℂ) v)
  rw [h1, h2, pi_norm_const]

/-- **Regular polygons in the plane**: the inhomogeneous Cauchy-Riemann equation is solvable with
values that are tangent to the sides and decay at the vertices. -/
theorem isSmoothlyRegular_plane_iff {P : PolygonVertices m} {T : Fin (m + 1) → Set (Fin 1 → ℂ)}
    {x : Fin m → Fin 1 → ℂ} {y : Fin 1 → ℂ} {u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)} :
    IsSmoothlyRegular (X := Fin 1 → ℂ) (standardStructure 1) P T x y u ↔
      IsHolomorphicPolygon (X := Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (standardStructure 1) P T x y u ∧
      ∀ φ : ℂ → ℂ, ContDiff ℝ ∞ φ → (∃ r < 1, ∀ z, r < ‖z‖ → φ z = 0) →
        ∃ g : ℂ → ℂ,
          ContDiffOn ℝ ∞ g
            (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) ∧
          (∀ j, ∀ t ∈ Set.Ioo (P.angle j.succ) (P.angle j.castSucc),
            (fun _ : Fin 1 => g (Complex.exp (t * Complex.I))) ∈
              tangentVectors (d := 1) (T j) (diskExtension u (Complex.exp (t * Complex.I)))) ∧
          (∀ j : Fin (m + 1), DecaysAt g (Complex.exp (P.angle j.castSucc * Complex.I))) ∧
          ∀ z ∈ ball (0 : ℂ) 1,
            fderiv ℝ g z Complex.I - Complex.I * fderiv ℝ g z 1 = φ z := by
  refine and_congr_right fun hu => ?_
  have hd : ContDiffOn ℝ ∞ (diskExtension u)
      (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) :=
    contMDiffOn_iff_contDiffOn.1 hu.contMDiffOn_diskExtension
  have hsub := ball_subset_sdiff_vertices P
  have hone : ∀ (e : Fin 1 → ℂ), (fun _ => e 0) = e := fun e =>
    funext fun i => by rw [Subsingleton.elim i 0]
  have hd1 : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g
      (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) →
      ∀ {z}, z ∈ ball (0 : ℂ) 1 → DifferentiableAt ℝ g z := fun hg z hz =>
    ((hg.mono hsub).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hdec : ∀ {g : ℂ → ℂ}, ContDiffOn ℝ ∞ g
      (closedBall 0 1 \ Set.range fun j => Complex.exp (P.angle j * Complex.I)) → ∀ j : Fin (m + 1),
      DecaysAt (fun z => (fun _ => g z : Fin 1 → ℂ))
          (Complex.exp (P.angle j.castSucc * Complex.I)) ↔
        DecaysAt g (Complex.exp (P.angle j.castSucc * Complex.I)) := fun {g} hg j =>
    decaysAt_single_iff fun z hz => (hd1 hg hz).differentiableWithinAt
  constructor
  · rintro h φ hφ ⟨r, hr, h0⟩
    obtain ⟨(ξ : ℂ → Fin 1 → ℂ), hξ, heq⟩ := h (fun z => (fun _ => Complex.I * φ z : Fin 1 → ℂ))
      (contMDiffOn_field_model_iff.2 ⟨hd.mono hsub, contDiffOn_pi.2 fun _ =>
        contDiffOn_const.mul hφ.contDiffOn⟩)
      ⟨r, hr, fun z hz => funext fun _ => by rw [h0 z hz, mul_zero]; rfl⟩
    obtain ⟨g, rfl⟩ : ∃ g : ℂ → ℂ, ξ = fun z => (fun _ => g z : Fin 1 → ℂ) :=
      ⟨fun z => ξ z 0, funext fun z => (hone (ξ z)).symm⟩
    obtain ⟨⟨b, c⟩, e⟩ := (mem_deformations_model_iff hd).1 hξ
    have hg := contDiffOn_pi.1 b 0
    refine ⟨g, hg, c, fun j => (hdec hg j).1 (e j), fun z hz => ?_⟩
    have h1 : fderiv ℝ g z 1 + Complex.I * fderiv ℝ g z Complex.I = Complex.I * φ z :=
      congrFun ((linearization_plane (diskExtension u) (hd1 hg hz)).symm.trans (heq z hz)) 0
    linear_combination -Complex.I * h1 + (fderiv ℝ g z Complex.I - φ z) * Complex.I_sq
  · rintro h (η : ℂ → Fin 1 → ℂ) hη ⟨r, hr, h0⟩
    have hη' := contDiffOn_pi.1 (contMDiffOn_field_model_iff.1 hη).2 0
    obtain ⟨g, hg, c, e, heq⟩ := h (fun z => -Complex.I * η z 0)
      (contDiff_const.mul (contDiff_of_eq_zero hη' hr fun z hz => congrFun (h0 z hz) 0))
      ⟨r, hr, fun z hz => by rw [show η z 0 = 0 from congrFun (h0 z hz) 0, mul_zero]⟩
    refine ⟨fun z => (fun _ => g z : Fin 1 → ℂ), (mem_deformations_model_iff hd).2
      ⟨⟨contDiffOn_pi.2 fun _ => hg, c⟩, fun j => (hdec hg j).2 (e j)⟩, fun z hz => ?_⟩
    refine (linearization_plane (diskExtension u) (hd1 hg hz)).trans ?_
    rw [← hone (η z)]
    funext _
    linear_combination Complex.I * heq z hz + (fderiv ℝ g z 1 - η z 0) * Complex.I_sq

end Published2.HolomorphicPolygon

end
