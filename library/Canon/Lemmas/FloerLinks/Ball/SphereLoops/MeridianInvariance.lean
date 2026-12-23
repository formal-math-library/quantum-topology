/-
Meridians of the points of a link and their invariance.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Meridian
import Canon.Lemmas.Knot.Reparametrization
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Meridians

The small loops of views round a point of a link of the sphere have the value one or not
independently of the frame of the circle, and the answer does not change when the point slides
along its component, when the link moves in the sphere or when it is parametrised anew.

## Main definitions and results

* `FloerLinks.SphereLoops.MeridiansForgotten`: small loops of views round the point.
* `FloerLinks.SphereLoops.MeridiansForgotten.of_frame`: one frame suffices.
* `FloerLinks.SphereLoops.meridiansForgotten_congr`: slides and motions in the sphere.
* `FloerLinks.SphereLoops.MeridiansForgotten.of_isReparametrization`: new parameters.
-/

open scoped Manifold ContDiff Topology Real RealInnerProductSpace
open Knot Metric Set Filter CategoryTheory

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ} {C : Type*} [Category C] (Ψ : Link.IsotopyFunctor (𝓡 3) E₃ n C)

/-- The loops of views from small circles round the point at the parameter `θ` of the component
`i` are forgotten, for every frame of the circle. -/
def MeridiansForgotten (L : Link (𝓡 3) S₃ n) (i : Fin n) (θ : ℝ) : Prop :=
  ∀ e₁ e₂ : E₄,
    LinearIndependent ℝ ![(L i θ : E₄), deriv (fun t => (L i t : E₄)) θ, e₁, e₂] →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleForgotten Ψ L (L i θ) (r • e₁) (r • e₂)

/-- Changing the last two vectors of a basis by a regular matrix, up to the first two, gives a
basis. -/
theorem linearIndependent_change {p v e₁ e₂ : E₄} (h : LinearIndependent ℝ ![p, v, e₁, e₂])
    {a b m₁ m₂ a' b' m₁' m₂' : ℝ} (hdet : m₁ * m₂' - m₂ * m₁' ≠ 0) :
    LinearIndependent ℝ ![p, v, a • p + b • v + m₁ • e₁ + m₂ • e₂,
      a' • p + b' • v + m₁' • e₁ + m₂' • e₂] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have := Fintype.linearIndependent_iff.1 h
    ![g 0 + g 2 * a + g 3 * a', g 1 + g 2 * b + g 3 * b', g 2 * m₁ + g 3 * m₁',
      g 2 * m₂ + g 3 * m₂'] (by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← hg]
      module)
  have h2 : g 2 * m₁ + g 3 * m₁' = 0 := by simpa using this 2
  have h3 : g 2 * m₂ + g 3 * m₂' = 0 := by simpa using this 3
  have g2 : g 2 = 0 := by
    have : g 2 * (m₁ * m₂' - m₂ * m₁') = 0 := by linear_combination m₂' * h2 - m₁' * h3
    exact (mul_eq_zero.1 this).resolve_right hdet
  have g3 : g 3 = 0 := by
    have : g 3 * (m₁ * m₂' - m₂ * m₁') = 0 := by linear_combination m₁ * h3 - m₂ * h2
    exact (mul_eq_zero.1 this).resolve_right hdet
  intro k
  fin_cases k
  · simpa [g2, g3] using this 0
  · simpa [g2, g3] using this 1
  · simpa using g2
  · simpa using g3

variable {Ψ}

/-- Frames joined by a path of frames at one point are forgotten together. -/
theorem smallCircles_frame_congr {L : Link (𝓡 3) S₃ n} {i : Fin n} {θ : ℝ} {e₁ e₂ : ℝ → E₄}
    (h₁ : ContDiff ℝ ∞ e₁) (h₂ : ContDiff ℝ ∞ e₂) (hli : ∀ s ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![(L i θ : E₄), deriv (fun t => (L i t : E₄)) θ, e₁ s, e₂ s]) :
    (∀ᶠ r in 𝓝[>] (0 : ℝ), CircleForgotten Ψ L (L i θ) (r • e₁ 0) (r • e₂ 0)) ↔
      ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleForgotten Ψ L (L i θ) (r • e₁ 1) (r • e₂ 1) :=
  smallCircles_congr (U := fun _ => L) (fun j => (L.contMDiff j).comp contMDiff_snd)
    (θ := fun _ => θ) contDiff_const h₁ h₂ hli

/-- **One frame suffices.** -/
theorem MeridiansForgotten.of_frame {L : Link (𝓡 3) S₃ n} {i : Fin n} {θ : ℝ} {e₁ e₂ : E₄}
    (hli : LinearIndependent ℝ ![(L i θ : E₄), deriv (fun t => (L i t : E₄)) θ, e₁, e₂])
    (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleForgotten Ψ L (L i θ) (r • e₁) (r • e₂)) :
    MeridiansForgotten Ψ L i θ := by
  intro f₁ f₂ hf
  set p := (L i θ : E₄)
  set v := deriv (fun t => (L i t : E₄)) θ
  let B := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  have hB : ∀ f : E₄, f = B.repr f 0 • p + B.repr f 1 • v + B.repr f 2 • e₁ + B.repr f 3 • e₂ :=
    fun f => by
      conv_lhs => rw [← B.sum_repr f]
      simp [Fin.sum_univ_four, B]
  obtain ⟨a, b, m₁, m₂, e⟩ : ∃ a b m₁ m₂ : ℝ, f₁ = a • p + b • v + m₁ • e₁ + m₂ • e₂ :=
    ⟨_, _, _, _, hB f₁⟩
  obtain ⟨a', b', m₁', m₂', e'⟩ : ∃ a b m₁ m₂ : ℝ, f₂ = a • p + b • v + m₁ • e₁ + m₂ • e₂ :=
    ⟨_, _, _, _, hB f₂⟩
  -- positive changes of frame are joined by paths
  have pos : ∀ {a b m₁ m₂ a' b' m₁' m₂' : ℝ}, 0 < m₁ * m₂' - m₂ * m₁' →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), CircleForgotten Ψ L p (r • (a • p + b • v + m₁ • e₁ + m₂ • e₂))
        (r • (a' • p + b' • v + m₁' • e₁ + m₂' • e₂)) := by
    intro a b m₁ m₂ a' b' m₁' m₂' hD
    have hz : (⟨m₁, m₂⟩ : ℂ) ≠ 0 := fun h => by
      have h0 : m₁ = 0 := congrArg Complex.re h
      have h1 : m₂ = 0 := congrArg Complex.im h
      rw [h0, h1] at hD
      norm_num at hD
    set z : ℂ := ⟨m₁, m₂⟩ with hzd
    set φ := z.arg
    set ρ := ‖z‖
    have hρ : 0 < ρ := norm_pos_iff.2 hz
    have hc : m₁ = ρ * Real.cos φ := (Complex.norm_mul_cos_arg z).symm
    have hs : m₂ = ρ * Real.sin φ := (Complex.norm_mul_sin_arg z).symm
    -- turn the frame
    have turn := (smallCircles_frame_congr (Ψ := Ψ) (L := L) (i := i) (θ := θ)
      (e₁ := fun x => (0 : ℝ) • p + (0 : ℝ) • v + Real.cos (x * φ) • e₁ + Real.sin (x * φ) • e₂)
      (e₂ := fun x => (0 : ℝ) • p + (0 : ℝ) • v + (-Real.sin (x * φ)) • e₁ + Real.cos (x * φ) • e₂)
      (by fun_prop) (by fun_prop) fun x _ => linearIndependent_change hli (by
        have := Real.sin_sq_add_cos_sq (x * φ)
        nlinarith)).1 (by simpa using h)
    -- join it to the given frame
    have join := (smallCircles_frame_congr (Ψ := Ψ) (L := L) (i := i) (θ := θ)
      (e₁ := fun x => (x * a) • p + (x * b) • v + ((1 - x) * Real.cos φ + x * m₁) • e₁ +
        ((1 - x) * Real.sin φ + x * m₂) • e₂)
      (e₂ := fun x => (x * a') • p + (x * b') • v + ((1 - x) * (-Real.sin φ) + x * m₁') • e₁ +
        ((1 - x) * Real.cos φ + x * m₂') • e₂)
      (by fun_prop) (by fun_prop) fun x hx => linearIndependent_change hli (ne_of_gt (by
        have hy : 0 < Real.cos φ * m₂' - Real.sin φ * m₁' := by
          have : m₁ * m₂' - m₂ * m₁' = ρ * (Real.cos φ * m₂' - Real.sin φ * m₁') := by
            rw [hc, hs]; ring
          rw [this] at hD
          exact pos_of_mul_pos_right hD hρ.le
        have e : ((1 - x) * Real.cos φ + x * m₁) * ((1 - x) * Real.cos φ + x * m₂') -
            ((1 - x) * Real.sin φ + x * m₂) * ((1 - x) * (-Real.sin φ) + x * m₁') =
            ((1 - x) + x * ρ) * ((1 - x) + x * (Real.cos φ * m₂' - Real.sin φ * m₁')) := by
          rw [hc, hs]
          linear_combination ((1 - x) ^ 2 + (1 - x) * x * ρ) * Real.sin_sq_add_cos_sq φ
        rw [e]
        rcases hx.1.eq_or_lt with h0 | h0
        · simp [← h0]
        · exact mul_pos (by nlinarith [mul_pos h0 hρ, hx.2]) (by nlinarith [mul_pos h0 hy, hx.2])))).1
      (by simpa using turn)
    simpa using join
  have hD : m₁ * m₂' - m₂ * m₁' ≠ 0 := fun hD => by
    have := Fintype.linearIndependent_iff.1 hf
      ![-(m₂' * a - m₂ * a'), -(m₂' * b - m₂ * b'), m₂', -m₂] (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [e, e', show (0 : E₄) = (m₁ * m₂' - m₂ * m₁') • e₁ by rw [hD, zero_smul]]
        module)
    have h2 : m₂' = 0 := by simpa using this 2
    have h3 : m₂ = 0 := by simpa using this 3
    have := Fintype.linearIndependent_iff.1 hf
      ![-(m₁' * a - m₁ * a'), -(m₁' * b - m₁ * b'), m₁', -m₁] (by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [e, e', h2, h3]
        module)
    have h2' : m₁' = 0 := by simpa using this 2
    have h3' : m₁ = 0 := by simpa using this 3
    have := Fintype.linearIndependent_iff.1 hf ![-a, -b, 1, 0] (by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [e, h3, h3']
      module) 2
    simp at this
  rcases lt_or_gt_of_ne hD with hn | hp
  · have := pos (a := a) (b := b) (m₁ := m₁) (m₂ := m₂) (a' := -a') (b' := -b') (m₁' := -m₁')
      (m₂' := -m₂') (by linarith)
    refine this.mono fun r hr => ?_
    have hrw : r • f₂ = -(r • ((-a') • p + (-b') • v + (-m₁') • e₁ + (-m₂') • e₂)) := by
      rw [e']; module
    rw [hrw, e]
    exact hr.neg_right
  · rw [e, e']
    exact pos hp

/-- At each point of a link of the sphere some vectors complete the point and the velocity to a
basis. -/
theorem exists_normal_frame (L : Link (𝓡 3) S₃ n) (i : Fin n) (θ : ℝ) :
    ∃ e₁ e₂ : E₄,
      LinearIndependent ℝ ![(L i θ : E₄), deriv (fun t => (L i t : E₄)) θ, e₁, e₂] := by
  set p := (L i θ : E₄) with hp
  set v := deriv (fun t => (L i t : E₄)) θ with hvd
  have hv : v ≠ 0 := Manifold.deriv_coe_ne_zero_of_mfderiv_sphere_ne_zero
    ((L.contMDiff i).mdifferentiableAt (by simp)) (L.mfderiv_ne_zero i θ)
  have hp1 : ‖p‖ = 1 := norm_eq_of_mem_sphere _
  have hd : DifferentiableAt ℝ (fun t => (L i t : E₄)) θ :=
    (((contMDiff_coe_sphere (n := 3)).comp (L.contMDiff i)).contDiff.differentiable (by simp)) θ
  have hinner : ⟪p, v⟫ = 0 := by
    have h1 := hd.hasDerivAt.inner ℝ hd.hasDerivAt
    have h2 : (fun t => ⟪(L i t : E₄), (L i t : E₄)⟫) = fun _ => (1 : ℝ) := funext fun t => by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    rw [h2, ← hvd, ← hp, real_inner_comm p v] at h1
    linarith [h1.unique (hasDerivAt_const θ (1 : ℝ))]
  have hpv : LinearIndepOn ℝ id ({p, v} : Set E₄) := by
    refine (LinearIndepOn.pair_iff id fun h => ?_).2 fun s t hst => ?_
    · rw [← h, real_inner_self_eq_norm_sq, hp1] at hinner
      norm_num at hinner
    · simp only [id] at hst
      have hs : s = 0 := by
        have := congrArg (fun x : E₄ => ⟪p, x⟫) hst
        simpa [inner_add_right, inner_smul_right, hinner, hp1] using this
      refine ⟨hs, ?_⟩
      rw [hs, zero_smul, zero_add, smul_eq_zero] at hst
      exact hst.resolve_right hv
  have hne : p ≠ v := fun h => by
    rw [← h, real_inner_self_eq_norm_sq, hp1] at hinner
    norm_num at hinner
  have hli : LinearIndependent ℝ ![p, v] :=
    LinearIndependent.pair_iff.2 ((LinearIndepOn.pair_iff id hne).1 hpv)
  let W := Submodule.span ℝ (range ![p, v])
  obtain ⟨W', hW'⟩ := W.exists_isCompl
  have hdim : Module.finrank ℝ W' = 2 := by
    have h := Submodule.finrank_add_eq_of_isCompl hW'
    rw [finrank_span_eq_card hli] at h
    simp at h
    omega
  let B := Module.finBasisOfFinrankEq ℝ W' hdim
  refine ⟨B 0, B 1, Fintype.linearIndependent_iff.2 fun g hg => ?_⟩
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
  have h1 : g 0 • p + g 1 • v ∈ W := W.add_mem
    (W.smul_mem _ (Submodule.subset_span ⟨0, rfl⟩)) (W.smul_mem _ (Submodule.subset_span ⟨1, rfl⟩))
  have h2 : g 0 • p + g 1 • v ∈ W' := by
    have : g 0 • p + g 1 • v = -((g 2 • B 0 + g 3 • B 1 : W') : E₄) := by
      rw [eq_neg_iff_add_eq_zero, ← hg]
      push_cast
      abel
    rw [this]
    exact W'.neg_mem (Subtype.prop _)
  have h0 := Submodule.disjoint_def.1 hW'.disjoint _ h1 h2
  obtain ⟨g0, g1⟩ := LinearIndependent.pair_iff.1 hli _ _ h0
  rw [h0, zero_add] at hg
  have hB : g 2 • B 0 + g 3 • B 1 = 0 := Subtype.ext (by simpa using hg)
  have := Fintype.linearIndependent_iff.1 B.linearIndependent ![g 2, g 3]
    (by simpa [Fin.sum_univ_two] using hB)
  intro k
  fin_cases k
  · exact g0
  · exact g1
  · simpa using this 0
  · simpa using this 1

/-- **Meridians are invariant under slides and motions in the sphere.** -/
theorem meridiansForgotten_congr {U : ℝ → Link (𝓡 3) S₃ n} (hU : Link.IsLinkFamily U)
    {i : Fin n} {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    MeridiansForgotten Ψ (U 0) i (θ 0) ↔ MeridiansForgotten Ψ (U 1) i (θ 1) := by
  refine (isPreconnected_Icc (a := (0 : ℝ)) (b := 1)).induction₂
    (fun x y => MeridiansForgotten Ψ (U x) i (θ x) ↔ MeridiansForgotten Ψ (U y) i (θ y))
    (fun s _ => ?_) (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  obtain ⟨e₁, e₂, hli⟩ := exists_normal_frame (U s) i (θ s)
  have hv : Continuous fun x => deriv (fun t => (U x i t : E₄)) (θ x) := by
    have hF := contDiff_coe_family hU i
    have : (fun x => deriv (fun t => (U x i t : E₄)) (θ x)) = fun x =>
        fderiv ℝ (fun z : ℝ × ℝ => (U z.1 i z.2 : E₄)) (x, θ x) (0, 1) := funext fun x =>
      (((hF.differentiable (by simp)) (x, θ x)).hasFDerivAt.comp_hasDerivAt (θ x)
        ((hasDerivAt_const (θ x) x).prodMk (hasDerivAt_id (θ x)))).deriv
    rw [this]
    exact ((hF.continuous_fderiv (by simp)).comp (continuous_id.prodMk hθ.continuous)).clm_apply
      continuous_const
  have hP : Continuous fun x => (U x i (θ x) : E₄) :=
    (contDiff_coe_family hU i).continuous.comp (continuous_id.prodMk hθ.continuous)
  have hopen : ∀ᶠ x in 𝓝 s, LinearIndependent ℝ
      ![(U x i (θ x) : E₄), deriv (fun t => (U x i t : E₄)) (θ x), e₁, e₂] := by
    have hc : Continuous fun x =>
        ![(U x i (θ x) : E₄), deriv (fun t => (U x i t : E₄)) (θ x), e₁, e₂] :=
      continuous_pi fun k => by fin_cases k <;> simp <;> first | exact hP | exact hv | fun_prop
    exact hc.continuousAt.eventually_mem (isOpen_setOfPred_linearIndependent.mem_nhds hli)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hopen
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hε)] with y hy
  let φ : ℝ → ℝ := fun x => s + x * (y - s)
  have hφ : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_id.mul contDiff_const)
  have hin : ∀ x ∈ Icc (0 : ℝ) 1, dist (φ x) s < ε := fun x hx => by
    rw [Real.dist_eq, show φ x - s = x * (y - s) by simp [φ], abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hx.2).trans_lt hy
  have step := smallCircles_congr (Ψ := Ψ) (hU.comp hφ) (i := i) (hθ.comp hφ)
    (e₁ := fun _ => e₁) (e₂ := fun _ => e₂) contDiff_const contDiff_const fun x hx =>
      hball (hin x hx)
  simp only [Function.comp_apply, φ, zero_mul, add_zero, one_mul, add_sub_cancel] at step
  exact ⟨fun h => .of_frame (hball hy) (step.1 (h e₁ e₂ hli)),
    fun h => .of_frame hli (step.2 (h e₁ e₂ (hball hy)))⟩

/-- Circles forgotten with new parameters are forgotten. -/
theorem CircleForgotten.of_isReparametrization {L L' : Link (𝓡 3) S₃ n}
    (hL : L'.IsReparametrization L) {p e₁ e₂ : E₄} (h : CircleForgotten Ψ L' p e₁ e₂) :
    CircleForgotten Ψ L p e₁ e₂ := by
  obtain ⟨σ', θ', hσ'⟩ := hL.symm
  obtain ⟨σ, θ, hσ⟩ := hL
  intro Q hQ hQf M h0 h1
  choose w hw hwQ using hQ
  set c : ℝ → E₄ := fun x => p + circleDir e₁ e₂ x
  have hc : ContDiff ℝ ∞ c := contDiff_const.add
    (((Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).smul contDiff_const).add
      ((Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).smul contDiff_const))
  have hc0 : ∀ x, c x ≠ 0 := fun x e => by
    have : ((w x : S₃) : E₄) = 0 := (hw x).trans (by rw [show p +
      circleDir e₁ e₂ x = 0 from e, smul_zero])
    exact ne_zero_of_mem_unit_sphere (w x) this
  have hmem : ∀ x, ‖c x‖⁻¹ • c x ∈ sphere (0 : E₄) 1 := fun x =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (hc0 x))
  have hwe : w = fun x => ⟨‖c x‖⁻¹ • c x, hmem x⟩ := funext fun x => Subtype.ext (hw x)
  have hsm : ContDiff ℝ ∞ fun x => ‖c x‖⁻¹ • c x :=
    ((hc.norm ℝ hc0).inv fun x => norm_ne_zero_iff.2 (hc0 x)).smul hc
  have hwm : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ w := by
    rw [hwe]
    exact hsm.contMDiff.codRestrict_sphere hmem
  -- the same points seen with the other parameters
  have hoff : ∀ x m s, L' m s ≠ w x := fun x m s e => by
    refine stereoInv_ne_spherePole (Q x (σ' m) (θ' m s)) ?_
    rw [(hwQ x).apply, ← (hσ' m).2.2.2 s, e, Lasagna.spherePole_eq_pole,
      Lasagna.Pole.sphereTurn_eq_pole_iff]
  obtain ⟨Q', hQ', hQ'v⟩ := exists_seen_family (U := fun _ : ℝ => L')
    (fun m => (L'.contMDiff m).comp contMDiff_snd) hwm hoff
  have hloop : w 1 = w 0 := Subtype.ext (by rw [hw, hw, circleDir_one])
  have h1' : Q' 1 = Q' 0 := (hQ'v 1).unique (hloop.symm ▸ hQ'v 0)
  have e := h Q' (fun x => ⟨w x, hw x, hQ'v x⟩) hQ' rfl h1'
  have happ : ∀ x m s, stereoInv (Q x m s) = Lasagna.Pole.sphereTurn (w x) (L m s) := fun x =>
    (hwQ x).apply
  have hrep : (Q' 0).IsReparametrization M := h0 ▸ ⟨σ, θ, fun m =>
    ⟨(hσ m).1, (hσ m).2.1, (hσ m).2.2.1, fun s => stereoInv_injective (by
      rw [happ, (hQ'v 0).apply, (hσ m).2.2.2 s])⟩⟩
  have key := Ψ.segTo_comp_map_atRest hQf hQ' h0 h1 rfl h1' hrep hrep fun p m s m' s' es => by
    rw [← h0] at es
    have eL : L m s = L' m' s' := (Manifold.sphereEquiv (Lasagna.Pole.turn (w 0))).injective
      (((happ 0 m s).symm.trans ((congrArg stereoInv es).trans ((hQ'v 0).apply m' s'))))
    exact stereoInv_injective (by rw [happ, (hQ'v p).apply, eL])
  rw [e, Category.comp_id] at key
  have hinv := Ψ.map_atRest_comp hrep hrep.symm (Link.IsReparametrization.refl M)
  rw [Ψ.map_atRest_self] at hinv
  have key' := congrArg (· ≫ Ψ.map (Link.Isotopy.atRest hrep.symm)) key
  simpa [Category.assoc, hinv] using key'

/-- **Meridians are invariant under new parameters.** -/
theorem MeridiansForgotten.of_isReparametrization {L L' : Link (𝓡 3) S₃ n}
    {i j : Fin n} {t u : ℝ} (hL : L'.IsReparametrization L) (heq : L i t = L' j u)
    (h : MeridiansForgotten Ψ L' j u) : MeridiansForgotten Ψ L i t := by
  intro e₁ e₂ hli
  have hL' := hL
  obtain ⟨σ, θ, hσ⟩ := hL
  obtain ⟨hθs, hθd, -, hθe⟩ := hσ i
  obtain ⟨rfl, k, hk⟩ := L'.injective ((hθe t).symm.trans heq)
  set v' := deriv (fun s => (L' (σ i) s : E₄)) u with hv'
  have hv : deriv (fun s => (L i s : E₄)) t = deriv (θ i) t • v' := by
    have hd : DifferentiableAt ℝ (fun s => (L' (σ i) s : E₄)) (θ i t) :=
      (((contMDiff_coe_sphere (n := 3)).comp (L'.contMDiff (σ i))).contDiff.differentiable
        (by simp)) _
    have he : (fun s => (L i s : E₄)) = (fun s => (L' (σ i) s : E₄)) ∘ θ i :=
      funext fun s => congrArg Subtype.val (hθe s)
    have hp : (fun s => (L' (σ i) s : E₄)) = fun s => (L' (σ i) (s - k * (2 * π)) : E₄) :=
      funext fun s => congrArg Subtype.val (((L'.periodic (σ i)).sub_int_mul_eq k).symm)
    rw [he, (hd.hasDerivAt.scomp t (hθs.differentiable (by simp) t).hasDerivAt).deriv, hv']
    congr 1
    conv_lhs => rw [hp, deriv_comp_sub_const (f := fun s => (L' (σ i) s : E₄)),
      show θ i t - k * (2 * π) = u by linarith]
  have hli' : LinearIndependent ℝ ![(L' (σ i) u : E₄), v', e₁, e₂] := by
    refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hg
    have := Fintype.linearIndependent_iff.1 hli ![g 0, g 1 / deriv (θ i) t, g 2, g 3] (by
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hv, heq, smul_smul, div_mul_cancel₀ _ (hθd t).ne']
      exact hg)
    intro m
    fin_cases m
    · simpa using this 0
    · simpa [(hθd t).ne'] using this 1
    · simpa using this 2
    · simpa using this 3
  rw [heq]
  exact (h e₁ e₂ hli').mono fun r hr => hr.of_isReparametrization hL'

end FloerLinks.SphereLoops

end
