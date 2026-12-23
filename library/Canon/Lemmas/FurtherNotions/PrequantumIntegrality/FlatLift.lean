/-
Lifts of maps from a ball to a circle bundle with connection that have a given connection form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.GlobalLift
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Lowering
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Lifts with a given connection form

Let `f` be a smooth map from a vector space to the base of a circle bundle with connection, and `β`
a one-form on the vector space whose curvature is that of the bundle pulled back along `f`.  Then
over every ball `f` has a lift to the bundle that pulls the connection form back to `β`.

## Main results

* `FurtherNotions.PrequantumIntegrality.isFlatAcyclic_of_convex`: flat bundles over compact convex sets
  are trivial.
* `FurtherNotions.PrequantumIntegrality.exists_isFormLiftAt`: the lifts.
-/

open Set Topology Filter Metric Module QuantumRep.SUn Disproofs FurtherTheory.Faithful
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.PrequantumIntegrality

section Convex

variable {V A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CommGroup A] {K : Set V}

/-- A convex set is locally path connected. -/
theorem locallyPathConnectedSpace_of_convex (hK : Convex ℝ K) : LocallyPathConnectedSpace K :=
  .of_bases (fun _ => nhds_basis_ball) fun x r hr => by
    rw [IsInducing.subtypeVal.isPathConnected_iff]
    have h : ((↑) : K → V) '' ball x r = K ∩ ball (x : V) r := by
      ext y
      simp [and_comm]
    rw [h]
    exact (hK.inter (convex_ball _ r)).isPathConnected ⟨x, x.2, mem_ball_self hr⟩

/-- Flat bundles over a compact convex set are trivial. -/
theorem isFlatAcyclic_of_convex (hK : Convex ℝ K) (hc : IsCompact K) (hne : K.Nonempty) :
    IsFlatAcyclic A (univ : Set K) := by
  have := isCompact_iff_compactSpace.1 hc
  have := hK.contractibleSpace hne
  have := locallyPathConnectedSpace_of_convex hK
  exact HasLowering.isFlatAcyclic (fun O hO h => ⟨O, hO, h, subset_rfl, fun H =>
    ⟨H, fun p => h (mem_univ _), fun _ _ => rfl⟩⟩) isCompact_univ

end Convex

/-- Local lifts of a map to a circle bundle that differ by locally constant rotations agree near
every point, up to a rotation, with one lift. -/
theorem exists_gluedLift {X P M : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [LocallyConnectedSpace X] [MulAction Circle P] {π : P → M}
    (hX : IsFlatAcyclic Circle (univ : Set X)) (hs : Function.Surjective π)
    (hp : ∀ p q, π p = π q ↔ ∃ c : Circle, c • p = q)
    (hf : ∀ (c : Circle) (p : P), c • p = p → c = 1) {f : X → M} {O : X → Set X}
    (hO : ∀ x, IsOpen (O x)) (hxO : ∀ x, x ∈ O x) {τ : X → X → P}
    (hτ : ∀ x, ∀ y ∈ O x, π (τ x y) = f y)
    (hττ : ∀ x x', ∀ y ∈ O x ∩ O x', ∃ k : Circle, ∀ᶠ z in 𝓝 y, τ x z = k • τ x' z) :
    ∃ σ : X → P, ∀ x, ∃ k : Circle, ∀ᶠ y in 𝓝 x, σ y = k • τ x y := by
  choose s hs using hs
  have hβ : ∀ x, ∀ y ∈ O x, circlePhase (s (f y)) (τ x y) • s (f y) = τ x y := fun x y hy =>
    circlePhase_smul ((hp _ _).1 (by rw [hs, hτ x y hy]))
  obtain ⟨b, hb⟩ := exists_flatSection hX hO hxO
    (β := fun x y => circlePhase (s (f y)) (τ x y)) fun x x' y hy => by
    obtain ⟨k, hk⟩ := hττ x x' y hy
    have key : ∀ᶠ z in 𝓝 y,
        circlePhase (s (f z)) (τ x z) / circlePhase (s (f z)) (τ x' z) = k := by
      filter_upwards [hk, (hO x).mem_nhds hy.1, (hO x').mem_nhds hy.2] with z hz h1 h2
      rw [div_eq_iff_eq_mul]
      exact circle_eq_of_smul_eq hf (p := s (f z)) (by rw [hβ x z h1, mul_smul, hβ x' z h2, hz])
    filter_upwards [key] with z hz
    rw [hz, key.self_of_nhds]
  refine ⟨fun y => b y • s (f y), fun x => ⟨b x / circlePhase (s (f x)) (τ x x), ?_⟩⟩
  filter_upwards [hb x x (hxO x), (hO x).mem_nhds (hxO x)] with y hy hyx
  rw [div_eq_iff_eq_mul.1 hy, mul_smul, hβ x y hyx]

variable {E F P M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}

variable (π θ) in
/-- At `y` the map `τ` is a smooth lift of `f` that pulls the connection form back to `β`. -/
structure IsFormLiftAt (f : V → M) (β : V → V →L[ℝ] ℝ) (τ : V → P) (y : V) : Prop where
  contMDiffAt : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ τ y
  proj_eq : π (τ y) = f y
  form_eq : pullForm θ τ y = β y

variable (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
  {f : V → M} {β : V → V →L[ℝ] ℝ}
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- A rotation of such a lift is one. -/
theorem IsFormLiftAt.smul {τ : V → P} {y : V} (hτ : IsFormLiftAt π θ f β τ y) (k : Circle) :
    IsFormLiftAt π θ f β (fun z => k • τ z) y := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective k
  refine ⟨(h.contMDiff_smul _).contMDiffAt.comp y hτ.contMDiffAt, (h.proj_smul _ _).trans
    hτ.proj_eq, (ContinuousLinearMap.ext fun v => ?_ : pullForm θ _ y = pullForm θ τ y).trans
      hτ.form_eq⟩
  have h1 := h.form_smul (a := fun _ : V => t) (mdifferentiableAt_const (I := 𝓘(ℝ, V)))
    (hτ.contMDiffAt.mdifferentiableAt (by simp)) v
  rw [mfderiv_const] at h1
  exact h1.trans (zero_add _)

/-- **Two lifts with the same connection form differ by a constant.** -/
theorem IsFormLiftAt.exists_smul (hd : finrank ℝ F = finrank ℝ E + 1) {τ τ' : V → P} {y : V}
    (hτ : ∀ᶠ z in 𝓝 y, IsFormLiftAt π θ f β τ z) (hτ' : ∀ᶠ z in 𝓝 y, IsFormLiftAt π θ f β τ' z) :
    ∃ k : Circle, ∀ᶠ z in 𝓝 y, τ z = k • τ' z := by
  obtain ⟨a, ha, has⟩ := h.exists_angle hd (J := 𝓘(ℝ, V)) (hτ'.mono fun z hz => hz.contMDiffAt)
    (hτ.mono fun z hz => hz.contMDiffAt) (by
      filter_upwards [hτ, hτ'] with z hz hz'
      rw [hz.proj_eq, hz'.proj_eq])
  obtain ⟨U, hU, hUo, hyU⟩ := _root_.eventually_nhds_iff.1
    (hτ.and (hτ'.and (ha.and has.eventually_nhds)))
  have key := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓘(ℝ, V)) (s := a) hUo
    (fun z hz => (hU z hz).2.2.1.mdifferentiableAt (by simp)) (fun z hz => ?_) hyU
  · refine ⟨Circle.exp (a y), ?_⟩
    filter_upwards [has, key] with z h1 h2
    rw [← h2, h1]
  · obtain ⟨h1, h2, h3, h4⟩ := hU z hz
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := (form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ, V)) h4 v).symm.trans
      (h.form_smul (h3.mdifferentiableAt (by simp)) (h2.contMDiffAt.mdifferentiableAt (by simp)) v)
    have e2 := DFunLike.congr_fun (h1.form_eq.trans h2.form_eq.symm) v
    exact add_eq_right.1 (e1.symm.trans e2)

/-- **Local lifts with a given connection form.** -/
theorem exists_eventually_isFormLiftAt [T2Space P] (hπ : Function.Surjective π)
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f) (hβ : ContDiff ℝ ∞ β)
    (hβΩ : ∀ y v w, fderiv ℝ β y v w - fderiv ℝ β y w v = -(2 * Real.pi) * pullTwoForm Ω f y v w)
    (y : V) : ∃ τ : V → P, ∀ᶠ z in 𝓝 y, IsFormLiftAt π θ f β τ z := by
  obtain ⟨p, hp⟩ := hπ (f y)
  obtain ⟨σ, -, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    h.contMDiff_proj (h.surjective_proj p)
  rw [hp] at hσ hπσ
  have hft : Tendsto f (𝓝 y) (𝓝 (f y)) := hf.continuous.tendsto _
  have hs : ∀ᶠ z in 𝓝 y, ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ (σ ∘ f) z := by
    filter_upwards [hft.eventually hσ] with z hz using hz.comp z hf.contMDiffAt
  -- the difference of the two connection forms is closed
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1
    (hs.eventually_nhds.and (hft.eventually hπσ).eventually_nhds)
  set γ : V → V →L[ℝ] ℝ := fun z => β z - pullForm θ (σ ∘ f) z with hγ
  have h1 : ∀ z ∈ ball y r, ContDiffAt ℝ ∞ γ z := fun z hz =>
    hβ.contDiffAt.sub (contDiffAt_pullForm h.contMDiff_form (hball z hz).1)
  obtain ⟨a, ha⟩ := (convex_ball y r).exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_ball
    (fun z hz => ((h1 z hz).differentiableAt (by simp)).differentiableWithinAt)
    fun z hz v w => by
      have h2 := fderiv_pullForm_sub_of_map h.contMDiff_form hΩ (hball z hz).1 v w
      have h3 : π ∘ σ ∘ f =ᶠ[𝓝 z] f := (hball z hz).2
      rw [pullTwoForm_proj (h.contMDiff_proj.mdifferentiableAt (by simp))
        ((hball z hz).1.self_of_nhds.mdifferentiableAt (by simp)), pullTwoForm_congr h3,
        ← hβΩ] at h2
      rw [hγ, fderiv_fun_sub (hβ.differentiable (by simp) z)
        ((contDiffAt_pullForm h.contMDiff_form (hball z hz).1).differentiableAt (by simp))]
      simp only [sub_apply]
      linarith
  have has : ContDiffOn ℝ ∞ a (ball y r) := by
    rw [contDiffOn_infty_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun z hz => (ha z hz).differentiableAt.differentiableWithinAt, fun z hz =>
      ((h1 z hz).contDiffWithinAt).congr (fun w hw => (ha w hw).fderiv) (ha z hz).fderiv⟩
  refine ⟨fun z => Circle.exp (a z) • σ (f z), ?_⟩
  filter_upwards [ball_mem_nhds y hr] with z hz
  have h2 := (has.contDiffAt (isOpen_ball.mem_nhds hz)).contMDiffAt
  have h3 := (hball z hz).1.self_of_nhds
  refine ⟨h.contMDiff_rotation.contMDiffAt.comp z (h2.prodMk h3),
    (h.proj_smul _ _).trans (hball z hz).2.self_of_nhds, ContinuousLinearMap.ext fun v => ?_⟩
  have h4 := h.form_smul (h2.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)) v
  have h5 : (id (mfderiv 𝓘(ℝ, V) 𝓘(ℝ) a z v) : ℝ) = β z v - pullForm θ (σ ∘ f) z v :=
    DFunLike.congr_fun (ha z hz).hasMFDerivAt.mfderiv v
  exact h4.trans ((congrArg (· + _) h5).trans (sub_add_cancel _ _))

/-- **Lifts with a given connection form** exist over every ball. -/
theorem exists_isFormLiftAt [T2Space P] [FiniteDimensional ℝ V]
    (hd : finrank ℝ F = finrank ℝ E + 1) (hπ : Function.Surjective π)
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ f) (hβ : ContDiff ℝ ∞ β)
    (hβΩ : ∀ y v w, fderiv ℝ β y v w - fderiv ℝ β y w v = -(2 * Real.pi) * pullTwoForm Ω f y v w)
    {R : ℝ} (hR : 0 < R) : ∃ τ : V → P, ∀ y ∈ ball (0 : V) R, IsFormLiftAt π θ f β τ y := by
  classical
  choose τ hτ using exists_eventually_isFormLiftAt h hπ hΩ hf hβ hβΩ
  choose O hO hOo hyO using fun y => _root_.eventually_nhds_iff.1 (hτ y)
  let K : Set V := closedBall 0 R
  have hK : Convex ℝ K := convex_closedBall 0 R
  have hKc : IsCompact K := isCompact_closedBall 0 R
  have := isCompact_iff_compactSpace.1 hKc
  have := locallyPathConnectedSpace_of_convex hK
  obtain ⟨σ, hσ⟩ := exists_gluedLift (isFlatAcyclic_of_convex hK hKc ⟨0, mem_closedBall_self hR.le⟩)
    hπ h.proj_eq_iff_smul h.eq_one_of_smul_eq (f := fun x : K => f x)
    (O := fun x : K => ((↑) : K → V) ⁻¹' O x) (fun x => (hOo x).preimage continuous_subtype_val)
    (fun x => hyO x) (τ := fun x y => τ x y) (fun x y hy => (hO x y hy).proj_eq)
    fun x x' y hy => by
      obtain ⟨k, hk⟩ := IsFormLiftAt.exists_smul h hd
        (eventually_of_mem ((hOo x).mem_nhds hy.1) (hO x))
        (eventually_of_mem ((hOo x').mem_nhds hy.2) (hO x'))
      exact ⟨k, continuous_subtype_val.continuousAt.eventually hk⟩
  refine ⟨fun y => if hy : y ∈ K then σ ⟨y, hy⟩ else τ y y, fun y hy => ?_⟩
  have hyK := ball_subset_closedBall hy
  obtain ⟨k, hk⟩ := hσ ⟨y, hyK⟩
  have h1 : ∀ᶠ z in 𝓝 y, ∀ hz : z ∈ K, σ ⟨z, hz⟩ = k • τ y z := by
    have h2 := hk
    rw [nhds_subtype_eq_comap, eventually_comap] at h2
    exact h2.mono fun z hz hzK => hz ⟨z, hzK⟩ rfl
  have h3 : (fun z => if hz : z ∈ K then σ ⟨z, hz⟩ else τ z z) =ᶠ[𝓝 y] fun z => k • τ y z := by
    filter_upwards [h1, isOpen_ball.mem_nhds hy] with z hz hzK
    rw [dif_pos (ball_subset_closedBall hzK), hz]
  have h4 := (hO y y (hyO y)).smul h k
  exact ⟨h4.contMDiffAt.congr_of_eventuallyEq h3, (congrArg π h3.self_of_nhds).trans h4.proj_eq,
    (pullForm_congr h3).trans h4.form_eq⟩

end FurtherNotions.PrequantumIntegrality
