import Canon.Lemmas.KZAssociator.Calculus
import Canon.Lemmas.KZ.ConnectionEquation
import Canon.KZ.ConnectionEquation
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Path

/-!
# Local solutions of an equation of connection type and their continuation along paths

For complex-valued forms `η₁, …, η_p` of degree one on a manifold and elements `c₁, …, c_p` of
degree one of a graded algebra, a function `F` with values in the graded completion solves
`dF = (∑ η_j c_j) · F` at a point when, in every degree, every linear coordinate of its term has
there the differential `∑ η_j` times the same coordinate of the term of `c_j * F`.

Two solutions on open sets that agree at a point agree near that point. It follows that a
function on the unit interval that follows local solutions along a path is determined by its
first value, and that two such functions along two paths that follow each other can be joined.

The last sections hold the corresponding facts for two other equations: `dF = ∑ η_j c_j`, whose
right side does not contain `F`, and `dF = F · (∑ η_j c_j)`, with the form on the right.
-/

namespace GradedCompletion

open scoped Manifold ContDiff Topology

section Germ

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {p : ℕ} {η : Fin p → (x : X) → TangentSpace I x →L[ℝ] ℂ} {c : Fin p → 𝒜 1}

/-- Two solutions of `dF = (∑ η_j c_j) · F` on open sets that have the same value at a common
point are equal near that point. -/
theorem eventually_eq_of_hasMFDerivAt {U V : Set X} {F G : X → GradedCompletion 𝒜}
    (hU : IsOpen U) (hV : IsOpen V)
    (hF : ∀ x ∈ U, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
        (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • η j x))
    (hG : ∀ x ∈ V, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (G y))) x
        (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * G x)) • η j x))
    {x : X} (hxU : x ∈ U) (hxV : x ∈ V) (h : F x = G x) : ∀ᶠ y in 𝓝 x, F y = G y := by
  have hI1 : IsManifold I 1 X := IsManifold.of_le (n := ∞) (by simp)
  set e := extChartAt I x with he
  have hN : e.symm ⁻¹' (U ∩ V) ∈ 𝓝 (e x) :=
    extChartAt_preimage_mem_nhds ((hU.inter hV).mem_nhds ⟨hxU, hxV⟩)
  have hT : e.target ∈ 𝓝[Set.range I] (e x) := extChartAt_target_mem_nhdsWithin x
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.1 hT
  set r := min r₁ r₂ with hr
  have hr0 : 0 < r := lt_min hr₁ hr₂
  set s := Metric.ball (e x) r ∩ Set.range I with hs
  have hs_conv : Convex ℝ s := (convex_ball _ _).inter I.convex_range
  have hex : e x ∈ Set.range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hxs : e x ∈ s := ⟨Metric.mem_ball_self hr0, hex⟩
  have hs_target : s ⊆ e.target := fun w hw =>
    hb₂ ⟨Metric.ball_subset_ball (min_le_right _ _) hw.1, hw.2⟩
  have hs_UV : ∀ w ∈ s, e.symm w ∈ U ∩ V := fun w hw =>
    hb₁ (Metric.ball_subset_ball (min_le_left _ _) hw.1)
  have key : ∀ d, ∀ w ∈ s, component 𝒜 d (F (e.symm w)) = component 𝒜 d (G (e.symm w)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro w hw
      refine KZAssociator.eq_of_forall_dual_eq fun φ => ?_
      set f : X → ℂ := fun y => φ (component 𝒜 d (F y)) - φ (component 𝒜 d (G y)) with hf
      have hderiv : ∀ v ∈ s, HasFDerivWithinAt (f ∘ e.symm) (0 : E →L[ℝ] ℂ) s v := by
        intro v hv
        have hz := hs_UV v hv
        have h1 : HasMFDerivAt I 𝓘(ℝ, ℂ) f (e.symm v) 0 := by
          refine ((hF _ hz.1 φ d).sub (hG _ hz.2 φ d)).congr_mfderiv ?_
          refine sub_eq_zero.2 (Finset.sum_congr rfl fun j _ => ?_)
          congr 2
          rcases d with _ | d
          · rw [KZAssociator.component_zero_ofHomogeneous_one_mul,
              KZAssociator.component_zero_ofHomogeneous_one_mul]
          · rw [KZAssociator.component_ofHomogeneous_one_mul,
              KZAssociator.component_ofHomogeneous_one_mul, ih d (Nat.lt_succ_self d) v hv]
        have h2 := (mdifferentiableWithinAt_extChartAt_symm (I := I)
          (hs_target hv)).hasMFDerivWithinAt
        have h3 := h1.comp_hasMFDerivWithinAt v h2
        rw [ContinuousLinearMap.zero_comp] at h3
        exact (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h3).mono Set.inter_subset_right
      have hmvt := hs_conv.norm_image_sub_le_of_norm_hasFDerivWithin_le (C := 0) hderiv
        (fun v _ => by simp) hxs hw
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
      have hx0 : e.symm (e x) = x := extChartAt_to_inv x
      have hfx : f x = 0 := by simp [hf, h]
      have hfw : f (e.symm w) = 0 := by
        have := hmvt
        simp only [Function.comp_apply, hx0] at this
        rw [this, hfx]
      exact sub_eq_zero.1 hfw
  have hmem : e.source ∩ e ⁻¹' Metric.ball (e x) r ∈ 𝓝 x :=
    Filter.inter_mem (extChartAt_source_mem_nhds x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr0))
  filter_upwards [hmem] with y hy
  have hys : e y ∈ s := ⟨hy.2, extChartAt_target_subset_range x (e.map_source hy.1)⟩
  have hFG := GradedCompletion.ext (fun d => key d (e y) hys)
  rwa [e.left_inv hy.1] at hFG

omit [IsManifold I ∞ X] in
/-- A solution of `dF = (∑ η_j c_j) · F` at a point, multiplied on the right by a constant
element of the completion, is a solution at that point. -/
theorem hasMFDerivAt_mul_const {F : X → GradedCompletion 𝒜} {x : X}
    (hF : ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
        (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • η j x))
    (a : GradedCompletion 𝒜) (φ : A →ₗ[ℂ] ℂ) (d : ℕ) :
    HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y * a))) x
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * (F x * a))) • η j x) := by
  have h1 : ∀ q ∈ Finset.antidiagonal d, HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun y => φ (component 𝒜 q.1 (F y) * component 𝒜 q.2 a)) x
      (∑ j, φ (component 𝒜 q.1 (ofHomogeneous 𝒜 1 (c j) * F x) * component 𝒜 q.2 a) •
        η j x : TangentSpace I x →L[ℝ] ℂ) :=
    fun q _ => hF (φ.comp (LinearMap.mulRight ℂ (component 𝒜 q.2 a))) q.1
  have h2 := HasMFDerivAt.sum h1
  have h3 : (fun y => φ (component 𝒜 d (F y * a))) =
      ∑ q ∈ Finset.antidiagonal d, fun y => φ (component 𝒜 q.1 (F y) * component 𝒜 q.2 a) := by
    funext y
    rw [Finset.sum_apply, component_mul, map_sum]
  rw [h3]
  refine h2.congr_mfderiv ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, ← component_mul, mul_assoc]

omit [IsManifold I ∞ X] in
/-- For a complex-valued function `f` with differential `f'` at `x` and an element `a` of degree
one, the function `exp (f a)` solves `dF = (f' a) · F` at `x`: the linear coordinate `φ` of its
term of degree `d` has there the differential `f'` times the same coordinate of the term of
`a * exp (f x a)`. -/
theorem hasMFDerivAt_component_exp_smul (a : 𝒜 1) {f : X → ℂ} {x : X}
    {f' : TangentSpace I x →L[ℝ] ℂ} (hf : HasMFDerivAt I 𝓘(ℝ, ℂ) f x f') (φ : A →ₗ[ℂ] ℂ)
    (d : ℕ) :
    HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (exp (f y • ofHomogeneous 𝒜 1 a)))) x
      (φ (component 𝒜 d (ofHomogeneous 𝒜 1 a * exp (f x • ofHomogeneous 𝒜 1 a))) • f') := by
  rcases d with _ | d
  · have hfun : (fun y => φ (component 𝒜 0 (exp (f y • ofHomogeneous 𝒜 1 a)))) =
        fun _ => φ 1 := by
      funext y
      rw [component_exp_smul_ofHomogeneous_one]
      simp
    have h0 : (φ (component 𝒜 0 (ofHomogeneous 𝒜 1 a * exp (f x • ofHomogeneous 𝒜 1 a))) • f' :
        TangentSpace I x →L[ℝ] ℂ) = 0 := by
      rw [KZAssociator.component_zero_ofHomogeneous_one_mul, map_zero]
      ext v
      simp
    rw [hfun]
    exact (hasMFDerivAt_const _ x).congr_mfderiv h0.symm
  · have hfun : (fun y => φ (component 𝒜 (d + 1) (exp (f y • ofHomogeneous 𝒜 1 a)))) =
        fun y => (((d + 1).factorial : ℂ)⁻¹ * f y ^ (d + 1)) * φ ((a : A) ^ (d + 1)) := by
      funext y
      rw [component_exp_smul_ofHomogeneous_one, map_smul, smul_eq_mul]
    rw [hfun, component_succ_ofHomogeneous_one_mul_exp, map_smul, smul_eq_mul]
    exact hasMFDerivAt_inv_factorial_mul_pow_succ hf _ d

omit [IsManifold I ∞ X] in
/-- For a complex-valued function `f` whose differential at `x` is the value there of the single
form `η 0`, an element `a` of degree one and a constant `K` of the completion, the function
`exp (f a) * K` solves `dF = (η 0 a) · F` at `x`. -/
theorem hasMFDerivAt_component_exp_smul_mul (a : 𝒜 1) {f : X → ℂ} {x : X}
    {η : Fin 1 → (x : X) → TangentSpace I x →L[ℝ] ℂ} (hf : HasMFDerivAt I 𝓘(ℝ, ℂ) f x (η 0 x))
    (K : GradedCompletion 𝒜) (φ : A →ₗ[ℂ] ℂ) (d : ℕ) :
    HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun y => φ (component 𝒜 d (exp (f y • ofHomogeneous 𝒜 1 a) * K))) x
      (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 ((fun _ : Fin 1 => a) j) *
        (exp (f x • ofHomogeneous 𝒜 1 a) * K))) • η j x) := by
  refine hasMFDerivAt_mul_const (c := fun _ : Fin 1 => a) (fun φ d => ?_) K φ d
  exact (hasMFDerivAt_component_exp_smul a hf φ d).congr_mfderiv
    (Fin.sum_univ_one fun j => φ (component 𝒜 d (ofHomogeneous 𝒜 1 a *
      exp (f x • ofHomogeneous 𝒜 1 a))) • η j x).symm

end Germ

section Line

/-- On the real line, the form `dt`, with complex values, is closed. -/
theorem isClosedOneForm_ofRealCLM :
    IsClosedOneForm 𝓘(ℝ, ℝ) fun _ : ℝ => (Complex.ofRealCLM : ℝ →L[ℝ] ℂ) := fun x =>
  ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun t : ℝ => (t : ℂ),
    Complex.ofRealCLM.contMDiff.contMDiffOn, fun _ _ => Complex.ofRealCLM.mfderiv_eq⟩

end Line

section Path

variable {X : Type*} [TopologicalSpace X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {S : Set X → (X → GradedCompletion 𝒜) → Prop}

/-- Uniqueness of continuation along a path. Let `S U F` be a property of functions `F` on open
sets `U`, such as being a solution of an equation, for which two functions that agree at a point
agree near it, and whose members have continuous linear coordinates in every degree. Then two
functions on the unit interval that follow members of `S` along a path and have the same first
value are equal. -/
theorem eq_of_forall_exists_eventually_eq
    (hgerm : ∀ U V F G x, S U F → S V G → x ∈ U → x ∈ V → F x = G x → ∀ᶠ y in 𝓝 x, F y = G y)
    (hcont : ∀ U F x, S U F → x ∈ U → ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      ContinuousAt (fun y => φ (component 𝒜 d (F y))) x)
    {x y : X} (γ : Path x y) {J K : unitInterval → GradedCompletion 𝒜}
    (hJ : ∀ t : unitInterval, ∃ U F, S U F ∧ γ t ∈ U ∧ ∀ᶠ s in 𝓝 t, J s = F (γ s))
    (hK : ∀ t : unitInterval, ∃ U F, S U F ∧ γ t ∈ U ∧ ∀ᶠ s in 𝓝 t, K s = F (γ s))
    (h0 : J 0 = K 0) : J = K := by
  have hc : ∀ (L : unitInterval → GradedCompletion 𝒜),
      (∀ t : unitInterval, ∃ U F, S U F ∧ γ t ∈ U ∧ ∀ᶠ s in 𝓝 t, L s = F (γ s)) →
      ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ), Continuous fun t => φ (component 𝒜 d (L t)) := by
    intro L hL φ d
    refine continuous_iff_continuousAt.2 fun t => ?_
    obtain ⟨U, F, hS, htU, hev⟩ := hL t
    have h1 : ContinuousAt (fun s => φ (component 𝒜 d (F (γ s)))) t :=
      ContinuousAt.comp (f := γ) (g := fun y => φ (component 𝒜 d (F y)))
        (hcont U F _ hS htU φ d) γ.continuous.continuousAt
    exact h1.congr (hev.mono fun s hs => by simp only [hs])
  have hclopen : IsClopen {t | J t = K t} := by
    constructor
    · have hset : {t | J t = K t} = ⋂ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
          {t | φ (component 𝒜 d (J t)) = φ (component 𝒜 d (K t))} := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        constructor
        · intro h φ d
          rw [h]
        · intro h
          exact GradedCompletion.ext fun d => KZAssociator.eq_of_forall_dual_eq fun φ => h φ d
      rw [hset]
      exact isClosed_iInter fun φ => isClosed_iInter fun d =>
        isClosed_eq (hc J hJ φ d) (hc K hK φ d)
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨U, F, hSF, htU, hevJ⟩ := hJ t
      obtain ⟨V, G, hSG, htV, hevK⟩ := hK t
      have hFG : F (γ t) = G (γ t) := by
        rw [← hevJ.self_of_nhds, ← hevK.self_of_nhds]
        exact ht
      have h1 := hgerm U V F G (γ t) hSF hSG htU htV hFG
      have h2 : ∀ᶠ s in 𝓝 t, F (γ s) = G (γ s) := γ.continuous.continuousAt.eventually h1
      filter_upwards [hevJ, hevK, h2] with s h3 h4 h5
      show J s = K s
      rw [h3, h4, h5]
  have huniv := hclopen.eq_univ ⟨0, h0⟩
  funext t
  have ht : t ∈ {t | J t = K t} := huniv ▸ Set.mem_univ t
  exact ht

/-- Continuations along two paths that follow each other can be joined. With `S` as in
`GradedCompletion.eq_of_forall_exists_eventually_eq`: if `J` follows members of `S` along `γ`,
`K` follows members of `S` along `δ`, and the last value of `J` is the first value of `K`, then
some function follows members of `S` along `γ` followed by `δ`, with the first value of `J` and
the last value of `K`. -/
theorem exists_eventually_eq_trans
    (hgerm : ∀ U V F G x, S U F → S V G → x ∈ U → x ∈ V → F x = G x → ∀ᶠ y in 𝓝 x, F y = G y)
    {x y z : X} (γ : Path x y) (δ : Path y z) {J K : unitInterval → GradedCompletion 𝒜}
    (hJ : ∀ t : unitInterval, ∃ U F, S U F ∧ γ t ∈ U ∧ ∀ᶠ s in 𝓝 t, J s = F (γ s))
    (hK : ∀ t : unitInterval, ∃ U F, S U F ∧ δ t ∈ U ∧ ∀ᶠ s in 𝓝 t, K s = F (δ s))
    (h : J 1 = K 0) :
    ∃ L : unitInterval → GradedCompletion 𝒜,
      (∀ t : unitInterval, ∃ U F, S U F ∧ (γ.trans δ) t ∈ U ∧
        ∀ᶠ s in 𝓝 t, L s = F ((γ.trans δ) s)) ∧ L 0 = J 0 ∧ L 1 = K 1 := by
  set σ₁ : unitInterval → unitInterval :=
    fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ)) with hσ₁
  set σ₂ : unitInterval → unitInterval :=
    fun t => Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) with hσ₂
  have hσ₁c : Continuous σ₁ := continuous_projIcc.comp (by fun_prop)
  have hσ₂c : Continuous σ₂ := continuous_projIcc.comp (by fun_prop)
  have htrans : ∀ t : unitInterval,
      (γ.trans δ) t = if (t : ℝ) ≤ 1 / 2 then γ (σ₁ t) else δ (σ₂ t) := fun t => rfl
  refine ⟨fun t => if (t : ℝ) ≤ 1 / 2 then J (σ₁ t) else K (σ₂ t), ?_, ?_, ?_⟩
  · intro t
    rcases lt_trichotomy (t : ℝ) (1 / 2) with ht | ht | ht
    · obtain ⟨U, F, hS, htU, hev⟩ := hJ (σ₁ t)
      refine ⟨U, F, hS, ?_, ?_⟩
      · rw [htrans, if_pos ht.le]
        exact htU
      · have h1 : ∀ᶠ s in 𝓝 t, J (σ₁ s) = F (γ (σ₁ s)) := hσ₁c.continuousAt.eventually hev
        have h2 : ∀ᶠ s : unitInterval in 𝓝 t, (s : ℝ) < 1 / 2 :=
          continuous_subtype_val.continuousAt.eventually (Iio_mem_nhds ht)
        filter_upwards [h1, h2] with s hs1 hs2
        rw [htrans, if_pos hs2.le, if_pos hs2.le, hs1]
    · have hσ₁t : σ₁ t = 1 := by
        apply Subtype.ext
        simp [hσ₁, ht, Set.projIcc]
      have hσ₂t : σ₂ t = 0 := by
        apply Subtype.ext
        simp [hσ₂, ht, Set.projIcc]
      obtain ⟨U, F, hSF, htU, hevJ⟩ := hJ 1
      obtain ⟨V, G, hSG, htV, hevK⟩ := hK 0
      have hγ1 : γ 1 = y := γ.target
      have hδ0 : δ 0 = y := δ.source
      have hFG : F y = G y := by
        have h1 := hevJ.self_of_nhds
        have h2 := hevK.self_of_nhds
        rw [hγ1] at h1
        rw [hδ0] at h2
        rw [← h1, ← h2, h]
      have hyU : y ∈ U := hγ1 ▸ htU
      have hyV : y ∈ V := hδ0 ▸ htV
      have hgermy := hgerm U V F G y hSF hSG hyU hyV hFG
      refine ⟨U, F, hSF, ?_, ?_⟩
      · rw [htrans, if_pos ht.le, hσ₁t, hγ1]
        exact hyU
      · have h1 : ∀ᶠ s in 𝓝 t, J (σ₁ s) = F (γ (σ₁ s)) := by
          have := hσ₁c.continuousAt (x := t)
          rw [ContinuousAt, hσ₁t] at this
          exact this.eventually hevJ
        have h2 : ∀ᶠ s in 𝓝 t, K (σ₂ s) = G (δ (σ₂ s)) := by
          have := hσ₂c.continuousAt (x := t)
          rw [ContinuousAt, hσ₂t] at this
          exact this.eventually hevK
        have h3 : ∀ᶠ s in 𝓝 t, F (δ (σ₂ s)) = G (δ (σ₂ s)) := by
          have := (δ.continuous.comp hσ₂c).continuousAt (x := t)
          rw [ContinuousAt, Function.comp_apply, hσ₂t, hδ0] at this
          exact this.eventually hgermy
        filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
        rw [htrans]
        by_cases hs : (s : ℝ) ≤ 1 / 2
        · rw [if_pos hs, if_pos hs, hs1]
        · rw [if_neg hs, if_neg hs, hs2, hs3]
    · obtain ⟨U, F, hS, htU, hev⟩ := hK (σ₂ t)
      refine ⟨U, F, hS, ?_, ?_⟩
      · rw [htrans, if_neg (not_le.2 ht)]
        exact htU
      · have h1 : ∀ᶠ s in 𝓝 t, K (σ₂ s) = F (δ (σ₂ s)) := hσ₂c.continuousAt.eventually hev
        have h2 : ∀ᶠ s : unitInterval in 𝓝 t, 1 / 2 < (s : ℝ) :=
          continuous_subtype_val.continuousAt.eventually (Ioi_mem_nhds ht)
        filter_upwards [h1, h2] with s hs1 hs2
        rw [htrans, if_neg (not_le.2 hs2), if_neg (not_le.2 hs2), hs1]
  · have h0 : σ₁ 0 = 0 := by
      apply Subtype.ext
      simp [hσ₁, Set.projIcc]
    show (if ((0 : unitInterval) : ℝ) ≤ 1 / 2 then J (σ₁ 0) else K (σ₂ 0)) = J 0
    rw [if_pos (by norm_num), h0]
  · have h1 : σ₂ 1 = 1 := by
      apply Subtype.ext
      simp [hσ₂, Set.projIcc]
      norm_num
    show (if ((1 : unitInterval) : ℝ) ≤ 1 / 2 then J (σ₁ 1) else K (σ₂ 1)) = K 1
    rw [if_neg (by norm_num), h1]

end Path

section Continuation

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {p : ℕ} {η : Fin p → (x : X) → TangentSpace I x →L[ℝ] ℂ} {c : Fin p → 𝒜 1}

/-- Two functions on the unit interval that follow local solutions of `dF = (∑ η_j c_j) · F`
along a path, with the same first value, are equal. -/
theorem eq_of_forall_exists_hasMFDerivAt {x y : X} (γ : Path x y)
    {J K : unitInterval → GradedCompletion 𝒜}
    (hJ : ∀ t : unitInterval, ∃ (U : Set X) (F : X → GradedCompletion 𝒜),
      (IsOpen U ∧ ∀ x ∈ U, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
        HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
          (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • η j x)) ∧
      γ t ∈ U ∧ ∀ᶠ s in 𝓝 t, J s = F (γ s))
    (hK : ∀ t : unitInterval, ∃ (U : Set X) (F : X → GradedCompletion 𝒜),
      (IsOpen U ∧ ∀ x ∈ U, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
        HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
          (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • η j x)) ∧
      γ t ∈ U ∧ ∀ᶠ s in 𝓝 t, K s = F (γ s))
    (h0 : J 0 = K 0) : J = K :=
  eq_of_forall_exists_eventually_eq
    (S := fun (U : Set X) (F : X → GradedCompletion 𝒜) =>
      IsOpen U ∧ ∀ x ∈ U, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
        HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
          (∑ j, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (c j) * F x)) • η j x))
    (fun _ _ _ _ _ hF hG hxU hxV h => eventually_eq_of_hasMFDerivAt hF.1 hG.1 hF.2 hG.2 hxU hxV h)
    (fun _ _ x hF hx φ d => (hF.2 x hx φ d).continuousAt) γ hJ hK h0

end Continuation

section Same

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]

/-- Two functions with values in the completion whose linear coordinates have, at every point of
an open set, one and the same differential `L φ d x`, given in advance, and which are equal at a
common point, are equal near that point. -/
theorem eventually_eq_of_hasMFDerivAt_same {U V : Set X} {F G : X → GradedCompletion 𝒜}
    {L : (A →ₗ[ℂ] ℂ) → ℕ → (x : X) → TangentSpace I x →L[ℝ] ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hF : ∀ x ∈ U, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x (L φ d x))
    (hG : ∀ x ∈ V, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (G y))) x (L φ d x))
    {x : X} (hxU : x ∈ U) (hxV : x ∈ V) (h : F x = G x) : ∀ᶠ y in 𝓝 x, F y = G y := by
  have hD : ∀ y ∈ U ∩ V, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun w => φ (component 𝒜 d (F w - G w))) y
        (∑ j : Fin 0, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (Fin.elim0 j : 𝒜 1) * (F y - G y))) •
          (Fin.elim0 j : TangentSpace I y →L[ℝ] ℂ)) := by
    intro y hy φ d
    have h1 := (hF y hy.1 φ d).sub (hG y hy.2 φ d)
    have h2 : (fun w => φ (component 𝒜 d (F w - G w))) =
        (fun w => φ (component 𝒜 d (F w))) - fun w => φ (component 𝒜 d (G w)) := by
      funext w
      rw [Pi.sub_apply, map_sub, map_sub]
    have e0 : (L φ d y - L φ d y : TangentSpace I y →L[ℝ] ℂ) =
        ∑ j : Fin 0, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (Fin.elim0 j : 𝒜 1) * (F y - G y))) •
          (Fin.elim0 j : TangentSpace I y →L[ℝ] ℂ) := by
      rw [sub_self, Finset.univ_eq_empty, Finset.sum_empty]
    rw [h2]
    exact h1.congr_mfderiv e0
  have hZ : ∀ y ∈ U ∩ V, ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun _ : X => φ (component 𝒜 d (0 : GradedCompletion 𝒜))) y
        (∑ j : Fin 0, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (Fin.elim0 j : 𝒜 1) *
          (0 : GradedCompletion 𝒜))) • (Fin.elim0 j : TangentSpace I y →L[ℝ] ℂ)) := by
    intro y _ φ d
    have e0 : (0 : TangentSpace I y →L[ℝ] ℂ) =
        ∑ j : Fin 0, φ (component 𝒜 d (ofHomogeneous 𝒜 1 (Fin.elim0 j : 𝒜 1) *
          (0 : GradedCompletion 𝒜))) • (Fin.elim0 j : TangentSpace I y →L[ℝ] ℂ) := by
      rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact (hasMFDerivAt_const _ y).congr_mfderiv e0
  have key := eventually_eq_of_hasMFDerivAt (η := fun j : Fin 0 => Fin.elim0 j)
    (c := fun j : Fin 0 => (Fin.elim0 j : 𝒜 1)) (F := fun w => F w - G w) (G := fun _ => 0)
    (hU.inter hV) (hU.inter hV) hD hZ ⟨hxU, hxV⟩ ⟨hxU, hxV⟩ (sub_eq_zero.2 h)
  exact key.mono fun y hy => sub_eq_zero.1 hy

omit [IsManifold I ∞ X] in
/-- For a complex-valued function `f` with differential `f'` at `x` and elements `K`, `b` of the
completion, every linear coordinate of a term of `K + f b` has at `x` the differential `f'`
times the same coordinate of the term of `b`. -/
theorem hasMFDerivAt_component_add_smul {f : X → ℂ} {x : X} {f' : TangentSpace I x →L[ℝ] ℂ}
    (hf : HasMFDerivAt I 𝓘(ℝ, ℂ) f x f') (K b : GradedCompletion 𝒜) (φ : A →ₗ[ℂ] ℂ) (d : ℕ) :
    HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (K + f y • b))) x
      (φ (component 𝒜 d b) • f') := by
  have hg : HasFDerivAt (fun z : ℂ => φ (component 𝒜 d K) + z * φ (component 𝒜 d b))
      (φ (component 𝒜 d b) • ContinuousLinearMap.id ℝ ℂ) (f x) :=
    ((hasFDerivAt_id (𝕜 := ℝ) (f x)).mul_const (φ (component 𝒜 d b))).const_add _
  have h1 := hg.hasMFDerivAt.comp x hf
  have h2 : (fun y => φ (component 𝒜 d (K + f y • b))) =
      (fun z : ℂ => φ (component 𝒜 d K) + z * φ (component 𝒜 d b)) ∘ f := by
    funext y
    simp only [Function.comp_apply, map_add, map_smul, smul_eq_mul]
  have e0 : ((φ (component 𝒜 d b) • ContinuousLinearMap.id ℝ ℂ).comp f' :
      TangentSpace I x →L[ℝ] ℂ) = φ (component 𝒜 d b) • f' := by
    ext v
    simp
  rw [h2]
  exact h1.congr_mfderiv e0

end Same

/-! ### The equation with the form on the right -/

section Right

variable {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
  {A : Type*} [Ring A] [Algebra ℂ A] {𝒜 : ℕ → Submodule ℂ A} [SetLike.GradedMonoid 𝒜]
  {p : ℕ} {η : Fin p → (x : X) → TangentSpace I x →L[ℝ] ℂ} {c : Fin p → 𝒜 1}

/-- For the equation with the form on the right, `dF = F · (∑ η_j c_j)`: a solution at a point,
multiplied on the left by a constant element of the completion, is a solution at that point. -/
theorem hasMFDerivAt_const_mul {F : X → GradedCompletion 𝒜} {x : X}
    (hF : ∀ (φ : A →ₗ[ℂ] ℂ) (d : ℕ),
      HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (F y))) x
        (∑ j, φ (component 𝒜 d (F x * ofHomogeneous 𝒜 1 (c j))) • η j x))
    (a : GradedCompletion 𝒜) (φ : A →ₗ[ℂ] ℂ) (d : ℕ) :
    HasMFDerivAt I 𝓘(ℝ, ℂ) (fun y => φ (component 𝒜 d (a * F y))) x
      (∑ j, φ (component 𝒜 d (a * F x * ofHomogeneous 𝒜 1 (c j))) • η j x) := by
  have h1 : ∀ q ∈ Finset.antidiagonal d, HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun y => φ (component 𝒜 q.1 a * component 𝒜 q.2 (F y))) x
      (∑ j, φ (component 𝒜 q.1 a * component 𝒜 q.2 (F x * ofHomogeneous 𝒜 1 (c j))) •
        η j x : TangentSpace I x →L[ℝ] ℂ) :=
    fun q _ => hF (φ.comp (LinearMap.mulLeft ℂ (component 𝒜 q.1 a))) q.2
  have h2 := HasMFDerivAt.sum h1
  have h3 : (fun y => φ (component 𝒜 d (a * F y))) =
      ∑ q ∈ Finset.antidiagonal d, fun y => φ (component 𝒜 q.1 a * component 𝒜 q.2 (F y)) := by
    funext y
    rw [Finset.sum_apply, component_mul, map_sum]
  rw [h3]
  refine h2.congr_mfderiv ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, ← map_sum, ← component_mul, mul_assoc]

/-- An element `a` of degree one commutes with `exp (s a)`. -/
theorem ofHomogeneous_one_mul_exp_smul (a : 𝒜 1) (s : ℂ) :
    ofHomogeneous 𝒜 1 a * exp (s • ofHomogeneous 𝒜 1 a) =
      exp (s • ofHomogeneous 𝒜 1 a) * ofHomogeneous 𝒜 1 a := by
  refine GradedCompletion.ext fun d => ?_
  rcases d with _ | d
  · rw [KZAssociator.component_zero_ofHomogeneous_one_mul,
      KZAssociator.component_zero_mul_ofHomogeneous_one]
  · rw [KZAssociator.component_ofHomogeneous_one_mul,
      KZAssociator.component_mul_ofHomogeneous_one, component_exp_smul_ofHomogeneous_one,
      mul_smul_comm, smul_mul_assoc, ← pow_succ', ← pow_succ]

/-- For a complex-valued function `f` whose differential at `x` is the value there of the single
form `η 0`, an element `a` of degree one and a constant `K` of the completion, the function
`K * exp (f a)` solves the equation with the form on the right, `dF = F · (η 0 a)`, at `x`. -/
theorem hasMFDerivAt_component_mul_exp_smul (a : 𝒜 1) {f : X → ℂ} {x : X}
    {η : Fin 1 → (x : X) → TangentSpace I x →L[ℝ] ℂ} (hf : HasMFDerivAt I 𝓘(ℝ, ℂ) f x (η 0 x))
    (K : GradedCompletion 𝒜) (φ : A →ₗ[ℂ] ℂ) (d : ℕ) :
    HasMFDerivAt I 𝓘(ℝ, ℂ)
      (fun y => φ (component 𝒜 d (K * exp (f y • ofHomogeneous 𝒜 1 a)))) x
      (∑ j, φ (component 𝒜 d (K * exp (f x • ofHomogeneous 𝒜 1 a) *
        ofHomogeneous 𝒜 1 ((fun _ : Fin 1 => a) j))) • η j x) := by
  refine hasMFDerivAt_const_mul (c := fun _ : Fin 1 => a) (fun φ d => ?_) K φ d
  have e0 : (φ (component 𝒜 d (ofHomogeneous 𝒜 1 a * exp (f x • ofHomogeneous 𝒜 1 a))) • η 0 x :
      TangentSpace I x →L[ℝ] ℂ) =
      ∑ j : Fin 1, φ (component 𝒜 d (exp (f x • ofHomogeneous 𝒜 1 a) *
        ofHomogeneous 𝒜 1 ((fun _ : Fin 1 => a) j))) • η j x := by
    rw [Fin.sum_univ_one, ofHomogeneous_one_mul_exp_smul]
  exact (hasMFDerivAt_component_exp_smul a hf φ d).congr_mfderiv e0

end Right

end GradedCompletion
