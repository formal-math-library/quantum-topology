/-
Global lifts of a map that preserves the curvature to circle bundles with connection.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.LocalLift
import Canon.Lemmas.FurtherTheory.Faithful.Lifts.Glue
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Global lifts

Two local lifts of a map to circle bundles with connection differ by a locally constant element of
the circle.  So over a compact manifold whose flat circle bundles are trivial they can be glued.

## Main results

* `FurtherTheory.Faithful.exists_equiv_lift`: a diffeomorphism of the base that takes the curvature
  of one bundle to that of another is covered by an isomorphism of the bundles with their
  connections.
-/

open Set Filter Module QuantumRep.SUn Disproofs
open scoped Manifold Topology ContDiff

noncomputable section

namespace FurtherTheory.Faithful

variable {E F P P' M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace P]
  [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P] [TopologicalSpace P'] [ChartedSpace F P']
  [IsManifold 𝓘(ℝ, F) ∞ P'] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [MulAction Circle P] [MulAction Circle P']
  {π : P → M} {θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ}
  {π' : P' → M} {θ' : Π p : P', TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ} {φ : M → M}

/-- The map between the bundles given by a local section and the map to which it is taken. -/
def liftMap (π : P → M) (σ : M → P) (τ : M → P') (p : P) : P' := circlePhase (σ (π p)) p • τ (π p)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ P]
  [MulAction Circle P] in
/-- A rotation of a local lift is a local lift. -/
theorem IsLiftPair.smul
    (h' : IsCircleConnection (E := E) (fun (t : ℝ) (p : P') => Circle.exp t • p) π' θ')
    {σ : M → P} {τ : M → P'} {x : M} (hp : IsLiftPair E π θ π' θ' φ σ τ x) (k : Circle) :
    IsLiftPair E π θ π' θ' φ σ (fun x => k • τ x) x := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective k
  refine ⟨hp.contMDiffAt_section, (h'.contMDiff_smul _).contMDiffAt.comp x hp.contMDiffAt_lift,
    hp.proj_section, hp.proj_lift.mono fun y hy => (h'.proj_smul _ _).trans hy, ?_⟩
  filter_upwards [hp.form_eq, (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).1
    (hp.contMDiffAt_lift.of_le (by simp))] with y hy hy' v
  have h1 := h'.form_smul (a := fun _ : M => t) (mdifferentiableAt_const (I := 𝓘(ℝ, E)))
    (hy'.mdifferentiableAt (by simp)) v
  rw [mfderiv_const] at h1
  exact (hy v).trans ((zero_add _).symm.trans h1.symm)

variable (h : IsCircleConnection (E := E) (fun (t : ℝ) (p : P) => Circle.exp t • p) π θ)
include h

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, E) ∞ M]
  [IsManifold 𝓘(ℝ, F) ∞ P'] in
/-- The map of a local lift on the rotations of the section. -/
theorem IsLiftPair.liftMap_smul {σ : M → P} {τ : M → P'} {x : M}
    (hp : IsLiftPair E π θ π' θ' φ σ τ x) (c : Circle) : liftMap π σ τ (c • σ x) = c • τ x := by
  have h1 : π (c • σ x) = x := (h.proj_smul _ _).trans hp.proj_section.self_of_nhds
  have h2 : circlePhase (σ x) (c • σ x) = c :=
    circle_eq_of_smul_eq h.eq_one_of_smul_eq (circlePhase_smul ⟨c, rfl⟩)
  rw [liftMap, h1, h2]

variable (h' : IsCircleConnection (E := E) (fun (t : ℝ) (p : P') => Circle.exp t • p) π' θ')
  (hd : finrank ℝ F = finrank ℝ E + 1)
include h' hd

/-- **Two local lifts differ by a constant.** -/
theorem IsLiftPair.exists_angles {σ σ' : M → P} {τ τ' : M → P'} {m : M}
    (hp : ∀ᶠ x in 𝓝 m, IsLiftPair E π θ π' θ' φ σ τ x)
    (hp' : ∀ᶠ x in 𝓝 m, IsLiftPair E π θ π' θ' φ σ' τ' x) :
    ∃ a b : M → ℝ, ∀ᶠ x in 𝓝 m, Circle.exp (a x) • σ x = σ' x ∧ Circle.exp (b x) • τ x = τ' x ∧
      b x - a x = b m - a m := by
  obtain ⟨a, ha, has⟩ := h.exists_angle hd (hp.mono fun x hx => hx.contMDiffAt_section)
    (hp'.mono fun x hx => hx.contMDiffAt_section) (by
      filter_upwards [hp, hp'] with x hx hx'
      rw [hx.proj_section.self_of_nhds, hx'.proj_section.self_of_nhds])
  obtain ⟨b, hb, hbs⟩ := h'.exists_angle hd (hp.mono fun x hx => hx.contMDiffAt_lift)
    (hp'.mono fun x hx => hx.contMDiffAt_lift) (by
      filter_upwards [hp, hp'] with x hx hx'
      rw [hx.proj_lift.self_of_nhds, hx'.proj_lift.self_of_nhds])
  obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1
    (hp.and (hp'.and (ha.and (has.eventually_nhds.and (hb.and hbs.eventually_nhds)))))
  refine ⟨a, b, ?_⟩
  have key := Manifold.eventually_eq_of_mfderiv_eq_zero (I := 𝓘(ℝ, E)) (s := fun x => b x - a x) hUo
    (fun y hy => ?_) (fun y hy => ?_) hmU
  · filter_upwards [has, hbs, key] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · obtain ⟨-, -, h1, -, h2, -⟩ := hU y hy
    exact (h2.mdifferentiableAt (by simp)).sub (h1.mdifferentiableAt (by simp))
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hU y hy
    have h7 := h3.mdifferentiableAt (by simp)
    have h8 := h5.mdifferentiableAt (by simp)
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 := (form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ, E)) h4 v).symm.trans
      (h.form_smul h7 (h1.contMDiffAt_section.mdifferentiableAt (by simp)) v)
    have e2 := (form_mfderiv_congr (θ := θ') (J := 𝓘(ℝ, E)) h6 v).symm.trans
      (h'.form_smul h8 (h1.contMDiffAt_lift.mdifferentiableAt (by simp)) v)
    have e3 : (id (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) b y v) : ℝ) = id (mfderiv 𝓘(ℝ, E) 𝓘(ℝ) a y v) :=
      add_right_cancel (e2.symm.trans ((h2.form_eq.self_of_nhds v).symm.trans
        (e1.trans (congrArg (_ + ·) (h1.form_eq.self_of_nhds v)))))
    exact (DFunLike.congr_fun (h8.hasMFDerivAt.sub h7.hasMFDerivAt).mfderiv v).trans
      (sub_eq_zero.2 e3)

/-- **Global lifts.**  Over a compact manifold whose flat circle bundles are trivial a map with
local lifts has a lift that agrees near every point with a local one. -/
theorem exists_lift [CompactSpace M] [T2Space M] (hπ : Function.Surjective π)
    (hπ' : Function.Surjective π') (hM : IsFlatAcyclic Circle (univ : Set M))
    (hφ : ∀ m, ∃ (σ : M → P) (τ : M → P'), ∀ᶠ x in 𝓝 m, IsLiftPair E π θ π' θ' φ σ τ x) :
    ∃ Ψ : P → P', (∀ (c : Circle) p, Ψ (c • p) = c • Ψ p) ∧ (∀ p, π' (Ψ p) = φ (π p)) ∧
      ∀ m, ∃ (σ : M → P) (τ : M → P'),
        ∀ᶠ x in 𝓝 m, IsLiftPair E π θ π' θ' φ σ τ x ∧ Ψ (σ x) = τ x := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  choose σ τ hστ using hφ
  choose O hO hOo hmO using fun m => eventually_nhds_iff.1 (hστ m)
  have key : ∀ m p, π p ∈ O m → ∃ c : Circle, c • σ m (π p) = p := fun m p hpm =>
    (h.proj_eq_iff_smul _ _).1 (hO m _ hpm).proj_section.self_of_nhds
  obtain ⟨Ψ, h1, h2, h3⟩ := exists_glued_lift hM hπ hπ' h.proj_eq_iff_smul h'.proj_eq_iff_smul
    h.eq_one_of_smul_eq h'.eq_one_of_smul_eq hOo hmO
    (Ψ := fun m => liftMap π (σ m) (τ m)) (fun m c p hpm => by
      obtain ⟨c', hc'⟩ := key m p hpm
      rw [← hc', ← mul_smul, (hO m _ hpm).liftMap_smul h, (hO m _ hpm).liftMap_smul h, mul_smul])
    (fun m p hpm => (h'.proj_smul _ _).trans (hO m _ hpm).proj_lift.self_of_nhds)
    fun m m' x hx => by
      obtain ⟨a, b, hab⟩ := IsLiftPair.exists_angles h h' hd
        (eventually_of_mem ((hOo m').mem_nhds hx.2) (hO m'))
        (eventually_of_mem ((hOo m).mem_nhds hx.1) (hO m))
      refine ⟨Circle.exp (b x - a x), ?_⟩
      filter_upwards [hab, (hOo m).mem_nhds hx.1, (hOo m').mem_nhds hx.2] with y hy hym hym' p hpy
      subst hpy
      obtain ⟨c, hc⟩ := key m p hym
      rw [← hc, (hO m _ hym).liftMap_smul h, ← hy.1, ← mul_smul, (hO m' _ hym').liftMap_smul h,
        ← hy.2.1, ← hy.2.2, ← mul_smul, ← mul_smul, Circle.exp_sub, mul_comm c (Circle.exp (a _)),
        ← mul_assoc, div_mul_cancel, mul_comm]
  refine ⟨Ψ, h1, h2, fun m => ?_⟩
  obtain ⟨k, hk⟩ := h3 m
  refine ⟨σ m, fun x => k • τ m x, ?_⟩
  filter_upwards [hk, (hOo m).mem_nhds (hmO m)] with x hx hxm
  refine ⟨(hO m x hxm).smul h' k, ?_⟩
  rw [hx _ (hO m x hxm).proj_section.self_of_nhds]
  have h4 := (hO m x hxm).liftMap_smul h 1
  rw [one_smul, one_smul] at h4
  rw [h4]

section Smooth

variable {Ψ : P → P'} (hΨ : ∀ (c : Circle) p, Ψ (c • p) = c • Ψ p)
  (hp : ∀ m, ∃ (σ : M → P) (τ : M → P'),
    ∀ᶠ x in 𝓝 m, IsLiftPair E π θ π' θ' φ σ τ x ∧ Ψ (σ x) = τ x)
include hΨ hp

/-- A map that agrees near every point with a local lift is smooth and preserves the connection. -/
theorem contMDiff_of_isLiftPair : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ Ψ ∧
    ∀ (p : P) (v : F), θ' (Ψ p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ p v) = θ p v := by
  have key : ∀ p, ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ Ψ p ∧
      ∀ v : F, θ' (Ψ p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ p v) = θ p v := by
    intro p
    obtain ⟨σ, τ, hστ⟩ := hp (π p)
    have hπt : Tendsto π (𝓝 p) (𝓝 (π p)) := h.contMDiff_proj.continuous.tendsto p
    obtain ⟨a, ha, has⟩ := h.exists_angle hd (J := 𝓘(ℝ, F)) (σ := fun q => σ (π q))
      (σ' := fun q => q)
      (x₀ := p) (by
        filter_upwards [hπt.eventually hστ] with q hq
        exact hq.1.contMDiffAt_section.comp q h.contMDiff_proj.contMDiffAt)
      (Eventually.of_forall fun q => contMDiffAt_id) (by
        filter_upwards [hπt.eventually hστ] with q hq
        exact hq.1.proj_section.self_of_nhds)
    have h1 : Ψ =ᶠ[𝓝 p] fun q => Circle.exp (a q) • τ (π q) := by
      filter_upwards [has, hπt.eventually hστ] with q hq hq'
      rw [← hq'.2, ← hΨ, hq]
    have h2 := hστ.self_of_nhds.1
    have h3 := h2.contMDiffAt_lift.comp p h.contMDiff_proj.contMDiffAt
    have h4 := h2.contMDiffAt_section.comp p h.contMDiff_proj.contMDiffAt
    have h5 := ha.self_of_nhds
    refine ⟨(h'.contMDiff_rotation.contMDiffAt.comp p (h5.prodMk h3)).congr_of_eventuallyEq h1,
      fun v => ?_⟩
    have e1 := (form_mfderiv_congr (θ := θ') (J := 𝓘(ℝ, F)) h1 v).trans
      (h'.form_smul (h5.mdifferentiableAt (by simp)) (h3.mdifferentiableAt (by simp)) v)
    have e2 := (form_mfderiv_congr (θ := θ) (J := 𝓘(ℝ, F)) has v).symm.trans
      (h.form_smul (h5.mdifferentiableAt (by simp)) (h4.mdifferentiableAt (by simp)) v)
    have hπd := h.contMDiff_proj.mdifferentiableAt (by simp) (x := p)
    have e3 := ((h2.contMDiffAt_lift.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      hπd.hasMFDerivAt).mfderiv
    have e4 := ((h2.contMDiffAt_section.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
      hπd.hasMFDerivAt).mfderiv
    have e5 := (congrArg (θ' (τ (π p))) (DFunLike.congr_fun e3 v)).trans
      ((h2.form_eq.self_of_nhds (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v)).symm.trans
        (congrArg (θ (σ (π p))) (DFunLike.congr_fun e4 v)).symm)
    have e6 := congrArg (θ p) (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, F)) (x := p)) v)
    exact e1.trans ((congrArg (_ + ·) e5).trans (e2.symm.trans e6))
  exact ⟨fun p => (key p).1, fun p => (key p).2⟩

/-- The inverse of a bijection that agrees near every point with a local lift of a diffeomorphism is
smooth. -/
theorem contMDiff_inverse_of_isLiftPair {φ' : M → M} (hφ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ')
    (hr : ∀ x, φ (φ' x) = x) {Ψ' : P' → P} (hl : ∀ p, Ψ' (Ψ p) = p) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ Ψ' := by
  intro q
  obtain ⟨σ, τ, hστ⟩ := hp (φ' (π' q))
  have hπ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ fun q => φ' (π' q) := hφ'.comp h'.contMDiff_proj
  have hπt : Tendsto (fun q => φ' (π' q)) (𝓝 q) (𝓝 (φ' (π' q))) := hπ.continuous.tendsto q
  obtain ⟨a, ha, has⟩ := h'.exists_angle hd (J := 𝓘(ℝ, F)) (σ := fun q => τ (φ' (π' q)))
    (σ' := fun q => q) (x₀ := q) (by
      filter_upwards [hπt.eventually hστ] with q hq
      exact hq.1.contMDiffAt_lift.comp q hπ.contMDiffAt)
    (Eventually.of_forall fun q => contMDiffAt_id) (by
      filter_upwards [hπt.eventually hστ] with q hq
      rw [hq.1.proj_lift.self_of_nhds, hr])
  refine (h.contMDiff_rotation.contMDiffAt.comp q (ha.self_of_nhds.prodMk
    (hστ.self_of_nhds.1.contMDiffAt_section.comp q hπ.contMDiffAt))).congr_of_eventuallyEq ?_
  filter_upwards [has, hπt.eventually hστ] with q hq hq'
  show Ψ' q = Circle.exp (a q) • σ (φ' (π' q))
  rw [← hl (Circle.exp (a q) • σ (φ' (π' q))), hΨ, hq'.2, hq]

end Smooth

/-- **Lifts of diffeomorphisms.**  Over a compact manifold whose flat circle bundles are trivial
every diffeomorphism that takes the curvature of one bundle to that of another is covered by an
isomorphism of the bundles that preserves the connections. -/
theorem exists_equiv_lift [T2Space P] [T2Space P'] [CompactSpace M] [T2Space M]
    (hπ : Function.Surjective π) (hπ' : Function.Surjective π')
    (hM : IsFlatAcyclic Circle (univ : Set M))
    {Ω : Π m : M, TangentSpace 𝓘(ℝ, E) m → TangentSpace 𝓘(ℝ, E) m → ℝ}
    (hΩ : HasCurvatureForm 𝓘(ℝ, F) θ fun p v w =>
      Ω (π p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π p w))
    (hΩ' : HasCurvatureForm 𝓘(ℝ, F) θ' fun p v w =>
      Ω (π' p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π' p v) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) π' p w))
    (φ : M ≃ M) (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ) (hφ' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm)
    (hφΩ : ∀ m v w, Ω (φ m) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ m v) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ m w) =
      Ω m v w) :
    ∃ Ψ : P ≃ P', (∀ (c : Circle) p, Ψ (c • p) = c • Ψ p) ∧ (∀ p, π' (Ψ p) = φ (π p)) ∧
      ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ Ψ ∧ ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ Ψ.symm ∧
        ∀ (p : P) (v : F), θ' (Ψ p) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, F) Ψ p v) = θ p v := by
  obtain ⟨Ψ, hΨ, hΨπ, hp⟩ := exists_lift h h' hd hπ hπ' hM
    (exists_isLiftPair h h' hπ hπ' hΩ hΩ' hφ hφΩ)
  have hb : Function.Bijective Ψ := by
    refine ⟨fun p q hpq => ?_, fun q => ?_⟩
    · obtain ⟨c, rfl⟩ := (h.proj_eq_iff_smul p q).1 (φ.injective (by rw [← hΨπ, ← hΨπ, hpq]))
      rw [hΨ] at hpq
      rw [h'.eq_one_of_smul_eq c _ hpq.symm, one_smul]
    · obtain ⟨p, hp⟩ := hπ (φ.symm (π' q))
      obtain ⟨c, hc⟩ := (h'.proj_eq_iff_smul (Ψ p) q).1 (by rw [hΨπ, hp, φ.apply_symm_apply])
      exact ⟨c • p, by rw [hΨ, hc]⟩
  obtain ⟨h1, h2⟩ := contMDiff_of_isLiftPair h h' hd hΨ hp
  exact ⟨Equiv.ofBijective Ψ hb, hΨ, hΨπ, h1, contMDiff_inverse_of_isLiftPair h h' hd hΨ hp hφ'
    φ.apply_symm_apply (Equiv.ofBijective Ψ hb).symm_apply_apply, h2⟩

end FurtherTheory.Faithful
