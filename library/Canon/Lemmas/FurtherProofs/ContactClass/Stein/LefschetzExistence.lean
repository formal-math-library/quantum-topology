/-
Lefschetz functions exist.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FibreStability
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.HolomorphicMorse
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.Lefschetz

/-!
# Existence of Lefschetz functions

A smooth function on a Stein domain that is holomorphic near its critical points, which are
nondegenerate, has finitely many of them.  Small constants added near them bring the critical
values into the slit plane and make their arguments distinct; the cut-offs make no new critical
point and no local maximum on a fibre.

## Main result

* `FurtherProofs.ContactClass.exists_isLefschetzFunction`
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold3

namespace FurtherProofs.ContactClass

/-- A small change brings a complex number into the slit plane, with an argument off a finite
set. -/
theorem exists_small_arg_notMem (w : ℂ) {S : Set ℂ} (hS : S ∈ 𝓝 0) (T : Finset ℝ) :
    ∃ e ∈ S, w + e ∈ Complex.slitPlane ∧ (w + e).arg ∉ T := by
  -- a number `u` off the real line nearby
  obtain ⟨t, ht, htw⟩ : ∃ t : ℝ, S ∈ 𝓝 (t * Complex.I) ∧ t ∉ ({-w.im} : Finset ℝ) := by
    have h : Continuous fun t : ℝ => (t : ℂ) * Complex.I := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, S ∈ 𝓝 (t * Complex.I) := h.continuousAt.eventually
      (p := fun z => S ∈ 𝓝 z) (by simpa using eventually_mem_nhds_iff.2 hS)
    exact ((h1.filter_mono nhdsWithin_le_nhds).and
      (({-w.im} : Finset ℝ).eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0))).exists
  set u := w + t * Complex.I
  have hus : u ∈ Complex.slitPlane := Or.inr fun h => by
    simp [u] at h htw
    exact htw (by linarith)
  -- turn it a little
  have hγ : Continuous fun θ : ℝ => (‖u‖ : ℂ) * Complex.exp (θ * Complex.I) := by fun_prop
  have hγ0 : (‖u‖ : ℂ) * Complex.exp (u.arg * Complex.I) = u := Complex.norm_mul_exp_arg_mul_I u
  have h1 : ∀ᶠ θ : ℝ in 𝓝 u.arg, (‖u‖ : ℂ) * Complex.exp (θ * Complex.I) - w ∈ S :=
    (hγ.sub continuous_const).continuousAt.preimage_mem_nhds (by
      rw [Pi.sub_apply, hγ0]; simpa [u] using ht)
  have h2 : ∀ᶠ θ : ℝ in 𝓝 u.arg, (‖u‖ : ℂ) * Complex.exp (θ * Complex.I) ∈ Complex.slitPlane :=
    hγ.continuousAt.preimage_mem_nhds (by rw [hγ0]; exact Complex.isOpen_slitPlane.mem_nhds hus)
  have h3 : ∀ᶠ θ : ℝ in 𝓝 u.arg, θ ∈ Ioo (-Real.pi) Real.pi := isOpen_Ioo.mem_nhds
    ⟨Complex.neg_pi_lt_arg u,
      (Complex.arg_le_pi u).lt_of_ne (Complex.mem_slitPlane_iff_arg.1 hus).1⟩
  obtain ⟨θ, hθ, hθT⟩ := (((h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds).and
    (T.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite u.arg))).exists
  refine ⟨_, hθ.1, by simpa using hθ.2.1, ?_⟩
  rwa [add_sub_cancel, Complex.arg_real_mul _ (norm_pos_iff.2 (Complex.slitPlane_ne_zero hus)),
    Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I (Ioo_subset_Ioc_self hθ.2.2)]

/-- Small changes bring finitely many complex numbers into the slit plane, with distinct
arguments. -/
theorem exists_small_injOn_arg {ι : Type*} (Z : Finset ι) (w : ι → ℂ) {S : Set ℂ} (hS : S ∈ 𝓝 0) :
    ∃ e : ι → ℂ, (∀ p ∈ Z, e p ∈ S ∧ w p + e p ∈ Complex.slitPlane) ∧
      InjOn (fun p => (w p + e p).arg) Z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨e, he, hinj⟩ := ih
    obtain ⟨ε, hε, hεs, hεT⟩ := exists_small_arg_notMem (w a) hS (s.image fun p => (w p + e p).arg)
    have hne : ∀ p ∈ s, p ≠ a := fun p hp h => ha (h ▸ hp)
    refine ⟨Function.update e a ε, fun p hp => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · simpa using ⟨hε, hεs⟩
      · simpa [hne p hp] using he p hp
    · rw [Finset.coe_insert, injOn_insert (by simpa using ha)]
      refine ⟨fun p hp q hq h => hinj hp hq ?_, ?_⟩
      · simpa [hne p hp, hne q hq] using h
      · rintro ⟨p, hp, h⟩
        exact hεT (Finset.mem_image.2 ⟨p, hp, by simpa [hne p hp] using h⟩)

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]

/-- That a point is regular and no local maximum on its fibre depends on the germ alone. -/
theorem regular_congr {ρ : V → ℝ} {f g : V → ℂ} {x : V} (h : g =ᶠ[𝓝 x] f)
    (hf : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) f x) ∧ ¬IsLocalMaxOn ρ (f ⁻¹' {f x}) x) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) g x) ∧ ¬IsLocalMaxOn ρ (g ⁻¹' {g x}) x := by
  have h1 : 𝓝[g ⁻¹' {g x}] x = 𝓝[f ⁻¹' {f x}] x := nhdsWithin_eq_iff_eventuallyEq.2
    (h.mono fun y hy => congrArg₂ (· = ·) hy h.self_of_nhds)
  refine ⟨?_, fun h2 => hf.2 ?_⟩
  · rw [h.mfderiv_eq]; exact hf.1
  · rwa [IsLocalMaxOn, h1] at h2

/-- A constant may be added to the function. -/
theorem regular_add_const {ρ : V → ℝ} {f : V → ℂ} {x : V} (ε : ℂ)
    (hd : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) f x)
    (hf : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) f x) ∧ ¬IsLocalMaxOn ρ (f ⁻¹' {f x}) x) :
    Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => f y + ε) x) ∧
      ¬IsLocalMaxOn ρ ((fun y => f y + ε) ⁻¹' {f x + ε}) x := by
  have h : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => f y + ε) x = mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) f x :=
    (mfderiv_add hd (mdifferentiableAt_const (c := ε))).trans (by
      rw [mfderiv_const]; exact add_zero _)
  refine ⟨by rw [h]; exact hf.1, fun h => hf.2 ?_⟩
  simpa [preimage, IsLocalMaxOn] using h

variable [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- A strictly plurisubharmonic function has no local maximum on a coordinate axis of a complex
chart. -/
theorem not_isLocalMaxOn_axis {ρ : V → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {p : V}
    (hx : IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ p) {φ : OpenPartialHomeomorph V (ℂ × ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V) (hp : p ∈ φ.source) (h0 : φ p = 0)
    {L : ℂ × ℂ →L[ℂ] ℂ} (hL : Function.Surjective L) :
    ¬IsLocalMaxOn ρ {x ∈ φ.source | L (φ x) = 0} p := by
  have hd : φ.MDifferentiable 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ × ℂ) :=
    ⟨(contMDiffOn_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp),
      (contMDiffOn_symm_of_mem_maximalAtlas hφ).mdifferentiableOn (by simp)⟩
  refine fun h => not_isLocalMaxOn_fibre_of_holomorphic hρ hx (F := L ∘ φ) ?_ ?_ ?_
  · filter_upwards [φ.open_source.mem_nhds hp] with y hy
      using L.differentiableAt.mdifferentiableAt.comp y (hd.mdifferentiableAt hy)
  · rw [mfderiv_comp p L.differentiableAt.mdifferentiableAt (hd.mdifferentiableAt hp),
      mfderiv_eq_fderiv, L.fderiv]
    exact hL.comp (hd.mfderiv_surjective hp)
  · refine eventually_nhdsWithin_iff.2 ?_
    filter_upwards [eventually_nhdsWithin_iff.1 h, φ.open_source.mem_nhds hp] with y hy hys hyf
    exact hy ⟨hys, by simpa [h0] using hyf⟩

/-- Near a nondegenerate critical point a holomorphic function plus a constant has the chart that a
Lefschetz function needs there. -/
theorem exists_lefschetzChart {ρ : V → ℝ} (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ) {p : V}
    (hx : IsSteinFillable.IsStrictlyPlurisubharmonicAt ρ p) {F F' : V → ℂ}
    (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hcrit : ¬Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F p))
    (hhol : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y)
    (hnd : ∀ v : ℂ × ℂ, v ≠ 0 → ∃ w : ℂ × ℂ,
      fderiv ℂ (fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) p).symm)) (chartAt (ℂ × ℂ) p p) v w ≠ 0)
    {ε : ℂ} (hε : F p + ε ≠ 0) (hF' : F' =ᶠ[𝓝 p] fun y => F y + ε) :
    ∃ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V, p ∈ φ.source ∧
      φ p = 0 ∧ (∀ x ∈ φ.source, F' x = F' p * Complex.exp ((φ x).1 * (φ x).2)) ∧
        ¬IsLocalMaxOn ρ {x ∈ φ.source | (φ x).1 = 0} p ∧
          ¬IsLocalMaxOn ρ {x ∈ φ.source | (φ x).2 = 0} p := by
  have hG : ∀ᶠ y in 𝓝 p, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) (fun y => F y + ε) y := by
    filter_upwards [hhol] with y hy using hy.add mdifferentiableAt_const
  have hfd : fderiv ℂ ((fun y => F y + ε) ∘ (chartAt (ℂ × ℂ) p).symm) =
    fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) p).symm) := funext fun z => fderiv_add_const ε
  have hzero : fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) p).symm) (chartAt (ℂ × ℂ) p p) = 0 := by
    by_contra h
    exact hcrit ((surjective_fderiv_chart_iff hF (mem_chart_source _ p)).1
      ((surjective_fderiv_iff ((contDiffAt_chart hhol).differentiableAt two_ne_zero)).2 h))
  obtain ⟨φ, hφ, hp, h0, hφF⟩ := exists_chart_eq_mul_exp (F := fun y => F y + ε) hG hε (by
    rw [← hfd] at hzero
    rw [hG.self_of_nhds.mfderiv]
    simp only [mfld_simps, chartAt_self_eq, fderivWithin_univ]
    exact hzero) (by rwa [hfd])
  -- shrink the chart to where `F'` is `F` plus the constant
  obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hF'
  have hφ' : φ.restr U ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V :=
    restr_mem_maximalAtlas (contDiffGroupoid ω 𝓘(ℂ, ℂ × ℂ)) hφ hUo
  have hp' : p ∈ (φ.restr U).source := by simpa [hUo.interior_eq] using ⟨hp, hpU⟩
  refine ⟨φ.restr U, hφ', hp', by simpa using h0, fun x hx => ?_,
    not_isLocalMaxOn_axis hρ hx hφ' hp' (by simpa using h0) (L := .fst ℂ ℂ ℂ) Prod.fst_surjective,
    not_isLocalMaxOn_axis hρ hx hφ' hp' (by simpa using h0) (L := .snd ℂ ℂ ℂ) Prod.snd_surjective⟩
  have hx : x ∈ φ.source ∧ x ∈ U := by simpa [hUo.interior_eq] using hx
  rw [hU x hx.2, hU p hpU]
  simpa using hφF x hx.1

/-- Smooth cut-off functions with complex values. -/
theorem exists_cutoff [T2Space V] {p : V} {N : Set V} (hN : N ∈ 𝓝 p) :
    ∃ k : V → ℂ, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ k ∧ k =ᶠ[𝓝 p] 1 ∧ IsCompact (tsupport k) ∧
      tsupport k ⊆ N := by
  obtain ⟨κ, -, hκ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ × ℂ)) p).mem_iff.1 hN
  have hsub : tsupport (fun x => (κ x : ℂ)) ⊆ tsupport κ := closure_mono fun x hx => by
    simpa using hx
  refine ⟨fun x => (κ x : ℂ), Complex.ofRealCLM.contMDiff.comp κ.contMDiff, ?_,
    κ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hκ⟩
  filter_upwards [κ.eventuallyEq_one] with x hx
  simp [hx]

/-- **Lefschetz functions exist.**  A smooth function that is holomorphic with nondegenerate
Hessian near its critical points and well placed with respect to the boundary becomes a Lefschetz
function after a change away from the boundary. -/
theorem exists_isLefschetzFunction [T2Space V] {ρ : V → ℝ} {c : ℝ}
    (hρ : IsSteinFillable.IsSteinDomain ρ c) {F : V → ℂ}
    (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    (hcrit : ∀ x, ρ x ≤ c → Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) ∨
      ρ x < c ∧ (∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F y) ∧
        ∀ v : ℂ × ℂ, v ≠ 0 → ∃ w : ℂ × ℂ,
          fderiv ℂ (fderiv ℂ (F ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) v w ≠ 0)
    (hout : ∀ y, ρ y = c → ∃ v : TangentSpace 𝓘(ℝ, ℂ × ℂ) y,
      (show ℂ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F y v) = F y ∧
        0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ y v))
    (hmax : ∀ x, ρ x ≤ c → Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) →
      ¬IsLocalMaxOn ρ (F ⁻¹' {F x}) x) :
    ∃ (F' : V → ℂ) (C : Finset V), IsLefschetzFunction ρ c F' C ∧
      ∀ y, ρ y = c → F' =ᶠ[𝓝 y] F := by
  obtain ⟨hρs, hK, hpsh, -⟩ := hρ
  -- the critical points are isolated, so there are finitely many
  let Z : Set V := {x | ρ x ≤ c ∧ ¬Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x)}
  have hZ := fun p (hp : p ∈ Z) => (hcrit p hp.1).resolve_left hp.2
  have hiso : ∀ x, ρ x ≤ c →
      ∀ᶠ y in 𝓝[≠] x, Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F y) := fun x hx =>
    (hcrit x hx).elim
      (fun h => nhdsWithin_le_nhds ((isOpen_setOf_surjective_mfderiv hF).mem_nhds h))
      fun h => eventually_surjective_mfderiv hF h.2.1 h.2.2
  have hfin : Z.Finite := by
    by_contra h
    obtain ⟨x, hx, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact h hK fun _ h => h.1
    exact accPt_iff_frequently_nhdsNE.1 hacc ((hiso x hx).mono fun y hy hyZ => hyZ.2 hy)
  -- cut-off functions about them
  obtain ⟨U, hU, hUd⟩ := hfin.t2_separation
  have hcut : ∀ p, ∃ k : V → ℂ, p ∈ Z → ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ k ∧ k =ᶠ[𝓝 p] 1 ∧
      IsCompact (tsupport k) ∧ ∀ y ∈ tsupport k, y ∈ U p ∧ ρ y < c ∧
        (∀ᶠ z in 𝓝 y, MDifferentiableAt 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ, ℂ) F z) ∧
          (y ≠ p → Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F y)) := by
    intro p
    by_cases hp : p ∈ Z
    · obtain ⟨hpc, hph, -⟩ := hZ p hp
      have h1 : ∀ᶠ y in 𝓝 p, y ∈ U p := (hU p).2.mem_nhds (hU p).1
      have h2 : ∀ᶠ y in 𝓝 p, ρ y < c := hρs.continuous.continuousAt.eventually_lt_const hpc
      obtain ⟨k, hk, hk1, hkc, hkN⟩ := exists_cutoff ((h1.and (h2.and
        (hph.eventually_nhds.and (eventually_nhdsWithin_iff.1 (hiso p hp.1))))))
      exact ⟨k, fun _ => ⟨hk, hk1, hkc, fun y hy => hkN hy⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose k hk using hcut
  -- small multiples of them keep the regular points regular
  have hsmall : ∀ᶠ e in 𝓝 (0 : ℂ), ∀ p ∈ Z, ∀ x ∈ tsupport (k p) \ interior {y | k p y = 1},
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) (fun y => F y + e * k p y) x) ∧
        ¬IsLocalMaxOn ρ ((fun y => F y + e * k p y) ⁻¹' {F x + e * k p x}) x := by
    refine (eventually_all_finite hfin).2 fun p hp => ?_
    obtain ⟨hks, hk1, hkc, hkN⟩ := hk p hp
    refine (hkc.diff isOpen_interior).eventually_forall_of_forall_eventually fun x hx => ?_
    obtain ⟨-, hxc, hxh, hxs⟩ := hkN x hx.1
    exact eventually_regular_add_mul hρs hF hks (hpsh x hxc.le) hxh
      (hxs fun h => hx.2 (by rw [h]; exact mem_interior_iff_mem_nhds.2 hk1))
  obtain ⟨e, he, hinj⟩ := exists_small_injOn_arg hfin.toFinset F hsmall
  -- the new function and its germs
  let F' : V → ℂ := fun x => F x + ∑ p ∈ hfin.toFinset, e p * k p x
  have hnear : ∀ p ∈ Z, ∀ x ∈ tsupport (k p), F' =ᶠ[𝓝 x] fun y => F y + e p * k p y := by
    intro p hp x hx
    filter_upwards [(hU p).2.mem_nhds ((hk p hp).2.2.2 x hx).1] with y hy
    refine congrArg (F y + ·) (Finset.sum_eq_single_of_mem p (hfin.mem_toFinset.2 hp)
      fun q hq hqp => ?_)
    have hqy : y ∉ tsupport (k q) := fun h => disjoint_left.1
      (hUd (hfin.mem_toFinset.1 hq) hp hqp) ((hk q (hfin.mem_toFinset.1 hq)).2.2.2 y h).1 hy
    rw [image_eq_zero_of_notMem_tsupport hqy, mul_zero]
  have hfar : ∀ x, (∀ p ∈ Z, x ∉ tsupport (k p)) → F' =ᶠ[𝓝 x] F := by
    intro x hx
    filter_upwards [(eventually_all_finite hfin).2 fun p hp =>
      notMem_tsupport_iff_eventuallyEq.1 (hx p hp)] with y hy
    refine (congrArg (F y + ·) (Finset.sum_eq_zero fun p hp => ?_)).trans (add_zero _)
    rw [hy p (hfin.mem_toFinset.1 hp), Pi.zero_apply, mul_zero]
  have hbd : ∀ y, ρ y = c → F' =ᶠ[𝓝 y] F := fun y hy =>
    hfar y fun p hp h => ((hk p hp).2.2.2 y h).2.1.ne hy
  have hcent : ∀ p ∈ Z, F' =ᶠ[𝓝 p] fun y => F y + e p := fun p hp => by
    have hk1 := (hk p hp).2.1
    have hps : p ∈ tsupport (k p) := subset_tsupport _ (by simp [hk1.self_of_nhds])
    filter_upwards [hnear p hp p hps, hk1] with y hy hy1
    simp [hy, hy1]
  have hreg : ∀ x ∉ hfin.toFinset, ρ x ≤ c →
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F' x) ∧
        ¬IsLocalMaxOn ρ (F' ⁻¹' {F' x}) x := by
    intro x hx hxc
    have hxs : Function.Surjective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x) :=
      by_contra fun h => hx (hfin.mem_toFinset.2 ⟨hxc, h⟩)
    by_cases h : ∃ p ∈ Z, x ∈ tsupport (k p)
    · obtain ⟨p, hp, hxp⟩ := h
      by_cases hi : x ∈ interior {y | k p y = 1}
      · refine regular_congr ((hnear p hp x hxp).trans ?_) (regular_add_const (e p)
          (hF.contMDiffAt.mdifferentiableAt (by simp)) ⟨hxs, hmax x hxc hxs⟩)
        filter_upwards [mem_interior_iff_mem_nhds.1 hi] with y hy
        rw [show k p y = 1 from hy, mul_one]
      · exact regular_congr (hnear p hp x hxp)
          ((he p (hfin.mem_toFinset.2 hp)).1 p hp x ⟨hxp, hi⟩)
    · push Not at h
      exact regular_congr (hfar x h) ⟨hxs, hmax x hxc hxs⟩
  refine ⟨F', hfin.toFinset, ⟨?_, fun x hx hxc => (hreg x hx hxc).1, fun p hp => ?_,
    fun p hp => ?_, ?_, fun p hp => ?_, fun y hy => ?_, fun x hx hxc => (hreg x hx hxc).2⟩, hbd⟩
  · exact hF.add (contMDiff_finsetSum fun p hp =>
      (ContinuousLinearMap.mul ℝ ℂ (e p)).contMDiff.comp (hk p (hfin.mem_toFinset.1 hp)).1)
  · exact (hZ p (hfin.mem_toFinset.1 hp)).1
  · rw [(hcent p (hfin.mem_toFinset.1 hp)).self_of_nhds]
    exact (he p hp).2
  · exact hinj.congr fun p hp => by rw [(hcent p (hfin.mem_toFinset.1 hp)).self_of_nhds]
  · have hpZ := hfin.mem_toFinset.1 hp
    obtain ⟨-, hph, hpn⟩ := hZ p hpZ
    exact exists_lefschetzChart hρs (hpsh p hpZ.1) hF hpZ.2 hph hpn
      (Complex.slitPlane_ne_zero (he p hp).2) (hcent p hpZ)
  · rw [(hbd y hy).mfderiv_eq, (hbd y hy).self_of_nhds]
    exact hout y hy

end FurtherProofs.ContactClass
