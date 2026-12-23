/-
A coordinate on the space of maps of the half plane up to symmetries near each class.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Slices
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.Artinian.Module

/-!
# A coordinate on the classes of maps

Each map of a space with slices lies on an arc that crosses the symmetries.  Near it every map is a
member of the arc moved by a small symmetry.  Finitely many values of the map determine the time on
the arc and the symmetry, by the inverse function theorem, and they depend on them smoothly.

## Main definitions

* `KnotContact.HalfMap.moved`: a map moved by a symmetry with three real parameters.
* `KnotContact.sliceSpace`: the parameters of the symmetries and the time.

## Main results

* `KnotContact.HasSlices.exists_coordinate`: the time on the arc as a function of the map.
-/

open Set Filter Topology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

namespace KnotContact

variable {S : Subgroup ℝˣ} {A : Set HalfMap} {u : HalfMap} {γ : ℝ → HalfMap} {t₀ : ℝ}

/-- The map `u` moved by the affine map `z ↦ e ^ a z + b` and with its covectors multiplied by
`e ^ c`. -/
def HalfMap.moved (u : HalfMap) (a b c : ℝ) (z : ℂ) : Phase :=
  ((u.toComplex (Real.exp a * z + b)).1, Real.exp c • (u.toComplex (Real.exp a * z + b)).2)

/-- Points of the half plane. -/
theorem HalfMap.toComplex_coe (u : HalfMap) (z : ℍ) : u.toComplex z = u z :=
  congrArg u (ofComplex_apply z)

/-- The map itself. -/
theorem HalfMap.moved_zero (u : HalfMap) (z : ℍ) : u.moved 0 0 0 z = u z := by
  simp [HalfMap.moved, HalfMap.toComplex_coe]

/-- A symmetry that fixes infinity is affine. -/
theorem coe_smul_of_apply_eq_zero {g : SL(2, ℝ)} (hg : g 1 0 = 0) (z : ℍ) :
    ((g • z : ℍ) : ℂ) = ((g • I : ℍ) : ℂ).im * z + ((g • I : ℍ) : ℂ).re := by
  have key : ∀ z : ℍ, ((g • z : ℍ) : ℂ) = (g 0 0 / g 1 1 : ℝ) * z + (g 0 1 / g 1 1 : ℝ) :=
    fun z => by
    rw [coe_specialLinearGroup_apply]
    simp only [Algebra.algebraMap_self, RingHom.id_apply, hg, Complex.ofReal_zero, zero_mul,
      zero_add, Complex.ofReal_div, add_div, mul_div_right_comm]
  rw [key z, key I]
  simp

/-- Symmetries in coordinates. -/
theorem HalfMap.move_apply_eq {g : SL(2, ℝ)} (hg : g 1 0 = 0) {c : ℝ} (hc : 0 < c) (z : ℍ) :
    HalfMap.move g c u z =
      u.moved (Real.log (g • I : ℍ).im) (g • I : ℍ).re (Real.log c) z := by
  rw [HalfMap.moved, Real.exp_log (g • I : ℍ).im_pos, Real.exp_log hc]
  have h := coe_smul_of_apply_eq_zero hg z
  have h1 : u.toComplex ((g • I : ℍ).im * z + (g • I : ℍ).re) = u (g • z) := by
    rw [← u.toComplex_coe, h]
    rfl
  rw [h1]
  rfl

/-- The derivative of an arc of maps that is moved by symmetries. -/
theorem IsSmoothArcAt.exists_hasStrictFDerivAt (h : IsSmoothArcAt γ t₀) (z : ℍ) :
    ∃ D : ℝ × ℝ × ℝ × ℝ →L[ℝ] Phase, HasStrictFDerivAt
      (fun p : ℝ × ℝ × ℝ × ℝ => (γ p.2.2.2).moved p.1 p.2.1 p.2.2.1 z) D (0, 0, 0, t₀) ∧
        ∀ a b c t, D (a, b, c, t) =
          (γ t₀).symmetryField a b c z + t • arcVelocity γ t₀ z := by
  obtain ⟨U, hU, hsm⟩ := h
  have hz : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have hΨ : HasStrictFDerivAt (fun q : ℝ × ℂ => (γ q.1).toComplex q.2)
      (fderiv ℝ (fun q : ℝ × ℂ => (γ q.1).toComplex q.2) (t₀, z)) (t₀, z) :=
    (hsm.contDiffAt (prod_mem_nhds hU hz)).hasStrictFDerivAt one_ne_zero
  set Ψ' := fderiv ℝ (fun q : ℝ × ℂ => (γ q.1).toComplex q.2) (t₀, z)
  let π₁ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)
  let σ₁ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)
  let π₂ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp σ₁
  let σ₂ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp σ₁
  let π₃ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp σ₂
  let π₄ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp σ₂
  have hm : HasStrictFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ =>
      (p.2.2.2, (Complex.ofRealCLM (Real.exp p.1) * z + Complex.ofRealCLM p.2.1 : ℂ))) _
        (0, 0, 0, t₀) :=
    π₄.hasStrictFDerivAt.prodMk (((Complex.ofRealCLM.hasStrictFDerivAt.comp _
      ((Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt _
        π₁.hasStrictFDerivAt)).mul_const _).add (Complex.ofRealCLM.comp π₂).hasStrictFDerivAt)
  have hΨ0 : HasStrictFDerivAt (fun q : ℝ × ℂ => (γ q.1).toComplex q.2) Ψ'
      (t₀, (Complex.ofRealCLM (Real.exp 0) * z + Complex.ofRealCLM 0 : ℂ)) := by
    simpa using hΨ
  have h1 := hΨ0.comp (0, 0, 0, t₀) hm
  have h2 := h1.fst.prodMk
    (((Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt _ π₃.hasStrictFDerivAt).smul h1.snd)
  refine ⟨_, h2, fun a b c t => ?_⟩
  have e1 : ∀ y : ℂ, Ψ' (0, y) = fderiv ℝ (γ t₀).toComplex z y := fun y =>
    (DFunLike.congr_fun (hΨ.hasFDerivAt.comp (z : ℂ) (hasFDerivAt_prodMk_right t₀ _)).fderiv y).symm
  have e2 : Ψ' (1, 0) = arcVelocity γ t₀ z := by
    have h3 := (hΨ.hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk
      (hasDerivAt_const t₀ (z : ℂ)))).deriv
    rw [← h3, arcVelocity]
    exact congrArg (deriv · t₀) (funext fun s => (γ s).toComplex_coe z)
  have e3 : ∀ (t : ℝ) (y : ℂ), Ψ' (t, y) = fderiv ℝ (γ t₀).toComplex z y + t • arcVelocity γ t₀ z :=
    fun t y => by
    rw [← e1, ← e2, ← map_smul, ← map_add]
    simp
  have e4 : (γ t₀).toComplex z = γ t₀ z := (γ t₀).toComplex_coe z
  have e5 : (π₁ (0, 0, 0, t₀) = 0 ∧ π₃ (0, 0, 0, t₀) = 0) ∧ π₁ (a, b, c, t) = a ∧
      π₂ (a, b, c, t) = b ∧ π₃ (a, b, c, t) = c ∧ π₄ (a, b, c, t) = t :=
    ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩
  refine Prod.ext ?_ ?_
  · simp [HalfMap.symmetryField, e5, e3, e4, mul_comm (z : ℂ)]
  · simp [HalfMap.symmetryField, e5, e3, e4, mul_comm (z : ℂ), add_right_comm]

/-- An arc is smooth at all times near one at which it is smooth. -/
theorem IsSmoothArcAt.eventually (h : IsSmoothArcAt γ t₀) : ∀ᶠ t in 𝓝 t₀, IsSmoothArcAt γ t := by
  obtain ⟨U, hU, hsm⟩ := h
  exact (eventually_mem_nhds_iff.2 hU).mono fun t ht => ⟨U, ht, hsm⟩

/-- Smooth arcs are continuous. -/
theorem IsSmoothArcAt.continuousAt (h : IsSmoothArcAt γ t₀) : ContinuousAt γ t₀ := by
  obtain ⟨U, hU, hsm⟩ := h
  refine ContinuousOn.continuousAt (s := U) ?_ hU
  rw [continuousOn_iff_continuous_domRestrict]
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun q : U × ℍ => (γ q.1).toComplex q.2 :=
    hsm.continuousOn.comp_continuous (f := fun q : U × ℍ => ((q.1 : ℝ), (q.2 : ℂ)))
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_coe.comp continuous_snd))
      fun q => ⟨q.1.2, q.2.im_pos⟩
  simp only [HalfMap.toComplex_coe] at h1
  exact h1

/-- The values of a smooth arc. -/
theorem IsSmoothArcAt.hasStrictDerivAt (h : IsSmoothArcAt γ t₀) (z : ℍ) :
    HasStrictDerivAt (fun t => γ t z) (arcVelocity γ t₀ z) t₀ := by
  obtain ⟨U, hU, hsm⟩ := h
  have hz : {w : ℂ | 0 < w.im} ∈ 𝓝 (z : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos
  have h1 : ContDiffAt ℝ 1 (fun t => (γ t).toComplex z) t₀ :=
    (hsm.contDiffAt (prod_mem_nhds hU hz)).comp t₀ (f := fun t => (t, (z : ℂ)))
      (contDiffAt_id.prodMk contDiffAt_const)
  simp only [HalfMap.toComplex_coe] at h1
  exact h1.hasStrictDerivAt one_ne_zero

/-- Finitely many points separate the functions of a space of finite dimension, and their values
have a linear left inverse. -/
theorem exists_leftInverse_eval {P W X : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup W] [Module ℝ W] (D : P →ₗ[ℝ] X → W)
    (hD : ∀ p, D p = 0 → p = 0) :
    ∃ (s : Finset X) (L : (s → W) →ₗ[ℝ] P), ∀ p, L (fun x => D p x) = p := by
  classical
  let K (s : Finset X) : Submodule ℝ P :=
    LinearMap.ker ((LinearMap.funLeft ℝ W (Subtype.val : s → X)).comp D)
  have hK : ∀ {s : Finset X} {p : P}, p ∈ K s ↔ ∀ x ∈ s, D p x = 0 := fun {s p} =>
    LinearMap.mem_ker.trans ⟨fun h x hx => congrFun h ⟨x, hx⟩, fun h => funext fun x => h x x.2⟩
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := IsArtinian.set_has_minimal (range K) (range_nonempty K)
  have hker : K s = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun p hp => hD p (funext fun x => ?_)
    by_contra hx
    refine hs (K (insert x s)) ⟨_, rfl⟩ (lt_of_le_of_ne
      (fun q hq => hK.2 fun y hy => hK.1 hq y (Finset.mem_insert_of_mem hy)) fun h => hx ?_)
    exact hK.1 (h.symm ▸ hp) x (Finset.mem_insert_self x s)
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  exact ⟨s, L, DFunLike.congr_fun hL⟩

/-- The parameters of the symmetries and the time. -/
def sliceSpace (S : Subgroup ℝˣ) : Submodule ℝ (ℝ × ℝ × ℝ × ℝ) where
  carrier := {p | S = ⊥ → p.2.2.1 = 0}
  add_mem' hp hq h := by simp [hp h, hq h]
  zero_mem' _ := rfl
  smul_mem' r p hp h := by simp [hp h]

/-- **The time on a slice** as a coordinate near its centre. -/
theorem HasSlices.exists_coordinate (hS : S = ⊥ ∨ S = Units.posSubgroup ℝ) (hA : HasSlices S A)
    (hu : u ∈ A) : ∃ (γ : ℝ → HalfMap) (T : HalfMap → ℝ), γ 0 = u ∧ (∀ᶠ t in 𝓝 0, γ t ∈ A) ∧
      IsSmoothArcAt γ 0 ∧ IsCrossing S u (arcVelocity γ 0) ∧ (∀ᶠ t in 𝓝 0, T (γ t) = t) ∧
      (∀ᶠ v in 𝓝 u, ContinuousAt T v) ∧ (∀ᶠ v in 𝓝[A] u, HalfMap.IsMoved S (γ (T v)) v) ∧
      (∀ᶠ x in 𝓝[A] u ×ˢ 𝓝[A] u, HalfMap.IsMoved S x.1 x.2 → T x.1 = T x.2) ∧
      ∀ (v : ℝ → HalfMap) (t₀ : ℝ), v t₀ = u → IsSmoothArcAt v t₀ → (∀ᶠ t in 𝓝 t₀, v t ∈ A) →
        ∃ r a b c : ℝ, (S = ⊥ → c = 0) ∧ HasStrictDerivAt (fun t => T (v t)) r t₀ ∧
          arcVelocity v t₀ = r • arcVelocity γ 0 + u.symmetryField a b c := by
  obtain ⟨γ, rfl, hγA, hγ, hcross, hnear⟩ := hA.exists_arc u hu
  have hγ' : Tendsto γ (𝓝 0) (𝓝[A] (γ 0)) := tendsto_nhdsWithin_iff.2 ⟨hγ.continuousAt, hγA⟩
  choose Dz hDz hDz' using hγ.exists_hasStrictFDerivAt
  let P := sliceSpace S
  let D : P →ₗ[ℝ] ℍ → Phase := LinearMap.pi fun z => (Dz z).toLinearMap.comp P.subtype
  obtain ⟨s, L, hL⟩ := exists_leftInverse_eval D fun p hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hcross p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2
      (funext fun z => (hDz' z _ _ _ _).symm.trans (congrFun hp z))
    exact Subtype.ext (Prod.ext h1 (Prod.ext h2 (Prod.ext h3 h4)))
  let L' := L.toContinuousLinearMap
  let F (v : HalfMap) : P := L' fun x => v x
  let G (p : P) : P := L' fun x => (γ p.1.2.2.2).moved p.1.1 p.1.2.1 p.1.2.2.1 x
  have hG : HasStrictFDerivAt G ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) 0 := by
    have h1 : HasStrictFDerivAt (fun (p : P) (x : s) =>
        (γ p.1.2.2.2).moved p.1.1 p.1.2.1 p.1.2.2.1 x)
          (ContinuousLinearMap.pi fun x : s => (Dz x).comp P.subtypeL) 0 :=
      hasStrictFDerivAt_pi.2 fun x => HasStrictFDerivAt.comp (0 : P) (hDz x)
        P.subtypeL.hasStrictFDerivAt
    have h2 : L'.comp (ContinuousLinearMap.pi fun x : s => (Dz x).comp P.subtypeL) =
        ((ContinuousLinearEquiv.refl ℝ P : P ≃L[ℝ] P) : P →L[ℝ] P) :=
      ContinuousLinearMap.ext fun p : P => hL p
    exact h2 ▸ L'.hasStrictFDerivAt.comp (0 : P) h1
  have hG0 : F (γ 0) = G 0 := congrArg L' (funext fun x => ((γ 0).moved_zero x).symm)
  have hF : Continuous F := L'.continuous.comp (continuous_pi fun x => continuous_eval_const _)
  let q (v : HalfMap) : P := hG.localInverse G _ 0 (F v)
  -- small symmetries are recognised
  have key : ∀ᶠ x in 𝓝 (0 : ℝ) ×ˢ 𝓝[A] (γ 0), HalfMap.IsMoved S (γ x.1) x.2 →
      (q x.2).1.2.2.2 = x.1 ∧ ∀ z : ℍ, x.2 z =
        (γ (q x.2).1.2.2.2).moved (q x.2).1.1 (q x.2).1.2.1 (q x.2).1.2.2.1 z := by
    have h1 := hG.eventually_left_inverse
    rw [nhds_subtype_eq_comap, eventually_comap] at h1
    have h2 : Tendsto (fun y : ℂ × ℝ × ℝ => (Real.log y.1.im, y.1.re, Real.log y.2.1, y.2.2))
        (𝓝 (Complex.I, 1, 0)) (𝓝 ((0 : P) : ℝ × ℝ × ℝ × ℝ)) := by
      have h3 : ContinuousAt (fun y : ℂ × ℝ × ℝ => Real.log y.1.im) (Complex.I, 1, 0) :=
        (Complex.continuous_im.comp continuous_fst).continuousAt.log (by simp)
      have h4 : ContinuousAt (fun y : ℂ × ℝ × ℝ => Real.log y.2.1) (Complex.I, 1, 0) :=
        (continuous_fst.comp continuous_snd).continuousAt.log (by simp)
      have h0 : ((0 : P) : ℝ × ℝ × ℝ × ℝ) =
          (Real.log Complex.I.im, Complex.I.re, Real.log 1, 0) := by
        simp only [Complex.I_im, Real.log_one, Complex.I_re]
        rfl
      rw [h0]
      exact h3.prodMk ((Complex.continuous_re.comp continuous_fst).continuousAt.prodMk
        (h4.prodMk (continuous_snd.comp continuous_snd).continuousAt))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually h1)
    have h5 : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) ε := Metric.ball_mem_nhds _ hε
    filter_upwards [(hγ'.prodMap tendsto_id).eventually (hA.eventually_near _ hu ε hε),
      hγA.prod_inl _, (eventually_mem_nhdsWithin (a := γ 0) (s := A)).prod_inr _, h5.prod_inl _]
      with ⟨t, v⟩ h6 h7 h8 h9 ⟨g, c, hc, hgc⟩
    have hg := hA.apply_eq_zero g c hc _ h7 (hgc ▸ h8)
    obtain ⟨h10, h11⟩ := h6 g c hc hgc
    obtain ⟨hc0, hcS⟩ : 0 < (c : ℝ) ∧ (S = ⊥ → Real.log c = 0) := by
      rcases hS with rfl | rfl
      · obtain rfl := Subgroup.mem_bot.1 hc
        simp
      · exact ⟨hc, fun h => by
          have h1 : (⟨2, 2⁻¹, by simp, by simp⟩ : ℝˣ) ∈ Units.posSubgroup ℝ :=
            two_pos (α := ℝ)
          rw [h, Subgroup.mem_bot] at h1
          exact absurd (congrArg Units.val h1) (by simp)⟩
    let p : P := ⟨(Real.log (g • I : ℍ).im, (g • I : ℍ).re, Real.log c, t), hcS⟩
    have hv (z : ℍ) : v z = (γ t).moved p.1.1 p.1.2.1 p.1.2.2.1 z :=
      (DFunLike.congr_fun hgc z).symm.trans (HalfMap.move_apply_eq hg hc0 z)
    have hdist : dist (((g • I : ℍ) : ℂ), (c : ℝ), t) (Complex.I, 1, 0) < ε := by
      rw [Prod.dist_eq, Prod.dist_eq, dist_eq_norm, Real.dist_eq]
      exact max_lt h10 (max_lt h11 h9)
    have hq : q v = p := (congrArg (hG.localInverse G _ 0)
      (congrArg L' (funext fun x : s => hv x))).trans (h3 hdist p rfl)
    rw [hq]
    exact ⟨rfl, hv⟩
  have hT : ∀ᶠ v in 𝓝 (γ 0), ContinuousAt (fun v => (q v).1.2.2.2) v := by
    let e := hG.toOpenPartialHomeomorph G
    filter_upwards [hF.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds
      (hG0 ▸ hG.image_mem_toOpenPartialHomeomorph_target))] with v hv
    have h1 : ContinuousAt q v :=
      (e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hv)).comp hF.continuousAt
    exact (continuous_subtype_val.continuousAt.comp h1).snd.snd.snd
  have hmov : ∀ᶠ v in 𝓝[A] (γ 0), HalfMap.IsMoved S (γ (q v).1.2.2.2) v ∧ ∀ z : ℍ, v z =
      (γ (q v).1.2.2.2).moved (q v).1.1 (q v).1.2.1 (q v).1.2.2.1 z := by
    obtain ⟨pa, hpa, pb, hpb, h⟩ := eventually_prod_iff.1 key
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 hpa
    filter_upwards [hnear ε hε, hpb] with v ⟨t, ht, htv⟩ hv
    obtain ⟨h2, h3⟩ := h (h1 (by simpa using ht)) hv htv
    exact ⟨by simpa only [h2] using htv, h3⟩
  have hTγ : ∀ᶠ t in 𝓝 0, (q (γ t)).1.2.2.2 = t := ((tendsto_id.prodMk hγ').eventually key).mono
    fun t ht => (ht ((HalfMap.isMoved_equivalence S).refl _)).1
  have hTq : Tendsto (fun v => (q v).1.2.2.2) (𝓝[A] (γ 0)) (𝓝 0) := by
    have h1 := hT.self_of_nhds.tendsto
    rw [hTγ.self_of_nhds] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hmm : ∀ᶠ x in 𝓝[A] (γ 0) ×ˢ 𝓝[A] (γ 0), HalfMap.IsMoved S x.1 x.2 →
      (q x.1).1.2.2.2 = (q x.2).1.2.2.2 :=
    (((hTq.prodMap tendsto_id).eventually key).and (hmov.prod_inl _)).mono fun x hx h =>
      (hx.1 ((HalfMap.isMoved_equivalence S).trans hx.2.1 h)).1.symm
  refine ⟨γ, fun v => (q v).1.2.2.2, rfl, hγA, hγ, hcross, hTγ, hT, hmov.mono fun _ h => h.1, hmm,
    fun v t₀ hv hsm hvA => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : P, HasStrictDerivAt (fun t => q (v t)) p t₀ := by
    have h1 : HasStrictDerivAt (fun t => F (v t)) (L' fun x => arcVelocity v t₀ x) t₀ :=
      L'.hasStrictFDerivAt.comp_hasStrictDerivAt t₀
        (hasStrictDerivAt_pi.2 fun x => hsm.hasStrictDerivAt x)
    have h2 := hG.to_localInverse
    rw [← hG0, ← hv] at h2
    exact ⟨_, h2.comp_hasStrictDerivAt t₀ h1⟩
  have hq0 : q (v t₀) = 0 := by
    rw [hv]
    exact (congrArg _ hG0).trans hG.localInverse_apply_image
  have hp' : HasStrictDerivAt (fun t => (q (v t)).1) p.1 t₀ :=
    P.subtypeL.hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hp
  refine ⟨p.1.2.2.2, p.1.1, p.1.2.1, p.1.2.2.1, p.2, hp'.snd.snd.snd, funext fun z => ?_⟩
  have h1 := hDz z
  have h2 : (0, 0, 0, 0) = (q (v t₀)).1 := (congrArg Subtype.val hq0).symm
  rw [h2] at h1
  have h3 := (h1.comp_hasStrictDerivAt t₀ hp').hasDerivAt
  have h4 : Tendsto v (𝓝 t₀) (𝓝[A] (γ 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨hv ▸ hsm.continuousAt, hvA⟩
  have h5 := (h3.congr_of_eventuallyEq ((h4.eventually hmov).mono fun t ht => ht.2 z)).deriv
  rw [arcVelocity, h5]
  exact (hDz' z _ _ _ _).trans (add_comm _ _)

end KnotContact

end
