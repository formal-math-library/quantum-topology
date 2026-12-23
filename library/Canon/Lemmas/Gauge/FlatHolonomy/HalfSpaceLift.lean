/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.Seeley.LocalExtension
import Canon.Lemmas.Gauge.FlatHolonomy.HorizontalSection
import Canon.Lemmas.Gauge.FlatLift
import Canon.Lemmas.Manifold.OpenSubsetExtension

/-!
# Horizontal lifts over a half-space

A smooth map `σ` from the half-space `0 ≤ ℓ` of a vector space to a principal bundle with a flat
connection becomes horizontal after multiplication by a smooth map `h` to the group.  On the open
half-space this is the lift over a vector space.  Along the lines that cross the boundary `h`
solves an equation whose coefficient extends smoothly over the boundary, and so does `h`.

## Main results

* `SeeleyExtension.exists_contDiff_eqOn_halfSpace`: smooth maps on a half-space extend.
* `PrincipalBundle.exists_horizontal_gauge_halfSpace`: the map `h`.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

noncomputable section

variable {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]

/-- A map to a finite-dimensional space that is smooth on a half-space agrees there with a smooth
map. -/
theorem SeeleyExtension.exists_contDiff_eqOn_halfSpace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (ℓ : N →L[ℝ] ℝ) {e : N} (he : ℓ e = 1) {f : N → E}
    (hf : ContDiffOn ℝ ∞ f {y | 0 ≤ ℓ y}) : ∃ g, ContDiff ℝ ∞ g ∧ EqOn g f {y | 0 ≤ ℓ y} := by
  let L : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm
  have : SecondCountableTopology N :=
    (ContinuousLinearEquiv.ofFinrankEq (Module.finrank_fin_fun ℝ).symm :
      N ≃L[ℝ] (Fin (Module.finrank ℝ N) → ℝ)).toHomeomorph.secondCountableTopology
  obtain ⟨g, hg, hgf⟩ := Manifold.exists_contMDiffOn_eqOn_of_local (I := 𝓘(ℝ, N)) (f := L ∘ f)
    isOpen_univ (subset_univ {y | 0 ≤ ℓ y})
    (fun x _ hx => (isClosed_le continuous_const ℓ.continuous).closure_subset hx)
    fun x hx => by
      obtain ⟨g, O, hO, hxO, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_halfSpace_nhds
        ℓ he (U := univ) (f := L ∘ f) (by
          rw [univ_inter]
          exact L.contDiff.comp_contDiffOn hf) univ_mem (x := x)
      exact ⟨O, hO.mem_nhds hxO, g, contMDiffOn_iff_contDiffOn.2 hg, fun y hy => hgf y hy.1 hy.2⟩
  refine ⟨L.symm ∘ g, L.symm.contDiff.comp (contDiffOn_univ.1 (contMDiffOn_iff_contDiffOn.1 hg)),
    fun y hy => ?_⟩
  show L.symm (g y) = f y
  rw [hgf hy]
  exact L.symm_apply_apply _

namespace PrincipalBundle

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth IM I I'} {Θ : ∀ p : P.E, TangentSpace I' p →L[ℝ] GroupLieAlgebra I G}

/-- If a curve `S` becomes horizontal after multiplication by `κ`, then `κ` solves the equation
`κ̇ κ⁻¹ = -Θ(Ṡ)`. -/
theorem IsConnection.hasRightLogDerivAt (hΘ : P.IsConnection I I' hP Θ) {S : ℝ → P.E} {κ : ℝ → G}
    {t : ℝ} (hS : MDifferentiableAt 𝓘(ℝ, ℝ) I' S t) (hκ : MDifferentiableAt 𝓘(ℝ, ℝ) I κ t)
    (h0 : Θ (op (κ t) • S t) (mfderiv 𝓘(ℝ, ℝ) I' (fun s => op (κ s) • S s) t (1 : ℝ)) = 0) :
    LieGroup.HasRightLogDerivAt I κ
      (-@id E (Θ (S t) (mfderiv 𝓘(ℝ, ℝ) I' S t (1 : ℝ)))) t := by
  set A : E := Θ (S t) (mfderiv 𝓘(ℝ, ℝ) I' S t (1 : ℝ))
  set c : E := mfderiv 𝓘(ℝ, ℝ) I κ t (1 : ℝ)
  have hinj : ∀ x y : E, (mfderiv I I (fun z : G => (κ t)⁻¹ * z) (κ t) x : E) =
      mfderiv I I (fun z : G => (κ t)⁻¹ * z) (κ t) y → x = y := by
    have hx : ∀ x : E, (mfderiv I I (fun z : G => κ t * z) 1
        (mfderiv I I (fun z : G => (κ t)⁻¹ * z) (κ t) x : E) : E) = x := fun x => by
      have e := mfderiv_comp_apply_of_eq (g := fun z : G => κ t * z)
        (f := fun z : G => (κ t)⁻¹ * z) (κ t)
        ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
        ((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp))
        (inv_mul_cancel (κ t)) x
      rw [show ((fun z : G => κ t * z) ∘ fun z : G => (κ t)⁻¹ * z) = id from
        funext fun z => mul_inv_cancel_left _ _, mfderiv_id] at e
      exact e.symm
    intro x y h
    rw [← hx x, h, hx y]
  have e1 := (hΘ.apply_mfderiv_smul hS hκ (1 : ℝ)).symm.trans h0
  have e2 := mfderiv_mul_left_inv_mul_right (I := I) (κ t) (-A)
  have e3 : c = mfderiv I I (fun z : G => z * κ t) 1 (-A) := hinj _ _ (by
    refine Eq.trans ?_ e2.symm
    have e4 := map_neg (LieGroup.adjoint I G (κ t)⁻¹) A
    exact (eq_neg_of_add_eq_zero_right e1).trans e4.symm)
  refine hκ.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  exact e3.trans (one_smul ℝ _).symm

variable [FiniteDimensional ℝ E] [T2Space G] [CompactSpace G]
  [LieGroup I (minSmoothness ℝ 3) G]

/-- Over an open half-space a flat connection has horizontal lifts. -/
theorem exists_horizontal_gauge_openHalfSpace (hΘ : P.IsConnection I I' hP Θ)
    (hflat : ∀ p (a b : TangentSpace I' p), LieGroup.curvatureForm I I' Θ p a b = 0)
    (ℓ : N →L[ℝ] ℝ) {e : N} (he : ℓ e = 1) {σ : N → P.E}
    (hσ : ContMDiffOn 𝓘(ℝ, N) I' ∞ σ {u | 0 < ℓ u}) :
    ∃ h : N → G, ContMDiffOn 𝓘(ℝ, N) I ∞ h {u | 0 < ℓ u} ∧ ∀ u, 0 < ℓ u → ∀ w,
      Θ (op (h u) • σ u) (mfderiv 𝓘(ℝ, N) I' (fun u => op (h u) • σ u) u w) = 0 := by
  set j : N → N := fun x => x + (Real.exp (ℓ x) - ℓ x) • e with hj
  set i : N → N := fun u => u + (Real.log (ℓ u) - ℓ u) • e with hi
  have hℓj : ∀ x, ℓ (j x) = Real.exp (ℓ x) := fun x => by simp [hj, he]
  have hℓi : ∀ u, ℓ (i u) = Real.log (ℓ u) := fun x => by simp [hi, he]
  have hji : ∀ u, 0 < ℓ u → j (i u) = u := fun u hu => by
    show i u + (Real.exp (ℓ (i u)) - ℓ (i u)) • e = u
    rw [hℓi, Real.exp_log hu, hi, add_assoc, ← add_smul]
    simp
  have hjs : ContDiff ℝ ∞ j :=
    contDiff_id.add (((Real.contDiff_exp.comp ℓ.contDiff).sub ℓ.contDiff).smul contDiff_const)
  have hO : IsOpen {u | 0 < ℓ u} := isOpen_lt continuous_const ℓ.continuous
  have his : ContDiffOn ℝ ∞ i {u | 0 < ℓ u} := contDiffOn_id.add
    (((ℓ.contDiff.contDiffOn.log fun u hu => ne_of_gt hu).sub ℓ.contDiff.contDiffOn).smul
      contDiffOn_const)
  have hψ : ContMDiff 𝓘(ℝ, N) I' ∞ (σ ∘ j) := hσ.comp_contMDiff hjs.contMDiff fun x => by
    show 0 < ℓ (j x)
    rw [hℓj]
    exact Real.exp_pos _
  obtain ⟨g, hg, -, hgh⟩ := exists_horizontal_gauge (V := ℝ) (hP := hP) (Θ := fun _ => Θ)
    (fun _ => hΘ) (hΘ.contMDiff.comp contMDiff_snd) (fun _ => hflat) hψ
  set F : N → P.E := fun x => op (g (0, x)) • σ (j x) with hF
  have hg0 : ContMDiff 𝓘(ℝ, N) I ∞ fun x => g (0, x) :=
    hg.comp (contDiff_const.prodMk contDiff_id).contMDiff
  have hFs : ContMDiff 𝓘(ℝ, N) I' ∞ F := hP.contMDiff_smul.comp (hψ.prodMk hg0)
  refine ⟨fun u => g (0, i u), hg0.comp_contMDiffOn his.contMDiffOn, fun u hu w => ?_⟩
  have hev : (fun u => op (g (0, i u)) • σ u) =ᶠ[𝓝 u] F ∘ i := by
    filter_upwards [hO.mem_nhds hu] with v hv
    show _ = op (g (0, i v)) • σ (j (i v))
    rw [hji v hv]
  rw [hev.mfderiv_eq, mfderiv_comp u (hFs.mdifferentiableAt (by simp))
    (((his.contDiffAt (hO.mem_nhds hu)).contMDiffAt).mdifferentiableAt (by simp))]
  exact (LieGroup.form_apply_foot_congr Θ hev.eq_of_nhds _).trans (hgh 0 (i u) _)

/-- **Horizontal lifts over a half-space.**  A smooth map `σ` from a closed half-space to the total
space becomes horizontal inside after multiplication by a map to the group that is smooth across
the boundary. -/
theorem exists_horizontal_gauge_halfSpace (hΘ : P.IsConnection I I' hP Θ)
    (hflat : ∀ p (a b : TangentSpace I' p), LieGroup.curvatureForm I I' Θ p a b = 0)
    (ℓ : N →L[ℝ] ℝ) {e : N} (he : ℓ e = 1) {σ : N → P.E}
    (hσ : ContMDiffOn 𝓘(ℝ, N) I' ∞ σ {u | 0 ≤ ℓ u}) :
    ∃ h : N → G, ContMDiffOn 𝓘(ℝ, N) I ∞ h {u | -1 < ℓ u} ∧ ∀ u, 0 < ℓ u → ∀ w,
      Θ (op (h u) • σ u) (mfderiv 𝓘(ℝ, N) I' (fun u => op (h u) • σ u) u w) = 0 := by
  have hO : IsOpen {u | 0 < ℓ u} := isOpen_lt continuous_const ℓ.continuous
  obtain ⟨h, hh, hhor⟩ := exists_horizontal_gauge_openHalfSpace hΘ hflat ℓ he
    (hσ.mono fun u (hu : 0 < ℓ u) => hu.le)
  have huniq : UniqueDiffOn ℝ {u | 0 ≤ ℓ u} := uniqueDiffOn_convex
    ((convex_Ici (0 : ℝ)).linear_preimage ℓ.toLinearMap)
    ⟨e, mem_interior.2 ⟨{u | 0 < ℓ u}, fun u (hu : 0 < ℓ u) => hu.le, hO, by simp [he]⟩⟩
  -- the coefficient of the equation along the lines in direction `e`, extended
  have hα : ContDiffOn ℝ ∞ (fun u => -@id E (Θ (σ u)
      (mfderivWithin 𝓘(ℝ, N) I' σ {u | 0 ≤ ℓ u} u e))) {u | 0 ≤ ℓ u} := by
    have hmk : ContMDiff 𝓘(ℝ, N) 𝓘(ℝ, N).tangent ∞
        (fun u : N => (⟨u, e⟩ : TangentBundle 𝓘(ℝ, N) N)) :=
      Manifold.contMDiff_tangentBundle_mk (I := 𝓘(ℝ, N)) (M := N) (fun _ _ => rfl)
        contMDiff_id contMDiff_const
    refine contMDiffOn_iff_contDiffOn.1 (ContMDiffOn.neg (G := E) ?_)
    exact hΘ.contMDiff.comp_contMDiffOn
      ((hσ.contMDiffOn_tangentMapWithin (m := ∞) le_rfl huniq.uniqueMDiffOn).comp
        hmk.contMDiffOn fun u hu => hu)
  obtain ⟨α, hαs, hαe⟩ :=
    SeeleyExtension.exists_contDiff_eqOn_halfSpace ℓ he hα
  obtain ⟨g, hg, -, -, hgu⟩ := LieGroup.exists_rightLogDeriv_solution (I := I) (G := G)
    (fun h => (LieGroup.boundarylessManifold I G).isInteriorPoint' h)
    (a := fun z : ℝ × N => α (z.2 + z.1 • e))
    (hαs.comp (contDiff_snd.add (contDiff_fst.smul contDiff_const)))
  have hsolve : ∀ u, 0 < ℓ u → h u = g (-1, u + e) * h (u + e) := by
    intro u hu
    have hlt : ∀ t ∈ Ioo (-1 - ℓ u) 1, 0 < ℓ (u + e + t • e) := fun t ht => by
      simp only [map_add, map_smul, he, smul_eq_mul, mul_one]
      linarith [ht.1]
    have := hgu (fun t => h (u + e + t • e)) (-1 - ℓ u) 1 (u + e) ⟨by linarith, one_pos⟩
      (fun t ht => ?_) (-1) ⟨by linarith, by norm_num⟩
    · simpa using this
    · set y := u + e + t • e with hy
      have hyO : {u | 0 < ℓ u} ∈ 𝓝 y := hO.mem_nhds (hlt t ht)
      have hyC : {u | 0 ≤ ℓ u} ∈ 𝓝 y := mem_of_superset hyO fun v (hv : 0 < ℓ v) => hv.le
      have hl : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, N) (fun s : ℝ => u + e + s • e) t :=
        (contDiff_const.add ((contDiff_id (n := ∞)).smul contDiff_const)).contMDiff
          |>.mdifferentiableAt (by simp)
      have hld : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, N) (fun s : ℝ => u + e + s • e) t (1 : ℝ) : N) = e := by
        rw [mfderiv_eq_fderiv]
        exact (congrArg (fun L : ℝ →L[ℝ] N ↦ L 1)
          (((hasDerivAt_id t).smul_const e).const_add (u + e)).hasFDerivAt.fderiv).trans (by simp)
      have hσd : MDifferentiableAt 𝓘(ℝ, N) I' σ y :=
        (hσ.contMDiffAt hyC).mdifferentiableAt (by simp)
      have hhd : MDifferentiableAt 𝓘(ℝ, N) I h y :=
        (hh.contMDiffAt hyO).mdifferentiableAt (by simp)
      have hF : MDifferentiableAt 𝓘(ℝ, N) I' (fun u => op (h u) • σ u) y :=
        (hP.contMDiff_smul.mdifferentiableAt (x := (σ y, h y)) (by simp)).comp y
          (hσd.prodMk hhd)
      have e1 := mfderiv_comp_apply_of_eq (g := fun u => op (h u) • σ u)
        (f := fun s : ℝ => u + e + s • e) t hF hl rfl (1 : ℝ)
      have e2 := mfderiv_comp_apply_of_eq (g := σ)
        (f := fun s : ℝ => u + e + s • e) t hσd hl rfl (1 : ℝ)
      have h1 := hΘ.hasRightLogDerivAt (S := fun s => σ (u + e + s • e))
        (κ := fun s => h (u + e + s • e)) (hσd.comp t hl) (hhd.comp t hl)
        ((congrArg (Θ (op (h y) • σ y)) e1).trans (hhor y (hlt t ht) _))
      have e3 : α y = -@id E (Θ (σ y) (mfderiv 𝓘(ℝ, ℝ) I' (fun s => σ (u + e + s • e)) t
          (1 : ℝ))) := by
        rw [hαe (mem_of_mem_nhds hyC)]
        refine congrArg (fun c : E' => -@id E (Θ (σ y) c)) ?_
        refine Eq.trans ?_ e2.symm
        rw [hld, mfderivWithin_of_mem_nhds hyC]
      show LieGroup.HasRightLogDerivAt I _ (α y) t
      rw [e3]
      exact h1
  refine ⟨fun u => g (-1, u + e) * h (u + e), ?_, fun u hu w => ?_⟩
  · have hadd : ContDiff ℝ ∞ fun u : N => u + e := contDiff_id.add contDiff_const
    exact (hg.comp (contDiff_const.prodMk hadd).contMDiff).contMDiffOn.mul
      (hh.comp hadd.contMDiff.contMDiffOn fun u (hu : -1 < ℓ u) => by
        show 0 < ℓ (u + e)
        rw [map_add, he]
        linarith)
  · have hev : (fun u => op (g (-1, u + e) * h (u + e)) • σ u) =ᶠ[𝓝 u]
        fun u => op (h u) • σ u := by
      filter_upwards [hO.mem_nhds hu] with v hv
      rw [hsolve v hv]
    rw [hev.mfderiv_eq]
    exact (LieGroup.form_apply_foot_congr Θ hev.eq_of_nhds _).trans (hhor u hu w)

end PrincipalBundle
