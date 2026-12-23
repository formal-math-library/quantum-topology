/-
Maps near a disc and smooth arcs of such maps are normalised by small symmetries.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.SplicedSolution
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.DerivativeLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Chart.NearMaps
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.ArcOfCoordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MarkedDisc
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain

/-!
# Normalised maps

A marked disc has as many equations as there are symmetries, and they tell the symmetries apart.  A
map near the disc with its first derivatives is given in the charts along the disc by small vectors.
The parameters of a symmetry and these vectors together are the zero of a map between spaces of the
same dimension, whose derivative is invertible, so a small symmetry makes the equations zero.  Along
a smooth arc of maps the symmetry depends smoothly on the time, by the implicit function theorem.

## Main results

* `KnotContact.Gluing.MarkedDisc.IsSlice.exists_isNormal`: maps near a disc are normalised.
* `KnotContact.Gluing.MarkedDisc.IsSlice.exists_velocity`: arcs stay normalised.
-/

open Set Filter Topology Asymptotics
open scoped ContDiff

noncomputable section

namespace KnotContact.Gluing

open Compactness (Target IsFamily)

variable {𝒯 : Set Target} {L : Set Phase} {N : Phase → Phase} {k n : ℕ} {D : MarkedDisc k n}
  {S : Subgroup ℝˣ}

/-- A zero persists under perturbations that are small together with their Lipschitz constants. -/
theorem exists_tendsto_zero {ι X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {l : Filter ι} {F : ι → X → Y}
    {G : X → Y} {A : X →L[ℝ] Y} (hA : A.IsInvertible) (hG : HasStrictFDerivAt G A 0)
    (h0 : Tendsto (fun i => F i 0) l (𝓝 0))
    (hF : (fun q : ι × X × X => F q.1 q.2.1 - F q.1 q.2.2 - (G q.2.1 - G q.2.2))
      =o[l ×ˢ 𝓝 (0, 0)] fun q => q.2.1 - q.2.2) :
    ∃ x : ι → X, Tendsto x l (𝓝 0) ∧ ∀ᶠ i in l, F i (x i) = 0 := by
  obtain ⟨e, rfl⟩ := hA
  set M : ℝ := ‖(e.symm : Y →L[ℝ] X)‖ + 1
  have hM : 0 < M := by positivity
  have h1 : ∀ᶠ q in l ×ˢ 𝓝 ((0 : X), (0 : X)), ‖F q.1 q.2.1 - F q.1 q.2.2 - e (q.2.1 - q.2.2)‖ ≤
      (2 * M)⁻¹ * ‖q.2.1 - q.2.2‖ := by
    refine ((hF.add (hG.isLittleO.comp_tendsto tendsto_snd)).congr_left fun q => ?_).def
      (by positivity)
    simp
  obtain ⟨p, hp, p', hp', h2⟩ := eventually_prod_iff.1 h1
  obtain ⟨r, hr, h3⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hp'
  have h4 : Tendsto (fun i => 2 * M * ‖F i 0‖) l (𝓝 0) := by simpa using h0.norm.const_mul (2 * M)
  have h5 : ∀ᶠ i in l, ∃ x, ‖x‖ ≤ 2 * M * ‖F i 0‖ ∧ F i x = 0 := by
    filter_upwards [hp, h4.eventually_le_const hr] with i hi hir
    have h5 : ApproximatesLinearOn (F i) (e : X →L[ℝ] Y) (Metric.closedBall 0 r)
        ⟨(2 * M)⁻¹, by positivity⟩ := fun x hx y hy =>
      h2 hi (h3 (x := (x, y)) ((closedBall_prod_same (0 : X) (0 : X) r).subset ⟨hx, hy⟩))
    have h6 : M * (2 * M)⁻¹ ≤ 1 / 2 := by field_simp; rfl
    obtain ⟨x, hx, hx0, -⟩ := FloerAnalysis.GLUB.existsUnique_zero h5
      (le_add_of_nonneg_right zero_le_one) h6 hir
    exact ⟨x, hx, hx0⟩
  choose! x hx using fun i (h : ∃ x, ‖x‖ ≤ 2 * M * ‖F i 0‖ ∧ F i x = 0) => h
  exact ⟨x, squeeze_zero_norm' (h5.mono fun i hi => (hx i hi).1) h4,
    h5.mono fun i hi => (hx i hi).2⟩

/-- If the derivatives converge, the differences from the limit have small Lipschitz constants. -/
theorem isLittleO_sub_sub {U : Set ℂ} (hU : IsOpen U) {w : ℂ → Phase} {u : ℕ → ℂ → Phase}
    (hw : DifferentiableOn ℝ w U) (hu : ∀ m, DifferentiableOn ℝ (u m) U)
    (hlim : TendstoLocallyUniformlyOn (fun m => fderiv ℝ (u m)) (fderiv ℝ w) atTop U) {z : ℂ}
    (hz : z ∈ U) : (fun q : ℕ × ℂ × ℂ => u q.1 q.2.1 - u q.1 q.2.2 - (w q.2.1 - w q.2.2))
      =o[atTop ×ˢ 𝓝 (z, z)] fun q => q.2.1 - q.2.2 := by
  refine isLittleO_iff.2 fun c hc => ?_
  obtain ⟨t, ht, h1⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim c hc z hz
  rw [hU.nhdsWithin_eq hz] at ht
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 (inter_mem ht (hU.mem_nhds hz))
  filter_upwards [prod_mem_prod h1 (Metric.ball_mem_nhds (z, z) hr)] with ⟨m, x, y⟩ ⟨hm, hxy⟩
  rw [← ball_prod_same] at hxy
  have h3 := (convex_ball z r).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
    (f := fun y => u m y - w y) (f' := fun y => fderiv ℝ (u m) y - fderiv ℝ w y) (C := c)
    (fun y hy => ?_) (fun y hy => ?_) hxy.2 hxy.1
  · refine (congrArg norm ?_).trans_le h3
    abel
  · exact (((hu m).differentiableAt (hU.mem_nhds (h2 hy).2)).hasFDerivAt.sub
      (hw.differentiableAt (hU.mem_nhds (h2 hy).2)).hasFDerivAt).hasFDerivWithinAt
  · rw [norm_sub_rev, ← dist_eq_norm]
    exact (hm y (h2 hy).1).le

/-- Maps that converge to a map near `g` are near `g` after symmetries that tend to the identity. -/
theorem eventually_norm_moved_sub_lt {ι : Type*} {l : Filter ι} {W : ι → ℂ → Phase}
    {w g : ℂ → Phase} {q : ι → ℝ × ℝ × ℝ} (hq : Tendsto q l (𝓝 0)) {ε : ℝ} (hε : 0 < ε)
    (hW : ∀ z : ℂ, 0 < z.im → Tendsto (fun p : ι × ℂ => W p.1 p.2) (l ×ˢ 𝓝 z) (𝓝 (w z)))
    (hg : ContinuousOn g {z | 0 < z.im})
    (h : ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖w z - g z‖ < ε) :
    ∀ᶠ i in l, ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖scaleFibre (Real.exp (q i).2.2)
      (W i (Real.exp (q i).1 * z + (q i).2.1)) - g z‖ < ε := by
  have hK : IsCompact (Metric.closedBall (0 : ℂ) ε⁻¹ ∩ {z | ε ≤ z.im}) :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)
  have h1 : ∀ z ∈ Metric.closedBall (0 : ℂ) ε⁻¹ ∩ {z | ε ≤ z.im}, ∀ᶠ p in l ×ˢ 𝓝 z,
      ‖scaleFibre (Real.exp (q p.1).2.2) (W p.1 (Real.exp (q p.1).1 * p.2 + (q p.1).2.1)) -
        g p.2‖ < ε := fun z hz => by
    have hz0 : 0 < z.im := hε.trans_le hz.2
    have h2 := hg.continuousAt ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz0)
    have h3 : ‖w z - g z‖ < ε := h z (mem_closedBall_zero_iff.1 hz.1) hz.2
    have h4 : Tendsto (fun p : ι × ℂ => ((q p.1).2.2, (Real.exp (q p.1).1 * p.2 + (q p.1).2.1 : ℂ)))
        (l ×ˢ 𝓝 z) (𝓝 (0, z)) := by
      have h5 : Continuous fun p : (ℝ × ℝ × ℝ) × ℂ =>
        (p.1.2.2, (Real.exp p.1.1 * p.2 + p.1.2.1 : ℂ)) := by fun_prop
      have h6 := h5.tendsto' (0, z) (0, z) (by simp)
      rw [nhds_prod_eq] at h6
      exact h6.comp (hq.prodMap tendsto_id)
    have h5 := (hW z hz0).comp (tendsto_fst.prodMk h4.snd_nhds)
    have h6 := (Real.continuous_exp.tendsto' 0 1 Real.exp_zero).comp h4.fst_nhds
    have h7 := (h5.fst_nhds.prodMk_nhds (h6.smul h5.snd_nhds)).sub (h2.tendsto.comp tendsto_snd)
    rw [one_smul] at h7
    exact h7.norm.eventually_lt_const h3
  have h2 : ∀ᶠ p in l ×ˢ 𝓝ˢ (Metric.closedBall (0 : ℂ) ε⁻¹ ∩ {z | ε ≤ z.im}),
      ‖scaleFibre (Real.exp (q p.1).2.2) (W p.1 (Real.exp (q p.1).1 * p.2 + (q p.1).2.1)) -
        g p.2‖ < ε := hK.mem_prod_nhdsSet_of_forall h1
  obtain ⟨p, hp, p', hp', h3⟩ := eventually_prod_iff.1 h2
  filter_upwards [hp] with i hi z hz hz'
  exact h3 hi (hp'.self_of_nhdsSet z ⟨mem_closedBall_zero_iff.2 hz, hz'⟩)

/-- Symmetries compose. -/
theorem moved_moved (u : HalfMap) (a₀ b₀ c₀ a b c : ℝ) (z : ℂ) :
    u.moved (a₀ + a) (Real.exp a₀ * b + b₀) (c₀ + c) z =
      scaleFibre (Real.exp c) (u.moved a₀ b₀ c₀ (Real.exp a * z + b)) := by
  have h : (Real.exp (a₀ + a) * z + (Real.exp a₀ * b + b₀ : ℝ) : ℂ) =
      Real.exp a₀ * (Real.exp a * z + b) + b₀ := by
    rw [Real.exp_add]
    push_cast
    ring
  rw [HalfMap.moved, h, Real.exp_add, mul_comm (Real.exp c₀), mul_smul]
  rfl

/-- The charts at `x` are smooth. -/
theorem contDiffAt_nearby_zero (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) {T : Target} (hT : T ∈ 𝒯)
    {x : Phase} (hx : x.2 ≠ 0) : ContDiffAt ℝ ∞ (nearby N T.acs x) 0 :=
  (contDiffAt_nearby hN.contDiffOn (h𝒯.contDiffOn_acs T hT) hx (v := 0) (by simpa using hx)).comp
    (0 : Vec) (f := fun v => (x, v)) (by fun_prop)

/-- Small vectors in the charts at `x`. -/
theorem exists_eventually_nearby (h𝒯 : IsFamily 𝒯) (hN : IsRetraction L N) {T : Target} (hT : T ∈ 𝒯)
    {x : Phase} (hx : x.2 ≠ 0) {r : ℝ} (hr : 0 < r) : ∃ M ≥ (0 : ℝ), ∀ᶠ v in 𝓝 (0 : Vec),
      ContDiffAt ℝ 1 (nearby N T.acs x) v ∧ (fderiv ℝ (nearby N T.acs x) v).IsInvertible ∧
        ‖fderiv ℝ (nearby N T.acs x) v - complexFrame T.acs x‖ < r ∧
          ‖v‖ ≤ M * ‖nearby N T.acs x v - x‖ := by
  have h1 := contDiffAt_nearby_zero h𝒯 hN hT hx
  have h2 := hasFDerivAt_nearby_zero (J := T.acs) hN.contDiffOn hx
  have h3 := h1.continuousAt_fderiv (by simp)
  rw [ContinuousAt, h2.fderiv] at h3
  obtain ⟨e, he⟩ := isInvertible_complexFrame h𝒯 hT hx
  obtain ⟨M, hM0, hM⟩ := (h2.isTheta_sub (he ▸ e.toHomeomorph.isInducing)).2.exists_nonneg
  refine ⟨M, hM0, ?_⟩
  filter_upwards [(h1.of_le (by simp) : ContDiffAt ℝ 1 _ _).eventually (by simp),
    h3.eventually (ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, he⟩),
    h3.eventually (Metric.ball_mem_nhds _ hr), hM.bound] with v h4 h5 h6 h7
  rw [nearby_zero, sub_zero] at h7
  exact ⟨h4, h5, mem_ball_iff_norm.1 h6, h7⟩

/-- The derivative of the difference of a map, scaled by `exp (-c)`, and a map that is moved by the
affine map `z ↦ exp a * z + b`. -/
theorem exists_hasStrictFDerivAt_sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (E : Submodule ℝ (ℝ × ℝ × ℝ)) {Φ : X → Phase} {A : X →L[ℝ] Phase} {v₀ : X} {W : ℝ × ℂ → Phase}
    {W' : ℝ × ℂ →L[ℝ] Phase} {t₀ : ℝ} {z : ℂ} (hA : HasStrictFDerivAt Φ A v₀)
    (hW : HasStrictFDerivAt W W' (t₀, z)) :
    ∃ K : ℝ × E × X →L[ℝ] Phase, HasStrictFDerivAt
      (fun p : ℝ × E × X => scaleFibre (Real.exp (-p.2.1.1.2.2)) (Φ p.2.2) -
        W (p.1, Real.exp p.2.1.1.1 * z + p.2.1.1.2.1)) K (t₀, 0, v₀) ∧
          ∀ t q v, K (t, q, v) = A v - (0, q.1.2.2 • (Φ v₀).2) - W' (t, q.1.1 * z + q.1.2.1) := by
  have h0 : HasStrictFDerivAt (fun p : ℝ × E × X => p) (.id ℝ _) (t₀, 0, v₀) :=
    hasStrictFDerivAt_id _
  have hE := E.subtypeL.hasStrictFDerivAt.comp (t₀, (0 : E), v₀) h0.snd.fst
  have h1 := Complex.ofRealCLM.hasStrictFDerivAt.comp (t₀, (0 : E), v₀)
    ((Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt _ hE.fst)
  have h2 := h0.fst.prodMk ((h1.mul_const z).add
    (Complex.ofRealCLM.hasStrictFDerivAt.comp _ hE.snd.fst))
  have h3 := HasStrictFDerivAt.comp (t₀, (0 : E), v₀) (by simpa using hW) h2
  have h4 := hA.comp (t₀, (0 : E), v₀) h0.snd.snd
  have h5 := h4.fst.prodMk
    (((Real.hasStrictDerivAt_exp _).comp_hasStrictFDerivAt _ hE.snd.snd.neg).smul h4.snd)
  refine ⟨_, h5.sub h3, fun t q v => ?_⟩
  ext1 <;> simp [mul_comm, sub_eq_add_neg]

namespace MarkedDisc

/-- The points at which the equations read values. -/
def readPoints (D : MarkedDisc k n) : Finset ℂ :=
  Finset.univ.biUnion fun j => (D.form j).support

theorem mem_readPoints {z : ℂ} : z ∈ D.readPoints ↔ ∃ j, z ∈ (D.form j).support := by
  simp [readPoints]

/-- If this is zero, the vectors in the charts along the disc give the map `w` moved by a symmetry,
and the equations have the value zero on it. -/
def defect (D : MarkedDisc k n) (N : Phase → Phase) {E : Submodule ℝ (ℝ × ℝ × ℝ)} (w : ℂ → Phase)
    (x : E × (D.readPoints → Vec)) : (D.readPoints → Phase) × (Fin n → ℝ) :=
  (fun z => scaleFibre (Real.exp (-x.1.1.2.2)) (nearby N D.target.acs (D.map z) (x.2 z)) -
    w (Real.exp x.1.1.1 * z + x.1.1.2.1), fun j => ∑ z : D.readPoints, D.form j z (x.2 z))

theorem sum_form (g : ℂ → Vec) (j : Fin n) :
    ((D.form j).sum fun z ℓ => ℓ (g z)) = ∑ z : D.readPoints, D.form j z (g z) := by
  rw [Finsupp.sum_of_support_subset _ (fun z hz => mem_readPoints.2 ⟨j, hz⟩) _ (by simp),
    ← Finset.sum_coe_sort]

/-- Zeros of the defect are normalised maps. -/
theorem isNormal_of_defect {w u : ℂ → Phase} {E : Submodule ℝ (ℝ × ℝ × ℝ)}
    {x : E × (D.readPoints → Vec)} {ρ ε : ℝ} (h : D.defect N w x = 0) (hx : ‖x.2‖ ≤ ρ)
    (hu : ∀ z, u z = scaleFibre (Real.exp x.1.1.2.2) (w (Real.exp x.1.1.1 * z + x.1.1.2.1)))
    (hnear : ∀ z : ℂ, ‖z‖ ≤ ε⁻¹ → ε ≤ z.im → ‖u z - D.map z‖ < ε) : D.IsNormal N ρ ε u := by
  have h0 : ∀ z : D.readPoints, Function.extend Subtype.val x.2 0 (z : ℂ) = x.2 z :=
    Subtype.val_injective.extend_apply x.2 0
  refine ⟨hnear, Function.extend Subtype.val x.2 0, fun j z hz => ?_, fun j => ?_⟩
  · have h1 := h0 ⟨z, mem_readPoints.2 ⟨j, hz⟩⟩
    have h2 := congrFun (congrArg Prod.fst h) ⟨z, mem_readPoints.2 ⟨j, hz⟩⟩
    rw [h1, hu, ← sub_eq_zero.1 h2, Real.exp_neg, scaleFibre_scaleFibre_inv (Real.exp_ne_zero _)]
    exact ⟨(norm_le_pi_norm x.2 _).trans hx, rfl⟩
  · rw [sum_form]
    simp only [h0]
    exact congrFun (congrArg Prod.snd h) j

/-- The derivative of the defect, for maps that depend on the time. -/
theorem exists_hasStrictFDerivAt_defect (E : Submodule ℝ (ℝ × ℝ × ℝ)) {W : ℝ × ℂ → Phase}
    {W' : D.readPoints → ℝ × ℂ →L[ℝ] Phase} {t₀ : ℝ} {v₀ : D.readPoints → Vec}
    {A : D.readPoints → Vec →L[ℝ] Phase}
    (hA : ∀ z : D.readPoints,
      HasStrictFDerivAt (nearby N D.target.acs (D.map z)) (A z) (v₀ z))
    (hW : ∀ z : D.readPoints, HasStrictFDerivAt W (W' z) (t₀, z)) :
    ∃ K : ℝ × E × (D.readPoints → Vec) →L[ℝ] (D.readPoints → Phase) × (Fin n → ℝ),
      HasStrictFDerivAt (fun p : ℝ × E × (D.readPoints → Vec) =>
        D.defect N (fun z => W (p.1, z)) p.2) K (t₀, 0, v₀) ∧ ∀ t q v, K (t, q, v) =
          (fun z => A z (v z) - (0, q.1.2.2 • (nearby N D.target.acs (D.map z) (v₀ z)).2) -
            W' z (t, q.1.1 * z + q.1.2.1), fun j => ∑ z : D.readPoints, D.form j z (v z)) := by
  choose K hK hK' using fun z : D.readPoints => exists_hasStrictFDerivAt_sub E ((hA z).comp v₀
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : D.readPoints => Vec) z).hasStrictFDerivAt)
    (hW z)
  let Λ : (D.readPoints → Vec) →L[ℝ] Fin n → ℝ :=
    .pi fun j => ∑ z : D.readPoints, (D.form j z).comp (.proj z)
  have hΛ : ∀ v, Λ v = fun j => ∑ z : D.readPoints, D.form j z (v z) := fun v => by ext; simp [Λ]
  let π : ℝ × E × (D.readPoints → Vec) →L[ℝ] D.readPoints → Vec :=
    (ContinuousLinearMap.snd ℝ _ _).comp (.snd ℝ _ _)
  refine ⟨(ContinuousLinearMap.pi K).prod (Λ.comp π),
    (hasStrictFDerivAt_pi.2 hK).prodMk ?_, fun t q v => ?_⟩
  · exact (Λ.comp π).hasStrictFDerivAt.congr_of_eventuallyEq (.of_forall fun p => hΛ _)
  · exact Prod.ext (funext fun z => hK' z t q v) (hΛ v)

/-- The derivative of the defect in the parameters of the symmetries and the vectors is invertible,
also for data near those of the disc. -/
theorem IsSlice.eventually_isInvertible (h : D.IsSlice N S) (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) (hT : D.target ∈ 𝒯) (hD0 : ∀ z ∈ D.readPoints, (D.map z).2 ≠ 0)
    {E : Submodule ℝ (ℝ × ℝ × ℝ)} (hE : Module.finrank ℝ E = n)
    (hES : ∀ q ∈ E, S = ⊥ → q.2.2 = 0) :
    ∀ᶠ d : (D.readPoints → Vec →L[ℝ] Phase) × (D.readPoints → Phase) ×
        (D.readPoints → ℂ →L[ℝ] Phase) in
      𝓝 (fun z => complexFrame D.target.acs (D.map z), fun z => D.map z, fun z => fderiv ℝ D.map z),
      ∀ K : E × (D.readPoints → Vec) →L[ℝ] (D.readPoints → Phase) × (Fin n → ℝ),
        (∀ q v, K (q, v) =
          (fun z => d.1 z (v z) - (0, q.1.2.2 • (d.2.1 z).2) - d.2.2 z (q.1.1 * z + q.1.2.1),
            fun j => ∑ z : D.readPoints, D.form j z (v z))) → K.IsInvertible := by
  let a : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ _ _).comp E.subtypeL
  let b : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp E.subtypeL)
  let c : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp E.subtypeL)
  let T (d : (D.readPoints → Vec →L[ℝ] Phase) × (D.readPoints → Phase) ×
      (D.readPoints → ℂ →L[ℝ] Phase)) :
      E × (D.readPoints → Vec) →L[ℝ] (D.readPoints → Phase) × (Fin n → ℝ) :=
    (ContinuousLinearMap.pi fun z => (d.1 z).comp ((ContinuousLinearMap.proj z).comp (.snd ℝ _ _)) -
      (c.smulRight ((0, (d.2.1 z).2) : Phase) +
        (d.2.2 z).comp (a.smulRight (z : ℂ) + b.smulRight (1 : ℂ))).comp (.fst ℝ _ _)).prod
      ((ContinuousLinearMap.pi fun j => ∑ z : D.readPoints, (D.form j z).comp (.proj z)).comp
        (.snd ℝ _ _))
  have hTa : ∀ d q v, T d (q, v) = (fun z => d.1 z (v z) - (0, q.1.2.2 • (d.2.1 z).2) -
      d.2.2 z (q.1.1 * z + q.1.2.1), fun j => ∑ z : D.readPoints, D.form j z (v z)) := by
    intro d q v
    ext1
    · ext1 z
      simp [T, a, b, c, sub_sub]
    · ext j
      simp [T]
  set d₀ : (D.readPoints → Vec →L[ℝ] Phase) × (D.readPoints → Phase) ×
      (D.readPoints → ℂ →L[ℝ] Phase) :=
    (fun z => complexFrame D.target.acs (D.map z), fun z => D.map z, fun z => fderiv ℝ D.map z)
  have h1 : Tendsto T (𝓝 d₀) (𝓝 (T d₀)) :=
    FloerAnalysis.tendsto_of_forall_tendsto_apply fun ⟨q, v⟩ => by
      simp only [hTa]
      exact Continuous.tendsto (by fun_prop) d₀
  have h2 : ∀ x, T d₀ x = 0 → x = 0 := by
    rintro ⟨q, v⟩ hx
    rw [hTa, Prod.mk_eq_zero] at hx
    have h3 : ∀ z : D.readPoints, complexFrame D.target.acs (D.map z) (v z) =
        symmetryVelocity D.map q.1.1 q.1.2.1 q.1.2.2 z := fun z => by
      have h4 := congrFun hx.1 z
      rw [Pi.zero_apply, sub_sub, sub_eq_zero] at h4
      rw [symmetryVelocity, add_comm]
      exact h4
    have h4 : ∀ z : D.readPoints, (complexFrame D.target.acs (D.map z)).IsInvertible := fun z =>
      isInvertible_complexFrame h𝒯 hT (hD0 z z.2)
    obtain ⟨ha, hb, hc⟩ := h.2 _ _ _ (hES q q.2) (funext fun j => by
      rw [value, sum_form]
      refine Eq.trans (Finset.sum_congr rfl fun z _ => ?_) (congrFun hx.2 j)
      rw [← h3, Pi.zero_apply, (hasFDerivAt_nearby_zero hN.contDiffOn (hD0 z z.2)).fderiv,
        (h4 z).inverse_apply_self])
    have hq : q = 0 := Subtype.ext (Prod.ext ha (Prod.ext hb hc))
    refine Prod.ext hq (funext fun z => (h4 z).injective ((h3 z).trans ?_))
    simp [symmetryVelocity, ha, hb, hc]
  have h3 : (T d₀).IsInvertible := by
    refine ⟨(LinearEquiv.ofInjectiveOfFinrankEq (T d₀).toLinearMap
      ((injective_iff_map_eq_zero _).2 h2) ?_).toContinuousLinearEquiv, rfl⟩
    simp [hE, add_comm, Module.finrank_pi_fintype]
  filter_upwards [h1.eventually (ContinuousLinearEquiv.isOpen.mem_nhds h3)] with d hd K hK
  rwa [show K = T d from ContinuousLinearMap.ext fun x => (hK x.1 x.2).trans (hTa d x.1 x.2).symm]

/-- **Maps near a disc are normalised** by small symmetries. -/
theorem IsSlice.exists_isNormal (h : D.IsSlice N S) (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) (hT : D.target ∈ 𝒯) (hD : ContDiffOn ℝ 1 D.map {z | 0 < z.im})
    (hD0 : ∀ z : ℂ, 0 < z.im → (D.map z).2 ≠ 0) (hf : ∀ j, ∀ z ∈ (D.form j).support, 0 < z.im)
    {u : ℕ → HalfMap} (hu : ∀ m, ContDiffOn ℝ 1 (u m).toComplex {z | 0 < z.im})
    (hlim : TendstoLocallyUniformlyOn (fun m => (u m).toComplex) D.map atTop {z | 0 < z.im})
    (hlim' : TendstoLocallyUniformlyOn (fun m => fderiv ℝ (u m).toComplex) (fderiv ℝ D.map) atTop
      {z | 0 < z.im}) :
    ∃ a b c : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) ∧
      (S = ⊥ → ∀ m, c m = 0) ∧ ∀ ρ > 0, ∀ ε > 0, ∀ᶠ m in atTop,
        D.IsNormal N ρ ε ((u m).moved (a m) (b m) (c m)) := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨E, hE, hES, -⟩ := exists_motions (m := 0) h.1
  have hs : ∀ z ∈ D.readPoints, 0 < z.im := fun z hz =>
    (mem_readPoints.1 hz).elim fun j hj => hf j z hj
  obtain ⟨K, hK, hK'⟩ := exists_hasStrictFDerivAt_defect E (D := D) (N := N) (v₀ := 0)
    (fun z : D.readPoints => (contDiffAt_nearby_zero h𝒯 hN hT (hD0 z (hs z z.2))).hasStrictFDerivAt'
      (hasFDerivAt_nearby_zero hN.contDiffOn (hD0 z (hs z z.2))) (by simp))
    (fun z : D.readPoints => ((hD.contDiffAt (hU.mem_nhds (hs z z.2))).hasStrictFDerivAt
      one_ne_zero).comp ((0 : ℝ), (z : ℂ)) hasStrictFDerivAt_snd)
  have hG : HasStrictFDerivAt (D.defect N (E := E) D.map) (K ∘L .inr ℝ ℝ _) 0 :=
    HasStrictFDerivAt.comp (0 : E × (D.readPoints → Vec)) hK
      ((hasStrictFDerivAt_const 0 _).prodMk (hasStrictFDerivAt_id _))
  have hKi : (K ∘L .inr ℝ ℝ _).IsInvertible :=
    (h.eventually_isInvertible h𝒯 hN hT (fun z hz => hD0 z (hs z hz)) hE
      fun q hq => (hES q).1 hq).self_of_nhds _ fun q v => by
        refine (hK' 0 q v).trans ?_
        simp [nearby_zero]
  have h0 : Tendsto (fun m => D.defect N (E := E) (u m).toComplex 0) atTop (𝓝 0) := by
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun z => ?_) (tendsto_pi_nhds.2 fun j => ?_)
    · simpa [nearby_zero, scaleFibre] using
        (tendsto_const_nhds (x := D.map z)).sub (hlim.tendsto_at (hs z z.2))
    · simp
  have hq : ContDiff ℝ 1 fun x : E × (D.readPoints → Vec) => x.1.1 :=
    E.subtypeL.contDiff.comp contDiff_fst
  obtain ⟨x, hx, hx0⟩ := exists_tendsto_zero hKi hG h0 (by
    refine IsLittleO.prod_left (isLittleO_pi.2 fun z => ?_) ?_
    · let τ (x : E × (D.readPoints → Vec)) : ℂ := Real.exp x.1.1.1 * z + x.1.1.2.1
      have h1 : ContDiff ℝ 1 τ :=
        ((Complex.ofRealCLM.contDiff.comp hq.fst.exp).mul contDiff_const).add
          (Complex.ofRealCLM.contDiff.comp hq.snd.fst)
      have h2 := (h1.continuous.prodMap h1.continuous).tendsto' (0, 0) (z, z) (by simp [τ])
      have h3 := (isLittleO_sub_sub hU (hD.differentiableOn one_ne_zero)
        (fun m => (hu m).differentiableOn one_ne_zero) hlim' (hs z z.2)).comp_tendsto
          (tendsto_id.prodMap h2)
      have h4 := h3.trans_isBigO
        ((h1.contDiffAt.hasStrictFDerivAt one_ne_zero).isBigO_sub.comp_tendsto tendsto_snd)
      refine h4.neg_left.congr_left fun q => ?_
      simp only [Function.comp_apply, Prod.map, id, defect, τ, Prod.fst_sub, Pi.sub_apply]
      abel
    · exact (isLittleO_zero _ _).congr_left fun q => by simp [defect])
  have hx' : Tendsto (fun m => (x m).1.1) atTop (𝓝 0) := (hq.continuous.tendsto' 0 0 rfl).comp hx
  refine ⟨fun m => (x m).1.1.1, fun m => (x m).1.1.2.1, fun m => (x m).1.1.2.2, hx'.fst_nhds,
    hx'.snd_nhds.fst_nhds, hx'.snd_nhds.snd_nhds, fun hS m => (hES _).1 (x m).1.2 hS,
    fun ρ hρ ε hε => ?_⟩
  have h1 : ∀ᶠ m in atTop, ‖(x m).2‖ ≤ ρ := by
    have h2 := hx.snd_nhds.norm
    rw [Prod.snd_zero, norm_zero] at h2
    exact h2.eventually_le_const hρ
  have h2 := eventually_norm_moved_sub_lt hx' hε (W := fun m => (u m).toComplex) (w := D.map)
    (g := D.map) (fun z hz => ?_) hD.continuousOn (by simp [hε])
  · filter_upwards [hx0, h1, h2] with m h3 h4 h5
    exact isNormal_of_defect h3 h4 (fun z => rfl) h5
  · refine TendstoLocallyUniformlyOn.tendsto_comp (s := {z : ℂ | 0 < z.im})
      (F := fun p : ℕ × ℂ => (u p.1).toComplex) (fun U hU z hz => ?_) (hD.continuousOn z hz) hz ?_
    · obtain ⟨t, ht, h3⟩ := hlim U hU z hz
      exact ⟨t, ht, h3.prod_inl _⟩
    · rw [hU.nhdsWithin_eq hz]
      exact tendsto_snd

/-- **Arcs stay normalised** after small symmetries, and their velocity is then a zero of the
equations. -/
theorem IsSlice.exists_velocity (h : D.IsSlice N S) (h𝒯 : IsFamily 𝒯)
    (hN : IsRetraction L N) (hT : D.target ∈ 𝒯) (hD : ContDiffOn ℝ 1 D.map {z | 0 < z.im})
    (hD0 : ∀ z : ℂ, 0 < z.im → (D.map z).2 ≠ 0) (hf : ∀ j, ∀ z ∈ (D.form j).support, 0 < z.im) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρ₀, ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ (γ : ℝ → HalfMap)
      (t₀ a₀ b₀ c₀ : ℝ), IsSmoothArcAt γ t₀ → D.IsNormal N ρ ε ((γ t₀).moved a₀ b₀ c₀) →
        (∀ j, ∀ z ∈ (D.form j).support,
          ‖fderiv ℝ ((γ t₀).moved a₀ b₀ c₀) z - fderiv ℝ D.map z‖ ≤ ε₀) →
            ∃ (a b c : ℝ → ℝ) (a' b' c' : ℝ), a t₀ = 0 ∧ b t₀ = 0 ∧ c t₀ = 0 ∧
              HasStrictDerivAt a a' t₀ ∧ HasStrictDerivAt b b' t₀ ∧ HasStrictDerivAt c c' t₀ ∧
              (S = ⊥ → ∀ t, c t = 0) ∧
              (∀ᶠ t in 𝓝 t₀, D.IsNormal N ρ ε
                ((γ t).moved (a₀ + a t) (Real.exp a₀ * b t + b₀) (c₀ + c t))) ∧
              D.IsTangent N ρ ((γ t₀).moved a₀ b₀ c₀)
                (movedVelocity γ t₀ a₀ b₀ c₀ a' b' c') := by
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  obtain ⟨E, hE, hES, -⟩ := exists_motions (m := 0) h.1
  have hs : ∀ z ∈ D.readPoints, 0 < z.im := fun z hz =>
    (mem_readPoints.1 hz).elim fun j hj => hf j z hj
  obtain ⟨r, hr, hinv⟩ := Metric.eventually_nhds_iff.1 (h.eventually_isInvertible h𝒯 hN hT
    (fun z hz => hD0 z (hs z hz)) hE fun q hq => (hES q).1 hq)
  choose M hM0 hM using fun z : D.readPoints =>
    exists_eventually_nearby h𝒯 hN hT (hD0 z (hs z z.2)) hr
  obtain ⟨ρ₀, hρ₀, hgood⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_all.2 hM)
  refine ⟨ρ₀, hρ₀, fun ρ hρ => ?_⟩
  obtain ⟨ε₀, hε₀, hε₀r, hε₀s⟩ : ∃ ε₀ > 0, ε₀ < r ∧ ∀ z : D.readPoints,
      M z * ε₀ < ρ ∧ ‖(z : ℂ)‖ ≤ ε₀⁻¹ ∧ ε₀ ≤ (z : ℂ).im := by
    have h1 : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ z : D.readPoints,
        M z * e < ρ ∧ ‖(z : ℂ)‖ ≤ e⁻¹ ∧ e ≤ (z : ℂ).im := by
      refine eventually_all.2 fun z => .and ?_ ((tendsto_inv_nhdsGT_zero.eventually_ge_atTop _).and
        (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hs z z.2))))
      exact mem_nhdsWithin_of_mem_nhds ((Continuous.tendsto' (by fun_prop) 0 0
        (mul_zero (M z))).eventually_lt_const hρ.1)
    have h2 : ∀ᶠ e : ℝ in 𝓝[>] 0, e < r := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)
    obtain ⟨e, h3, h4, h5⟩ := (eventually_mem_nhdsWithin.and (h2.and h1)).exists
    exact ⟨e, h3, h4, h5⟩
  refine ⟨ε₀, hε₀, fun ε hε γ t₀ a₀ b₀ c₀ hγ hn hd => ?_⟩
  obtain ⟨hnear, v, hv, hv0⟩ := hn
  have hv' : ∀ z : D.readPoints, ‖v z‖ ≤ ρ ∧
      nearby N D.target.acs (D.map z) (v z) = (γ t₀).moved a₀ b₀ c₀ z :=
    fun z => (mem_readPoints.1 z.2).elim fun j hj => hv j z hj
  have hgood' (z : D.readPoints) := hgood (mem_closedBall_zero_iff.2 ((hv' z).1.trans hρ.2)) z
  have hnear' : ∀ z : D.readPoints, ‖(γ t₀).moved a₀ b₀ c₀ z - D.map z‖ < ε := fun z =>
    hnear z ((hε₀s z).2.1.trans (inv_anti₀ hε.1 hε.2)) (hε.2.trans (hε₀s z).2.2)
  have hlt : ∀ z : D.readPoints, ‖v z‖ < ρ := fun z => by
    refine ((hgood' z).2.2.2.trans ?_).trans_lt (hε₀s z).1
    rw [(hv' z).2]
    exact mul_le_mul_of_nonneg_left ((hnear' z).le.trans hε.2) (hM0 z)
  -- the maps of the arc depend smoothly on the time and on the point
  have hW : ∀ z : ℂ, 0 < z.im →
      ContDiffAt ℝ 1 (fun p : ℝ × ℂ => (γ p.1).moved a₀ b₀ c₀ p.2) (t₀, z) := fun z hz => by
    obtain ⟨V, hV, hsm⟩ := hγ
    have h1 : 0 < (Real.exp a₀ * z + b₀ : ℂ).im := by
      rw [Complex.add_im, Complex.im_ofReal_mul, Complex.ofReal_im, add_zero]
      exact mul_pos (Real.exp_pos a₀) hz
    have h2 := (hsm.contDiffAt (prod_mem_nhds hV (hU.mem_nhds h1))).comp (t₀, z)
      (f := fun p : ℝ × ℂ => (p.1, Real.exp a₀ * p.2 + b₀)) (by fun_prop)
    exact h2.fst.prodMk (h2.snd.const_smul _)
  have hW' (z : D.readPoints) := (hW z (hs z z.2)).hasStrictFDerivAt one_ne_zero
  have hWz (z : D.readPoints) (y : ℂ) : fderiv ℝ (fun p : ℝ × ℂ => (γ p.1).moved a₀ b₀ c₀ p.2)
      (t₀, z) (0, y) = fderiv ℝ ((γ t₀).moved a₀ b₀ c₀) z y :=
    (DFunLike.congr_fun ((hW' z).hasFDerivAt.comp (z : ℂ) (hasFDerivAt_prodMk_right t₀ _)).fderiv
      y).symm
  have hWt (z : D.readPoints) : fderiv ℝ (fun p : ℝ × ℂ => (γ p.1).moved a₀ b₀ c₀ p.2) (t₀, z)
      (1, 0) = deriv (fun t => (γ t).moved a₀ b₀ c₀ z) t₀ :=
    ((hW' z).hasFDerivAt.comp_hasDerivAt t₀ ((hasDerivAt_id t₀).prodMk
      (hasDerivAt_const t₀ (z : ℂ)))).deriv.symm
  obtain ⟨K, hK, hK'⟩ := exists_hasStrictFDerivAt_defect E (v₀ := fun z => v z)
    (fun z : D.readPoints => (hgood' z).1.hasStrictFDerivAt one_ne_zero) hW'
  have hKi : (K ∘L .inr ℝ ℝ _).IsInvertible := by
    refine hinv (y := (fun z => fderiv ℝ (nearby N D.target.acs (D.map z)) (v z),
      fun z => (γ t₀).moved a₀ b₀ c₀ z, fun z => fderiv ℝ ((γ t₀).moved a₀ b₀ c₀) z)) ?_ _
        fun q v => ?_
    · refine max_lt ((dist_pi_lt_iff hr).2 fun z => ?_) (max_lt ((dist_pi_lt_iff hr).2 fun z => ?_)
        ((dist_pi_lt_iff hr).2 fun z => ?_))
      · rw [dist_eq_norm]
        exact (hgood' z).2.2.1
      · rw [dist_eq_norm]
        exact (hnear' z).trans (hε.2.trans_lt hε₀r)
      · rw [dist_eq_norm]
        exact (mem_readPoints.1 z.2).elim fun j hj => (hd j z hj).trans_lt hε₀r
    · refine (hK' 0 q v).trans ?_
      simp only [hWz, hv']
  -- the symmetries and the vectors as functions of the time
  set ψ := hK.implicitFunctionOfProdDomain hKi
  have hψ0 : ψ t₀ = ((0 : E), fun z : D.readPoints => v z) :=
    (hK.eventually_apply_eq_iff_implicitFunctionOfProdDomain hKi).self_of_nhds.1 rfl
  obtain ⟨ξ, hξ, hKξ⟩ : ∃ ξ, HasStrictDerivAt ψ ξ t₀ ∧ K (1, ξ) = 0 := by
    refine ⟨_, (hK.hasStrictFDerivAt_implicitFunctionOfProdDomain hKi).hasStrictDerivAt, ?_⟩
    rw [← K.comp_inl_add_comp_inr, neg_apply, map_neg]
    exact add_neg_eq_zero.2 (hKi.self_apply_inverse ((K ∘L .inl ℝ ℝ _) 1)).symm
  let i : E × (D.readPoints → Vec) →L[ℝ] ℝ × ℝ × ℝ := E.subtypeL ∘L .fst ℝ _ _
  have hq (ℓ : ℝ × ℝ × ℝ →L[ℝ] ℝ) : HasStrictDerivAt (fun t => ℓ (ψ t).1.1) (ℓ ξ.1.1) t₀ :=
    (ℓ ∘L i).hasStrictFDerivAt.comp_hasStrictDerivAt t₀ hξ
  have hq0 : (ψ t₀).1.1 = 0 := by simp [hψ0]
  refine ⟨fun t => (ψ t).1.1.1, fun t => (ψ t).1.1.2.1, fun t => (ψ t).1.1.2.2, ξ.1.1.1, ξ.1.1.2.1,
    ξ.1.1.2.2, by simp [hq0], by simp [hq0], by simp [hq0], hq (.fst ℝ _ _),
    hq (.fst ℝ _ _ ∘L .snd ℝ _ _), hq (.snd ℝ _ _ ∘L .snd ℝ _ _),
    fun hS t => (hES _).1 (ψ t).1.2 hS, ?_, v, hv, funext fun j => ?_⟩
  · have h0 : D.defect N ((γ t₀).moved a₀ b₀ c₀) ((0 : E), fun z : D.readPoints => v z) = 0 := by
      refine Prod.ext (funext fun z => ?_) (funext fun j => ?_)
      · simp [defect, hv', scaleFibre]
      · exact (sum_form v j).symm.trans (hv0 j)
    have h1 : ∀ᶠ t in 𝓝 t₀, ‖(ψ t).2‖ ≤ ρ := by
      refine (hξ.hasDerivAt.continuousAt.snd.norm.eventually_lt_const ?_).mono fun t => le_of_lt
      change ‖(ψ t₀).2‖ < ρ
      rw [hψ0]
      exact (pi_norm_lt_iff hρ.1).2 hlt
    have h2 : Tendsto (fun t => (ψ t).1.1) (𝓝 t₀) (𝓝 0) := by
      rw [← hq0]
      exact (continuous_subtype_val.comp continuous_fst).continuousAt.comp
        hξ.hasDerivAt.continuousAt
    have h3 := eventually_norm_moved_sub_lt h2 hε.1 (W := fun t => (γ t).moved a₀ b₀ c₀)
      (g := D.map) (fun z hz => nhds_prod_eq (x := t₀) (y := z) ▸ (hW z hz).continuousAt)
      hD.continuousOn hnear
    filter_upwards [hK.eventually_apply_implicitFunctionOfProdDomain hKi, h1, h3] with t h4 h5 h6
    refine isNormal_of_defect (h4.trans h0) h5 (moved_moved _ _ _ _ _ _ _) ?_
    simpa only [moved_moved] using h6
  · rw [hK', Prod.mk_eq_zero] at hKξ
    rw [value, sum_form]
    refine (Finset.sum_congr rfl fun z _ => ?_).trans (congrFun hKξ.2 j)
    have h1 := congrFun hKξ.1 z
    have h2 (y : ℂ) : ((1 : ℝ), y) = (1, 0) + (0, y) := by simp
    rw [Pi.zero_apply, sub_sub, sub_eq_zero, h2, map_add, hWt, hWz, (hv' z).2] at h1
    refine congrArg _ ((hgood' z).2.1.inverse_apply_eq.2 ?_)
    rw [h1, movedVelocity, symmetryVelocity]
    abel

end MarkedDisc

end KnotContact.Gluing

end
