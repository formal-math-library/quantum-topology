/-
Flat connections are locally pure gauges.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FrameMeanValue
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.Holonomy
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Frame
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback

/-!
# Pure gauges

Near a point where its curvature vanishes, a connection on a framed manifold is `h⁻¹ dh` for a
function `h` with values in the unit quaternions.  Two such functions differ by a locally constant
factor.

## Main definition

* `FurtherProofs.PropertyP.IsPureGauge I e A V h`: on `V` the connection is `h⁻¹ dh`.

## Main results

* `FurtherProofs.PropertyP.exists_isPureGauge`: existence.
* `FurtherProofs.PropertyP.IsPureGauge.eventually_eq`: uniqueness.
* `FurtherProofs.PropertyP.IsPureGauge.comp_smul`: the group of a twist.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Metric FurtherProofs.PropertyP.Local

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {V V' : Set M}
  {h h' : M → unitary ℍ[ℝ]}

variable (I) in
/-- On the set `V` the function `h` is smooth and the connection `A` is `h⁻¹ dh`. -/
structure IsPureGauge (e : ι → (x : M) → TangentSpace I x) (A : ι → M → ℍ[ℝ]) (V : Set M)
    (h : M → unitary ℍ[ℝ]) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (h x : ℍ[ℝ])) V
  frameDeriv_eq (i : ι) : ∀ x ∈ V, frameDeriv e i (fun y => (h y : ℍ[ℝ])) x = h x * A i x

namespace IsPureGauge

theorem mono (hh : IsPureGauge I e A V h) (hV : V' ⊆ V) : IsPureGauge I e A V' h :=
  ⟨hh.contMDiffOn.mono hV, fun i x hx => hh.frameDeriv_eq i x (hV hx)⟩

theorem mdifferentiableAt (hh : IsPureGauge I e A V h) (hV : IsOpen V) {x : M} (hx : x ∈ V) :
    MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => (h y : ℍ[ℝ])) x :=
  (hh.contMDiffOn.contMDiffAt (hV.mem_nhds hx)).mdifferentiableAt (by simp)

/-- The derivative of the inverse. -/
theorem frameDeriv_star (hh : IsPureGauge I e A V h) (hV : IsOpen V) (hA : ∀ i x, (A i x).re = 0)
    (i : ι) {x : M} (hx : x ∈ V) :
    frameDeriv e i (fun y => star (h y : ℍ[ℝ])) x = -(A i x * star (h x : ℍ[ℝ])) := by
  have h1 := frameDeriv_clm_apply e i conjugation (hh.mdifferentiableAt hV hx)
  rw [hh.frameDeriv_eq i x hx] at h1
  refine h1.trans ?_
  rw [conjugation_apply, star_mul, Quaternion.star_eq_neg.2 (hA i x), neg_mul]

/-- A pure gauge of a twisted connection, moved by an element of the group. -/
theorem comp_smul {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} (ht : IsTwist e q)
    (hA : IsConnection I q A) (hV : IsOpen V) (hh : IsPureGauge I e A V h) (g : G)
    {u : unitary ℍ[ℝ]} (hu : (u : ℍ[ℝ]) = q g) :
    IsPureGauge I e A ((g • ·) ⁻¹' V) fun x => h (g • x) * u := by
  have hg := ht.contMDiff_smul g
  refine ⟨?_, fun i x hx => ?_⟩
  · exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).contMDiff.comp_contMDiffOn
      ((hh.contMDiffOn.comp hg.contMDiffOn fun x hx => hx).prodMk_space contMDiffOn_const)
  · have hd := hh.mdifferentiableAt hV hx
    have h1 : frameDeriv e i (fun y => (h (g • y) : ℍ[ℝ])) x =
        frameDeriv e i (fun y => (h y : ℍ[ℝ])) (g • x) :=
      (ht.isFrameIdentification g).frameDeriv_comp (mem_univ x) i hd
    have h2 := frameDeriv_fun_mul e i (p := fun y => (h (g • y) : ℍ[ℝ])) (q := fun _ => (u : ℍ[ℝ]))
      (hd.comp x (hg.mdifferentiableAt (by simp))) mdifferentiableAt_const
    simp only [Submonoid.coe_mul]
    rw [h2, frameDeriv_fun_const, mul_zero, zero_add, h1, hh.frameDeriv_eq i _ hx, (hA i).2.2 g x,
      hu, mul_assoc, inv_mul_cancel_right₀ (ht.ne_zero g), mul_assoc]

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]

/-- **Uniqueness**: two pure gauges of a connection differ by a locally constant factor. -/
theorem eventually_eq (he : IsLocalFrameOn I E ∞ e univ) (hA : ∀ i x, (A i x).re = 0)
    (hV : IsOpen V) (hh : IsPureGauge I e A V h) (hV' : IsOpen V') (hh' : IsPureGauge I e A V' h')
    {x : M} (hx : x ∈ V ∩ V') : ∀ᶠ y in 𝓝 x, h' y * (h y)⁻¹ = h' x * (h x)⁻¹ := by
  obtain ⟨N, K, C, hN, hxN, hNK, hK, -, -, hC⟩ :=
    exists_norm_sub_le_of_frameDeriv he (hV.inter hV') hx
  filter_upwards [hN.mem_nhds hxN] with y hy
  have h1 := hC (fun z => (h' z : ℍ[ℝ]) * star (h z : ℍ[ℝ])) 0 le_rfl (fun z hz => ?_)
    (fun z hz i => ?_) y hy x hxN
  · rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h1
    exact Subtype.ext h1
  · have h2 := hh.mdifferentiableAt hV (hK hz).1
    exact (hh'.mdifferentiableAt hV' (hK hz).2).mul
      (conjugation.mdifferentiableAt.comp (I' := 𝓘(ℝ, ℍ[ℝ])) z h2)
  · have h2 := hh.mdifferentiableAt hV (hK hz).1
    have h3 : MDifferentiableAt I 𝓘(ℝ, ℍ[ℝ]) (fun y => star (h y : ℍ[ℝ])) z :=
      conjugation.mdifferentiableAt.comp (I' := 𝓘(ℝ, ℍ[ℝ])) z h2
    rw [frameDeriv_fun_mul e i (hh'.mdifferentiableAt hV' (hK hz).2) h3,
      hh.frameDeriv_star hV hA i (hK hz).1, hh'.frameDeriv_eq i z (hK hz).2, mul_neg, mul_assoc,
      neg_add_cancel, norm_zero]

end IsPureGauge

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [Fintype ι]

/-- **Existence**: near a point where the curvature vanishes a connection is a pure gauge. -/
theorem exists_isPureGauge {he : IsLocalFrameOn I E ∞ e univ}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) {x₀ : M} {U : Set M}
    (hU : U ∈ 𝓝 x₀) (hflat : ∀ x ∈ U, ∀ i j, curvature he A i j x = 0) :
    ∃ V h, V ⊆ U ∧ IsOpen V ∧ x₀ ∈ V ∧ IsPathConnected V ∧ IsPureGauge I e A V h := by
  classical
  set φ := extChartAt I x₀ with hφ
  have hev : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x₀) :=
    Filter.inter_mem ((isOpen_extChartAt_target x₀).mem_nhds (mem_extChartAt_target x₀))
      ((continuousAt_extChartAt_symm x₀).preimage_mem_nhds (by rwa [extChartAt_to_inv]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hev
  set W := ball (φ x₀) ε with hW
  have hp : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm W :=
    (contMDiffOn_extChartAt_symm x₀).mono fun z hz => (hball hz).1
  have hα : IsConnectionOn (formPullback he φ.symm A) W :=
    ⟨contDiffOn_formPullback isOpen_ball hp hA, fun z v _ => re_formPullback hA0 v⟩
  obtain ⟨f, hf, -⟩ := exists_isFrameAlong (j := .id ℝ E) hα isOpen_ball (fun z hz v w => by
    simp [curvature_formPullback isOpen_ball hp hA hz, hflat _ (hball hz).2])
    (σ := fun z => z - φ x₀) (h := fun _ => 1) (fun z s => add_sub_right_comm _ _ _) (by fun_prop)
    (fun z hz τ hτ => by
      rw [ContinuousLinearMap.id_apply,
        show z - (1 - τ) • (z - φ x₀) = φ x₀ + τ • (z - φ x₀) by module]
      exact (convex_ball _ _).add_smul_sub_mem (mem_ball_self hε) hz hτ)
    contDiffOn_const fun _ _ => norm_one
  let h : M → unitary ℍ[ℝ] := fun y =>
    if hy : ‖f (φ y)‖ = 1 then (⟨f (φ y), mem_unitary_of_norm hy⟩ : unitary ℍ[ℝ])⁻¹ else 1
  have hh : ∀ z ∈ W, (h (φ.symm z) : ℍ[ℝ]) = star (f z) := fun z hz => by
    simp only [h, φ.right_inv (hball hz).1, hf.norm_eq_one z hz, dite_true]
    rfl
  have hWφ : φ.symm '' W = φ.source ∩ φ ⁻¹' W :=
    φ.symm_image_eq_source_inter_preimage fun z hz => (hball hz).1
  have hopen : IsOpen (φ.symm '' W) := hWφ ▸ (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball
  have hs : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => (h y : ℍ[ℝ])) (φ.symm '' W) := by
    have h1 : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun y => star (f (φ y))) (φ.symm '' W) := by
      rw [hWφ]
      exact (conjugation.contDiff.comp_contDiffOn hf.contDiffOn).contMDiffOn.comp
        (contMDiffOn_extChartAt.mono fun y hy => extChartAt_source I x₀ ▸ hy.1) fun y hy => hy.2
    refine h1.congr ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [hh z hz, φ.right_inv (hball hz).1]
  refine ⟨φ.symm '' W, h, image_subset_iff.2 fun z hz => (hball hz).2, hopen,
    ⟨φ x₀, mem_ball_self hε, extChartAt_to_inv x₀⟩,
    ((convex_ball _ _).isPathConnected ⟨φ x₀, mem_ball_self hε⟩).image' hp.continuousOn, hs, ?_⟩
  rintro i _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : E, mfderiv 𝓘(ℝ, E) I φ.symm z w = e i (φ.symm z) := by
    have h1 := isInvertible_mfderivWithin_extChartAt_symm (I := I) (hball hz).1
    rw [I.range_eq_univ, mfderivWithin_univ] at h1
    exact h1.surjective _
  have h2 := mfderiv_comp z ((hs.contMDiffAt (hopen.mem_nhds ⟨z, hz, rfl⟩)).mdifferentiableAt
    (by simp)) ((hp.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))
  have h3 : (fun y => (h y : ℍ[ℝ])) ∘ φ.symm =ᶠ[𝓝 z] conjugation ∘ f :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hh
  have h4 : formPullback he φ.symm A z w = A i (φ.symm z) :=
    (congrArg (fun v => Manifold.ofFrame he A (φ.symm z) ![v]) hw).trans
      (Manifold.ofFrame_apply_frame he A i (φ.symm z))
  have h5 := hf.fderiv_eq z w hz
  rw [ContinuousLinearMap.id_apply, h4] at h5
  have h6 : fderiv ℝ (conjugation ∘ f) z w = conjugation (fderiv ℝ f z w) := by
    rw [fderiv_comp z conjugation.differentiableAt ((hf.contDiffOn.contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)), conjugation.fderiv]
    rfl
  rw [h5, ← mfderiv_eq_fderiv, ← h3.mfderiv_eq, h2] at h6
  refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) (fun y => (h y : ℍ[ℝ])) (φ.symm z)) hw.symm).trans
    (h6.trans ?_)
  rw [hh z hz, conjugation_apply, star_neg, star_mul, Quaternion.star_eq_neg.2 (hA0 i _), mul_neg,
    neg_neg]

end FurtherProofs.PropertyP
