/-
The holonomies of a connection round the orbits of a motion which ends in the group of a twist.
-/
import Canon.Lemmas.Manifold.ExpFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Segments
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Square

/-!
# Holonomies round the orbits of a motion

Let a motion of an open part of a framed manifold lead after the time one to an element `g` of the
group of a twist.  The holonomies of a connection round the orbits are a section of the twisted
bundle with values in the unit quaternions.  Its covariant derivative is bounded by the integral of
the curvature along the orbit.  The twisted functions which are nearly parallel along the orbits
nearly commute with it.

## Main results

* `FurtherProofs.PropertyP.IsConnectionOn.fderiv_transport`: the derivative of the transport of a
  connection along the lines of a product.
* `FurtherProofs.PropertyP.exists_holonomy_of_velocity`: the section.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

namespace IsConnectionOn

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {α : ℝ × P → ℝ × P →L[ℝ] ℍ[ℝ]}
  {W : Set P} {z : P} (hα : IsConnectionOn α (univ ×ˢ W)) (hW : IsOpen W)
include hα hW

private theorem contDiffAt (hz : z ∈ W) (s : ℝ) : ContDiffAt ℝ ∞ α (s, z) :=
  hα.contDiffOn.contDiffAt ((isOpen_univ.prod hW).mem_nhds ⟨mem_univ _, hz⟩)

private theorem isImaginaryPath_line (hz : z ∈ W) : IsImaginaryPath fun s => α (s, z) (1, 0) :=
  ⟨continuous_iff_continuousAt.2 fun s => ((hα.contDiffAt hW hz s).continuousAt.comp
    (f := fun s : ℝ => (s, z)) (by fun_prop)).clm_apply continuousAt_const,
      fun s => hα.re _ _ ⟨mem_univ _, hz⟩⟩

private theorem contDiffAt_line (hz : z ∈ W) (s : ℝ) (n : ℕ) :
    ContDiffAt ℝ n (fun p : P × ℝ => α (p.2, p.1) (1, 0)) (z, s) :=
  (((hα.contDiffAt hW hz s).comp (z, s) (f := fun p : P × ℝ => (p.2, p.1))
    (contDiffAt_snd.prodMk contDiffAt_fst)).clm_apply contDiffAt_const).of_le (mod_cast le_top)

/-- The transport along the lines of a product is smooth. -/
theorem contDiffAt_transport (hz : z ∈ W) :
    ContDiffAt ℝ ∞ (fun z => transport (fun s => α (s, z) (1, 0)) 1) z :=
  contDiffAt_infty.2 fun n => PropertyP.contDiffAt_transport n
    ((hW.eventually_mem hz).mono fun _ h => hα.isImaginaryPath_line hW h)
      fun s _ => hα.contDiffAt_line hW hz s n

/-- **The derivative of the transport** along the lines of a product. -/
theorem fderiv_transport (hz : z ∈ W) (v : P) :
    fderiv ℝ (fun z => transport (fun s => α (s, z) (1, 0)) 1) z v =
      transport (fun s => α (s, z) (1, 0)) 1 * (α (0, z) (0, v) + ∫ s in (0 : ℝ)..1,
        dressed (fun s => α (s, z) (1, 0)) (fun s => formCurvature α (s, z) (1, 0) (0, v)) s) -
          α (1, z) (0, v) * transport (fun s => α (s, z) (1, 0)) 1 := by
  set b : ℝ → ℍ[ℝ] := fun s => α (s, z) (1, 0)
  set F : ℝ → ℍ[ℝ] := fun s => formCurvature α (s, z) (1, 0) (0, v)
  have hb : IsImaginaryPath b := hα.isImaginaryPath_line hW hz
  have hd : ∀ s, HasFDerivAt α (fderiv ℝ α (s, z)) (s, z) := fun s =>
    ((hα.contDiffAt hW hz s).differentiableAt (by simp)).hasFDerivAt
  have h1 : ∀ s, fderiv ℝ (fun z => α (s, z) (1, 0)) z v = fderiv ℝ α (s, z) (0, v) (1, 0) :=
    fun s => by
      refine (DFunLike.congr_fun (((hd s).comp z (hasFDerivAt_prodMk_right s z)).clm_apply
        (hasFDerivAt_const (1, 0) z)).fderiv v).trans ?_
      simp
  have hT := continuous_transport hb.continuous
  have h4 : Continuous fun s : ℝ => fderiv ℝ α (s, z) :=
    (hα.contDiffOn.continuousOn_fderiv_of_isOpen (isOpen_univ.prod hW)
      (by simp)).comp_continuous (f := fun s : ℝ => (s, z)) (by fun_prop) fun s => ⟨mem_univ _, hz⟩
  have h5 : Continuous fun s : ℝ => α (s, z) := continuous_iff_continuousAt.2 fun s =>
    (hα.contDiffAt hW hz s).continuousAt.comp (f := fun s : ℝ => (s, z)) (by fun_prop)
  have h40 : ∀ u w, Continuous fun s => fderiv ℝ α (s, z) u w := fun u w =>
    (h4.clm_apply continuous_const).clm_apply continuous_const
  have h50 : ∀ w, Continuous fun s => α (s, z) w := fun w => h5.clm_apply continuous_const
  have hF : Continuous F := ((h40 _ _).sub (h40 _ _)).add
    (((h50 _).mul (h50 _)).sub ((h50 _).mul (h50 _)))
  have hdress : ∀ {a : ℝ → ℍ[ℝ]}, Continuous a → Continuous (dressed b a) := fun ha =>
    ((conjugation.continuous.comp hT).mul ha).mul hT
  have h2 : ∀ s, HasDerivAt (fun s => star (transport b s) * α (s, z) (0, v) * transport b s)
      (dressed b (fun s => fderiv ℝ α (s, z) (0, v) (1, 0)) s + dressed b F s) s := fun s => by
    have h3 : HasFDerivAt (fun s => α (s, z)) _ s :=
      (hd s).comp s (hasFDerivAt_prodMk_left s z)
    refine (((hb.hasDerivAt_star_transport s).mul (h3.clm_apply
      (hasFDerivAt_const (0, v) s)).hasDerivAt).mul
        (hasDerivAt_transport hb.continuous s)).congr_deriv ?_
    simp only [dressed, F, formCurvature, Ring.lie_def]
    simp
    noncomm_ring
  have h3 := hdress (h40 (0, v) (1, 0))
  have h6 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => h2 s)
    ((h3.add (hdress hF)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (h3.intervalIntegrable _ _)
    ((hdress hF).intervalIntegrable _ _), transport_zero hb.continuous, star_one, one_mul,
    mul_one] at h6
  refine (PropertyP.fderiv_transport
    ((hW.eventually_mem hz).mono fun _ h => hα.isImaginaryPath_line hW h)
      (fun s _ => by simpa using hα.contDiffAt_line hW hz s 1) v).trans ?_
  simp only [h1]
  rw [transportDeriv, eq_sub_of_add_eq h6, mul_sub, mul_sub, ← mul_assoc, ← mul_assoc,
    hb.transport_mul_star, one_mul]
  simp only [mul_add]
  abel

end IsConnectionOn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] [Fintype ι] in
/-- The derivative of a function which is given in coordinates near the point. -/
private theorem frameDeriv_of_eventuallyEq_comp {T : M → ℍ[ℝ]} {F : E → ℍ[ℝ]} {φ : M → E} {x : M}
    (hT : T =ᶠ[𝓝 x] F ∘ φ) (hF : DifferentiableAt ℝ F (φ x))
    (hφ : MDifferentiableAt I 𝓘(ℝ, E) φ x) (i : ι) :
    frameDeriv e i T x = fderiv ℝ F (φ x) (mfderiv I 𝓘(ℝ, E) φ x (e i x)) := by
  have h := mfderiv_comp x hF.mdifferentiableAt hφ
  rw [mfderiv_eq_fderiv] at h
  unfold frameDeriv
  rw [hT.mfderiv_eq, h]
  rfl

section Motion

variable (he : IsLocalFrameOn I E ∞ e univ) {O : Set M} {Θ : ℝ → M → M} {g : G} {B : ι → M → ℍ[ℝ]}
  {c : ι → M → ℝ} {x : M}

/-- The values of the form `B` on the velocity of the path `Θ · x`. -/
private def orbitForm (Θ : ℝ → M → M) (B : ι → M → ℍ[ℝ]) (x : M) (s : ℝ) : ℍ[ℝ] :=
  formPullback he (fun s => Θ s x) B s 1

/-- The transport of the form `B` along the path `Θ · x`. -/
private def orbitTransport (Θ : ℝ → M → M) (B : ι → M → ℍ[ℝ]) (x : M) : ℍ[ℝ] :=
  transport (orbitForm he Θ B x) 1

/-- The curvature of the form `B` at the point `Θ s x`, on the vector `c` of the frame and the image
of the field `i` under the motion. -/
def orbitCurvature (Θ : ℝ → M → M) (c : ι → M → ℝ) (B : ι → M → ℍ[ℝ]) (i : ι) (x : M) (s : ℝ) :
    ℍ[ℝ] :=
  ∑ k, ∑ j, (c k (Θ s x) * he.coeff j (Θ s x) (mfderiv I I (Θ s) x (e i x))) •
    curvature he B k j (Θ s x)

variable (hO : IsOpen O)
  (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Θ z.1 z.2) (univ ×ˢ O))
include hO hΘ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
private theorem contMDiff_orbit (hx : x ∈ O) : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s => Θ s x := fun s =>
  (hΘ.contMDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hx⟩)).comp s
    (f := fun s : ℝ => (s, x)) (contMDiffAt_id.prodMk contMDiffAt_const)

private theorem isImaginaryPath_orbitForm (hB : IsConnection I q B) (hx : x ∈ O) :
    IsImaginaryPath (orbitForm he Θ B x) :=
  ⟨(contDiffOn_univ.1 (contDiffOn_formPullback isOpen_univ (contMDiff_orbit hO hΘ hx).contMDiffOn
    fun i => (hB i).1)).continuous.clm_apply continuous_const, fun _ =>
      re_formPullback (fun i => (hB i).2.1) 1⟩

variable (ht : IsTwist e q) (h0 : ∀ x ∈ O, Θ 0 x = x) (h1 : ∀ x ∈ O, Θ 1 x = g • x)
  (hv : ∀ s, ∀ x ∈ O,
    mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s (1 : ℝ) = ∑ k, c k (Θ s x) • e k (Θ s x))
  (hB : IsConnection I q B)
include ht h0 h1 hv hB

/-- The transport of a connection round the orbits is smooth, and its derivative. -/
private theorem contMDiffAt_and_frameDeriv_orbitTransport (hx : x ∈ O) :
    ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (orbitTransport he Θ B) x ∧ ∀ i,
      frameDeriv e i (orbitTransport he Θ B) x = orbitTransport he Θ B x * (B i x +
        ∫ s in (0 : ℝ)..1, dressed (orbitForm he Θ B x) (orbitCurvature he Θ c B i x) s) -
          q g * B i x * (q g)⁻¹ * orbitTransport he Θ B x := by
  set φ := extChartAt I x
  have hxφ : φ.symm (φ x) = x := extChartAt_to_inv x
  -- coordinates near the point and along the orbits
  obtain ⟨r, hr, hW⟩ : ∃ r > 0, Metric.ball (φ x) r ⊆ φ.target ∩ φ.symm ⁻¹' O :=
    Metric.mem_nhds_iff.1 (inter_mem (mem_interior_iff_mem_nhds.1
      (I.isInteriorPoint_iff.1 BoundarylessManifold.isInteriorPoint))
        ((continuousAt_extChartAt_symm x).preimage_mem_nhds (hO.mem_nhds (hxφ.symm ▸ hx))))
  set W := Metric.ball (φ x) r
  have hWc : IsConvexPart I x W := ⟨convex_ball _ _, Metric.isOpen_ball, fun z hz => (hW hz).1⟩
  have hxW : φ x ∈ W := Metric.mem_ball_self hr
  have hψ : ContMDiffOn 𝓘(ℝ, E) I ∞ φ.symm W :=
    (contMDiffOn_extChartAt_symm x).mono hWc.subset_target
  have hψd : MDifferentiableAt 𝓘(ℝ, E) I φ.symm (φ x) :=
    (hψ.contMDiffAt (hWc.isOpen.mem_nhds hxW)).mdifferentiableAt (by simp)
  let Ψ : ℝ × E → M := fun y => Θ y.1 (φ.symm y.2)
  have hΨ : ContMDiffOn 𝓘(ℝ, ℝ × E) I ∞ Ψ (univ ×ˢ W) :=
    hΘ.comp (f := fun y : ℝ × E => (y.1, φ.symm y.2)) (contDiff_fst.contMDiff.contMDiffOn.prodMk
      (hψ.comp contDiff_snd.contMDiff.contMDiffOn fun y hy => hy.2)) fun y hy => ⟨hy.1, (hW hy.2).2⟩
  have hΨd : ∀ s, ∀ z ∈ W, MDifferentiableAt 𝓘(ℝ, ℝ × E) I Ψ (s, z) := fun s z hz =>
    (hΨ.contMDiffAt ((isOpen_univ.prod hWc.isOpen).mem_nhds ⟨mem_univ _, hz⟩)).mdifferentiableAt
      (by simp)
  let α := formPullback he Ψ B
  have hα : IsConnectionOn α (univ ×ˢ W) :=
    ⟨contDiffOn_formPullback (isOpen_univ.prod hWc.isOpen) hΨ fun i => (hB i).1,
      fun _ v _ => re_formPullback (fun i => (hB i).2.1) v⟩
  have hα1 : ∀ s, ∀ z ∈ W, α (s, z) (1, 0) = orbitForm he Θ B (φ.symm z) s := fun s z hz => by
    have h2 := DFunLike.congr_fun (formPullback_comp (he := he) (A := B) (φ := fun s => (s, z))
      (hΨd s z hz) (by fun_prop)) 1
    rw [(hasFDerivAt_prodMk_left s z).fderiv] at h2
    exact h2.symm
  have hα2 : ∀ s, ∀ v, α (s, φ x) (0, v) = formPullback he (fun z => Θ s (φ.symm z)) B (φ x) v :=
    fun s v => by
    have h2 := DFunLike.congr_fun (formPullback_comp (he := he) (A := B) (φ := fun z => (s, z))
      (hΨd s _ hxW) (by fun_prop)) v
    rw [(hasFDerivAt_prodMk_right s (φ x)).fderiv] at h2
    exact h2.symm
  have hα0 : ∀ v, α (0, φ x) (0, v) = formPullback he φ.symm B (φ x) v := fun v => by
    rw [hα2, formPullback_congr (p' := φ.symm) ((hWc.isOpen.eventually_mem hxW).mono fun z hz =>
      h0 _ (hW hz).2)]
  have hα3 : ∀ v, α (1, φ x) (0, v) = q g * formPullback he φ.symm B (φ x) v * (q g)⁻¹ :=
    fun v => by
    rw [hα2, formPullback_congr (p' := fun z => g • φ.symm z)
      ((hWc.isOpen.eventually_mem hxW).mono fun z hz => h1 _ (hW hz).2)]
    exact formPullback_smul ht hB hψd g v
  have hΨ1 : ∀ s, (mfderiv 𝓘(ℝ, ℝ × E) I Ψ (s, φ x) (1, 0) : E) =
      ∑ k, c k (Θ s x) • (e k (Θ s x) : E) := fun s => by
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, ℝ)) (f := fun s : ℝ => (s, φ x)) s (hΨd s _ hxW)
      (hasFDerivAt_prodMk_left s (φ x)).differentiableAt.mdifferentiableAt (1 : ℝ)
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_left s (φ x)).fderiv] at h2
    have h3 : Ψ ∘ (fun s : ℝ => (s, φ x)) = fun s => Θ s x := funext fun s => by
      simp only [Ψ, Function.comp_apply, hxφ]
    rw [h3] at h2
    exact h2.symm.trans (hv s x hx)
  have hΨ2 : ∀ s (v : E), (mfderiv 𝓘(ℝ, ℝ × E) I Ψ (s, φ x) (0, v) : E) =
      mfderiv I I (Θ s) x (mfderiv 𝓘(ℝ, E) I φ.symm (φ x) v) := fun s v => by
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, E)) (f := fun z : E => (s, z)) (φ x) (hΨd s _ hxW)
      (hasFDerivAt_prodMk_right s (φ x)).differentiableAt.mdifferentiableAt v
    rw [mfderiv_eq_fderiv, (hasFDerivAt_prodMk_right s (φ x)).fderiv] at h2
    have h3 : MDifferentiableAt I I (Θ s) (φ.symm (φ x)) := by
      rw [hxφ]
      exact ((hΘ.contMDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ s, hx⟩)).comp x
        (f := fun y => (s, y)) (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
          (by simp)
    have h4 := mfderiv_comp_apply (φ x) h3 hψd v
    rw [hxφ] at h4
    exact h2.symm.trans h4
  have hF' : ∀ s i (v : E), (mfderiv 𝓘(ℝ, E) I φ.symm (φ x) v : E) = e i x →
      formCurvature α (s, φ x) (1, 0) (0, v) = orbitCurvature he Θ c B i x s := fun s i v hv => by
    refine (curvature_formPullback (isOpen_univ.prod hWc.isOpen) hΨ (fun i => (hB i).1)
      ⟨mem_univ _, hxW⟩ _ _).trans ?_
    have key : ∀ (p : M) (z w : E), p = Θ s x → z = ∑ k, c k (Θ s x) • (e k (Θ s x) : E) →
        w = mfderiv I I (Θ s) x (e i x) → ∀ k j, (he.coeff k p z * he.coeff j p w) •
          curvature he B k j p = (c k (Θ s x) * he.coeff j (Θ s x) (mfderiv I I (Θ s) x (e i x))) •
            curvature he B k j (Θ s x) := by
      rintro p z w rfl rfl rfl k j
      exact congrArg (fun r : ℝ => (r * _) • _)
        (he.coeff_sum_smul (mem_univ (Θ s x)) (fun k => c k (Θ s x)) k)
    have h3 := hΨ2 s v
    rw [hv] at h3
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ =>
      key _ _ _ (by simp only [Ψ, hxφ]) (hΨ1 s) h3 k j
  have hT : orbitTransport he Θ B =ᶠ[𝓝 x]
      (fun z => transport (fun s => α (s, z) (1, 0)) 1) ∘ φ := by
    filter_upwards [extChartAt_source_mem_nhds (I := I) x,
      (continuousAt_extChartAt x).preimage_mem_nhds (hWc.isOpen.mem_nhds hxW)] with y hy hy'
    have h2 : (fun s => α (s, φ y) (1, 0)) = orbitForm he Θ B y := funext fun s => by
      rw [hα1 s _ hy', φ.left_inv hy]
    exact (congrArg (transport · 1) h2).symm
  have hl := hα.contDiffAt_transport hWc.isOpen hxW
  have hφ : ContMDiffAt I 𝓘(ℝ, E) ∞ φ x := contMDiffAt_extChartAt
  refine ⟨(ContMDiffAt.comp x hl.contMDiffAt hφ).congr_of_eventuallyEq hT, fun i => ?_⟩
  have h2 : ∀ v : E, formPullback he φ.symm B (φ x) v = B i x →
      (mfderiv 𝓘(ℝ, E) I φ.symm (φ x) v : E) = e i x →
        fderiv ℝ (fun z => transport (fun s => α (s, z) (1, 0)) 1) (φ x) v =
          orbitTransport he Θ B x * (B i x + ∫ s in (0 : ℝ)..1,
            dressed (orbitForm he Θ B x) (orbitCurvature he Θ c B i x) s) -
              q g * B i x * (q g)⁻¹ * orbitTransport he Θ B x := fun v hv hv' => by
    have h2 : (fun s => α (s, φ x) (1, 0)) = orbitForm he Θ B x := funext fun s => by
      rw [hα1 s _ hxW, hxφ]
    rw [hα.fderiv_transport hWc.isOpen hxW v, hα0, hα3, hv, h2,
      funext fun s => hF' s i v hv']
    rfl
  have h3 : (mfderiv 𝓘(ℝ, E) I φ.symm (φ x) (mfderiv I 𝓘(ℝ, E) φ x (e i x)) : E) = e i x := by
    have h3 := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I)
      (mem_extChartAt_source x)
    rw [mfderivWithin_of_mem_nhds (mem_of_superset (hWc.isOpen.mem_nhds hxW)
      (hWc.subset_target.trans (extChartAt_target_subset_range x)))] at h3
    exact DFunLike.congr_fun h3 (e i x)
  exact (frameDeriv_of_eventuallyEq_comp hT (hl.differentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp)) i).trans
      (h2 _ (formPullback_extChartAt_symm he hWc ⟨mem_extChartAt_source x, hxW⟩ i) h3)

end Motion

/-- **The holonomies of a connection** round the orbits of the motion `Θ`, which ends in an element
`g` of the group.  The functions `c` are the components of the velocity of the motion. -/
theorem exists_holonomy_of_velocity (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    {O : Set M} (hO : IsOpen O) {Θ : ℝ → M → M} {c : ι → M → ℝ} {g : G}
    (hΘ : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × M => Θ z.1 z.2) (univ ×ˢ O))
    (h0 : ∀ x ∈ O, Θ 0 x = x) (h1 : ∀ x ∈ O, Θ 1 x = g • x)
    (hΘG : ∀ (k : G) s, ∀ x ∈ O, Θ s (k • x) = k • Θ s x)
    (hv : ∀ s, ∀ x ∈ O,
      mfderiv 𝓘(ℝ, ℝ) I (fun s => Θ s x) s (1 : ℝ) = ∑ k, c k (Θ s x) • e k (Θ s x))
    {B : ι → M → ℍ[ℝ]} (hB : IsConnection I q B) :
    ∃ n : M → ℍ[ℝ], ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ n O ∧ (∀ x ∈ O, ‖n x‖ = 1) ∧
      (∀ x ∈ O, ∀ i, ‖covDeriv e B n i x‖ ≤
        ∫ s in (0 : ℝ)..1, ‖orbitCurvature he Θ c B i x s‖) ∧
      (∀ (k : G) (ε : ℝ), q k * q g = ε • (q g * q k) →
        ∀ x ∈ O, n (k • x) = ε • (q k * n x * (q k)⁻¹)) ∧
      ∀ f : M → ℍ[ℝ], ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f →
        (∀ x, f (g • x) = q g * f x * (q g)⁻¹) → ∀ x ∈ O, ‖f x - n x * f x * (n x)⁻¹‖ ≤
          ∫ s in (0 : ℝ)..1, ‖∑ k, c k (Θ s x) • covDeriv e B f k (Θ s x)‖ := by
  set T := orbitTransport he Θ B
  have hb : ∀ x ∈ O, IsImaginaryPath (orbitForm he Θ B x) := fun x hx =>
    isImaginaryPath_orbitForm he hO hΘ hB hx
  have hd : ∀ x ∈ O, ∀ s, MDifferentiableAt 𝓘(ℝ, ℝ) I (fun s => Θ s x) s := fun x hx s =>
    (contMDiff_orbit hO hΘ hx s).mdifferentiableAt (by simp)
  have hT : ∀ x ∈ O, ‖T x‖ = 1 := fun x hx => (hb x hx).norm_transport 1
  have hTd := fun x (hx : x ∈ O) =>
    contMDiffAt_and_frameDeriv_orbitTransport he hO hΘ ht h0 h1 hv hB hx
  have hq := ht.ne_zero
  have hTk : ∀ k, ∀ x ∈ O, T (k • x) = q k * T x * (q k)⁻¹ := fun k x hx => by
    have h2 : orbitForm he Θ B (k • x) = fun s => q k * orbitForm he Θ B x s * (q k)⁻¹ :=
      funext fun s => by
        rw [orbitForm, funext fun s => hΘG k s x hx]
        exact formPullback_smul ht hB (hd x hx s) k 1
    exact (congrArg (transport · 1) h2).trans ((hb x hx).transport_conj (hq k) 1)
  -- the section
  let L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (q g)).comp conjugation
  have hL : ∀ y, L y = star y * q g := fun _ => rfl
  have hn1 : ∀ x ∈ O, ‖L (T x)‖ = 1 := fun x hx => by
    rw [hL, norm_mul, norm_star, hT x hx, ht.norm_eq_one, one_mul]
  have hn : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => L (T x)) O := fun x hx =>
    (L.contDiff.contMDiff.contMDiffAt.comp x (hTd x hx).1).contMDiffWithinAt
  refine ⟨fun x => L (T x), hn, hn1, fun x hx i => ?_, fun k ε hε x hx => ?_,
    fun f hf hfg x hx => ?_⟩
  · set D := ∫ s in (0 : ℝ)..1, dressed (orbitForm he Θ B x) (orbitCurvature he Θ c B i x) s
    have h2 : star (q g * B i x * (q g)⁻¹) = -(q g * B i x * (q g)⁻¹) :=
      Quaternion.star_eq_neg.2 ((hB i).2.2 g x ▸ (hB i).2.1 (g • x))
    have h3 : covDeriv e B (fun x => L (T x)) i x = star D * star (T x) * q g := by
      rw [covDeriv, frameDeriv_clm_apply e i L ((hTd x hx).1.mdifferentiableAt (by simp)),
        (hTd x hx).2 i, Ring.lie_def, hL, hL, star_sub, star_mul, star_mul, star_add, h2,
        Quaternion.star_eq_neg.2 ((hB i).2.1 x)]
      simp only [sub_mul, add_mul, mul_neg, neg_mul, mul_assoc, inv_mul_cancel₀ (hq g), mul_one]
      abel
    rw [h3, norm_mul, norm_mul, norm_star, norm_star, hT x hx, ht.norm_eq_one, mul_one, mul_one]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
    simp only [dressed, norm_mul, norm_star, (hb x hx).norm_transport, one_mul, mul_one]
  · have h2 : ε * ε = 1 := by
      have h3 := congrArg norm hε
      rw [norm_smul, norm_mul, norm_mul, ht.norm_eq_one, ht.norm_eq_one, mul_one, mul_one,
        Real.norm_eq_abs] at h3
      rw [← abs_mul_abs_self, ← h3, mul_one]
    have h3 : q g * (q k)⁻¹ = ε • ((q k)⁻¹ * q g) := by
      have h4 := congrArg (fun y => (q k)⁻¹ * y * (q k)⁻¹) hε
      simp only [mul_smul_comm, smul_mul_assoc] at h4
      rwa [inv_mul_cancel_left₀ (hq k), ← mul_assoc, mul_inv_cancel_right₀ (hq k)] at h4
    show L (T (k • x)) = ε • (q k * L (T x) * (q k)⁻¹)
    rw [hL, hL, hTk k x hx, star_mul, star_mul, star_inv₀, star_eq_inv_of_norm (ht.norm_eq_one k),
      inv_inv]
    simp only [mul_assoc, h3, mul_smul_comm, smul_smul, h2, one_smul]
  · have h2 : ∀ s, HasDerivAt (fun s => f (Θ s x))
        (∑ k, c k (Θ s x) • frameDeriv e k f (Θ s x)) s := fun s => by
      obtain ⟨D, hD, hD1⟩ : ∃ D : ℝ →L[ℝ] ℍ[ℝ], HasFDerivAt (fun s => f (Θ s x)) D s ∧
          D 1 = ∑ k, c k (Θ s x) • frameDeriv e k f (Θ s x) := by
        refine ⟨_, (((hf (Θ s x)).mdifferentiableAt (by simp)).hasMFDerivAt.comp s
          (hd x hx s).hasMFDerivAt).hasFDerivAt, ?_⟩
        refine (congrArg (mfderiv I 𝓘(ℝ, ℍ[ℝ]) f (Θ s x)) (hv s x hx)).trans ?_
        rw [map_sum]
        exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
      exact hD1 ▸ hD.hasDerivAt
    have h3 : Continuous fun s => ∑ k, c k (Θ s x) • frameDeriv e k f (Θ s x) := by
      rw [← funext fun s => (h2 s).deriv]
      exact (hf.comp (contMDiff_orbit hO hΘ hx)).contDiff.continuous_deriv (by simp)
    have h4 := (hb x hx).norm_mul_transport_sub_le (hb x hx) (fun s _ => h2 s) h3.continuousOn
    have h5 : ∀ s, ∑ k, c k (Θ s x) • frameDeriv e k f (Θ s x) + orbitForm he Θ B x s * f (Θ s x) -
        f (Θ s x) * orbitForm he Θ B x s = ∑ k, c k (Θ s x) • covDeriv e B f k (Θ s x) :=
      fun s => by
      have h6 : orbitForm he Θ B x s = ∑ k, c k (Θ s x) • B k (Θ s x) := by
        refine (congrArg (Manifold.ofFrameMap he B (Θ s x)) (hv s x hx)).trans ?_
        refine (map_sum (Manifold.ofFrameMap he B (Θ s x))
          (fun k => (c k (Θ s x) • e k (Θ s x) : E)) Finset.univ).trans
            (Finset.sum_congr rfl fun k _ => ?_)
        exact (map_smul (Manifold.ofFrameMap he B (Θ s x)) (c k (Θ s x)) (e k (Θ s x) : E)).trans
          (congrArg (c k (Θ s x) • ·) (Manifold.ofFrame_apply_frame he B k _))
      simp only [h6, covDeriv, Ring.lie_def, smul_add, smul_sub, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
      abel
    simp only [h5, pathSize, h0 x hx, h1 x hx, hfg x] at h4
    have h6 : f x - L (T x) * f x * (L (T x))⁻¹ =
        -((T x)⁻¹ * (q g * f x * (q g)⁻¹ * T x - T x * f x)) := by
      rw [hL, star_eq_inv_of_norm (hT x hx), mul_inv_rev, inv_inv, mul_sub,
        inv_mul_cancel_left₀ (norm_ne_zero_iff.1 (by simp [hT x hx])), neg_sub]
      simp only [mul_assoc]
    refine le_trans (le_of_eq ?_) h4
    rw [h6, norm_neg, norm_mul, norm_inv, hT x hx, inv_one, one_mul]
    rfl

end FurtherProofs.PropertyP
