/-
The transport along the fibres as a frame over the chart.
-/
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.CoreFrame

/-!
# Frames by transport along the fibres

For a unitary map `S` of the plane and a number `c` the transport along the fibres times
`exp (c φ I)` and `S` is a frame over the chart in which a flat connection does not depend on the
fibre coordinate and has the fibre components `c`. It is periodic if the transport along the fibres
is `exp (2π c I)`.

## Main results

* `Gauge.SeifertFlow.transportFrame`: the frame.
* `Gauge.SeifertFlow.transportFrame_periodic`: its periodicity.
* `Gauge.SeifertFlow.contDiffOn_transportForm`, `transportForm_invariant`, `transportForm_fibre`:
  the connection in it.
-/

open Set Metric Filter Manifold3.SeifertBlocks
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  {B : Manifold3.SeifertBlocks o α β a b}

/-- The arc of a fibre from the angle `0`. -/
def fibreArc (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i) {z : ℂ}
    (hz : z ∈ ({0, 1} : Set ℂ)ᶜ) (φ : ℝ) : Path (B.chart (0, z)) (B.chart (φ, z)) where
  toFun s := B.chart ((s : ℝ) * φ, z)
  continuous_toFun := continuous_iff_continuousAt.2 fun s =>
    (B.contMDiffAt_chart hβ (p := ((s : ℝ) * φ, z)) hz).continuousAt.comp
      (f := fun s : unitInterval => ((s : ℝ) * φ, z)) (by fun_prop)
  source' := by simp
  target' := by simp

variable {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
  {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)}

/-- Over a strip of the chart a flat connection has a primitive whose increments along the fibres
are the transports of the arcs. -/
theorem exists_stripPrimitive (hβ : ∀ i, 0 < β i) (hA : A.IsFlat) (hτ : IsTransport A τ) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ({0, 1} : Set ℂ)ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ hs : ball z₀ δ ⊆ ({0, 1} : Set ℂ)ᶜ,
      ∃ h : ℝ × ℂ → specialUnitaryGroup (Fin 2) ℂ,
        (∀ p ∈ (univ : Set ℝ) ×ˢ ball z₀ δ,
          ContDiffAt ℝ ∞ (fun q => (h q : Matrix (Fin 2) (Fin 2) ℂ)) p ∧
            fderiv ℝ (fun q => (h q : Matrix (Fin 2) (Fin 2) ℂ)) p =
              (ContinuousLinearMap.mul ℝ _ (h p : Matrix (Fin 2) (Fin 2) ℂ)).comp
                (pullbackForm A.toFun B.chart p)) ∧
        ∀ φ z (hz : z ∈ ball z₀ δ),
          τ.toFun (fibreArc B hβ (hs hz) φ) = (h (0, z))⁻¹ * h (φ, z) ∧
          τ.toFun (fibreArc B hβ (hs hz) φ) = (h (2 * Real.pi, z))⁻¹ * h (φ + 2 * Real.pi, z) := by
  obtain ⟨δ, hδ, hs⟩ := Metric.isOpen_iff.1
    ((finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl z₀ hz₀
  obtain ⟨h, hh, hpot⟩ := exists_primitive_pullback hA hτ (f := B.chart)
    (isOpen_univ.prod isOpen_ball) (convex_univ.prod (convex_ball z₀ δ))
    ⟨(0, z₀), mem_univ _, mem_ball_self hδ⟩ fun p hp => B.contMDiffAt_chart hβ (hs hp.2)
  refine ⟨δ, hδ, hs, h, hh, fun φ z hz => ?_⟩
  have hseg : ∀ (x : ℝ) (s : unitInterval), Path.segment ((x, z) : ℝ × ℂ) (φ + x, z) s =
      ((s : ℝ) * φ + x, z) := fun x s => by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module, Prod.smul_mk, Prod.mk_add_mk,
      smul_eq_mul, Complex.real_smul]
    push_cast
    exact Prod.ext (by ring) (by ring)
  refine ⟨?_, hpot (Path.segment _ _) (fun s => ?_) _ fun s => ?_⟩
  · have := hpot (Path.segment ((0, z) : ℝ × ℂ) (φ + 0, z))
      (fun s => by rw [hseg]; exact ⟨mem_univ _, hz⟩) (fibreArc B hβ (hs hz) φ)
      fun s => by rw [hseg, add_zero]; rfl
    rwa [add_zero] at this
  · rw [hseg]
    exact ⟨mem_univ _, hz⟩
  · rw [hseg]
    exact (B.chart_eq_iff hβ _ _ (hs hz) (hs hz)).2 ⟨rfl, -1, by push_cast; ring⟩

/-- The arcs of a whole turn more differ by the fibre. -/
theorem toFun_fibreArc_add (hβ : ∀ i, 0 < β i) (hA : A.IsFlat) (hτ : IsTransport A τ) {m : ℕ}
    (hfib : ∀ (w : ℂ) (hw : w ∈ domain),
      (τ.toFun (B.fibreLoop hw) : Matrix (Fin 2) (Fin 2) ℂ) = (-1) ^ m)
    {z : ℂ} (hz : z ∈ ({0, 1} : Set ℂ)ᶜ) (φ : ℝ) :
    (τ.toFun (fibreArc B hβ hz (φ + 2 * Real.pi)) : Matrix (Fin 2) (Fin 2) ℂ) =
      (-1) ^ m * τ.toFun (fibreArc B hβ hz φ) := by
  obtain ⟨δ, hδ, hs, h, -, hT⟩ := exists_stripPrimitive (B := B) hβ hA hτ hz
  have hzb : z ∈ ball z δ := mem_ball_self hδ
  rw [← hfib _ (flatten_unflatten hβ hz).1, ← τ.toFun_congr (fibreArc B hβ hz (2 * Real.pi))
    (B.fibreLoop (flatten_unflatten hβ hz).1) fun s => rfl, ← Submonoid.coe_mul]
  refine congrArg Subtype.val ?_
  rw [(hT (φ + 2 * Real.pi) z hzb).1, (hT (2 * Real.pi) z hzb).1, (hT φ z hzb).2]
  group

/-- Equal angles give a scalar. -/
theorem phase_const_mul (x : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    phase (fun _ => x) * X = X * phase fun _ => x := by
  simp [phase, ← Matrix.smul_one_eq_diagonal]

open Classical in
/-- **The frame by transport along the fibres.** -/
def transportFrame (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)) (c : ℝ)
    (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) (p : ℝ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if hz : p.2 ∈ ({0, 1} : Set ℂ)ᶜ then
    star (τ.toFun (fibreArc B hβ hz p.1) : Matrix (Fin 2) (Fin 2) ℂ) *
      phase (fun _ => c * p.1) * S p.2
  else 1

/-- A flat connection in the frame by transport. -/
def transportForm (B : Manifold3.SeifertBlocks o α β a b) (hβ : ∀ i, 0 < β i)
    (A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ))
    (τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)) (c : ℝ)
    (S : ℂ → Matrix (Fin 2) (Fin 2) ℂ) : ℝ × ℂ → ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  gaugeForm (fun q => star (transportFrame B hβ τ c S q)) (pullbackForm A.toFun B.chart)

variable {c : ℝ} {S : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hβ : ∀ i, 0 < β i)

/-- The frame is unitary. -/
theorem transportFrame_mem_unitaryGroup
    (hu : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ Matrix.unitaryGroup (Fin 2) ℂ) {p : ℝ × ℂ}
    (hp : p.2 ∈ ({0, 1} : Set ℂ)ᶜ) :
    transportFrame B hβ τ c S p ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [transportFrame, dif_pos hp]
  exact mul_mem (mul_mem (Unitary.star_mem (τ.toFun _).2.1) (phase_mem_unitaryGroup _)) (hu _ hp)

variable (hA : A.IsFlat) (hτ : IsTransport A τ) (hS : ContDiffOn ℝ ∞ S {0, 1}ᶜ)
  (hu : ∀ z ∈ ({0, 1} : Set ℂ)ᶜ, S z ∈ Matrix.unitaryGroup (Fin 2) ℂ)

include hA hτ hS hu

/-- Locally in the plane the frame is `h* exp (c φ I) G` with a primitive `h` and a map `G` of the
plane. -/
theorem exists_transportFrame_strip {z₀ : ℂ} (hz₀ : z₀ ∈ ({0, 1} : Set ℂ)ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (h : ℝ × ℂ → Matrix (Fin 2) (Fin 2) ℂ)
      (G : ℂ → Matrix (Fin 2) (Fin 2) ℂ), ContDiffOn ℝ ∞ G (ball z₀ δ) ∧
        ∀ p : ℝ × ℂ, p.2 ∈ ball z₀ δ →
          ContDiffAt ℝ ∞ h p ∧ h p * star (h p) = 1 ∧ star (G p.2) * G p.2 = 1 ∧
          fderiv ℝ h p =
            (ContinuousLinearMap.mul ℝ _ (h p)).comp (pullbackForm A.toFun B.chart p) ∧
          transportFrame B hβ τ c S p = star (h p) * (phase (fun _ => c * p.1) * G p.2) := by
  have hP : IsOpen ({0, 1} : Set ℂ)ᶜ := ((finite_singleton _).insert _).isClosed.isOpen_compl
  obtain ⟨δ, hδ, hs, h, hh, hT⟩ := exists_stripPrimitive (B := B) hβ hA hτ hz₀
  refine ⟨δ, hδ, fun q => (h q : Matrix (Fin 2) (Fin 2) ℂ),
    fun w => (h (0, w) : Matrix (Fin 2) (Fin 2) ℂ) * S w, fun w hw => ?_, fun p hp => ?_⟩
  · exact (((hh (0, w) ⟨mem_univ _, hw⟩).1.comp w
      (contDiffAt_const.prodMk contDiffAt_id)).mul
        (hS.contDiffAt (hP.mem_nhds (hs hw)))).contDiffWithinAt
  · obtain ⟨h1, h2⟩ := hh p ⟨mem_univ _, hp⟩
    refine ⟨h1, Matrix.mem_unitaryGroup_iff.1 (h p).2.1,
      Matrix.mem_unitaryGroup_iff'.1 (mul_mem (h (0, p.2)).2.1 (hu _ (hs hp))), h2, ?_⟩
    simp only [transportFrame, dif_pos (hs hp), (hT p.1 p.2 hp).1, Submonoid.coe_mul, star_mul,
      coe_inv_specialUnitaryGroup, star_star]
    rw [← mul_assoc (phase _), phase_const_mul]
    simp only [mul_assoc]

/-- The frame is smooth. -/
theorem contDiffAt_transportFrame {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1} : Set ℂ)ᶜ) :
    ContDiffAt ℝ ∞ (transportFrame B hβ τ c S) p := by
  obtain ⟨δ, hδ, h, G, hG, hp'⟩ := exists_transportFrame_strip (B := B) (c := c) hβ hA hτ hS hu hp
  have hev : ∀ᶠ q in 𝓝 p, q.2 ∈ ball p.2 δ :=
    continuous_snd.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hδ)
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun q hq => (hp' q hq).2.2.2.2)
  exact ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ] Matrix (Fin 2) (Fin 2)
    ℂ).contDiff.contDiffAt.comp p (hp' p (mem_ball_self hδ)).1).mul
      ((contDiff_phase.comp (contDiff_pi.2 fun _ =>
        contDiff_const.mul contDiff_fst)).contDiffAt.mul
          ((hG.contDiffAt (ball_mem_nhds _ hδ)).comp p contDiffAt_snd))

/-- Locally in the plane the connection in the frame is `c dφ` moved by a map of the plane. -/
theorem exists_transportForm_strip {z₀ : ℂ} (hz₀ : z₀ ∈ ({0, 1} : Set ℂ)ᶜ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ G : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ G (ball z₀ δ) ∧
      ∀ p : ℝ × ℂ, p.2 ∈ ball z₀ δ → star (G p.2) * G p.2 = 1 ∧
        transportForm B hβ A τ c S p = gaugeForm (fun q => star (G q.2)) (fun _ => imagDiag.comp
          ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight fun _ => c)) p := by
  obtain ⟨δ, hδ, h, G, hG, hp'⟩ := exists_transportFrame_strip (B := B) (c := c) hβ hA hτ hS hu hz₀
  refine ⟨δ, hδ, G, hG, fun p hp => ⟨(hp' p hp).2.2.1, ?_⟩⟩
  obtain ⟨h1, h2, -, h3, -⟩ := hp' p hp
  have hev : ∀ᶠ q in 𝓝 p, q.2 ∈ ball z₀ δ :=
    continuous_snd.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hp)
  have hGd : DifferentiableAt ℝ (fun q : ℝ × ℂ => G q.2) p :=
    ((hG.contDiffAt (isOpen_ball.mem_nhds hp)).differentiableAt (by simp)).comp p
      differentiableAt_snd
  have hx : HasFDerivAt (fun (q : ℝ × ℂ) (_ : Fin 2) => c * q.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight fun _ => c) p := by
    refine ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight
      fun _ : Fin 2 => c).hasFDerivAt.congr_of_eventuallyEq (.of_forall fun q => ?_)
    funext j
    simp [mul_comm]
  have hxd : DifferentiableAt ℝ (fun q : ℝ × ℂ => phase fun _ => c * q.1) p :=
    ((hasFDerivAt_phase _).comp p hx).differentiableAt
  have e1 := gaugeForm_star_of_primitive (g := transportFrame B hβ τ c S)
    (G := fun q : ℝ × ℂ => phase (fun _ => c * q.1) * G q.2) h3 (h1.differentiableAt (by simp)) h2
    (hxd.mul hGd) (hev.mono fun q hq => (hp' q hq).2.2.2.2)
  have e2 : (fun q : ℝ × ℂ => star (phase (fun _ => c * q.1) * G q.2)) =
      fun q => star (G q.2) * star (phase fun _ => c * q.1) := funext fun q => star_mul _ _
  have e3 := gaugeForm_mul (g := fun q : ℝ × ℂ => star (G q.2))
    (h := fun q : ℝ × ℂ => star (phase fun _ => c * q.1)) hGd.star hxd.star 0
    (by rw [star_star]; exact Matrix.mem_unitaryGroup_iff'.1 (phase_mem_unitaryGroup _))
  rw [transportForm, e1, e2, e3]
  refine gaugeForm_congr .rfl ?_
  rw [gaugeForm_star_phase hx.differentiableAt, hx.fderiv]

/-- The connection in the frame is smooth. -/
theorem contDiffOn_transportForm :
    ContDiffOn ℝ ∞ (transportForm B hβ A τ c S) (univ ×ˢ {0, 1}ᶜ) := fun p hp => by
  obtain ⟨δ, hδ, G, hG, hD⟩ := exists_transportForm_strip (B := B) (c := c) hβ hA hτ hS hu hp.2
  have hU : IsOpen ((univ : Set ℝ) ×ˢ ball p.2 δ) := isOpen_univ.prod isOpen_ball
  refine ((contDiffOn_gaugeForm hU ((starL' ℝ : Matrix (Fin 2) (Fin 2) ℂ ≃L[ℝ]
    Matrix (Fin 2) (Fin 2) ℂ).contDiff.comp_contDiffOn (hG.comp contDiff_snd.contDiffOn
      fun q hq => hq.2)) (contDiffOn_const (c := imagDiag.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).smulRight fun _ => c)))).contDiffAt (hU.mem_nhds
        ⟨mem_univ _, mem_ball_self hδ⟩) |>.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hU.mem_nhds ⟨mem_univ _, mem_ball_self hδ⟩] with q hq
  exact (hD q hq.2).2

/-- The connection in the frame does not depend on the fibre coordinate. -/
theorem transportForm_invariant (φ : ℝ) {z : ℂ} (hz : z ∈ ({0, 1} : Set ℂ)ᶜ) :
    transportForm B hβ A τ c S (φ, z) = transportForm B hβ A τ c S (0, z) := by
  obtain ⟨δ, hδ, G, hG, hD⟩ := exists_transportForm_strip (B := B) (c := c) hβ hA hτ hS hu hz
  have hd : ∀ ψ : ℝ, fderiv ℝ (fun q : ℝ × ℂ => star (G q.2)) (ψ, z) =
      (fderiv ℝ (fun w => star (G w)) z).comp (ContinuousLinearMap.snd ℝ ℝ ℂ) := fun ψ =>
    HasFDerivAt.fderiv ((((hG.contDiffAt (ball_mem_nhds _ hδ)).differentiableAt
      (by simp)).star.hasFDerivAt).comp (f := Prod.snd) (ψ, z) hasFDerivAt_snd)
  refine ContinuousLinearMap.ext fun v => ?_
  rw [(hD (φ, z) (mem_ball_self hδ)).2, (hD (0, z) (mem_ball_self hδ)).2, gaugeForm_apply,
    gaugeForm_apply, hd φ, hd 0]

/-- The fibre components of the connection in the frame. -/
theorem transportForm_fibre {p : ℝ × ℂ} (hp : p.2 ∈ ({0, 1} : Set ℂ)ᶜ) :
    transportForm B hβ A τ c S p (1, 0) = imagDiag fun _ => c := by
  obtain ⟨δ, hδ, G, hG, hD⟩ := exists_transportForm_strip (B := B) (c := c) hβ hA hτ hS hu hp
  have hd : HasFDerivAt (fun q : ℝ × ℂ => star (G q.2))
      ((fderiv ℝ (fun w => star (G w)) p.2).comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) p :=
    (((hG.contDiffAt (ball_mem_nhds _ hδ)).differentiableAt (by simp)).star.hasFDerivAt).comp
      (f := Prod.snd) p hasFDerivAt_snd
  obtain ⟨h1, h2⟩ := hD p (mem_ball_self hδ)
  rw [h2, gaugeForm_apply, hd.fderiv]
  simp [imagDiag_apply, star_star, h1, ← Matrix.smul_one_eq_diagonal]

/-- The connection in the frame is skew-Hermitian and reads as the connection. -/
theorem transportForm_skew_and_hasReading :
    (∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ → ∀ v,
      star (transportForm B hβ A τ c S p v) = -transportForm B hβ A τ c S p v) ∧
      HasReading B (transportFrame B hβ τ c S) (transportForm B hβ A τ c S) A.toFun := by
  have hP : IsOpen ({0, 1} : Set ℂ)ᶜ := ((finite_singleton _).insert _).isClosed.isOpen_compl
  have hd : ∀ p : ℝ × ℂ, p.2 ∈ ({0, 1} : Set ℂ)ᶜ →
      DifferentiableAt ℝ (transportFrame B hβ τ c S) p := fun p hp =>
    (contDiffAt_transportFrame hβ hA hτ hS hu hp).differentiableAt (by simp)
  refine ⟨fun p hp v => star_gaugeForm (hd p hp).star ?_ v ?_, fun p hp v => ?_⟩
  · filter_upwards [(hP.preimage continuous_snd).mem_nhds hp] with q hq
    rw [star_star]
    exact Matrix.mem_unitaryGroup_iff'.1 (transportFrame_mem_unitaryGroup hβ hu hq)
  · rw [pullbackForm_apply]
    exact star_connection_apply A _ _
  · rw [← pullbackForm_apply]
    refine congrArg (fun L : ℝ × ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ => L v)
      (gaugeForm_cancel (hd p hp) ?_).symm
    filter_upwards [(hP.preimage continuous_snd).mem_nhds hp] with q hq
    exact ⟨Matrix.mem_unitaryGroup_iff.1 (transportFrame_mem_unitaryGroup hβ hu hq),
      Matrix.mem_unitaryGroup_iff'.1 (transportFrame_mem_unitaryGroup hβ hu hq)⟩

omit hS hu in
/-- With the sign `(-1) ^ m` along the fibres the frame with `c = m / 2` is periodic. -/
theorem transportFrame_periodic {m : ℕ}
    (hfib : ∀ (w : ℂ) (hw : w ∈ domain),
      (τ.toFun (B.fibreLoop hw) : Matrix (Fin 2) (Fin 2) ℂ) = (-1) ^ m)
    (φ : ℝ) {z : ℂ} (hz : z ∈ ({0, 1} : Set ℂ)ᶜ) :
    transportFrame B hβ τ ((m : ℝ) / 2) S (φ + 2 * Real.pi, z) =
      transportFrame B hβ τ ((m : ℝ) / 2) S (φ, z) := by
  have h1 : phase (fun _ => (m : ℝ) / 2 * (φ + 2 * Real.pi)) =
      (-1) ^ m * phase fun _ => (m : ℝ) / 2 * φ := by
    rw [show ((-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ m) = ((-1 : ℂ) ^ m) • 1 by
        rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one],
      smul_mul_assoc, one_mul, phase, phase, ← Matrix.diagonal_smul]
    congr 1
    funext j
    rw [Pi.smul_apply, smul_eq_mul, ← Complex.exp_pi_mul_I, ← Complex.exp_nat_mul,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : star ((-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ m) * (-1) ^ m = 1 := by
    rw [star_pow, star_neg, star_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  simp only [transportFrame, dif_pos hz, toFun_fibreArc_add hβ hA hτ hfib hz, star_mul, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (star ((-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ m)), h2, one_mul]

end Gauge.SeifertFlow

end
