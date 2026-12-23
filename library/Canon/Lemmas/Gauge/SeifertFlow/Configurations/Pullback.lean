/-
Primitives of flat connections along maps of convex sets.
-/
import Canon.Lemmas.Covering.PullbackPotential
import Canon.Lemmas.Gauge.Holonomy.Transport
import Canon.Lemmas.Gauge.SeifertFlow.Configurations.Reading
import Mathlib.Analysis.Convex.Contractible

/-!
# Flat connections along parametrisations

Along a smooth map of a convex open set a flat connection has a primitive `h`, the transport of
the image of a path being the increment of `h`. In a frame `g = h* G` the connection is then
`G* dG`.

## Main results

* `Gauge.SeifertFlow.pullbackForm`: a one-form along a map of a vector space.
* `Gauge.SeifertFlow.exists_primitive_pullback`: the primitive.
* `Gauge.SeifertFlow.gaugeForm_star_of_primitive`: the connection in the frame `h* G`.
-/

open Set Metric Filter
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Matrix (specialUnitaryGroup)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.SeifertFlow

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {A : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ}

/-- A one-form along a map of a vector space. -/
def pullbackForm (A : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (f : V → M) (p : V) : V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  ((oneForm (F := EuclideanSpace ℝ (Fin 3))).symm (A (f p))).comp
    (mfderiv 𝓘(ℝ, V) (𝓡 3) f p : V →L[ℝ] EuclideanSpace ℝ (Fin 3))

/-- The values of a form along a map. -/
theorem pullbackForm_apply (f : V → M) (p v : V) :
    pullbackForm A f p v = A (f p) ![mfderiv 𝓘(ℝ, V) (𝓡 3) f p v] := by
  refine congrArg (A (f p)) ?_
  funext k
  fin_cases k
  rfl

/-- The form along a map depends only on the map near the point. -/
theorem pullbackForm_congr {f f' : V → M} {p : V} (h : f =ᶠ[𝓝 p] f') :
    pullbackForm A f p = pullbackForm A f' p := by
  refine ContinuousLinearMap.ext fun v => ?_
  rw [pullbackForm_apply, pullbackForm_apply]
  have key : ∀ x : M, x = f' p → ∀ u : Fin 1 → EuclideanSpace ℝ (Fin 3),
      (A x : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) u =
        (A (f' p) : EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) u := by
    rintro x rfl u
    rfl
  refine (key _ h.eq_of_nhds _).trans (congrArg (A (f' p)) ?_)
  funext k
  fin_cases k
  exact congrArg (fun L : V →L[ℝ] EuclideanSpace ℝ (Fin 3) => L v) h.mfderiv_eq

/-- The form along a composite with a map of vector spaces. -/
theorem pullbackForm_comp {f : V → M} {φ : W → V} {q : W}
    (hf : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) f (φ q)) (hφ : DifferentiableAt ℝ φ q) :
    pullbackForm A (f ∘ φ) q = (pullbackForm A f (φ q)).comp (fderiv ℝ φ q) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have h := mfderiv_comp_apply q hf hφ.mdifferentiableAt v
  rw [mfderiv_eq_fderiv] at h
  rw [ContinuousLinearMap.comp_apply, pullbackForm_apply, pullbackForm_apply]
  exact congrArg (fun u : EuclideanSpace ℝ (Fin 3) => (A (f (φ q)) :
    EuclideanSpace ℝ (Fin 3) [⋀^Fin 1]→L[ℝ] Matrix (Fin 2) (Fin 2) ℂ) ![u]) h

/-- A form is zero in the frame of a unitary primitive. -/
theorem gaugeForm_eq_zero_of_primitive {h : V → Matrix (Fin 2) (Fin 2) ℂ}
    {a : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V}
    (hd : fderiv ℝ h p = (ContinuousLinearMap.mul ℝ _ (h p)).comp (a p)) :
    gaugeForm h a p = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp [gaugeForm_apply, hd, mul_assoc]

/-- **A flat form in an adapted frame.** In the frame `g = h* G`, for `h` a unitary primitive, a
form is `G* dG`. -/
theorem gaugeForm_star_of_primitive {g h G : V → Matrix (Fin 2) (Fin 2) ℂ}
    {a : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V}
    (hd : fderiv ℝ h p = (ContinuousLinearMap.mul ℝ _ (h p)).comp (a p))
    (hh : DifferentiableAt ℝ h p) (hu : h p * star (h p) = 1) (hG : DifferentiableAt ℝ G p)
    (hg : g =ᶠ[𝓝 p] fun q => star (h q) * G q) :
    gaugeForm (fun q => star (g q)) a p = gaugeForm (fun q => star (G q)) 0 p := by
  rw [gaugeForm_congr (g' := fun q => star (G q) * h q)
    (hg.mono fun q hq => by simp [hq]) (D' := a) rfl, gaugeForm_mul (g := fun q => star (G q))
      hG.star hh a hu]
  exact gaugeForm_congr .rfl (gaugeForm_eq_zero_of_primitive hd)

/-- A form moved to a unitary frame and back is the form. -/
theorem gaugeForm_cancel {g : V → Matrix (Fin 2) (Fin 2) ℂ}
    {a : V → V →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ} {p : V} (hg : DifferentiableAt ℝ g p)
    (hu : ∀ᶠ q in 𝓝 p, g q * star (g q) = 1 ∧ star (g q) * g q = 1) :
    gaugeForm g (gaugeForm (fun q => star (g q)) a) p = a p := by
  rw [← gaugeForm_mul (h := fun q => star (g q)) hg hg.star a
      (by rw [star_star]; exact hu.self_of_nhds.2),
    gaugeForm_congr (g' := fun _ => 1) (hu.mono fun q hq => hq.1) (D' := a) rfl]
  refine ContinuousLinearMap.ext fun v => ?_
  simp [gaugeForm_apply]

/-- The trivial form in the frame of phases is the differential of the angles. -/
theorem gaugeForm_star_phase {x : V → Fin 2 → ℝ} {p : V} (hx : DifferentiableAt ℝ x p) :
    gaugeForm (fun q => star (phase (x q))) 0 p = imagDiag.comp (fderiv ℝ x p) := by
  have hs : (fun q => star (phase (x q))) = fun q => phase (-(x q)) := funext fun q => by
    rw [phase, phase, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    rw [Pi.star_apply, RCLike.star_def, ← Complex.exp_conj]
    simp
  rw [hs, gaugeForm_phase (x := fun q => -(x q)) hx.neg (y := 0) (by simp), fderiv_fun_neg]
  simp

variable [IsManifold (𝓡 3) ∞ M]

/-- **Primitives along maps.** Along a smooth map of a convex open set a flat connection has a
primitive, whose increments are the transports of the images of the paths in the set. -/
theorem exists_primitive_pullback {A : Connection (𝓡 3) M (specialUnitaryGroup (Fin 2) ℂ)}
    {τ : PathTransport M (specialUnitaryGroup (Fin 2) ℂ)} (hA : A.IsFlat)
    (hτ : IsTransport A τ) {f : V → M} {s : Set V} (hs : IsOpen s) (hc : Convex ℝ s)
    (hne : s.Nonempty) (hf : ∀ p ∈ s, ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞ f p) :
    ∃ h : V → specialUnitaryGroup (Fin 2) ℂ,
      (∀ p ∈ s, ContDiffAt ℝ ∞ (fun q => (h q : Matrix (Fin 2) (Fin 2) ℂ)) p ∧
        fderiv ℝ (fun q => (h q : Matrix (Fin 2) (Fin 2) ℂ)) p =
          (ContinuousLinearMap.mul ℝ _ (h p : Matrix (Fin 2) (Fin 2) ℂ)).comp
            (pullbackForm A.toFun f p)) ∧
      ∀ ⦃a b : V⦄ (P : Path a b), (∀ t, P t ∈ s) → ∀ ⦃x y : M⦄ (Q : Path x y),
        (∀ t, Q t = f (P t)) → τ.toFun Q = (h a)⁻¹ * h b := by
  classical
  have := hc.contractibleSpace hne
  have hcont : ContinuousOn f s := fun p hp => (hf p hp).continuousAt.continuousWithinAt
  let F : C(s, M) := ⟨fun p => f p, hcont.domRestrict⟩
  obtain ⟨u, hu⟩ := τ.exists_potential_map F
  let h : V → specialUnitaryGroup (Fin 2) ℂ := fun p => if hp : p ∈ s then u ⟨p, hp⟩ else 1
  have hpot : ∀ ⦃a b : V⦄ (P : Path a b), (∀ t, P t ∈ s) → ∀ ⦃x y : M⦄ (Q : Path x y),
      (∀ t, Q t = f (P t)) → τ.toFun Q = (h a)⁻¹ * h b := by
    intro a b P hP x y Q hQ
    have ha : a ∈ s := by simpa using hP 0
    have hb : b ∈ s := by simpa using hP 1
    let P' : Path (⟨a, ha⟩ : s) ⟨b, hb⟩ :=
      ⟨⟨fun t => ⟨P t, hP t⟩, P.continuous.subtype_mk _⟩, Subtype.ext P.source,
        Subtype.ext P.target⟩
    simp only [h, dif_pos ha, dif_pos hb]
    rw [τ.toFun_congr Q (P'.map F.continuous) hQ]
    exact hu P'
  refine ⟨h, fun p hp => ?_, hpot⟩
  obtain ⟨U, h₀, hU, -, hxU, hh₀⟩ := exists_isPrimitiveOn A hA (f p)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hs.mem_nhds hp) ((hf p hp).continuousAt.preimage_mem_nhds (hU.mem_nhds hxU)))
  set c : specialUnitaryGroup (Fin 2) ℂ := h p * (h₀ (f p))⁻¹
  have hev : (fun q => (h q : Matrix (Fin 2) (Fin 2) ℂ)) =ᶠ[𝓝 p]
      (fun y => (c * h₀ y : specialUnitaryGroup (Fin 2) ℂ).1) ∘ f := by
    filter_upwards [ball_mem_nhds p hδ] with q hq
    obtain ⟨P, hP⟩ := ((convex_ball p δ).isPathConnected ⟨p, mem_ball_self hδ⟩).joinedIn p
      (mem_ball_self hδ) q hq
    have hPs : ∀ t, P t ∈ s ∧ f (P t) ∈ U := fun t => hball (hP t)
    let Q : Path (f p) (f q) := P.map' (hcont.mono (range_subset_iff.2 fun t => (hPs t).1))
    have e := (hpot P (fun t => (hPs t).1) Q fun t => rfl).symm.trans
      (hτ hU hh₀ Q fun t => (hPs t).2)
    change (h q).1 = (c * h₀ (f q)).1
    rw [mul_assoc, ← e, mul_inv_cancel_left]
  have hc' := hh₀.const_mul c
  refine ⟨((hc'.contMDiffAt _ hxU).comp p (hf p hp)).contDiffAt.congr_of_eventuallyEq hev, ?_⟩
  refine ContinuousLinearMap.ext fun v => ?_
  rw [hev.fderiv_eq, hev.eq_of_nhds]
  have h1 := mfderiv_comp_apply p (hc'.hasMFDerivAt hxU).mdifferentiableAt
    ((hf p hp).mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv] at h1
  refine (h1.trans (hc'.deriv_eq _ hxU _)).trans ?_
  rw [ContinuousLinearMap.comp_apply, pullbackForm_apply]
  rfl

/-- **Descent along the exponential.** A smooth function of period `2π I` is a smooth function of
the exponential. -/
theorem exists_descent_exp {Ψ : ℂ → Matrix (Fin 2) (Fin 2) ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hper : ∀ L (k : ℤ), Ψ (L + k * (2 * Real.pi * Complex.I)) = Ψ L) :
    ∃ f : ℂ → Matrix (Fin 2) (Fin 2) ℂ, ContDiffOn ℝ ∞ f {0}ᶜ ∧
      ∀ L, f (Complex.exp L) = Ψ L := by
  have key : ∀ L, Ψ (Complex.log (Complex.exp L)) = Ψ L := fun L => by
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (Complex.exp_log (Complex.exp_ne_zero L))
    rw [hk, hper]
  refine ⟨fun ξ => Ψ (Complex.log ξ), fun ξ (hξ : ξ ≠ 0) => ?_, key⟩
  have hlog : ContDiffAt ℝ ∞ (fun η => Complex.log ξ + Complex.log (η / ξ)) ξ :=
    contDiffAt_const.add (((Complex.contDiffAt_log (by simp [hξ])).restrict_scalars ℝ).comp ξ
      (contDiffAt_id.div_const _))
  refine ((hΨ.contDiffAt.comp ξ hlog).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_compl_singleton.mem_nhds (show ξ ∈ ({0} : Set ℂ)ᶜ from hξ)] with η hη
  simp only [Function.comp_apply]
  rw [← key (Complex.log ξ + Complex.log (η / ξ)), Complex.exp_add, Complex.exp_log hξ,
    Complex.exp_log (div_ne_zero hη hξ), mul_div_cancel₀ _ hξ]

end Gauge.SeifertFlow

end
