/-
A link whose exterior is a smooth surface bundle over the circle, of degree one on the meridians,
has a binding function.
-/
import Canon.Lemmas.CircleFibration.SmoothForward
import Canon.Lemmas.Knot.CrowellMurasugi.Fibred.Glue
import Canon.Manifold3.SmoothSurfaceBundle

/-!
# From a smooth bundle of the exterior to a binding function

Let `T` be a tube of a link of the 3-sphere whose exterior is a smooth manifold with boundary,
smoothly included and with smooth retractions, and `p` a smooth surface bundle of the exterior
over the circle.  Through each point of the exterior runs a curve along which `p` turns at unit
speed.  It stays in the exterior, so at a point of a boundary torus it is tangent to the torus:
the angle of `p` is regular off the closed tube and along the tori.  If moreover `p` has the same
degree `1` or `-1` on all meridians of a tube with one orientation sign, the link has a binding
function.

## Main results

* `Knot.Link.exists_isBindingFunction_of_isSmoothSurfaceBundle`: the binding function.
-/

open scoped Manifold ContDiff ComplexConjugate Topology
open Metric Set Filter

noncomputable section

namespace Knot

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

variable {n : ℕ}

/-- The identity or the conjugation of `ℂ`, according to a sign. -/
theorem exists_signedConj {d : ℤ} (hd : d = 1 ∨ d = -1) :
    ∃ c : ℂ →L[ℝ] ℂ, (∀ z, ‖c z‖ = ‖z‖) ∧
      (∀ z w, (conj (c z) * c w).im = (d : ℝ) * (conj z * w).im) ∧
      ∀ θ : ℝ, c (Complex.exp (θ * Complex.I)) = Complex.exp (((d : ℝ) * θ : ℝ) * Complex.I) := by
  rcases hd with rfl | rfl
  · exact ⟨ContinuousLinearMap.id ℝ ℂ, fun z => rfl, fun z w => by simp, fun θ => by simp⟩
  · refine ⟨Complex.conjCLE.toContinuousLinearMap, fun z => by simp, fun z w => ?_, fun θ => ?_⟩
    · simp [Complex.mul_im]
      ring
    · simp [← Complex.exp_conj]

/-- The tube in the coordinates `(t, log w)` has bijective differential. -/
theorem Tube.bijective_mfderiv_log {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T
    : Tube L) (i : Fin n) (q : ℝ × ℂ) :
    Function.Bijective
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun q : ℝ × ℂ => T i (q.1, Complex.exp q.2)) q) := by
  set A : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod (Complex.exp q.2 • ContinuousLinearMap.snd ℝ ℝ ℂ) with hA
  have he : HasFDerivAt (fun q : ℝ × ℂ => (q.1, Complex.exp q.2)) A q :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ) (p := q)).cexp
  have hAb : Function.Bijective A := by
    refine ⟨fun v v' h => ?_, fun v => ⟨(v.1, (Complex.exp q.2)⁻¹ * v.2), ?_⟩⟩
    · simp only [hA, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', smul_apply,
        ContinuousLinearMap.coe_snd', Prod.mk.injEq, smul_eq_mul] at h
      exact Prod.ext h.1 (mul_left_cancel₀ (Complex.exp_ne_zero _) h.2)
    · simp [hA]
  have h := mfderiv_comp q ((T.contMDiff_self i _).mdifferentiableAt (by simp))
    he.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv, he.fderiv] at h
  rw [show (fun q : ℝ × ℂ => T i (q.1, Complex.exp q.2)) =
    T i ∘ fun q : ℝ × ℂ => (q.1, Complex.exp q.2) from rfl, h]
  exact (T.mfderiv_self_bijective i _).comp hAb

/-- **A link with a bundle of its exterior of degree one on the meridians has a binding function.**
Let `T` be a tube of a link of the 3-sphere, all components with the same orientation sign, whose
exterior is a smooth manifold with boundary, smoothly included and with smooth retractions.  If a
smooth surface bundle of the exterior over the circle has the same degree `1` or `-1` on all
meridians, the link has a binding function. -/
theorem Link.exists_isBindingFunction_of_isSmoothSurfaceBundle
    {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (hn : 0 < n) (T : Tube L)
    [ChartedSpace (EuclideanHalfSpace 3) ↥T.exterior] [IsManifold (𝓡∂ 3) ∞ ↥T.exterior]
    (hval : ContMDiff (𝓡∂ 3) (𝓡 3) ∞
      (Subtype.val : ↥T.exterior → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (hret : ∀ r : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ↥T.exterior,
      (∀ x : ↥T.exterior, r x = x) → ContMDiffOn (𝓡 3) (𝓡∂ 3) ∞ r T.exterior)
    {p : C(↥T.exterior, Circle)} (hp : Manifold3.IsSmoothSurfaceBundle p) {d : ℤ}
    (hd : d = 1 ∨ d = -1)
    (hdeg : ∀ i, ∃ θ : ℝ → ℝ, Continuous θ ∧ θ (2 * Real.pi) = θ 0 + d * (2 * Real.pi) ∧
      ∀ (s : ℝ) (h : T i (0, Complex.exp (s * Complex.I)) ∈ T.exterior),
        Circle.exp (θ s) = p ⟨_, h⟩)
    (hsign : ∀ i j, 0 < Tube.frameDet (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) (0, 0) *
      Tube.frameDet (fun p => (T j p : EuclideanSpace ℝ (Fin 4))) (0, 0)) :
    ∃ Φ, L.IsBindingFunction Φ := by
  classical
  obtain ⟨c, hcn, hcim, hcexp⟩ := exists_signedConj hd
  have hd0 : (d : ℝ) ≠ 0 := by rcases hd with rfl | rfl <;> simp
  set base : ↥T.exterior := ⟨T ⟨0, hn⟩ (0, 1), T.apply_mem_exterior_iff.2 (by simp)⟩
  set r : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ↥T.exterior := fun y => if h : y ∈ T.exterior
      then ⟨y, h⟩ else base with hr
  have hrx : ∀ x : ↥T.exterior, r x = x := fun x => by simp [hr, x.2]
  set P : (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℂ := fun y => c (p (r y) : ℂ) with hP
  have hpc : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ fun y => (p y : ℂ) :=
    Circle.contMDiff_of_trivializations (n := 3) (J := 𝓡∂ 2) fun b => by
      obtain ⟨F, i₁, i₂, -, e, he, hes, -⟩ := hp b
      exact ⟨F, i₁, i₂, e, he, hes⟩
  have hPon : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ P T.exterior :=
    (c.contMDiff.comp hpc).comp_contMDiffOn (hret r hrx)
  have hexp : ∀ i, MapsTo (fun q : ℝ × ℂ => T i (q.1, Complex.exp q.2)) {q | 0 ≤ q.2.re}
      T.exterior := fun i q hq => T.apply_mem_exterior_iff.2 (by
    rw [Complex.norm_exp]
    exact Real.one_le_exp hq)
  -- a curve in the exterior along which `P` turns
  have hcurve : ∀ x ∈ T.exterior, ∃ γ : ℝ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1), γ 0 = x ∧
      MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), γ s ∈ T.exterior) ∧
      ∃ δ : ℂ, (conj (P x) * δ).im ≠ 0 ∧ HasDerivAt (fun s => P (γ s)) δ 0 := fun x hx => by
    obtain ⟨F, _, _, _, e, hb, -, hes⟩ := hp (p ⟨x, hx⟩)
    have hxs : (⟨x, hx⟩ : ↥T.exterior) ∈ e.source := e.mem_source.2 hb
    set q : ℝ → Circle × F := fun s => (Circle.exp s * p ⟨x, hx⟩, (e ⟨x, hx⟩).2) with hq
    have hq0 : q 0 = e ⟨x, hx⟩ := Prod.ext (by simp [hq, e.coe_fst hxs]) rfl
    have hqs : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡∂ 2)) ∞ q :=
      ((contMDiff_mul_right (a := p ⟨x, hx⟩)).comp (contMDiff_circleExp.of_le le_top)).prodMk
        contMDiff_const
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), q s ∈ e.target :=
      hqs.continuous.continuousAt.preimage_mem_nhds
        (e.open_target.mem_nhds (hq0 ▸ e.toOpenPartialHomeomorph.map_source hxs))
    refine ⟨fun s => (e.toOpenPartialHomeomorph.symm (q s)).1, ?_, ?_,
      Eventually.of_forall fun s => (e.toOpenPartialHomeomorph.symm (q s)).2,
      c (Complex.I * p ⟨x, hx⟩), ?_, ?_⟩
    · simp only [hq0]
      rw [show e.toOpenPartialHomeomorph.symm (e ⟨x, hx⟩) = ⟨x, hx⟩ from
        e.toOpenPartialHomeomorph.left_inv hxs]
    · exact ((hval _).comp 0 (((hes _ hev.self_of_nhds).contMDiffAt
        (e.open_target.mem_nhds hev.self_of_nhds)).comp 0 (hqs 0))).mdifferentiableAt (by simp)
    · have hPx : P x = c (p ⟨x, hx⟩ : ℂ) := by simp [hP, hr, hx]
      rw [hPx, hcim, mul_left_comm, Complex.conj_mul', Circle.norm_coe]
      simpa using hd0
    · have h1 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * (p ⟨x, hx⟩ : ℂ))
          (Complex.I * p ⟨x, hx⟩) 0 := by
        simpa using ((((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const Complex.I).cexp).mul_const
          (p ⟨x, hx⟩ : ℂ)
      refine (c.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).congr_of_eventuallyEq ?_
      filter_upwards [hev] with s hs
      have hps : p (e.toOpenPartialHomeomorph.symm (q s)) = (q s).1 := by
        rw [← e.coe_fst (e.toOpenPartialHomeomorph.map_target hs)]
        exact congrArg Prod.fst (e.toOpenPartialHomeomorph.right_inv hs)
      simp only [hq] at hps
      simp only [hP, hrx, Function.comp_apply, hq]
      rw [hps, Circle.coe_mul, Circle.coe_exp]
  refine Link.exists_isBindingFunction_of_exteriorAngle hn T (P := P) hPon.continuousOn
    (fun x _ => (hcn _).trans (Circle.norm_coe _)) (hPon.mono fun x hx => ?_)
    (fun x hx => ?_) (fun i => ?_)
    (fun i q hq => ?_) (fun i => ?_) hsign
  · exact fun h => hx (by rw [T.closedTube_eq]; exact Or.inl h)
  · have hxe : x ∈ T.exterior := fun h => hx (by rw [T.closedTube_eq]; exact Or.inl h)
    obtain ⟨γ, hγ0, hγd, -, δ, hδ, hPd⟩ := hcurve x hxe
    have hPx : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) P (γ 0) := by
      rw [hγ0]
      have hn' : T.exterior ∈ 𝓝 x := mem_of_superset
        (T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx)
        fun y hy h => hy (by rw [T.closedTube_eq]; exact Or.inl h)
      exact ((hPon x hxe).contMDiffAt hn').mdifferentiableAt (by simp)
    subst hγ0
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ), ?_⟩
    have h := mfderiv_comp (0 : ℝ) hPx hγd
    rw [mfderiv_eq_fderiv, (show HasDerivAt (P ∘ γ) δ 0 from hPd).hasFDerivAt.fderiv] at h
    have e : mvfderiv (𝓡 3) P (γ 0) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ)) = δ :=
      ((congrArg (fun A : ℝ →L[ℝ] ℂ => A 1) h).symm).trans (one_smul ℝ δ)
    rw [e]
    exact hδ
  · exact contMDiffOn_iff_contDiffOn.1 (hPon.comp
      ((T.contMDiff_self i).comp (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk
        (contDiff_snd.cexp (𝕜 := ℝ))))).contMDiffOn (hexp i))
  · set f : ℝ × ℂ → (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun q => T i (q.1, Complex.exp
      q.2) with hf
    have hfs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f := (T.contMDiff_self i).comp
      (contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_snd.cexp (𝕜 := ℝ))))
    have hqC : q ∈ {q : ℝ × ℂ | 0 ≤ q.2.re} := show 0 ≤ q.2.re from hq.ge
    obtain ⟨g, hg0, hgs, hgr⟩ := Manifold.exists_contMDiffAt_rightInverse (by simp) (hfs q)
      (T.bijective_mfderiv_log i q)
    obtain ⟨γ, hγ0, hγd, hγe, δ, hδ, hPd⟩ := hcurve (f q) (hexp i hqC)
    have hσd : DifferentiableAt ℝ (fun s => g (γ s)) 0 :=
      mdifferentiableAt_iff_differentiableAt.1
        ((show MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (γ 0) from
          hγ0.symm ▸ hgs.mdifferentiableAt (by simp)).comp 0 hγd)
    have hσ0 : g (γ 0) = q := by rw [hγ0, hg0]
    have hfσ : ∀ᶠ s in 𝓝 (0 : ℝ), f (g (γ s)) = γ s :=
      (hγ0 ▸ hγd.continuousAt.tendsto).eventually hgr
    have hσC : ∀ᶠ s in 𝓝 (0 : ℝ), g (γ s) ∈ {q : ℝ × ℂ | 0 ≤ q.2.re} := by
      filter_upwards [hfσ, hγe] with s hs hse
      rw [← hs, hf] at hse
      have h1 := T.apply_mem_exterior_iff.1 hse
      rwa [Complex.norm_exp, Real.one_le_exp_iff] at h1
    have hσ' := hσd.hasDerivAt
    refine ⟨deriv (fun s => g (γ s)) 0, ?_, ?_⟩
    · refine IsLocalMin.hasDerivAt_eq_zero (f := fun s => (g (γ s)).2.re) (a := (0 : ℝ)) ?_ ?_
      · filter_upwards [hσC] with s hs
        rw [hσ0, hq]
        exact hs
      · exact (Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hσ'
    · have hb' : DifferentiableWithinAt ℝ (fun q => P (f q)) {q : ℝ × ℂ | 0 ≤ q.2.re}
          (g (γ 0)) := by
        rw [hσ0]
        exact ((contMDiffOn_iff_contDiffOn.1 (hPon.comp hfs.contMDiffOn (hexp i))).differentiableOn
          (by simp)) q hqC
      have h1 := hb'.hasFDerivWithinAt.comp_hasDerivAt (0 : ℝ) hσ' hσC
      have h2 : HasDerivAt (fun s => P (f (g (γ s)))) δ 0 :=
        hPd.congr_of_eventuallyEq (hfσ.mono fun s hs => congrArg P hs)
      have e := h1.unique h2
      rw [hσ0] at e
      rw [e]
      exact hδ
  · obtain ⟨θ, hθ, hθd, hθe⟩ := hdeg i
    refine ⟨fun s => (d : ℝ) * θ s, hθ.const_mul _, ?_, fun s => ?_⟩
    · rcases hd with rfl | rfl
      · simp [hθd]
      · simp [hθd]
        ring
    · have hs : T i (0, Complex.exp (s * Complex.I)) ∈ T.exterior :=
        T.apply_mem_exterior_iff.2 (by rw [Complex.norm_exp_ofReal_mul_I])
      rw [← hcexp, ← Circle.coe_exp (θ s), hθe s hs]
      simp [hP, hr, hs]

end Knot
