/-
Lemmas only: a sheet made linear near one of its crossings with the sutures.
-/
import Canon.Lemmas.FloerLinks.Detection.LinearisedFamily
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.CarriedSheet
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.SheetPath
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A sheet made linear near a crossing

Read in space through a diffeomorphism, a sheet crosses the sutures where the height, the sign and
the angle of its map have a regular common zero.  A path of sheets makes the angle, near such a
crossing, any linear map with the same derivative along the suture, and the crossings stay.

## Main results

* `FloerLinks.Lattice.exists_linearisedSheet`: the path of sheets.
* `FloerLinks.Lattice.exists_linearisedSheets`: the same at finitely many crossings at once.
-/

noncomputable section

open Set Metric Function Filter Topology Canon.Sutured
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A compactly supported family of maps of space, extended by zero, is smooth on the sphere. -/
theorem contMDiff_extend_toSphereThree {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : ℝ × Space → V} (hΨ : ContDiff ℝ ∞ Ψ) {K : Set Space} (hK : IsCompact K)
    (h0 : ∀ u z, z ∉ K → Ψ (u, z) = 0) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) :
    ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞
      fun p : ℝ × SphereThree => extend Canon.toSphereThree (fun z => Ψ (p.1, z)) 0 (e p.2) := by
  have hinj : Injective Canon.toSphereThree :=
    Canon.isOpenEmbedding_toSphereThree.injective
  intro p
  by_cases hp : e p.2 = SphereThree.northPole
  · refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    have hnot : e p.2 ∉ Canon.toSphereThree '' K := fun ⟨z, _, hz⟩ =>
      Canon.toSphereThree_ne_northPole z (hz.trans hp)
    filter_upwards [(e.continuous.comp continuous_snd).continuousAt.eventually
      ((hK.image Canon.continuous_toSphereThree).isClosed.isOpen_compl.mem_nhds hnot)] with q hq
    by_cases hr : ∃ z, Canon.toSphereThree z = e q.2
    · obtain ⟨z, hz⟩ := hr
      rw [← hz, hinj.extend_apply]
      exact h0 _ _ fun hzK => hq ⟨z, hzK, hz⟩
    · rw [extend_apply' _ _ _ hr]
      rfl
  · have hof : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × Space) ∞
        (fun q : ℝ × SphereThree => (q.1, Canon.ofSphereThree (e q.2))) p := by
      have he : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × SphereThree => e q.2 :=
        e.contMDiff.comp contMDiff_snd
      have hc : ContMDiffAt (𝓘(ℝ).prod (𝓡 3)) (𝓡 3) ∞
          (Canon.ofSphereThree ∘ fun q : ℝ × SphereThree => e q.2) p :=
        ContMDiffAt.comp p (Canon.contMDiffOn_ofSphereThree.contMDiffAt
          (isOpen_compl_singleton.mem_nhds hp)) he.contMDiffAt
      exact contMDiffAt_fst.prodMk_space hc
    refine (hΨ.contMDiff.contMDiffAt.comp p hof).congr_of_eventuallyEq ?_
    filter_upwards [(e.continuous.comp continuous_snd).continuousAt.eventually
      (isOpen_compl_singleton.mem_nhds hp)] with q (hq : e q.2 ≠ SphereThree.northPole)
    conv_lhs => rw [← Canon.toSphereThree_ofSphereThree hq, hinj.extend_apply]
    rfl

/-- A map on the sphere whose composite with a map from space has surjective derivative has
surjective derivative. -/
theorem surjective_mfderiv_of_surjective_fderiv {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : SphereThree → V} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ f) {π : Space → SphereThree}
    (hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π) {z : Space}
    (h : Surjective (fderiv ℝ (fun y => f (π y)) z)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) f (π z)) := by
  have h1 := mfderiv_comp z (hf.mdifferentiableAt (by simp)) (hπ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h1
  intro v
  obtain ⟨w, rfl⟩ := h v
  exact ⟨mfderiv (𝓡 3) (𝓡 3) π z w, (congrArg (fun T => T w) h1).symm⟩

variable {P : Piece SphereThree} {φ : SphereThree → ℂ}

/-- **A sheet made linear near a crossing with the sutures**, along a path of sheets with the same
crossings that changes it only in a given neighbourhood. -/
theorem exists_linearisedSheet (hs : P.IsSheet φ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    {y₀ : Space} (hH : P.height (e.symm (Canon.toSphereThree y₀)) = 0)
    (hS : P.sign (e.symm (Canon.toSphereThree y₀)) = 0)
    (h1 : φ (e.symm (Canon.toSphereThree y₀)) = 1) (A : Space →L[ℝ] ℝ)
    (hA : ∀ v, fderiv ℝ (fun z => P.height (e.symm (Canon.toSphereThree z))) y₀ v = 0 →
      fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y₀ v = 0 →
        A v = fderiv ℝ (fun z => (φ (e.symm (Canon.toSphereThree z))).im) y₀ v)
    {W : Set SphereThree} (hW : W ∈ 𝓝 (e.symm (Canon.toSphereThree y₀))) :
    ∃ Φ : ℝ → SphereThree → ℂ, P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      (∀ u x, x ∉ W → Φ u x = φ x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Φ u x ≠ φ x → 0 < (Φ u x).re) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.sutures, Φ u x = 1 ↔ φ x = 1) ∧
      ∀ᶠ z in 𝓝 y₀,
        Φ 1 (e.symm (Canon.toSphereThree z)) = Complex.exp (A (z - y₀) * Complex.I) := by
  classical
  set π := fun z => e.symm (Canon.toSphereThree z) with hπdef
  have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π := e.symm.contMDiff.comp Canon.contMDiff_toSphereThree
  set G := fun z => φ (π z) with hGdef
  have hG : ContDiff ℝ ∞ G := (Detection.comp_toSphereThree
    (hs.contMDiff.comp e.symm.contMDiff)).1
  have hHc : ContDiff ℝ ∞ fun z => P.height (π z) := (Detection.comp_toSphereThree
    (P.isCompactSide.contMDiff.comp e.symm.contMDiff)).1
  have hSc : ContDiff ℝ ∞ fun z => P.sign (π z) :=
    (Detection.comp_toSphereThree (P.contMDiff_sign.comp e.symm.contMDiff)).1
  set U := {z | 0 < (G z).re} ∩ π ⁻¹' (interior W ∩ P.filledᶜ) with hUdef
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp hG.continuous)).inter
    ((isOpen_interior.inter P.isClosed_filled.isOpen_compl).preimage hπ.continuous)
  have hG1 : G y₀ = 1 := h1
  have hy₀ : y₀ ∈ U := ⟨by simp [hG1], mem_interior_iff_mem_nhds.2 hW,
    fun hf => hs.ne_one_of_filled _ hf h1⟩
  have hslit : ∀ z ∈ U, G z ∈ Complex.slitPlane := fun z hz => Or.inl hz.1
  set θ := fun z => (Complex.log (G z)).im with hθdef
  set ρ := fun z => (Complex.log (G z)).re with hρdef
  have hlog : ContDiffOn ℝ ∞ (fun z => Complex.log (G z)) U := fun z hz =>
    (((Complex.contDiffAt_log (hslit z hz)).restrict_scalars ℝ).comp z
      hG.contDiffAt).contDiffWithinAt
  have hθ : ContDiffOn ℝ ∞ θ U := Complex.imCLM.contDiff.comp_contDiffOn hlog
  have hρ : ContDiffOn ℝ ∞ ρ U := Complex.reCLM.contDiff.comp_contDiffOn hlog
  have hdθ : fderiv ℝ θ y₀ = fderiv ℝ (fun z => (G z).im) y₀ := by
    have hd := (hG.differentiable (by simp) y₀).hasFDerivAt
    have hl : HasFDerivAt (fun z => Complex.log (G z)) (fderiv ℝ G y₀) y₀ := by
      have := (Complex.hasStrictFDerivAt_log_real (hslit y₀ hy₀)).hasFDerivAt.comp y₀ hd
      rwa [hG1, inv_one, one_smul, ContinuousLinearMap.one_def,
        ContinuousLinearMap.id_comp] at this
    exact (Complex.imCLM.hasFDerivAt.comp y₀ hl).fderiv.trans
      (Complex.imCLM.hasFDerivAt.comp y₀ hd).fderiv.symm
  have hbij : Bijective ((fderiv ℝ (fun z => P.height (π z)) y₀).prod
      ((fderiv ℝ (fun z => P.sign (π z)) y₀).prod (fderiv ℝ θ y₀))) := by
    have hsur := surjective_fderiv_comp_symm (f := fun u => (P.height u, P.sign u, (φ u).im))
      (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space
        (Complex.imCLM.contDiff.contMDiff.comp hs.contMDiff))) e
      (e.apply_symm_apply (Canon.toSphereThree y₀)).symm (hs.transverse_sutures _ hH hS h1)
    have hGi : ContDiff ℝ ∞ fun z => (G z).im := Complex.imCLM.contDiff.comp hG
    rw [show (fun z => (P.height (e.symm (Canon.toSphereThree z)),
        P.sign (e.symm (Canon.toSphereThree z)), (φ (e.symm (Canon.toSphereThree z))).im)) =
        fun z => (P.height (π z), P.sign (π z), (G z).im) from rfl,
      (hHc.differentiable (by simp) y₀).fderiv_prodMk
        ((hSc.prodMk hGi).differentiable (by simp) y₀),
      (hSc.differentiable (by simp) y₀).fderiv_prodMk (hGi.differentiable (by simp) y₀),
      ← hdθ] at hsur
    refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (((fderiv ℝ (fun z => P.height (π z)) y₀).prod
        ((fderiv ℝ (fun z => P.sign (π z)) y₀).prod (fderiv ℝ θ y₀)) :
          Space →L[ℝ] ℝ × ℝ × ℝ) : Space →ₗ[ℝ] ℝ × ℝ × ℝ))).2 hsur, hsur⟩
  obtain ⟨θ', R, hR, hsub, hθ', hoff, hlin, hball⟩ :=
    Detection.exists_linearisedFamily (F := fun z => P.height (π z))
      (S := fun z => P.sign (π z)) hU hHc.contDiffOn hSc.contDiffOn hθ hy₀ hH hS
      (by simp [hθdef, hG1]) hbij A (fun v hv hv' => (hA v hv hv').trans
        (congrArg (fun T : Space →L[ℝ] ℝ => T v) hdθ).symm)
      (univ_mem : univ ∈ 𝓝 y₀) one_pos
  let μ : ContDiffBump y₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  set Δ : ℝ × Space → ℂ := fun p =>
    if p.2 ∈ U then (p.1 : ℂ) * (((-(μ p.2 * ρ p.2) : ℝ) : ℂ) + ((θ' p.2 - θ p.2 : ℝ) : ℂ) *
      Complex.I) else 0 with hΔdef
  have hΔ0 : ∀ u z, z ∉ closedBall y₀ R → Δ (u, z) = 0 := fun u z hz => by
    have hμ : μ z = 0 := μ.zero_of_le_dist (le_of_lt (by simpa [dist_comm] using hz))
    simp [hΔdef, hμ, hoff z hz]
  have hΔ : ContDiff ℝ ∞ Δ := contDiff_iff_contDiffAt.2 fun p => by
    by_cases hp : p.2 ∈ U
    · have hev : ∀ᶠ q : ℝ × Space in 𝓝 p, q.2 ∈ U :=
        continuous_snd.continuousAt.eventually (hU.mem_nhds hp)
      have at' : ∀ {g : Space → ℝ}, ContDiffOn ℝ ∞ g U →
          ContDiffAt ℝ ∞ (fun q : ℝ × Space => g q.2) p := fun hg =>
        (hg.contDiffAt (hU.mem_nhds hp)).comp p contDiffAt_snd
      refine ContDiffAt.congr_of_eventuallyEq ?_ (hev.mono fun q hq => if_pos hq)
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p contDiffAt_fst).mul
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp p
          (((μ.contDiff.contDiffAt.comp p contDiffAt_snd).mul (at' hρ)).neg)).add
          ((Complex.ofRealCLM.contDiff.contDiffAt.comp p ((at' hθ').sub (at' hθ))).mul
            contDiffAt_const))
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (isClosed_closedBall.isOpen_compl.mem_nhds fun h => hp (hsub h).2)] with q hq
      exact hΔ0 q.1 q.2 hq
  set Φ : ℝ → SphereThree → ℂ := fun u x =>
    φ x * Complex.exp (extend Canon.toSphereThree (fun z => Δ (u, z)) 0 (e x)) with hΦdef
  have hπΦ : ∀ u z, Φ u (π z) = G z * Complex.exp (Δ (u, z)) := fun u z => by
    simp only [hΦdef, hπdef, hGdef, e.apply_symm_apply,
      Canon.isOpenEmbedding_toSphereThree.injective.extend_apply]
  -- off the ball nothing changes
  set K := π '' closedBall y₀ R
  have hK : IsClosed K := ((isCompact_closedBall _ _).image hπ.continuous).isClosed
  have hΦK : ∀ u x, x ∉ K → Φ u x = φ x := fun u x hx => by
    by_cases hr : ∃ z, Canon.toSphereThree z = e x
    · obtain ⟨z, hz⟩ := hr
      have hxz : π z = x := by rw [hπdef]; simp [hz]
      rw [← hxz, hπΦ, hΔ0 u z fun h => hx ⟨z, h, hxz⟩]
      simp [hGdef]
    · simp [hΦdef, extend_apply' _ _ _ hr]
  -- on the ball the map is an exponential
  have hexp : ∀ u, ∀ z ∈ U, G z * Complex.exp (Δ (u, z)) = Complex.exp
      ((((1 - u * μ z) * ρ z : ℝ) : ℂ) + (((1 - u) * θ z + u * θ' z : ℝ) : ℂ) * Complex.I) := by
    intro u z hz
    conv_lhs => rw [← Complex.exp_log (Complex.slitPlane_ne_zero (hslit z hz)),
      ← Complex.re_add_im (Complex.log (G z)), ← Complex.exp_add]
    congr 1
    simp only [hΔdef, hρdef, hθdef, if_pos hz]
    push_cast
    ring
  have hρ0 : ∀ z ∈ U, 0 ≤ P.height (π z) → ρ z = 0 := fun z hz hh => by
    simp [hρdef, hGdef, Complex.log_re, hs.norm_eq_one _ hh]
  have hone : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall y₀ R, 0 ≤ P.height (π z) →
      Φ u (π z) = 1 → (1 - u) * θ z + u * θ' z = 0 := fun u hu z hz hh h => by
    obtain ⟨hb, -, -⟩ := hball z hz u hu
    rw [hπΦ, hexp u z (hsub hz).2, hρ0 z (hsub hz).2 hh, mul_zero, Complex.ofReal_zero,
      zero_add] at h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
    have him := congrArg Complex.im hn
    simp at him
    rcases eq_or_ne n 0 with rfl | hn0
    · simpa using him
    · have h2 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      rw [him, abs_mul, abs_mul, abs_two, abs_of_pos Real.pi_pos] at hb
      nlinarith [Real.pi_gt_three]
  have hsmooth : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × SphereThree => Φ p.1 p.2 :=
    (contDiff_fst.mul contDiff_snd : ContDiff ℝ ∞ fun q : ℂ × ℂ => q.1 * q.2).contMDiff.comp
      ((hs.contMDiff.comp contMDiff_snd).prodMk_space (Complex.contDiff_exp.contMDiff.comp
        (contMDiff_extend_toSphereThree hΔ (isCompact_closedBall y₀ R) hΔ0 e)))
  have hΦu : ∀ u, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (Φ u) := fun u =>
    hsmooth.comp (contMDiff_const.prodMk contMDiff_id)
  -- the derivative of the three functions at a value one of a changed map
  have hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall y₀ R, 0 ≤ P.height (π z) →
      Φ u (π z) = 1 →
      Surjective (fderiv ℝ (fun y => (P.height (π y), P.sign (π y), (Φ u (π y)).im)) z) := by
    intro u hu z hz hh h
    have hzU := (hsub hz).2
    have hb0 := hone u hu z hz hh h
    have hda : DifferentiableAt ℝ (fun y => (1 - u * μ y) * ρ y) z :=
      ((differentiableAt_const _).sub ((μ.contDiff (n := ⊤).differentiable (by simp) z).const_mul
        u)).mul ((hρ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hzU))
    have hdb : DifferentiableAt ℝ (fun y => (1 - u) * θ y + u * θ' y) z :=
      (((hθ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hzU)).const_mul _).add
        (((hθ'.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hzU)).const_mul _)
    have hval : HasFDerivAt (fun y => (Φ u (π y)).im)
        (fderiv ℝ (fun y => (1 - u) * θ y + u * θ' y) z) z := by
      refine ((hda.hasFDerivAt.exp.mul hdb.hasFDerivAt.sin).congr_fderiv ?_).congr_of_eventuallyEq
        ((hU.eventually_mem hzU).mono fun y hy => ?_)
      · simp [hb0, hρ0 z hzU hh]
      · show (Φ u (π y)).im = _
        rw [hπΦ, hexp u y hy, Complex.exp_im]
        simp
    obtain ⟨-, hbj, -⟩ := hball z hz u hu
    have e1 := (hHc.differentiable (by simp) z).hasFDerivAt
    have e2 := (hSc.differentiable (by simp) z).hasFDerivAt
    rw [(e1.prodMk (e2.prodMk hdb.hasFDerivAt)).fderiv] at hbj
    rw [(e1.prodMk (e2.prodMk hval)).fderiv]
    exact hbj.2
  have hnear : ∀ u x, x ∉ K → (fun y => (Φ u y).im) =ᶠ[𝓝 x] fun y => (φ y).im := fun u x hx =>
    (hK.isOpen_compl.eventually_mem hx).mono fun y hy => by simp [hΦK u y hy]
  have hpathΦ : ∀ u ∈ Icc (0 : ℝ) 1, P.IsSheet (Φ u) := by
    intro u hu
    have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (Φ u y).im :=
      Complex.imCLM.contDiff.contMDiff.comp (hΦu u)
    have hall : ∀ z ∈ closedBall y₀ R, 0 ≤ P.height (π z) → Φ u (π z) = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
          (fun y => (P.height y, P.sign y, (Φ u y).im)) (π z)) := fun z hz hh h =>
      surjective_mfderiv_of_surjective_fderiv
        (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space him)) hπ
        (hder u hu z hz hh h)
    have hproj : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (T : ℝ × ℝ × ℝ →L[ℝ] V),
        Surjective T → ∀ z ∈ closedBall y₀ R, 0 ≤ P.height (π z) → Φ u (π z) = 1 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V)
          (fun y => T (P.height y, P.sign y, (Φ u y).im)) (π z)) := by
      intro V _ _ T hT z hz hh h
      have hd := (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space him)
        (π z)).mdifferentiableAt (by simp)
      have hc := mfderiv_comp (π z) T.differentiableAt.mdifferentiableAt hd
      rw [mfderiv_eq_fderiv, T.fderiv] at hc
      intro v
      obtain ⟨w, rfl⟩ := hT v
      obtain ⟨t, ht⟩ := hall z hz hh h w
      exact ⟨t, (congrArg (fun L => L t) hc).trans (congrArg T ht)⟩
    refine ⟨hΦu u, fun x hx => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx hσ h => ?_,
      fun x hx => ?_⟩
    · by_cases hxK : x ∈ K
      · obtain ⟨z, hz, rfl⟩ := hxK
        rw [hπΦ, hexp u z (hsub hz).2, hρ0 z (hsub hz).2 hx, mul_zero, Complex.ofReal_zero,
          zero_add, Complex.norm_exp_ofReal_mul_I]
      · rw [hΦK u x hxK]; exact hs.norm_eq_one x hx
    · by_cases hxK : x ∈ K
      · obtain ⟨z, hz, rfl⟩ := hxK
        intro h0
        obtain ⟨t, ht⟩ := hproj ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (fun r => ⟨(0, 0, r), rfl⟩) z hz hx h (1 : ℝ)
        exact (zero_ne_one (α := ℝ)) ((congrArg (fun L => L t) h0).symm.trans ht)
      · rw [(hnear u x hxK).mfderiv_eq]
        exact hs.regular x hx (hΦK u x hxK ▸ h)
    · by_cases hxK : x ∈ K
      · obtain ⟨z, hz, rfl⟩ := hxK
        exact hproj ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))
          (fun r => ⟨(r.1, 0, r.2), rfl⟩) z hz hx.ge h
      · rw [((EventuallyEq.refl _ P.height).prodMk (hnear u x hxK)).mfderiv_eq]
        exact hs.transverse x hx (hΦK u x hxK ▸ h)
    · by_cases hxK : x ∈ K
      · obtain ⟨z, hz, rfl⟩ := hxK
        exact hall z hz hx.ge h
      · rw [((EventuallyEq.refl _ P.height).prodMk
          ((EventuallyEq.refl _ P.sign).prodMk (hnear u x hxK))).mfderiv_eq]
        exact hs.transverse_sutures x hx hσ (hΦK u x hxK ▸ h)
    · rw [hΦK u x fun ⟨z, hz, he⟩ => (hsub hz).2.2.2 (show π z ∈ P.filled from he ▸ hx)]
      exact hs.ne_one_of_filled x hx
  have hΦ0 : Φ 0 = φ := funext fun x => by
    by_cases hr : ∃ z, Canon.toSphereThree z = e x
    · obtain ⟨z, hz⟩ := hr
      simp [hΦdef, ← hz, Canon.isOpenEmbedding_toSphereThree.injective.extend_apply, hΔdef]
    · simp [hΦdef, extend_apply' _ _ _ hr]
  refine ⟨Φ, ⟨hsmooth, hpathΦ⟩, hΦ0, fun u x hx => hΦK u x fun ⟨z, hz, he⟩ =>
    hx (he ▸ interior_subset (hsub hz).2.2.1), fun u hu x hx => ?_, fun u hu x hx => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ : x ∈ K := by_contra fun h => hx (hΦK u x h)
    obtain ⟨hb, -, -⟩ := hball z hz u hu
    rw [hπΦ, hexp u z (hsub hz).2, Complex.exp_re]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_self, add_zero, Complex.add_im,
      Complex.mul_im, mul_one, zero_add]
    obtain ⟨b1, b2⟩ := abs_le.1 hb
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩)
  · obtain ⟨hxh, hxs⟩ := hx
    by_cases hxK : x ∈ K
    swap
    · rw [hΦK u x hxK]
    obtain ⟨z, hz, rfl⟩ := hxK
    have hkey : ∀ t ∈ Icc (0 : ℝ) 1, Φ t (π z) = 1 → z = y₀ := fun t ht h =>
      (hball z hz t ht).2.2 hxh hxs (hone t ht z hz hxh.ge h)
    constructor
    · intro h
      rw [hkey u hu h]
      exact h1
    · intro h
      rw [hkey 0 ⟨le_rfl, zero_le_one⟩ (by rw [hΦ0]; exact h), hπΦ, hexp u y₀ hy₀]
      simp [hρdef, hθdef, hG1, hlin.self_of_nhds]
  · filter_upwards [hlin, hU.eventually_mem hy₀, μ.eventuallyEq_one] with z h2 h3 h4
    show Φ 1 (π z) = _
    rw [hπΦ, hexp 1 z h3, h2, h4]
    simp

/-- **A sheet made linear near finitely many crossings**, along a path of sheets with the same
crossings. -/
theorem exists_linearisedSheets (hs : P.IsSheet φ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    (Z : Finset Space) (A : Space → (Space →L[ℝ] ℝ))
    (hZ : ∀ y ∈ Z, P.height (e.symm (Canon.toSphereThree y)) = 0 ∧
      P.sign (e.symm (Canon.toSphereThree y)) = 0 ∧ φ (e.symm (Canon.toSphereThree y)) = 1 ∧
      ∀ v, fderiv ℝ (fun z => P.height (e.symm (Canon.toSphereThree z))) y v = 0 →
        fderiv ℝ (fun z => P.sign (e.symm (Canon.toSphereThree z))) y v = 0 →
          A y v = fderiv ℝ (fun z => (φ (e.symm (Canon.toSphereThree z))).im) y v)
    {W : Space → Set SphereThree} (hW : ∀ y ∈ Z, W y ∈ 𝓝 (e.symm (Canon.toSphereThree y))) :
    ∃ Φ : ℝ → SphereThree → ℂ, P.IsSheetPath Φ ∧ Φ 0 = φ ∧
      (∀ u x, (∀ y ∈ Z, x ∉ W y) → Φ u x = φ x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, Φ u x ≠ φ x → 0 < (Φ u x).re) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ P.sutures, Φ u x = 1 ↔ φ x = 1) ∧
      ∀ y ∈ Z, ∀ᶠ z in 𝓝 y,
        Φ 1 (e.symm (Canon.toSphereThree z)) = Complex.exp (A y (z - y) * Complex.I) := by
  classical
  set π := fun z => e.symm (Canon.toSphereThree z) with hπdef
  have hinj : Injective π :=
    e.symm.injective.comp Canon.isOpenEmbedding_toSphereThree.injective
  obtain ⟨V, hV, hVd⟩ := (Z.finite_toSet.image π).t2_separation
  have hC : ∀ y ∈ Z, ∃ C ∈ 𝓝 (π y), IsClosed C ∧ C ⊆ W y ∩ V (π y) := fun y hy =>
    exists_mem_nhds_isClosed_subset (inter_mem (hW y hy) ((hV (π y)).2.mem_nhds (hV (π y)).1))
  choose C hC hCc hCs using hC
  have hdisj : ∀ y (hy : y ∈ Z) y' (hy' : y' ∈ Z), ∀ x, x ∈ C y hy → x ∈ C y' hy' → y = y' :=
    fun y hy y' hy' x hx hx' => by
      by_contra hne
      exact Set.disjoint_left.1 (hVd (mem_image_of_mem π hy) (mem_image_of_mem π hy')
        (hinj.ne hne)) (hCs y hy hx).2 (hCs y' hy' hx').2
  choose Ψ hΨ hΨ0 hΨoff hΨre hΨsut hΨlin using fun y : Z => exists_linearisedSheet hs e
    (hZ y.1 y.2).1 (hZ y.1 y.2).2.1 (hZ y.1 y.2).2.2.1 (A y.1) (hZ y.1 y.2).2.2.2 (hC y.1 y.2)
  set Φ : ℝ → SphereThree → ℂ := fun u x => φ x + ∑ y : Z, (Ψ y u x - φ x) with hΦ
  have hone : ∀ (y : Z) u x, (∀ y' : Z, y' ≠ y → x ∉ C y'.1 y'.2) → Φ u x = Ψ y u x := by
    intro y u x h
    simp only [hΦ]
    rw [Finset.sum_eq_single y (fun y' _ hy' => sub_eq_zero.2 (hΨoff y' u x (h y' hy')))
      (fun h => absurd (Finset.mem_univ y) h)]
    ring
  have hnone : ∀ u x, (∀ y : Z, x ∉ C y.1 y.2) → Φ u x = φ x := fun u x h => by
    simp only [hΦ]
    rw [Finset.sum_eq_zero fun y _ => sub_eq_zero.2 (hΨoff y u x (h y)), add_zero]
  -- near every point the path is one of the paths or constant
  have hcase : ∀ x, (∃ y : Z, ∀ᶠ w in 𝓝 x, ∀ u, Φ u w = Ψ y u w) ∨
      ∀ᶠ w in 𝓝 x, ∀ u, Φ u w = φ w := by
    intro x
    by_cases h : ∃ y : Z, x ∈ C y.1 y.2
    · obtain ⟨y, hy⟩ := h
      refine Or.inl ⟨y, ?_⟩
      have hev : ∀ᶠ w in 𝓝 x, ∀ y' : Z, y' ≠ y → w ∉ C y'.1 y'.2 := by
        refine eventually_all.2 fun y' => ?_
        by_cases hy' : y' = y
        · exact Eventually.of_forall fun w h => absurd hy' h
        · exact ((hCc y'.1 y'.2).isOpen_compl.eventually_mem fun hx' => hy'
            (Subtype.ext (hdisj _ y'.2 _ y.2 x hx' hy))).mono fun w hw _ => hw
      exact hev.mono fun w hw u => hone y u w hw
    · refine Or.inr ?_
      have hev : ∀ᶠ w in 𝓝 x, ∀ y : Z, w ∉ C y.1 y.2 := eventually_all.2 fun y =>
        (hCc y.1 y.2).isOpen_compl.eventually_mem fun hx => h ⟨y, hx⟩
      exact hev.mono fun w hw u => hnone u w hw
  have hlocal : ∀ u x, u ∈ Icc (0 : ℝ) 1 → ∃ ψ, P.IsSheet ψ ∧ ∀ᶠ w in 𝓝 x, Φ u w = ψ w :=
    fun u x hu => (hcase x).elim (fun ⟨y, hy⟩ => ⟨Ψ y u, (hΨ y).isSheet u hu,
      hy.mono fun w hw => hw u⟩) fun h => ⟨φ, hs, h.mono fun w hw => hw u⟩
  have him : ∀ {u x} {ψ : SphereThree → ℂ}, (∀ᶠ w in 𝓝 x, Φ u w = ψ w) →
      (fun w => (Φ u w).im) =ᶠ[𝓝 x] fun w => (ψ w).im :=
    fun h => h.mono fun w hw => congrArg Complex.im hw
  refine ⟨Φ, ⟨fun p => ?_, fun u hu => ⟨fun x => ?_, fun x hx => ?_, fun x hx h => ?_,
    fun x hx h => ?_, fun x hx hσ h => ?_, fun x hx => ?_⟩⟩, ?_, fun u x hx =>
      hnone u x fun y hy => hx y.1 y.2 (hCs y.1 y.2 hy).1, fun u hu x hx => ?_,
    fun u hu x hx => ?_, fun y hy => ?_⟩
  · rcases hcase p.2 with ⟨y, hy⟩ | hy
    · exact ((hΨ y).contMDiff p).congr_of_eventuallyEq
        ((continuous_snd.continuousAt.eventually hy).mono fun q hq => hq q.1)
    · exact ((hs.contMDiff.comp contMDiff_snd) p).congr_of_eventuallyEq
        ((continuous_snd.continuousAt.eventually hy).mono fun q hq => hq q.1)
  · obtain ⟨ψ, hψ, he⟩ := hlocal u x hu
    exact (hψ.contMDiff x).congr_of_eventuallyEq he
  · obtain ⟨ψ, hψ, he⟩ := hlocal u x hu
    rw [he.self_of_nhds]; exact hψ.norm_eq_one x hx
  · obtain ⟨ψ, hψ, he⟩ := hlocal u x hu
    rw [(him he).mfderiv_eq]
    exact hψ.regular x hx (he.self_of_nhds ▸ h)
  · obtain ⟨ψ, hψ, he⟩ := hlocal u x hu
    rw [((EventuallyEq.refl _ P.height).prodMk (him he)).mfderiv_eq]
    exact hψ.transverse x hx (he.self_of_nhds ▸ h)
  · obtain ⟨ψ, hψ, he⟩ := hlocal u x hu
    rw [((EventuallyEq.refl _ P.height).prodMk
      ((EventuallyEq.refl _ P.sign).prodMk (him he))).mfderiv_eq]
    exact hψ.transverse_sutures x hx hσ (he.self_of_nhds ▸ h)
  · obtain ⟨ψ, hψ, he⟩ := hlocal u x hu
    rw [he.self_of_nhds]; exact hψ.ne_one_of_filled x hx
  · funext x
    simp [hΦ, hΨ0]
  · rcases hcase x with ⟨y, hy⟩ | hy
    · rw [hy.self_of_nhds u] at hx ⊢
      exact hΨre y u hu x hx
    · exact absurd (hy.self_of_nhds u) hx
  · rcases hcase x with ⟨y, hy⟩ | hy
    · rw [hy.self_of_nhds u]
      exact hΨsut y u hu x hx
    · rw [hy.self_of_nhds u]
  · have hπc : ContinuousAt π y :=
      (e.symm.continuous.comp Canon.continuous_toSphereThree).continuousAt
    filter_upwards [hΨlin ⟨y, hy⟩, hπc.eventually_mem (hC y hy)] with z hz hzC
    exact (hone ⟨y, hy⟩ 1 (π z) fun y' hne hy' =>
      hne (Subtype.ext (hdisj _ y'.2 _ hy (π z) hy' hzC))).trans hz

end FloerLinks.Lattice

end
