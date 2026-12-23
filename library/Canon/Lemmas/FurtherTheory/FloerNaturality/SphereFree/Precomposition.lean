/-
Smooth families of complex structures moved by diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.MarkedSurface
import Canon.Lemmas.FloerAnalysis.SurfaceJacobian

/-!
# Complex structures moved by diffeomorphisms

A smooth family of complex structures stays smooth when each of them is moved by a member of a
smooth family of orientation preserving diffeomorphisms.

## Main results

* `FurtherTheory.FloerNaturality.IsSurfaceFamily.precomp`: families moved by diffeomorphisms.
* `FurtherTheory.FloerNaturality.MarkedSurface.isSurfaceFamily_const`: constant families.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter FloerAnalysis FloerAnalysis.Beltrami

noncomputable section

namespace FurtherTheory.FloerNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {R : P → Type*} [∀ b, TopologicalSpace (R b)] [∀ b, ChartedSpace ℂ (R b)]
  {B : Set P} {h : ∀ b, S' ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R b}

/-- The parts of a composite of real-linear maps of the plane. -/
theorem dz_dbar_comp {L M N : ℂ →L[ℝ] ℂ} {μ : ℂ} (h : ∀ v, L v = M (N v))
    (hM : dbarMap M = μ * dzMap M) :
    dzMap L = dzMap M * (dzMap N + μ * conj (dbarMap N)) ∧
      dbarMap L = dzMap M * (dbarMap N + μ * conj (dzMap N)) :=
  dz_dbar_of_eq fun v => by
    rw [h, map_eq_dz_add_dbar M, map_eq_dz_add_dbar N, hM]
    simp only [map_add, map_mul, Complex.conj_conj]
    ring

/-- **A smooth family of complex structures moved by a smooth family of diffeomorphisms is
smooth.** -/
theorem IsSurfaceFamily.precomp (hh : IsSurfaceFamily B h)
    {ψ : P → S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S'}
    (hψ : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ (fun q : P × S => ψ q.1 q.2) (B ×ˢ univ))
    (hdet : ∀ b ∈ B, IsOrientationPreservingOn (ψ b) univ) :
    IsSurfaceFamily B fun b => (ψ b).trans (h b) := by
  have hd : ∀ b ∈ B, ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((ψ b).trans (h b)) p : ℂ →L[ℝ] ℂ).det :=
    fun b hb p => by
      have h1 := det_mfderiv_comp (g := h b) (f := ψ b) (x := p)
        (((h b).contMDiff _).mdifferentiableAt (by simp))
        (((ψ b).contMDiff _).mdifferentiableAt (by simp))
      exact (mul_pos (hh.det_pos b hb _) (hdet b hb p (mem_univ p))).trans_eq h1.symm
  refine .of_coefficient hd fun p₀ => ?_
  set φ := chartAt ℂ p₀ with hφ
  set L : P × ℂ → ℂ →L[ℝ] ℂ := fun x =>
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ((ψ x.1).trans (h x.1) ∘ φ.symm) x.2 with hL
  have hLdet : ∀ x ∈ B ×ˢ φ.target, ‖dbarMap (L x)‖ < ‖dzMap (L x)‖ := fun x hx =>
    norm_dbarMap_lt (IsSurfaceFamily.det_mfderiv_comp_symm_pos
      (h := fun b => (ψ b).trans (h b)) (hd x.1 hx.1) p₀ hx.2).2
  refine ⟨fun x => dbarMap (L x) / dzMap (L x), ?_, fun b hb z hz => ?_⟩
  · rintro ⟨b₀, z₀⟩ hx₀
    set q₀ := ψ b₀ (φ.symm z₀) with hq₀
    set φ₁ := chartAt ℂ q₀ with hφ₁
    obtain ⟨μ, hμ, hbel⟩ := hh.exists_coefficient q₀
    set F : P × ℂ → ℂ := fun x => φ₁ (ψ x.1 (φ.symm x.2)) with hF
    have hsymm : ContMDiffWithinAt 𝓘(ℝ, P × ℂ) (𝓘(ℝ, P).prod 𝓘(ℝ, ℂ)) ∞
        (fun x : P × ℂ => (x.1, φ.symm x.2)) (B ×ˢ φ.target) (b₀, z₀) :=
      (contDiff_fst.contMDiff.contMDiffAt.contMDiffWithinAt).prodMk
        (((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p₀)).contMDiffAt
          (φ.open_target.mem_nhds hx₀.2)).comp (b₀, z₀)
            contDiff_snd.contMDiff.contMDiffAt).contMDiffWithinAt
    have hψφ : ContMDiffWithinAt 𝓘(ℝ, P × ℂ) 𝓘(ℝ, ℂ) ∞
        (fun x : P × ℂ => ψ x.1 (φ.symm x.2)) (B ×ˢ φ.target) (b₀, z₀) :=
      ContMDiffWithinAt.comp (g := fun q : P × S => ψ q.1 q.2)
        (f := fun x : P × ℂ => (x.1, φ.symm x.2)) (b₀, z₀)
        (hψ (b₀, φ.symm z₀) ⟨hx₀.1, mem_univ _⟩) hsymm fun x hx => ⟨hx.1, mem_univ _⟩
    have hFs : ContDiffWithinAt ℝ ∞ F (B ×ˢ φ.target) (b₀, z₀) :=
      contMDiffWithinAt_iff_contDiffWithinAt.1 (ContMDiffAt.comp_contMDiffWithinAt (g := φ₁)
        (b₀, z₀) ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
          (φ₁.open_source.mem_nhds (mem_chart_source ℂ q₀))) hψφ)
    set N : P × ℂ → ℂ →L[ℝ] ℂ := fun x => fderivWithin ℝ (fun w => F (x.1, w)) φ.target x.2
    have hN : ContDiffWithinAt ℝ ∞ N (B ×ˢ φ.target) (b₀, z₀) := by
      refine ContDiffWithinAt.fderivWithin (f := fun (x : P × ℂ) w => F (x.1, w)) (n := ∞) ?_
        contDiffWithinAt_snd φ.open_target.uniqueDiffOn (by simp) hx₀ fun x hx => hx.2
      exact ContDiffWithinAt.comp (g := F) ((b₀, z₀), z₀) hFs
        (contDiff_fst.fst.prodMk contDiff_snd).contDiffWithinAt fun x hx => ⟨hx.1.1, hx.2⟩
    have key : ∀ᶠ x in 𝓝[B ×ˢ φ.target] (b₀, z₀), F x ∈ φ₁.target ∧
        ∃ M : ℂ →L[ℝ] ℂ, (∀ v, L x v = M (N x v)) ∧ dbarMap M = μ (x.1, F x) * dzMap M := by
      filter_upwards [hψφ.continuousWithinAt.eventually (φ₁.open_source.mem_nhds
        (mem_chart_source ℂ q₀)), self_mem_nhdsWithin] with x hx hxB
      obtain ⟨hMd, -, -, hM⟩ := hbel x.1 hxB.1 (F x) (φ₁.map_source hx)
      refine ⟨φ₁.map_source hx, _, fun v => ?_, hM⟩
      have hsymm' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm x.2 :=
        mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ p₀) hxB.2
      have hg : ContinuousAt (fun w => ψ x.1 (φ.symm w)) x.2 :=
        (ψ x.1).continuous.continuousAt.comp (φ.continuousAt_symm hxB.2)
      have hFd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w => F (x.1, w)) x.2 :=
        MDifferentiableAt.comp (g := φ₁) x.2 (mdifferentiableAt_atlas (chart_mem_atlas ℂ q₀) hx)
          ((((ψ x.1).contMDiff _).mdifferentiableAt (by simp)).comp x.2 hsymm')
      have hev : (ψ x.1).trans (h x.1) ∘ φ.symm =ᶠ[𝓝 x.2]
          (h x.1 ∘ φ₁.symm) ∘ fun w => F (x.1, w) := by
        filter_upwards [hg.eventually_mem (φ₁.open_source.mem_nhds hx)] with w hw
        exact congrArg (h x.1) (φ₁.left_inv hw).symm
      have h1 := mfderiv_comp x.2 hMd hFd
      rw [← hev.mfderiv_eq, mfderiv_eq_fderiv, ← fderivWithin_of_isOpen φ.open_target hxB.2] at h1
      exact ContinuousLinearMap.ext_iff.1 h1 v
    have hμF : ContDiffWithinAt ℝ ∞ (fun x => μ (x.1, F x)) (B ×ˢ φ.target) (b₀, z₀) :=
      ContDiffWithinAt.comp_of_preimage_mem_nhdsWithin (g := μ) (f := fun x => (x.1, F x))
        (b₀, z₀) (hμ (b₀, F (b₀, z₀)) ⟨hx₀.1, φ₁.map_source (mem_chart_source ℂ q₀)⟩)
        (contDiffWithinAt_fst.prodMk hFs)
        (by filter_upwards [key, self_mem_nhdsWithin] with x hx hxB using ⟨hxB.1, hx.1⟩)
    have hdz : ContDiffWithinAt ℝ ∞ (fun x => dzMap (N x)) (B ×ˢ φ.target) (b₀, z₀) :=
      ((hN.clm_apply contDiffWithinAt_const).sub
        (contDiffWithinAt_const.mul (hN.clm_apply contDiffWithinAt_const))).div_const 2
    have hdb : ContDiffWithinAt ℝ ∞ (fun x => dbarMap (N x)) (B ×ˢ φ.target) (b₀, z₀) :=
      ((hN.clm_apply contDiffWithinAt_const).add
        (contDiffWithinAt_const.mul (hN.clm_apply contDiffWithinAt_const))).div_const 2
    have hconj : ∀ {f : P × ℂ → ℂ}, ContDiffWithinAt ℝ ∞ f (B ×ˢ φ.target) (b₀, z₀) →
        ContDiffWithinAt ℝ ∞ (fun x => conj (f x)) (B ×ˢ φ.target) (b₀, z₀) := fun hf =>
      Complex.conjCLE.contDiff.contDiffAt.comp_contDiffWithinAt (b₀, z₀) hf
    have hform : ∀ᶠ x in 𝓝[B ×ˢ φ.target] (b₀, z₀), dbarMap (L x) / dzMap (L x) =
        (dbarMap (N x) + μ (x.1, F x) * conj (dzMap (N x))) *
          (dzMap (N x) + μ (x.1, F x) * conj (dbarMap (N x)))⁻¹ := by
      filter_upwards [key, self_mem_nhdsWithin] with x ⟨_, M, hM, hMb⟩ hx
      obtain ⟨h1, h2⟩ := dz_dbar_comp hM hMb
      have hne := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hLdet x hx))
      rw [h1] at hne
      rw [h1, h2, mul_div_mul_left _ _ (left_ne_zero_of_mul hne), div_eq_mul_inv]
    refine ContDiffWithinAt.congr_of_eventuallyEq ((hdb.add (hμF.mul (hconj hdz))).mul
      ((hdz.add (hμF.mul (hconj hdb))).inv ?_)) hform (hform.self_of_nhdsWithin hx₀)
    obtain ⟨-, M, hM, hMb⟩ := key.self_of_nhdsWithin hx₀
    have hne := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hLdet _ hx₀))
    rw [(dz_dbar_comp hM hMb).1] at hne
    exact right_ne_zero_of_mul hne
  · have h1 := hLdet (b, z) ⟨hb, hz⟩
    have hne := norm_pos_iff.1 ((norm_nonneg _).trans_lt h1)
    refine ⟨?_, (div_mul_cancel₀ _ hne).symm⟩
    rw [norm_div]
    exact (div_lt_one (norm_pos_iff.2 hne)).2 h1

namespace MarkedSurface

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- The constant family of a surface itself. -/
theorem isSurfaceFamily_refl (B : Set P) : IsSurfaceFamily B fun _ => (refl S).map where
  det_pos _ _ p := (refl S).isOrientationPreservingOn p (mem_univ p)
  exists_structure p₀ := by
    refine ⟨fun _ => Complex.I, contDiffOn_const, fun b _ z hz => ?_⟩
    obtain ⟨-, c, -, hc⟩ := exists_mfderiv_chart_symm p₀ hz
    refine (hc _).trans ((mul_comm _ _).trans (congrArg (Complex.I * ·) ?_))
    exact ((hc 1).trans (mul_one c)).symm

/-- A constant family is smooth. -/
theorem isSurfaceFamily_const (X : MarkedSurface S) (B : Set P) :
    IsSurfaceFamily B fun _ => X.map :=
  (isSurfaceFamily_refl (S := X.Carrier) B).precomp (ψ := fun _ => X.map)
    (X.map.contMDiff.comp contMDiff_snd).contMDiffOn fun _ _ => X.isOrientationPreservingOn

/-- A marked surface with the marking moved by an orientation preserving diffeomorphism. -/
def precomp (X : MarkedSurface S') (ψ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S')
    (hψ : IsOrientationPreservingOn ψ univ) : MarkedSurface S where
  Carrier := X.Carrier
  map := ψ.trans X.map
  isOrientationPreservingOn p _ :=
    (mul_pos (X.isOrientationPreservingOn _ (mem_univ _)) (hψ p (mem_univ p))).trans_eq
      (det_mfderiv_comp ((X.map.contMDiff _).mdifferentiableAt (by simp))
        ((ψ.contMDiff _).mdifferentiableAt (by simp))).symm

end MarkedSurface

end FurtherTheory.FloerNaturality
