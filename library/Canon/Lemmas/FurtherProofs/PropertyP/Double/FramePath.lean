/-
Maps that carry a frame to another one up to a path of frames.
-/
import Canon.Lemmas.Manifold.FrameCoeff
import Canon.Lemmas.Manifold.ExpFrame
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Frames and local diffeomorphisms

A local diffeomorphism carries a frame to fields which can be compared with a frame of the target.
Up to a path of invertible matrices the result does not change under isotopies.

## Main definitions and results

* `FurtherProofs.PropertyP.CarriesFrame g e F`: the map `g` carries `e` to `F`, up to a path.
* `FurtherProofs.PropertyP.CarriesFrame.comp`
* `FurtherProofs.PropertyP.CarriesFrame.of_isotopy`
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The map `g` carries the frame `e` to the frame `F`, up to a path of invertible matrices that
begins with the identity. -/
def CarriesFrame (g : M → N) (e : ι → (x : M) → TangentSpace I x)
    (F : ι → (y : N) → TangentSpace J y) : Prop :=
  ∃ B : ℝ × M → Matrix ι ι ℝ, (∀ i j, ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun q => B q i j) ∧
    (∀ q, (B q).det ≠ 0) ∧ (∀ x, B (0, x) = 1) ∧
    ∀ i x, mfderiv I J g x (e i x) = ∑ j, B (1, x) i j • F j (g x)

namespace CarriesFrame

variable {e : ι → (x : M) → TangentSpace I x} {F : ι → (y : N) → TangentSpace J y}
  {G : ι → (z : P) → TangentSpace K z} {g : M → N}

/-- Compositions. -/
theorem comp {k : N → P} (hk : CarriesFrame k F G) (hg : CarriesFrame g e F)
    (hk' : ContMDiff J K ∞ k) (hg' : ContMDiff I J ∞ g) : CarriesFrame (k ∘ g) e G := by
  obtain ⟨C, hC, hC', hC0, hC1⟩ := hk
  obtain ⟨B, hB, hB', hB0, hB1⟩ := hg
  refine ⟨fun q => B q * C (q.1, g q.2), fun i j => ?_, fun q => ?_, fun x => ?_, fun i x => ?_⟩
  · simp only [Matrix.mul_apply]
    exact ContMDiff.sum fun l _ => (hB i l).mul
      ((hC l j).comp (contMDiff_fst.prodMk (hg'.comp contMDiff_snd)))
  · rw [Matrix.det_mul]
    exact mul_ne_zero (hB' q) (hC' _)
  · show B (0, x) * C (0, g x) = 1
    rw [hB0, hC0, one_mul]
  · rw [mfderiv_comp_apply x (hk'.mdifferentiableAt (by simp)) (hg'.mdifferentiableAt (by simp)),
      hB1, map_sum]
    simp only [map_smul, hC1, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm

/-- **Isotopies.**  The last map of an isotopy carries the frame to the same one as the first. -/
theorem of_isotopy [IsManifold I ∞ M] [IsManifold J ∞ N] (he : IsLocalFrameOn I E ∞ e univ)
    (hF : IsLocalFrameOn J E' ∞ F univ) {ψ : ℝ × M → N} (hψ : ContMDiff (𝓘(ℝ).prod I) J ∞ ψ)
    (h0 : ∀ i x, mfderiv I J (fun x => ψ (0, x)) x (e i x) = F i (ψ (0, x)))
    (hinj : ∀ t x, Function.Injective (mfderiv I J (fun x => ψ (t, x)) x)) :
    CarriesFrame (fun x => ψ (1, x)) e F := by
  have hslice : ∀ (q : ℝ × M) (v : TangentSpace I q.2),
      mfderiv I J (fun x => ψ (q.1, x)) q.2 v = mfderiv (𝓘(ℝ).prod I) J ψ q (0, v) := fun q v => by
    have h1 : MDifferentiableAt I (𝓘(ℝ).prod I) (fun x : M => (q.1, x)) q.2 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h2 := mfderiv_comp_apply q.2 (hψ.mdifferentiableAt (by simp) :
      MDifferentiableAt (𝓘(ℝ).prod I) J ψ (q.1, q.2)) h1 v
    rw [mfderiv_prod_right] at h2
    exact h2
  have hsum : ∀ i (q : ℝ × M), mfderiv I J (fun x => ψ (q.1, x)) q.2 (e i q.2) =
      ∑ j, hF.coeff j (ψ q) (mfderiv I J (fun x => ψ (q.1, x)) q.2 (e i q.2)) • F j (ψ q) :=
    fun i q => hF.coeff_sum_eq (fun _ => mfderiv I J (fun x => ψ (q.1, x)) q.2 (e i q.2))
      (mem_univ (ψ q))
  refine ⟨fun q => Matrix.of fun i j => hF.coeff j (ψ q)
    (mfderiv I J (fun x => ψ (q.1, x)) q.2 (e i q.2)), fun i j => ?_, fun q hq => ?_, fun x => ?_,
    fun i x => hsum i (1, x)⟩
  · have h1 : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I).tangent ∞
        fun q : ℝ × M => (⟨q, (0, e i q.2)⟩ : TangentBundle (𝓘(ℝ).prod I) (ℝ × M)) := by
      refine contMDiff_equivTangentBundleProd_symm.comp ((?_ :
        ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℝ).tangent ∞
          fun q : ℝ × M => (⟨q.1, 0⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ)).prodMk
        ((contMDiffOn_univ.1 (he.contMDiffOn i)).comp contMDiff_snd :
          ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
            fun q : ℝ × M => (⟨q.2, e i q.2⟩ : TangentBundle I M)))
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace 𝓘(ℝ, ℝ) : ℝ → Type _)).comp contMDiff_fst
    have h2 := (contMDiff_frame_coeff_totalSpace hF).comp
      ((hψ.contMDiff_tangentMap (m := ∞) le_rfl).comp h1)
    refine (contMDiff_pi_space.1 h2 j).congr fun q => ?_
    exact congrArg (hF.coeff j (ψ q)) (hslice q (e i q.2))
  · obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hq
    refine hc (funext fun i => ?_)
    refine Fintype.linearIndependent_iff.1 (he.linearIndependent (mem_univ q.2)) c
      (hinj q.1 q.2 ?_) i
    rw [map_sum, map_zero]
    have h1 : ∀ j, ∑ i, c i * hF.coeff j (ψ q)
        (mfderiv I J (fun x => ψ (q.1, x)) q.2 (e i q.2)) = 0 := fun j => congrFun hc0 j
    calc ∑ i, mfderiv I J (fun x => ψ (q.1, x)) q.2 (c i • e i q.2)
        = ∑ i, c i • ∑ j, hF.coeff j (ψ q)
            (mfderiv I J (fun x => ψ (q.1, x)) q.2 (e i q.2)) • F j (ψ q) :=
          Finset.sum_congr rfl fun i _ => by rw [map_smul, ← hsum]
      _ = ∑ j, (∑ i, c i * hF.coeff j (ψ q)
            (mfderiv I J (fun x => ψ (q.1, x)) q.2 (e i q.2))) • F j (ψ q) := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = 0 := by simp only [h1, zero_smul, Finset.sum_const_zero]
  · ext i j
    show hF.coeff j (ψ (0, x)) (mfderiv I J (fun x => ψ (0, x)) x (e i x)) = _
    rw [h0, hF.coeff_self (mem_univ _), Matrix.one_apply]

/-- If the segments between the images of the frame and the new one consist of frames, then the map
carries one to the other. -/
theorem of_segment [IsManifold I ∞ M] [IsManifold J ∞ N] (he : IsLocalFrameOn I E ∞ e univ)
    (hF : IsLocalFrameOn J E' ∞ F univ) (hg : ContMDiff I J ∞ g)
    (h : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, ∀ c : ι → ℝ,
      ∑ i, c i • ((1 - t) • F i (g x) + t • mfderiv I J g x (e i x)) = 0 → c = 0) :
    CarriesFrame g e F := by
  let C : M → Matrix ι ι ℝ := fun x =>
    Matrix.of fun i j => hF.coeff j (g x) (mfderiv I J g x (e i x))
  have hsum : ∀ i x, mfderiv I J g x (e i x) = ∑ j, C x i j • F j (g x) := fun i x =>
    hF.coeff_sum_eq (fun _ => mfderiv I J g x (e i x)) (mem_univ (g x))
  have hC : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => C x i j := fun i j =>
    contMDiff_pi_space.1 ((contMDiff_frame_coeff_totalSpace hF).comp
      ((hg.contMDiff_tangentMap (m := ∞) le_rfl).comp (contMDiffOn_univ.1 (he.contMDiffOn i)))) j
  refine ⟨fun q => Matrix.of fun i j => (1 - Real.smoothTransition q.1) * (if i = j then 1 else 0) +
    Real.smoothTransition q.1 * C q.2 i j, fun i j => ?_, fun q hq => ?_, fun x => ?_,
    fun i x => ?_⟩
  · have h1 : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ fun q : ℝ × M => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub h1).mul contMDiff_const).add (h1.mul ((hC i j).comp contMDiff_snd))
  · obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hq
    refine hc (h q.2 (Real.smoothTransition q.1)
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩ c ?_)
    have h1 : ∀ j, ∑ i, c i * ((1 - Real.smoothTransition q.1) * (if i = j then 1 else 0) +
        Real.smoothTransition q.1 * C q.2 i j) = 0 := fun j => congrFun hc0 j
    calc _ = ∑ i, c i • ∑ j, ((1 - Real.smoothTransition q.1) * (if i = j then 1 else 0) +
            Real.smoothTransition q.1 * C q.2 i j) • F j (g q.2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hsum]
          simp only [add_smul, Finset.sum_add_distrib, mul_smul, Finset.smul_sum, ite_smul,
            one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_ite, smul_zero]
      _ = ∑ j, (∑ i, c i * ((1 - Real.smoothTransition q.1) * (if i = j then 1 else 0) +
            Real.smoothTransition q.1 * C q.2 i j)) • F j (g q.2) := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = 0 := by simp only [h1, zero_smul, Finset.sum_const_zero]
  · ext i j
    simp [Matrix.one_apply]
  · simp [hsum]

end CarriesFrame

end FurtherProofs.PropertyP
