/-
Regular connections over the product of a surface and a torus whose second circle has any length.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ArcLength
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.PlaneStretch
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.ProductRegular

/-!
# Regular connections for all lengths of the second circle

Let a bundle over the product of a closed surface and the flat torus be odd over the fibres.  The
second circle of the torus gets any line element.  In the coordinate by arc length the torus is flat
again.  So all anti-self-dual connections are regular, if the area of the surface is large compared
with the charge and the length of the circle.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.stretch`: odd tori do not depend on the
  metric.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsOddTorus.comp`: other coordinates on an odd
  torus.
* `FurtherProofs.InstantonKnot.MetricFrame.HasPlaneFactor.surjective_of_line`: the connections are
  regular.
-/

open scoped Manifold ContDiff Quaternion Real
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Odd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T} {φ : ℝ × ℝ → M}

/-- Odd tori do not depend on the metric. -/
theorem QuaternionBundle.IsOddTorus.stretch (h : F.IsOddTorus φ) (G : T.Stretch) :
    (F.stretch G).IsOddTorus φ := by
  obtain ⟨V, p, q, hV, h1⟩ := h.exists_frame
  exact ⟨h.contMDiff, h.apply_add_left, h.apply_add_right, V, p, q, ⟨hV.map_mul, hV.contDiffAt⟩, h1⟩

/-- Other coordinates on an odd torus. -/
theorem QuaternionBundle.IsOddTorus.comp (h : F.IsOddTorus φ) {σ : ℝ × ℝ → ℝ × ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hl : ∀ z, σ (z + (1, 0)) = σ z + (1, 0))
    (hr : ∀ z, σ (z + (0, 1)) = σ z + (0, 1)) : F.IsOddTorus fun z => φ (σ z) := by
  obtain ⟨V, p, q, hV, ⟨hp, hp'⟩, ⟨hq, hq'⟩, h1⟩ := h.exists_frame
  have hd := hσ.differentiable (by simp)
  exact ⟨h.contMDiff.comp hσ.contMDiff, fun z => by rw [hl, h.apply_add_left],
    fun z => by rw [hr, h.apply_add_right], fun z => V (σ z), fun z => p (σ z), fun z => q (σ z),
    hV.comp hσ, ⟨hp.comp hd, fun z => by simpa only [hl] using hp' (σ z)⟩,
    ⟨hq.comp hd, fun z => by simpa only [hr] using hq' (σ z)⟩,
    fun z => by simpa only [hl, hr] using h1 (σ z)⟩

end Odd

section Line

variable {v : ℝ → ℝ} {g : squareTorus.Stretch}
  (hg : ∀ y, g.toFun (FlatTorus.proj y) = Matrix.diagonal ![1, (v (y 1))⁻¹]) {L : ℝ} {e : ℝ → ℝ}
  (hed : ∀ t, HasDerivAt e (L * (v (e t))⁻¹) t)
include hg hed

/-- The frames of the torus in the coordinate by arc length. -/
private theorem mfderiv_line (z w : ℝ × ℝ) (i : Fin 2)
    (hw : !₂[w.1, w.2] = EuclideanSpace.single i (1 : ℝ)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, e z.2]) z w =
      (√π * (![1, L] : Fin 2 → ℝ) i) •
        (squareTorus.stretch g).frame i (FlatTorus.proj !₂[z.1, e z.2]) := by
  have h0 : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hσ : HasFDerivAt (fun z : ℝ × ℝ => (z.1, e z.2)) ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((L * (v (e z.2))⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    hasFDerivAt_fst.prodMk ((hed z.2).comp_hasFDerivAt z hasFDerivAt_snd)
  have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (fun z : ℝ × ℝ => FlatTorus.proj !₂[z.1, e z.2]) z w =
      !₂[w.1, L * (v (e z.2))⁻¹ * w.2] :=
    (congrArg (fun L : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) => L w)
      (((contMDiff_square.mdifferentiable (by simp) (z.1, e z.2)).hasMFDerivAt.comp z
        hσ.hasMFDerivAt).mfderiv)).trans (mfderiv_square _ _)
  have h2 : (squareTorus.stretch g).frame i (FlatTorus.proj !₂[z.1, e z.2]) =
      (![1, (v (e z.2))⁻¹] : Fin 2 → ℝ) i • (√π)⁻¹ • EuclideanSpace.single i (1 : ℝ) := by
    rw [MetricFrame.stretch]
    simp only [hg, Fin.sum_univ_two, frame_squareTorus]
    fin_cases i <;> simp [Matrix.diagonal] <;> rfl
  rw [h1, h2]
  refine PiLp.ext fun j => ?_
  have h3 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u j) hw
  show _ = (√π * (![1, L] : Fin 2 → ℝ) i) * ((![1, (v (e z.2))⁻¹] : Fin 2 → ℝ) i *
    ((√π)⁻¹ * (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) j))
  fin_cases i <;> fin_cases j <;> simp at h3 <;> simp [h3] <;> field_simp

end Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  [IsManifold I ∞ B] {S : MetricFrame I B 2}
  {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4} {κ : B × FlatTorus 2 → ℝ}
  (hTS : T.frame = (S.prod squareTorus).frame) (hT : T.HasPlaneFactor κ) {v : ℝ → ℝ} {G : T.Stretch}
  (hG : ∀ x y, G.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (v (y 1))⁻¹])
include hTS hT hG

/-- The new metric of the product comes from one of the torus. -/
private theorem exists_stretch_squareTorus [Nonempty B] [CompleteSpace E] :
    ∃ g : squareTorus.Stretch,
      (∀ y, g.toFun (FlatTorus.proj y) = Matrix.diagonal ![1, (v (y 1))⁻¹]) ∧
      (T.stretch G).frame = (S.prod (squareTorus.stretch g)).frame ∧
        (T.stretch G).HasPlaneFactor κ := by
  have x₀ := Classical.arbitrary B
  set f : FlatTorus 2 → ℝ := fun q => G.toFun (x₀, q) 3 3
  have hfv (y : EuclideanSpace ℝ (Fin 2)) : f (FlatTorus.proj y) = (v (y 1))⁻¹ := by
    simp [f, hG, Matrix.diagonal]
  have hG' (p : B × FlatTorus 2) : G.toFun p = Matrix.diagonal ![1, 1, 1, f p.2] := by
    obtain ⟨y, hy⟩ := FlatTorus.proj_surjective p.2
    rw [← hy, hfv, ← hG p.1, hy]
  have hf : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ f := (hT.contMDiff_of_diagonal hG').comp
    (contMDiff_const.prodMk contMDiff_id : ContMDiff (𝓡 2) _ ∞ fun q => (x₀, q))
  have hf0 (q : FlatTorus 2) : 0 < f q := by
    have h := G.det_pos (x₀, q)
    rw [hG', Matrix.det_diagonal, Fin.prod_univ_four] at h
    simpa using h
  let g : squareTorus.Stretch :=
    { toFun q := Matrix.diagonal ![1, f q]
      det_pos q := by simpa [Matrix.det_diagonal] using hf0 q
      contMDiffOn k i j := by
        have h : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun q => Matrix.diagonal ![1, f q] i j := by
          fin_cases i <;> fin_cases j <;> first | exact hf | exact contMDiff_const
        refine h.contMDiffOn.congr fun q hq => ?_
        rw [turn_squareTorus hq, Matrix.transpose_one, one_mul, mul_one] }
  refine ⟨g, fun y => by simp [g, hfv], funext₂ fun i p => ?_, hT.stretch_diagonal hG' ?_⟩
  · have h1 : (T.stretch G).frame i p =
        (![1, 1, 1, f p.2] : Fin 4 → ℝ) i • (S.prod squareTorus).frame i p := by
      rw [← hTS]
      simp [MetricFrame.stretch, hG', Matrix.diagonal_apply, ite_smul]
    have h2 (i : Fin 2) : (squareTorus.stretch g).frame i p.2 =
        (![1, f p.2] : Fin 2 → ℝ) i • squareTorus.frame i p.2 := by
      simp [MetricFrame.stretch, g, Matrix.diagonal_apply, ite_smul]
    refine h1.trans ?_
    revert i
    refine Fin.addCases (m := 2) (n := 2) (fun i _ => ?_) (fun i _ => ?_)
    · have h3 : (![1, 1, 1, f p.2] : Fin 4 → ℝ) (Fin.castAdd 2 i) = 1 := by fin_cases i <;> rfl
      rw [h3, one_smul]
      exact (productFrame_castAdd _ _ i p).trans (productFrame_castAdd _ _ i p).symm
    · have h3 : (![1, 1, 1, f p.2] : Fin 4 → ℝ) (Fin.natAdd 2 i) = ![1, f p.2] i := by
        fin_cases i <;> rfl
      rw [h3]
      refine (congrArg _ (productFrame_natAdd _ _ i p)).trans
        (Eq.trans ?_ (productFrame_natAdd _ _ i p).symm)
      exact Prod.ext (smul_zero _) (h2 i).symm
  · intro p i hi
    rw [hTS]
    refine (frameDeriv_productFrame_comp_snd (m := 2) (n := 2) _ _
      (hf.mdifferentiable (by simp) p.2) i).trans ?_
    revert i
    refine Fin.addCases (m := 2) (n := 2) (fun i _ => Fin.append_left _ _ i) (fun i hi => ?_)
    rw [Fin.append_right, show i = 0 by fin_cases i <;> first | rfl | exact (hi rfl).elim]
    obtain ⟨y, hy⟩ := FlatTorus.proj_surjective p.2
    rw [← hy]
    refine (frameDeriv_squareTorus 0 f y).trans ?_
    have h1 := (contMDiff_iff_contDiff.1 (hf.comp (FlatTorus.contMDiff_proj ∞))).differentiable
      (by simp) y
    rw [← (h1.hasFDerivAt.hasLineDerivAt (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).lineDeriv,
      show f ∘ FlatTorus.proj = fun y => (v (y 1))⁻¹ from funext hfv, lineDeriv]
    simp

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I B]
  [T2Space B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [ConnectedSpace B]

/-- **Anti-self-dual connections are regular** over the product of a surface and a torus whose
second circle has the line element `v`, if the area of the surface is large compared with the charge
and the bundle is odd over the fibres. -/
theorem MetricFrame.HasPlaneFactor.surjective_of_line (hv : ContDiff ℝ ∞ v) (hv0 : ∀ t, 0 < v t)
    (hv1 : Function.Periodic v 1) {F : QuaternionBundle T}
    (hF : ∀ x, F.IsOddTorus fun z => (x, FlatTorus.proj !₂[z.1, z.2]))
    {A : B × FlatTorus 2 → FormSpace} (hA : (F.stretch G).IsSolution 0 A)
    (hc : 100 * π * (1 + (∫ t in (0 : ℝ)..1, v t) ^ 2) ^ 2 * ∫ p, F.chargeDensity 0 p ∂T.volume <
      (∫ t in (0 : ℝ)..1, v t) * S.volume.real univ) :
    Function.Surjective ((F.stretch G).deformationOperator hA.isConnection
      ((isCompact_range hA.isConnection.1.continuous_norm).bddAbove.imp
        fun _ h x => h ⟨x, rfl⟩)) := by
  obtain ⟨g, hg, hTg, hTκ⟩ := exists_stretch_squareTorus hTS hT hG
  obtain ⟨e, he, hem, he0, he1, hes, hed⟩ := exists_arcLength hv hv0 hv1
  have hL : 0 < ∫ t in (0 : ℝ)..1, v t := intervalIntegral.intervalIntegral_pos_of_pos
    (hv.continuous.intervalIntegrable 0 1) hv0 one_pos
  have h0 : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hψ : (squareTorus.stretch g).HasSides (fun z => FlatTorus.proj !₂[z.1, e z.2]) (√π * 1)
      (√π * ∫ t in (0 : ℝ)..1, v t) := by
    refine ⟨by positivity, by positivity, contMDiff_square.comp (ContDiff.contMDiff
      (f := fun z : ℝ × ℝ => (z.1, e z.2)) (by fun_prop)), fun y _ => ?_,
      fun z => mfderiv_line hg hed z _ 0 ?_, fun z => mfderiv_line hg hed z _ 1 ?_, ?_⟩
    · obtain ⟨z, hz, rfl⟩ := exists_proj_eq y
      have h1 : e 1 = 1 := by simpa [he0] using he1 0
      refine ⟨(z.1, e.symm z.2), ⟨⟨hz.1.1, ?_⟩, hz.2.1, ?_⟩, ?_⟩
      · exact hem.le_iff_le.1 (by simpa [he0] using hz.1.2)
      · exact hem.le_iff_le.1 (by simpa [h1] using hz.2.2)
      · simp
    · ext i
      fin_cases i <;> simp
    · ext i
      fin_cases i <;> simp
    · rw [volume_stretch_squareTorus he0 he1 hem hL hv0 hes hv.continuous hg, smul_smul,
        ← ENNReal.ofReal_mul (by positivity), mul_one, ← mul_assoc √π,
        Real.mul_self_sqrt Real.pi_pos.le, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
        one_smul]
  refine hTκ.surjective_of_sides hTg hψ hA (fun x => ((hF x).comp (σ := fun z => (z.1, e z.2))
    (by fun_prop) (fun z => by simp) fun z => by simp [he1]).stretch G) ?_
  have h1 := QuaternionBundle.setIntegral_chargeDensity_stretch G (F := F) (A := 0)
    QuaternionBundle.isConnection_zero .univ
  rw [setIntegral_univ, setIntegral_univ, show G.components (0 : B × FlatTorus 2 → FormSpace) = 0
    from funext fun x => PiLp.ext fun i => by simp [MetricFrame.Stretch.components_apply]] at h1
  rw [h1, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, mul_one √π, ← mul_assoc √π,
    Real.mul_self_sqrt Real.pi_pos.le, mul_assoc π]
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left hc Real.pi_pos)
  ring

end FurtherProofs.InstantonKnot
