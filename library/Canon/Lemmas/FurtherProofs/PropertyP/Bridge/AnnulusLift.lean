/-
Polar coordinates lift to coverings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.CircleFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Hole
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.HoleRoots
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse

/-!
# Lifts of polar coordinates

In polar coordinates a part of the product of the plane and a surface is a part of the cylinder over
the product of the surface and a circle.  If two functions on both sides differ by squares, then
this is also so for their coverings, and the spin structures and complex structures are those of the
frame which is turned once about the circle.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.IsTurnedFrame.exists_annulusLift`
-/

open scoped Manifold ContDiff Quaternion ComplexConjugate Topology
open Set Manifold Module TopologicalSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
  {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y} {v : N → ℍ[ℝ]} {K : SurfaceNeck} {J : K × ℝ → N}

omit [CompactSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Polar coordinates are injective off the origin. -/
theorem IsCircleProduct.annulusMap_eq_iff (hJ : IsCircleProduct J) {t ε : ℝ} (hε : ε ≠ 0)
    {w w' : ℂ × K} (h0 : w.1 ≠ 0) (h0' : w'.1 ≠ 0) :
    annulusMap J t ε w = annulusMap J t ε w' ↔ w = w' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := norm_pos_iff.2 h0
  have h2 := norm_pos_iff.2 h0'
  have h3 : ‖w.1‖ = ‖w'.1‖ := Real.log_injOn_pos h1 h2
    (mul_left_cancel₀ hε (add_left_cancel (congrArg Prod.fst h)))
  obtain ⟨h4, k, hk⟩ := hJ.eq_iff.1 (congrArg Prod.snd h)
  refine Prod.ext ?_ h4
  rw [← Complex.norm_mul_exp_arg_mul_I w.1, ← Complex.norm_mul_exp_arg_mul_I w'.1, h3]
  congr 1
  refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-k, ?_⟩
  have h5 : w'.1.arg = w.1.arg + k * (2 * Real.pi) := hk
  rw [h5]
  push_cast
  ring

omit [CompactSpace N] [T2Space N] [IsManifold (𝓡 3) ∞ N] in
/-- Every point of the cylinder has polar coordinates. -/
theorem IsCircleProduct.exists_polar_eq (hJ : IsCircleProduct J) {t ε : ℝ} (hε : ε ≠ 0)
    (p : ℝ × N) : ∃ w : ℂ × K, Real.log ‖w.1‖ = (p.1 - t) / ε ∧ w.1 ≠ 0 ∧
      annulusMap J t ε w = p := by
  obtain ⟨⟨s, θ⟩, hq⟩ := hJ.surjective p.2
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w = Real.exp ((p.1 - t) / ε) * Complex.exp (θ * Complex.I) := ⟨_, rfl⟩
  have h0 : w ≠ 0 := hw ▸ mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _))
    (Complex.exp_ne_zero _)
  have h1 : ‖w‖ = Real.exp ((p.1 - t) / ε) := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have h2 : Real.log ‖w‖ = (p.1 - t) / ε := by rw [h1, Real.log_exp]
  refine ⟨(w, s), h2, h0, Prod.ext ?_ ?_⟩
  · show t + ε * Real.log ‖w‖ = p.1
    rw [h2, mul_div_cancel₀ _ hε, add_sub_cancel]
  · have h3 : Complex.exp (θ * Complex.I) = Complex.exp (Complex.arg w * Complex.I) := by
      have h4 := Complex.norm_mul_exp_arg_mul_I w
      rw [h1] at h4
      exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)) (h4.trans hw)).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h3
    have h4 : (θ : ℂ) = Complex.arg w + k * (2 * Real.pi) :=
      mul_right_cancel₀ Complex.I_ne_zero (hk.trans (by ring))
    exact (hJ.eq_iff (p := (s, Complex.arg w)) (q := (s, θ)).2 ⟨rfl, k, by exact_mod_cast h4⟩).trans
      hq

/-- **Polar coordinates lift** to coverings. -/
theorem SurfaceNeck.IsTurnedFrame.exists_annulusLift (hF : K.IsTurnedFrame J f v)
    (hJ : IsCircleProduct J) (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ)
    {A : Fin 2 → ℂ × K → ℂ} {U : Opens (ℂ × K)} (hA : IsLabelling (𝓘(ℝ, ℂ).prod (𝓡 2)) A U)
    {A' : Fin 2 → ℝ × N → ℂ} {U' : Opens (ℝ × N)} (hA' : IsLabelling (𝓘(ℝ).prod (𝓡 3)) A' U')
    (hU : ∀ w ∈ U, w.1 ≠ 0) {t ε : ℝ} (hε : 0 < ε) (hg : MapsTo (annulusMap J t ε) U U')
    (hAA : ∀ i, IsSquareTimes U (A i) fun w => A' i (annulusMap J t ε w)) :
    ∃ m : hA.piece finrank_neck K.isLocalFrameOn → hA'.piece HoledCylinder.finrank_cylinder
        (isLocalFrameOn_cylinderFrame hf), Piece.IsPart m ∧
      Piece.CarriesField m (fun x => normalField K.normal (hA.base _ _ x).2)
        (fun x => v (hA'.base _ _ x).2) ∧
      ∀ x, hA'.base _ _ (m x) = annulusMap J t ε (hA.base _ _ x) := by
  obtain ⟨f', -, hf'⟩ := hJ.exists_frame K.isStableFrame
  choose r hrc hr' using hAA
  have hr : ∀ i, ∀ w ∈ U, A' i (annulusMap J t ε w) = r i w ^ 2 * A i w := fun i w hw =>
    (hr' i w hw).2
  have hgs : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) ∞ (annulusMap J t ε) U :=
    fun w hw => (hJ.isPlaneAt_annulusMap K.isStableFrame hf' _ ε (hU w hw)
      w.2).contMDiffAt.contMDiffWithinAt
  have hgi : InjOn (annulusMap J t ε) U := fun w hw w' hw' =>
    (hJ.annulusMap_eq_iff hε.ne' (hU w hw) (hU w' hw')).1
  let M (w : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
    complexMatrix w⁻¹ * !![ε, 0; 0, 1] * complexMatrix (w / ‖w‖)
  let u (w : ℂ × K) : ℍ[ℝ] := unitQuaternion (normalField K.normal w.2) (w.1 / ‖w.1‖)
  let P (q : ℝ × (ℂ × K)) : Matrix (Fin 4) (Fin 4) ℝ := planeMatrix (normalField K.normal q.2.2)
    ((1 - Real.smoothTransition q.1) • 1 + Real.smoothTransition q.1 • M q.2.1)
  have hn : ∀ w : ℂ × K, normalField K.normal w.2 * normalField K.normal w.2 = -1 := fun w =>
    K.isStableFrame.normal_mul_self _
  have hc1 : ∀ w ∈ U, ‖w.1 / ‖w.1‖‖ = 1 := fun w hw => by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hU w hw))]
  have hu1 : ∀ w ∈ U, ‖u w‖ = 1 := fun w hw => norm_unitQuaternion (hn w) (hc1 w hw)
  have hM : ∀ w ∈ U, 0 < (M w.1).det ∧ 0 ≤ (M w.1).trace := fun w hw =>
    det_and_trace_annulus hε (hU w hw)
  have hns : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun w : ℂ × K =>
      normalField K.normal w.2 := K.isStableFrame.contMDiff_normalField.comp contMDiff_snd
  have hcs : ∀ w ∈ U, ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
      (fun w : ℂ × K => w.1 / ‖w.1‖) w := fun w hw =>
    (contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_norm ℝ (hU w hw))).inv (by simpa using hU w hw))).comp_contMDiffAt
        (f := Prod.fst) contMDiffAt_fst
  have hMs : ∀ i j, ∀ w ∈ U, ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ) ∞
      (fun w : ℂ × K => M w.1 i j) w := fun i j w hw => by
    simp only [M, Matrix.mul_apply]
    exact ContMDiffAt.sum fun k _ => (ContMDiffAt.sum fun l _ => (contMDiffAt_complexMatrix
      ((contDiffAt_inv ℝ (hU w hw)).comp_contMDiffAt (f := Prod.fst) contMDiffAt_fst) _ _).mul
        contMDiffAt_const).mul (contMDiffAt_complexMatrix (hcs w hw) _ _)
  have hge : ∀ i, ∀ w ∈ U, mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ).prod (𝓡 3)) (annulusMap J t ε) w
      (stableFrame planeFrame K.normal K.tangent i w) = ∑ j, (planeMatrix (normalField K.normal w.2)
        (M w.1) * pairTurn (u w) 1) i j • cylinderFrame f j (annulusMap J t ε w) := fun i w hw =>
    hF.mfderiv_annulusMap hJ _ ε (hU w hw) w.2 i
  refine ⟨IsLabelling.map hA finrank_neck K.isLocalFrameOn hA' HoledCylinder.finrank_cylinder
    (isLocalFrameOn_cylinderFrame hf) hg hr, ?_, ?_, fun x => IsLabelling.base_map hg hr x⟩
  · refine IsLabelling.isPart_map hg hr hgs hrc hgi fun w hw => ⟨_, ?_, fun i => hge i w hw⟩
    rw [Matrix.det_mul, det_planeMatrix (hn w), det_pairTurn, hu1 w hw, norm_one]
    simpa using (hM w hw).1
  refine IsLabelling.carriesField_map hg hr hgs hrc (u := u) (v := fun _ => 1)
    (P := P) (s := fun w => normalField K.normal w.2) (s' := fun q => v q.2) ?_ contMDiffOn_const ?_
    hu1 (fun _ _ => norm_one) ?_ ?_ ?_ ?_
  · intro w hw
    exact (((Complex.reCLM.contDiff.contDiffAt.comp_contMDiffAt (hcs w hw)).smul
      contMDiffAt_const).add ((Complex.imCLM.contDiff.contDiffAt.comp_contMDiffAt (hcs w hw)).smul
        (hns w))).contMDiffWithinAt
  · intro i j q hq
    have h3 : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ) ∞
        (fun q : ℝ × (ℂ × K) => Real.smoothTransition q.1) q :=
      Real.smoothTransition.contDiff.contDiffAt.comp_contMDiffAt contMDiffAt_fst
    exact (contMDiffAt_planeMatrix ((hns q.2).comp q contMDiffAt_snd) (fun i j =>
      ((contMDiffAt_const.sub h3).mul contMDiffAt_const).add
        (h3.mul ((hMs i j q.2 hq.2).comp q contMDiffAt_snd))) i j).contMDiffWithinAt
  · intro t w hw
    rw [det_planeMatrix (hn w)]
    exact (det_segment_pos (hM w hw).1 (hM w hw).2 ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩).ne'
  · intro w hw
    simp [P, planeMatrix_one]
  · intro i w hw
    have h3 : P (1, w) = planeMatrix (normalField K.normal w.2) (M w.1) := by
      simp [P, Real.smoothTransition.one_of_one_le le_rfl]
    rw [h3]
    exact hge i w hw
  · intro w hw
    have h3 : normalField K.normal w.2 * u w = u w * normalField K.normal w.2 := by
      simp [u, unitQuaternion, mul_add, add_mul]
    rw [mul_assoc, h3, ← mul_assoc, star_mul_self_of_norm_eq_one (hu1 w hw), one_mul]
    exact hF.field_eq _

end FurtherProofs.PropertyP
