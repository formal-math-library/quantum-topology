/-
Maps which respect frames and complex structures up to paths.
-/
import Canon.Lemmas.Analysis.HalfLineEquation
import Canon.Lemmas.Manifold.SmoothFamilyCurve
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.OpenCover
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Maps which respect frames and complex structures up to paths

Left multiplication by a quaternion `q` with `q * q = -1` is a complex structure.  A smooth path of
functions with such values is a path of conjugations: with `w' = c w` and `c = q q' / 2` the
function `star w * q * w` does not change.  So a map of framed four-manifolds lifts to a map of the
coverings which carries the complex structures as soon as there are two paths: one from the identity
to the matrix of the map in the frames, and one from the first complex structure to the pullback of
the second.

## Main results

* `FurtherProofs.PropertyP.exists_linearSolution`: smooth solutions of linear equations.
* `FurtherProofs.PropertyP.exists_conj_path`: paths of complex structures are conjugations.
* `FurtherProofs.PropertyP.IsLabelling.isPart_and_carriesField_map`: the lift of a map.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold Module TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

/-- The derivative of a conjugate by the solution of a linear equation. -/
theorem hasDerivAt_conj {c f' : ℍ[ℝ]} {f w : ℝ → ℍ[ℝ]} {t : ℝ} (hc : c.re = 0)
    (hf : HasDerivAt f f' t) (hw : HasDerivAt w (c * w t) t) :
    HasDerivAt (fun s => star (w s) * f s * w s)
      (star (w t) * (f' + f t * c - c * f t) * w t) t := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  refine ((hw.star.mul hf).mul hw).congr_deriv ?_
  rw [Pi.mul_apply, StarMul.star_mul, Quaternion.star_eq_neg.2 hc]
  noncomm_ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

section Conj

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **The linear equation** `w' = c w` with a smooth coefficient has a smooth solution, which is the
same for equal coefficients. -/
theorem exists_linearSolution {c : ℝ × M → ℍ[ℝ]}
    (hc : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ c) :
    ∃ w : ℝ × M → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ x, w (0, x) = 1) ∧
      (∀ t x, HasDerivAt (fun s => w (s, x)) (c (t, x) * w (t, x)) t) ∧
      ∀ x y, (∀ t, c (t, x) = c (t, y)) → ∀ t, w (t, x) = w (t, y) := by
  choose v hv0 hv using fun f : {f : ℝ → ℍ[ℝ] // Continuous f} =>
    LinearEquationLine.exists_solution f.2
  have hcx (x : M) : Continuous fun s => c (s, x) := hc.continuous.comp (Continuous.prodMk_left x)
  let w (x : M) : ℝ → ℍ[ℝ] := v ⟨fun s => c (s, x), hcx x⟩
  have hw0 (x : M) : w x 0 = 1 := hv0 _
  have hw (x : M) (t : ℝ) : HasDerivAt (w x) (c (t, x) * w x t) t := hv ⟨_, hcx x⟩ t
  refine ⟨fun p => w p.2 p.1, ?_, hw0, fun t x => hw x t, fun x y h t =>
    congrArg (fun f => v f t) (Subtype.ext (funext h))⟩
  set J := I.transContinuousLinearEquiv (toEuclidean (E := E))
  have : J.Boundaryless := ⟨by
    rw [ModelWithCorners.transContinuousLinearEquiv_range, I.range_eq_univ, image_univ,
      (toEuclidean (E := E)).surjective.range_eq]⟩
  set d := ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M (toEuclidean (E := E))
  have h1 := HalfLineEquation.contMDiffOn_solution (I := 𝓘(ℝ).prod J) (M := ℝ × M) isOpen_univ
    (β := fun σ p => p.1 • c (p.1 * σ, p.2)) (u := fun σ p => w p.2 (p.1 * σ))
    (((contMDiff_fst.comp contMDiff_snd).smul (hc.comp (((contMDiff_fst.comp contMDiff_snd).mul
      contMDiff_fst).prodMk (d.symm.contMDiff.comp
        (contMDiff_snd.comp contMDiff_snd))))).contMDiffOn) (fun p _ => by simp [hw0])
    fun σ _ p _ => by
      have h := (hw p.2 (p.1 * σ)).scomp σ ((hasDerivAt_id σ).const_mul p.1)
      rw [mul_one, ← smul_mul_assoc] at h
      exact h.hasDerivWithinAt
  have h2 := h1.comp_contMDiff (contMDiff_const.prodMk
    (contMDiff_fst.prodMk (d.contMDiff.comp contMDiff_snd))) fun p => ⟨zero_le_one' ℝ, trivial⟩
  exact h2.congr fun p => congrArg (w p.2) (mul_one p.1).symm

/-- **A path of complex structures** is a path of conjugations, the same one for equal paths. -/
theorem exists_conj_path {q : ℝ × M → ℍ[ℝ]} (hq : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ q)
    (hq1 : ∀ p, q p * q p = -1) :
    ∃ u : ℝ × M → ℍ[ℝ], ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ u ∧ (∀ p, ‖u p‖ = 1) ∧
      (∀ x, u (0, x) = 1) ∧ (∀ t x, q (t, x) = star (u (t, x)) * q (0, x) * u (t, x)) ∧
      ∀ x y, (∀ t, q (t, x) = q (t, y)) → ∀ t, u (t, x) = u (t, y) := by
  obtain ⟨q', hq', hd⟩ := exists_contMDiff_timeDeriv (F := fun t x => q (t, x)) hq
  have h1 : ∀ t x, q' t x * q (t, x) = -(q (t, x) * q' t x) := fun t x => by
    have h := ((hd t x).mul (hd t x)).unique
      ((hasDerivAt_const t (-1 : ℍ[ℝ])).congr_of_eventuallyEq
        (.of_forall fun s => hq1 (s, x)))
    exact eq_neg_of_add_eq_zero_left h
  set c : ℝ × M → ℍ[ℝ] := fun p => (2⁻¹ : ℝ) • (q p * q' p.1 p.2) with hc
  have hm : ContMDiff (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p => q p * q' p.1 p.2 :=
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiff (hq.prodMk_space hq')
  have hc0 : ∀ p, (c p).re = 0 := fun ⟨t, x⟩ => by
    have h := congrArg QuaternionAlgebra.re (h1 t x)
    simp only [hc, Quaternion.re_smul, Quaternion.re_neg, Quaternion.re_mul, smul_eq_mul] at h ⊢
    linarith
  obtain ⟨w, hw, hw0, hwd, hwc⟩ := exists_linearSolution (c := c)
    (((2⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℍ[ℝ]).contDiff.comp_contMDiff hm)
  have hconst : ∀ (f f' : ℝ → ℍ[ℝ]) (x : M), (∀ t, HasDerivAt f (f' t) t) →
      (∀ t, f' t + f t * c (t, x) - c (t, x) * f t = 0) →
      ∀ t, star (w (t, x)) * f t * w (t, x) = f 0 := fun f f' x hf h t => by
    have h2 : ∀ t, HasDerivAt (fun s => star (w (s, x)) * f s * w (s, x)) 0 t := fun t =>
      (hasDerivAt_conj (hc0 _) (hf t) (hwd t x)).congr_deriv (by rw [h, mul_zero, zero_mul])
    rw [is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv) t 0]
    simp [hw0]
  have hw1 : ∀ p, star (w p) * w p = 1 := fun p => by
    simpa using hconst (fun _ => 1) (fun _ => 0) p.2 (fun t => hasDerivAt_const t _)
      (fun t => by simp) p.1
  have hwn : ∀ p, ‖w p‖ = 1 := fun p => by
    have h := congrArg norm (hw1 p)
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (w p)]
  have hw2 : ∀ p, w p * star (w p) = 1 := fun p => self_mul_star_of_norm_eq_one (hwn p)
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  refine ⟨fun p => star (w p), (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contMDiff hw,
    fun p => by rw [norm_star, hwn], fun x => by simp only [hw0, star_one], fun t x => ?_,
    fun x y h t => congrArg star (hwc x y (fun t => ?_) t)⟩
  rw [star_star, ← hconst (fun s => q (s, x)) (q' · x) x (hd · x) (fun t => ?_) t]
  · simp only [← mul_assoc, hw2, one_mul]
    rw [mul_assoc, hw2, mul_one]
  · have h2 := hq1 (t, x)
    have h3 := h1 t x
    simp only [hc]
    rw [mul_smul_comm, smul_mul_assoc, ← mul_assoc, h2, mul_assoc, h3, mul_neg, ← mul_assoc, h2,
      neg_one_mul]
    module
  · have h2 : q' t x = q' t y := (hd t x).unique ((hd t y).congr_of_eventuallyEq (.of_forall h))
    simp only [hc, h, h2]

end Conj
variable {W : Type} [TopologicalSpace W] [T2Space W] [SigmaCompactSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] {e : Fin 4 → (w : W) → TangentSpace I w}
  {A : Fin 2 → W → ℂ} {U : Opens W} {hA : IsLabelling I A U} {hE : finrank ℝ E = 4}
  {he : IsLocalFrameOn I E ∞ e univ}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [I'.Boundaryless] {W' : Type} [TopologicalSpace W'] [T2Space W'] [SigmaCompactSpace W']
  [ChartedSpace H' W'] [IsManifold I' ∞ W'] {e' : Fin 4 → (w : W') → TangentSpace I' w}
  {A' : Fin 2 → W' → ℂ} {U' : Opens W'} {hA' : IsLabelling I' A' U'} {hE' : finrank ℝ E' = 4}
  {he' : IsLocalFrameOn I' E' ∞ e' univ} {g : W → W'} {r : Fin 2 → W → ℂ}
  (hg : MapsTo g U U') (hr : ∀ i, ∀ w ∈ U, A' i (g w) = r i w ^ 2 * A i w)

/-- **Maps which respect frames and complex structures up to paths.** -/
theorem IsLabelling.isPart_and_carriesField_map (hgs : ContMDiffOn I I' ∞ g U)
    (hrc : ∀ i, ContinuousOn (r i) U) (hgi : InjOn g U) {P : ℝ × W → Matrix (Fin 4) (Fin 4) ℝ}
    (hP : ∀ i j, ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (fun p => P p i j) (univ ×ˢ U))
    (hP0 : ∀ t, ∀ w ∈ U, (P (t, w)).det ≠ 0) (hP1 : ∀ w ∈ U, P (0, w) = 1)
    (hge : ∀ i, ∀ w ∈ U, mfderiv I I' g w (e i w) = ∑ j, P (1, w) i j • e' j (g w))
    {q : ℝ × W → ℍ[ℝ]} (hq : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ, ℍ[ℝ]) ∞ q (univ ×ˢ U))
    (hq1 : ∀ t, ∀ w ∈ U, q (t, w) * q (t, w) = -1) {s : W → ℍ[ℝ]} {s' : W' → ℍ[ℝ]}
    (hs : ∀ w ∈ U, q (0, w) = s w) (hs' : ∀ w ∈ U, q (1, w) = s' (g w)) :
    Piece.IsPart (map hA hE he hA' hE' he' hg hr) ∧
      Piece.CarriesField (map hA hE he hA' hE' he' hg hr) (fun x => s (hA.base hE he x))
        fun x => s' (hA'.base hE' he' x) := by
  have := sigmaCompactSpace_opens I U
  have := sigmaCompactSpace_opens I' U'
  have hm : ContMDiff (𝓘(ℝ).prod I) (𝓘(ℝ).prod I) ∞ fun p : ℝ × U => (p.1, (p.2 : W)) :=
    contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd)
  have hmU : ∀ p : ℝ × U, (p.1, (p.2 : W)) ∈ (univ : Set ℝ) ×ˢ (U : Set W) := fun p =>
    ⟨trivial, p.2.2⟩
  obtain ⟨u, hu, hu1, hu0, huq, -⟩ := exists_conj_path (hq.comp_contMDiff hm hmU) fun p =>
    hq1 p.1 p.2 p.2.2
  constructor
  · refine isPart_map hg hr hgs hrc hgi fun w hw => ⟨P (1, w), ?_, fun i => hge i w hw⟩
    have hc : Continuous fun t => (P (t, w)).det := Continuous.matrix_det <|
      continuous_matrix fun i j => (hP i j).continuousOn.comp_continuous (Continuous.prodMk_left w)
        fun t => ⟨trivial, hw⟩
    by_contra! h
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨1, h⟩
      ⟨0, by rw [hP1 w hw, Matrix.det_one]; exact zero_le_one⟩
    exact hP0 t w hw ht
  · refine RootData.carriesField_pieceMap _ (contMDiff_codRestrict hg hgs) (fun i =>
      continuousOn_iff_continuous_domRestrict.1 (hrc i)) (u := fun w => u (1, w)) (v := fun _ => 1)
      (P := fun p => P (p.1, p.2) * (pairTurn (u p) 1)ᵀ)
      (hu.comp (contMDiff_const.prodMk contMDiff_id)) contMDiff_const (fun i j => ?_)
      (fun w => hu1 _) (fun _ => norm_one) (fun p => ?_) (fun w => ?_) (fun i w => ?_)
      (s := fun w => s w) (s' := fun w => s' w) fun w => ?_
    · simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact ContMDiff.sum fun k _ => ((hP i k).comp_contMDiff hm hmU).mul
        ((contDiff_pairTurn j k).comp_contMDiff (hu.prodMk_space contMDiff_const))
    · rw [Matrix.det_mul, Matrix.det_transpose, det_pairTurn, hu1, norm_one]
      simpa using hP0 p.1 p.2 p.2.2
    · rw [hP1 w w.2, hu0, pairTurn_one, Matrix.transpose_one, mul_one]
    · rw [mul_assoc, transpose_pairTurn, pairTurn_star_mul (hu1 _) norm_one, mul_one]
      exact (mfderiv_codRestrict hg hgs w _).trans (hge i w w.2)
    · exact (hs' w w.2).symm.trans ((huq 1 w).trans (by rw [Function.comp_apply, hs w w.2]))

end FurtherProofs.PropertyP
