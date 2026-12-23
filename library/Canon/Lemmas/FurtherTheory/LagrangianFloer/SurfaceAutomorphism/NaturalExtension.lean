/-
Homeomorphisms of the projective line extend naturally to the upper half-plane.
-/
import Canon.Lemmas.Analysis.BarycentricExtension.Homeomorph
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.BoundaryOrder
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction

/-!
# The natural extension of a homeomorphism of the projective line

A homeomorphism `h` of the real projective line extends to a continuous injective map `E` of the
upper half-plane which keeps every relation `h ∘ M = N ∘ h` with matrices `M` and `N`.  After a
rotation `h` fixes the point at infinity and is a homeomorphism of the real line.  If it is
increasing, then `E` is its barycentric extension; otherwise a reflection makes it increasing.

## Main results

* `FurtherTheory.LagrangianFloer.exists_naturalExtension`
-/

open BarycentricExtension Filter FockGoncharov Function GarsideBaxter.Anosov
open GarsideBaxter.HigherTeichmuller MeasureTheory Projectivization Set Topology
open scoped LinearAlgebra.Projectivization MatrixGroups Real UpperHalfPlane

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- The Möbius map of a matrix on the real line. -/
private def moebius (M : SL(2, ℝ)) (x : ℝ) : ℝ := (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)

/-- An increasing homeomorphism of the line has a natural extension to the upper half-plane. -/
private theorem exists_extension_of_strictMono {f : ℝ → ℝ} (hm : StrictMono f)
    (hs : Surjective f) : ∃ E : ℍ → ℍ, Continuous E ∧ Injective E ∧ ∀ M N : SL(2, ℝ),
      (∀ᵐ x, f (moebius M x) = moebius N (f x)) → ∀ z, E (M • z) = N • E z := by
  have hdet (M : SL(2, ℝ)) : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
    rw [← Matrix.det_fin_two, M.2]
    exact one_pos
  let φ : ℝ ≃o ℝ := hm.orderIsoOfSurjective f hs
  refine ⟨fun z => ⟨extension φ z, im_extension_pos φ z.im_pos⟩, ?_, fun z w h => ?_,
    fun M N h z => UpperHalfPlane.ext ?_⟩
  · exact UpperHalfPlane.isEmbedding_coe.continuous_iff.2
      ((continuousOn_extension φ).comp_continuous UpperHalfPlane.continuous_coe fun z => z.im_pos)
  · exact UpperHalfPlane.ext ((bijOn_extension φ).injOn z.im_pos w.im_pos
      (congrArg UpperHalfPlane.coe h))
  · change extension φ (M • z : ℍ) = _
    rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    exact extension_moebius φ φ (hdet M) (hdet N) h z.im_pos

/-- A homeomorphism of the line has a natural extension to the upper half-plane. -/
private theorem exists_extension_of_bijective {f : ℝ → ℝ} (hf : Continuous f) (hb : Bijective f) :
    ∃ E : ℍ → ℍ, Continuous E ∧ Injective E ∧ ∀ M N : SL(2, ℝ),
      (∀ᵐ x, f (moebius M x) = moebius N (f x)) → ∀ z, E (M • z) = N • E z := by
  rcases hf.strictMono_of_inj hb.1 with hm | hm
  · exact exists_extension_of_strictMono hm hb.2
  obtain ⟨E, hE, hi, hE'⟩ := exists_extension_of_strictMono (f := fun x => -f x)
    (fun x y h => neg_lt_neg (hm h)) (neg_surjective.comp hb.2)
  refine ⟨fun z => UpperHalfPlane.J • E z, (continuous_const_smul UpperHalfPlane.J).comp hE,
    (MulAction.injective _).comp hi, fun M N h z => UpperHalfPlane.ext ?_⟩
  -- the reflection conjugates `N` to `N'`
  let N' : SL(2, ℝ) := ⟨!![N 0 0, -N 0 1; -N 1 0, N 1 1], by
    have := N.2
    rw [Matrix.det_fin_two] at this ⊢
    simpa using this⟩
  have h' : ∀ᵐ x, -f (moebius M x) = moebius N' (-f x) := h.mono fun x hx => by
    rw [hx]
    simp [moebius, N', neg_div, ← neg_add_rev, add_comm]
  dsimp only
  rw [hE' M N' h', UpperHalfPlane.coe_J_smul, UpperHalfPlane.coe_specialLinearGroup_apply,
    UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_J_smul]
  simp [N', map_div₀, ← neg_div, add_comm]

/-- The point of the projective line with a real affine coordinate. -/
private def realPoint (x : ℝ) : ℙ ℝ (Fin 2 → ℝ) :=
  mk ℝ ![x, 1] fun h => one_ne_zero (congrFun h 1)

/-- The affine coordinate of a point of the projective line. -/
private def coordinate (p : ℙ ℝ (Fin 2 → ℝ)) : ℝ :=
  (lineDirection p).2 / (1 - (lineDirection p).1)

/-- The angle of a real point. -/
private theorem realPoint_eq_circlePoint (x : ℝ) : realPoint x = circlePoint (Real.arctan x) :=
  (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨Real.sqrt (1 + x ^ 2), by
    have : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
    ext i
    fin_cases i <;> simp [Real.sin_arctan, Real.cos_arctan] <;> field_simp⟩

/-- A real point is not at infinity. -/
private theorem realPoint_ne (x : ℝ) : realPoint x ≠ circlePoint (π / 2) := fun h => by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h
  simpa using congrFun hc 1

/-- A real point determines its coordinate. -/
private theorem realPoint_injective : Injective realPoint := fun x y h => by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℝ _ _ _ _).1 h
  obtain rfl : c = 1 := by simpa using congrFun hc 1
  simpa using (congrFun hc 0).symm

/-- A point that is not at infinity is the real point of its coordinate. -/
private theorem realPoint_coordinate {p : ℙ ℝ (Fin 2 → ℝ)} (hp : p ≠ circlePoint (π / 2)) :
    (lineDirection p).1 ≠ 1 ∧ realPoint (coordinate p) = p := by
  induction p using Projectivization.ind with
  | h v hv =>
  have hs := (sq_add_sq_pos hv).ne'
  have h1 : v 1 ≠ 0 := fun h => hp <| (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨v 0, by
    ext i
    fin_cases i <;> simp [h]⟩
  have hd : 1 - v 0 ^ 2 / (v 0 ^ 2 + v 1 ^ 2) = v 1 ^ 2 / (v 0 ^ 2 + v 1 ^ 2) := by
    field_simp
    ring
  refine ⟨fun h => ?_, (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨(v 1)⁻¹, ?_⟩⟩
  · rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, lineDirection_mk, hd, div_eq_zero_iff] at h
    simp [h1, hs] at h
  · ext i
    fin_cases i
    · simp only [lineDirection_mk, coordinate, hd, Fin.zero_eta, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      field_simp
    · simp [h1]

/-- A matrix acts on the real points by its Möbius map, off the pole. -/
private theorem smul_realPoint {M : SL(2, ℝ)} {x : ℝ} (h : M 1 0 * x + M 1 1 ≠ 0) :
    M • realPoint x = realPoint (moebius M x) := by
  refine (mk_eq_mk_iff' ℝ _ _ _ _).2 ⟨M 1 0 * x + M 1 1, ?_⟩
  change _ = (M : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![x, 1]
  ext i
  fin_cases i <;> simp [moebius, Matrix.mulVec, dotProduct, mul_div_cancel₀ _ h]

/-- The action on the real points gives the values of the Möbius map. -/
private theorem moebius_eq_of_smul_realPoint {M : SL(2, ℝ)} {x y : ℝ}
    (h : M • realPoint x = realPoint y) : moebius M x = y := by
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff ℝ _ _ _ _).1 h
  change _ = (M : Matrix (Fin 2) (Fin 2) ℝ).mulVec ![x, 1] at hc
  have h0 : c * y = M 0 0 * x + M 0 1 := by
    simpa [Matrix.mulVec, dotProduct, Units.smul_def] using congrFun hc 0
  have h1 : (c : ℝ) = M 1 0 * x + M 1 1 := by
    simpa [Matrix.mulVec, dotProduct, Units.smul_def] using congrFun hc 1
  rw [moebius, ← h0, ← h1, mul_div_cancel_left₀ _ c.ne_zero]

/-- Almost no point of the line is the pole of a matrix. -/
private theorem ae_ne_pole (M : SL(2, ℝ)) : ∀ᵐ x, M 1 0 * x + M 1 1 ≠ 0 := by
  refine Set.Subsingleton.measure_zero (fun x hx y hy => ?_) _
  simp only [mem_compl_iff, mem_ofPred_eq, not_not] at hx hy
  by_contra hxy
  have h0 : M 1 0 = 0 := (mul_eq_zero.1 (by linear_combination hx - hy :
    M 1 0 * (x - y) = 0)).resolve_right (sub_ne_zero.2 hxy)
  rw [h0, zero_mul, zero_add] at hx
  refine zero_ne_one (α := ℝ) ?_
  rw [← M.2, Matrix.det_fin_two, h0, hx, mul_zero, mul_zero, sub_zero]

/-- **The natural extension.**  A homeomorphism of the real projective line extends to a continuous
injective map of the upper half-plane that keeps all relations with matrices. -/
theorem exists_naturalExtension (h : ℙ ℝ (Fin 2 → ℝ) ≃ ℙ ℝ (Fin 2 → ℝ))
    (hc : Continuous fun t : ℝ => lineDirection (h (circlePoint t))) :
    ∃ E : ℍ → ℍ, Continuous E ∧ Injective E ∧
      ∀ M N : SL(2, ℝ), (∀ x, h (M • x) = N • h x) → ∀ z, E (M • z) = N • E z := by
  -- a rotation brings the point at infinity into place
  obtain ⟨θ, hθ⟩ := exists_circlePoint_eq (h.symm (circlePoint (π / 2)))
  set R := planeRotation (π / 2 - θ) with hRdef
  have hR : h (R • circlePoint (π / 2)) = circlePoint (π / 2) := by
    rw [planeRotation_smul_circlePoint, sub_sub_cancel, hθ, h.apply_symm_apply]
  have hne (x : ℝ) : h (R • realPoint x) ≠ circlePoint (π / 2) := fun hx =>
    realPoint_ne x (MulAction.injective R (h.injective (hx.trans hR.symm)))
  set f : ℝ → ℝ := fun x => coordinate (h (R • realPoint x))
  have hf (x : ℝ) : realPoint (f x) = h (R • realPoint x) := (realPoint_coordinate (hne x)).2
  have hfc : Continuous f := by
    have h1 : Continuous fun x : ℝ => lineDirection (h (R • realPoint x)) := by
      simp only [realPoint_eq_circlePoint, hRdef, planeRotation_smul_circlePoint]
      exact hc.comp (Real.continuous_arctan.sub continuous_const)
    exact (continuous_snd.comp h1).div (continuous_const.sub (continuous_fst.comp h1))
      fun x => sub_ne_zero.2 (realPoint_coordinate (hne x)).1.symm
  have hfb : Bijective f := by
    refine ⟨fun x y hxy => realPoint_injective (MulAction.injective R (h.injective ?_)),
      fun y => ?_⟩
    · rw [← hf, ← hf, hxy]
    · have hy : R⁻¹ • h.symm (realPoint y) ≠ circlePoint (π / 2) := fun e => realPoint_ne y <| by
        rw [← hR, ← e, smul_inv_smul, h.apply_symm_apply]
      refine ⟨coordinate (R⁻¹ • h.symm (realPoint y)), realPoint_injective ?_⟩
      rw [hf, (realPoint_coordinate hy).2, smul_inv_smul, h.apply_symm_apply]
  obtain ⟨E, hE, hi, hE'⟩ := exists_extension_of_bijective hfc hfb
  refine ⟨fun z => E (R⁻¹ • z), hE.comp (continuous_const_smul _), hi.comp (MulAction.injective _),
    fun M N hMN z => ?_⟩
  have hz := hE' (R⁻¹ * M * R) N ?_ (R⁻¹ • z)
  · rwa [mul_smul, smul_inv_smul, mul_smul] at hz
  filter_upwards [ae_ne_pole (R⁻¹ * M * R)] with x hx
  refine (moebius_eq_of_smul_realPoint ?_).symm
  rw [hf, hf, ← hMN, ← smul_realPoint hx, mul_smul, mul_smul, smul_inv_smul]

end FurtherTheory.LagrangianFloer
