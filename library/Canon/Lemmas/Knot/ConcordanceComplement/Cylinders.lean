/-
The annuli of a link concordance as cylinders in ℝ⁴ minus the origin.
-/
import Canon.Knot.LinkConcordance
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A concordance as cylinders in `ℝ⁴ ∖ 0`

The map `(x, h) ↦ exp h • x` carries `S³ × ℝ` to `ℝ⁴` minus the origin. A concordance of two links
of the sphere goes to immersed cylinders, one for each component, disjoint and embedded modulo the
period, that are cones over the first link below the unit sphere and over the second one outside
the sphere of radius `exp 1`.

## Main definitions and results

* `Knot.ConcordanceCylinders p q`: such cylinders for two families of curves `p`, `q`.
* `Knot.Link.Concordant.nonempty_concordanceCylinders`: a concordance gives them.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Module

namespace Knot

/-- Cylinders in `ℝ⁴` minus the origin joining the cones over two families of curves of the unit
sphere: the form taken by a concordance under `(x, h) ↦ exp h • x`. -/
structure ConcordanceCylinders {m : ℕ} (p q : Fin m → ℝ → EuclideanSpace ℝ (Fin 4)) where
  /-- The cylinders. -/
  toFun : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 4)
  /-- The cylinders are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (toFun i)
  /-- The cylinders have period `2π` in the first variable. -/
  periodic : ∀ i t u, toFun i (t + 2 * Real.pi, u) = toFun i (t, u)
  /-- The cylinders are immersed. -/
  injective_fderiv : ∀ i x, Function.Injective (fderiv ℝ (toFun i) x)
  /-- The cylinders are disjoint and embedded modulo the period. -/
  injective : ∀ i j s t u v, toFun i (s, u) = toFun j (t, v) →
    i = j ∧ u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)
  /-- The length of the collars at both ends. -/
  ε : ℝ
  /-- The collars are not empty. -/
  ε_pos : 0 < ε
  /-- The lower ends are cones over the first family. -/
  apply_of_lt : ∀ i t u, u < ε → toFun i (t, u) = Real.exp u • p i t
  /-- The upper ends are cones over the second family. -/
  apply_of_gt : ∀ i t u, 1 - ε < u → toFun i (t, u) = Real.exp u • q i t
  /-- The first family lies on the unit sphere. -/
  norm_bottom : ∀ i t, ‖p i t‖ = 1
  /-- The second family lies on the unit sphere. -/
  norm_top : ∀ i t, ‖q i t‖ = 1
  /-- The middles of the cylinders lie between the two spheres. -/
  norm_mem : ∀ i t u, 0 < u → u < 1 → 1 < ‖toFun i (t, u)‖ ∧ ‖toFun i (t, u)‖ < Real.exp 1

/-- **A concordance gives cylinders.** -/
theorem Link.Concordant.nonempty_concordanceCylinders {m : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (h : L.Concordant L') :
    Nonempty (ConcordanceCylinders (fun i t => (L i t : EuclideanSpace ℝ (Fin 4)))
      fun i t => (L' i t : EuclideanSpace ℝ (Fin 4))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨F, hs, hp, h0, h1, hmid, hinj, hd⟩ := h
  choose ε₀ hε₀ h0 using h0
  choose ε₁ hε₁ h1 using h1
  obtain ⟨ε, hε, hεle⟩ : ∃ ε > 0, ∀ i, ε ≤ ε₀ i ∧ ε ≤ ε₁ i :=
    ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Set.Ioi 0)).and (Filter.eventually_all.2 fun i =>
      ((eventually_le_nhds (hε₀ i)).filter_mono nhdsWithin_le_nhds).and
        ((eventually_le_nhds (hε₁ i)).filter_mono nhdsWithin_le_nhds))).exists
  let G : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) :=
    fun i z => Real.exp (F i z).2 • ((F i z).1 : EuclideanSpace ℝ (Fin 4))
  have hFfst : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
      fun z => ((F i z).1 : EuclideanSpace ℝ (Fin 4)) := fun i =>
    (contMDiff_coe_sphere (n := 3)).comp (contMDiff_fst.comp (hs i))
  have hc1 : ∀ i, ContDiff ℝ ∞ fun z => ((F i z).1 : EuclideanSpace ℝ (Fin 4)) := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (hFfst i)
  have hc2 : ∀ i, ContDiff ℝ ∞ fun z => (F i z).2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (contMDiff_snd.comp (hs i))
  have hnorm : ∀ i z, ‖G i z‖ = Real.exp (F i z).2 := fun i z => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine ⟨⟨G, fun i => (hc2 i).exp.smul (hc1 i), fun i t u => ?_, fun i z => ?_,
    fun i j s t u v he => ?_, ε, hε, fun i t u hu => ?_, fun i t u hu => ?_,
    fun i t => norm_eq_of_mem_sphere _, fun i t => norm_eq_of_mem_sphere _,
    fun i t u hu hu' => ?_⟩⟩
  · simp only [G, hp]
  · -- immersion
    let a : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) := fun z => ((F i z).1 : EuclideanSpace ℝ (Fin 4))
    let b : ℝ × ℝ → ℝ := fun z => (F i z).2
    have ha : HasFDerivAt a (fderiv ℝ a z) z := ((hc1 i).differentiable (by simp) z).hasFDerivAt
    have hb : HasFDerivAt b (fderiv ℝ b z) z := ((hc2 i).differentiable (by simp) z).hasFDerivAt
    rw [show G i = (fun x => Real.exp (b x)) • a from rfl, (hb.exp.smul ha).fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have horth : ⟪a z, fderiv ℝ a z v⟫ = 0 := by
      have h2 := fderiv_inner_apply ℝ (ha.differentiableAt) (ha.differentiableAt) v
      rw [show (fun z => ⟪a z, a z⟫) = fun _ => (1 : ℝ) from funext fun z => by
        rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow], fderiv_const_apply,
        real_inner_comm] at h2
      simp only [zero_apply] at h2
      rw [real_inner_comm]
      linarith
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply] at hv
    have hbv : fderiv ℝ b z v = 0 := by
      have h2 := congrArg (fun e => ⟪a z, e⟫) hv
      simp only [inner_add_right, real_inner_smul_right, horth, mul_zero, zero_add,
        inner_zero_right, real_inner_self_eq_norm_sq, a, norm_eq_of_mem_sphere, one_pow, mul_one,
        smul_eq_mul] at h2
      exact (mul_eq_zero.1 h2).resolve_left (Real.exp_pos _).ne'
    have hav : fderiv ℝ a z v = 0 := by
      simp only [hbv, smul_eq_mul, mul_zero, zero_smul, add_zero, smul_eq_zero,
        (Real.exp_pos _).ne', false_or] at hv
      exact hv
    have h1F : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) (fun z => (F i z).1) z :=
      (contMDiff_fst.comp (hs i)).mdifferentiableAt (by simp)
    have h2F : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun z => (F i z).2) z :=
      (contMDiff_snd.comp (hs i)).mdifferentiableAt (by simp)
    have hι : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4))
        (F i z).1 :=
      ((contMDiff_coe_sphere (m := 1)) _).mdifferentiableAt one_ne_zero
    have ea : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) a z v =
        fderiv ℝ a z v := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      rfl
    have eb : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) b z v = fderiv ℝ b z v := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
      rfl
    refine hd i z (Eq.trans ?_ (map_zero _).symm)
    refine (DFunLike.congr_fun (mfderiv_prodMk h1F h2F) v).trans ?_
    refine Prod.ext ?_ (eb.trans hbv)
    refine injective_mvfderiv_subtypeVal_sphere (n := 3) (F i z).1 ?_
    have hc := mfderiv_comp_apply z hι h1F v
    exact (hc.symm.trans (ea.trans hav)).trans (map_zero _).symm
  · have hh : (F i (s, u)).2 = (F j (t, v)).2 :=
      Real.exp_injective (by rw [← hnorm i, ← hnorm j]; exact congrArg _ he)
    refine hinj i j s t u v (Prod.ext (Subtype.ext ?_) hh)
    simp only [G, hh] at he
    exact smul_right_injective _ (Real.exp_pos _).ne' he
  · simp only [G, h0 i t u (hu.trans_le (hεle i).1)]
  · simp only [G, h1 i t u (lt_of_le_of_lt (by linarith [(hεle i).2]) hu)]
  · rw [hnorm, Real.one_lt_exp_iff, Real.exp_lt_exp]
    exact hmid i t u hu hu'

end Knot
