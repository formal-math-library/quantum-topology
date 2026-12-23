/-
Logarithms on a thickened annulus.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.ClosureData
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameClass
import Canon.Lemmas.Surface.AnnulusTwist

/-!
# Logarithms on a thickened annulus

The quotient of two maps from a thickened annulus to the circle has a logarithm if it has one on the
edges.  The logarithm may be given on both edges, if one of the maps is changed by a twist of the
annulus.

## Main results

* `InstantonKnot.exists_twist_log`
* `InstantonKnot.exists_auxiliary_log`: the same for the auxiliary surface of a closure.
-/

open Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open Surface.AnnulusTwist GaugeAnalysis.KnotClosure

theorem profile_sideLevel (i : Fin 2) : profile (sideLevel i) = sideLevel i := by
  fin_cases i
  · exact profile_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)
  · exact profile_of_ge (show (2 / 3 : ℝ) ≤ 1 by norm_num)

/-- A twist by whole turns fixes the edges. -/
theorem twist_sideLevel (k : ℤ) (z : Circle) (i : Fin 2) :
    twist k (z, sideLevel i) = (z, sideLevel i) := by
  rw [twist_apply, profile_sideLevel]
  fin_cases i
  · simp [sideLevel]
  · simp [sideLevel, mul_comm (2 * Real.pi) (k : ℝ)]

/-- On a thickened annulus the logarithm of a map to the circle may be given on both edges, if the
annulus is twisted. -/
theorem exists_twist_log {g : Circle → ℂ} {l : Circle → ℝ} (hl : Continuous l)
    (hg : ∀ z, g z = z * Complex.exp (l z * Complex.I))
    {θ : Icc (-1 : ℝ) 1 × Circle × unitInterval → ℂ} (hθ : Continuous θ) (hn : ∀ p, ‖θ p‖ = 1)
    {a : Fin 2 → Icc (-1 : ℝ) 1 × Circle → ℝ} (ha : ∀ i, Continuous (a i))
    (h : ∀ i q, g q.2 = θ (q.1, q.2, sideLevel i) * Complex.exp (a i q * Complex.I)) :
    ∃ (k : ℤ) (b : Icc (-1 : ℝ) 1 × Circle × unitInterval → ℝ), Continuous b ∧
      (∀ i q, b (q.1, q.2, sideLevel i) = a i q) ∧
        ∀ p, g (twist k p.2).1 = θ p * Complex.exp (b p * Complex.I) := by
  have hconn : PreconnectedSpace (Icc (-1 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  let o : Icc (-1 : ℝ) 1 := ⟨0, by norm_num⟩
  have : Nonempty (Icc (-1 : ℝ) 1) := ⟨o⟩
  -- the logarithm for the product
  obtain ⟨c, hc, hcθ⟩ : SameClassOn univ θ fun p => g p.2.1 := by
    let s (r : unitInterval) (t : Icc (-1 : ℝ) 1) : Icc (-1 : ℝ) 1 := ⟨r * t, abs_le.1 (by
      rw [abs_mul, abs_of_nonneg r.2.1]
      exact mul_le_one₀ r.2.2 (abs_nonneg _) (abs_le.2 t.2))⟩
    have hs : Continuous fun p : unitInterval × Icc (-1 : ℝ) 1 => s p.1 p.2 :=
      Continuous.subtype_mk (by fun_prop) _
    have h2 := SameClassOn.of_continuous
      (F := fun (r : unitInterval) (p : Icc (-1 : ℝ) 1 × Circle × unitInterval) =>
        θ (s r p.1, p.2.1, r * p.2.2)) (hθ.comp ((hs.comp (by fun_prop :
          Continuous fun p : unitInterval × Icc (-1 : ℝ) 1 × Circle × unitInterval =>
            (p.1, p.2.1))).prodMk (by fun_prop))) (fun _ _ => hn _) 1 0
    refine (h2.congr (fun p _ => ?_) fun p _ => ?_).trans
      (η := fun p => θ (o, p.2.1, 0)) ⟨fun p => a 0 (o, p.2.1), ?_, fun p _ => h 0 (o, p.2.1)⟩
    · exact congrArg θ (Prod.ext (Subtype.ext (by simp [s])) (Prod.ext rfl (by simp)))
    · exact congrArg θ (Prod.ext (Subtype.ext (by simp [s, o])) (Prod.ext rfl (by simp)))
    · exact ((ha 0).comp (by fun_prop)).continuousOn
  rw [continuousOn_univ] at hc
  -- on the edges it is right up to whole turns
  have key (i : Fin 2) : ∃ m : ℤ, ∀ q : Icc (-1 : ℝ) 1 × Circle,
      c (q.1, q.2, sideLevel i) = a i q + m * (2 * Real.pi) := by
    refine Circle.exists_int_of_exp_eq (by fun_prop) (ha i) fun q => Circle.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    have h2 : θ (q.1, q.2, sideLevel i) ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; norm_num)
    exact mul_left_cancel₀ h2 ((hcθ (q.1, q.2, sideLevel i) trivial).symm.trans (h i q))
  obtain ⟨m₀, hm₀⟩ := key 0
  obtain ⟨m₁, hm₁⟩ := key 1
  have hp := contDiff_profile.continuous
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (k : ℝ) = m₀ - m₁ := ⟨m₀ - m₁, by push_cast; rfl⟩
  refine ⟨k, fun p => c p - m₀ * (2 * Real.pi) + 2 * Real.pi * k * profile p.2.2 +
    l (twist k p.2).1 - l p.2.1, by fun_prop, Fin.forall_fin_two.2 ⟨fun q => ?_, fun q => ?_⟩,
      fun p => ?_⟩
  · simp only [hm₀, profile_sideLevel, twist_sideLevel]
    rw [show (sideLevel 0 : ℝ) = 0 from rfl]
    ring
  · simp only [hm₁, profile_sideLevel, twist_sideLevel]
    rw [hk, show (sideLevel 1 : ℝ) = 1 from rfl]
    ring
  · have h2 : (p.2.1 : ℂ) = θ p * Complex.exp ((c p - l p.2.1 : ℝ) * Complex.I) := by
      refine mul_right_cancel₀ (Complex.exp_ne_zero (l p.2.1 * Complex.I)) ?_
      rw [← hg, mul_assoc, ← Complex.exp_add]
      refine (hcθ p trivial).trans ?_
      congr 2
      push_cast
      ring
    have h3 : ((twist k p.2).1 : ℂ) =
        p.2.1 * Complex.exp ((2 * Real.pi * k * profile p.2.2 : ℝ) * Complex.I) := by
      rw [twist_apply, Circle.coe_mul, Circle.coe_exp]
    rw [hg, h3, h2, mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
    refine congrArg _ (Complex.exp_eq_exp_iff_exists_int.2 ⟨m₀, ?_⟩)
    push_cast
    ring

open GaugeAnalysis in
/-- The collapse of the circle is homotopic to the identity. -/
theorem exists_log_collapse {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ∃ l : Circle → ℝ, Continuous l ∧
    ∀ z : Circle, collapse δ z = z * Complex.exp (l z * Complex.I) := by
  refine ⟨fun z => Complex.arg (collapse δ z * (starRingEnd ℂ) z),
    continuous_iff_continuousAt.2 fun z => ?_, fun z => ?_⟩
  · have h1 := (contDiffAt_collapse (δ := δ) hδ hδ1 z.norm_coe).continuousAt
    exact ContinuousAt.comp (f := fun z : Circle => collapse δ z * (starRingEnd ℂ) z)
      (Complex.continuousAt_arg (collapse_mul_conj_mem_slitPlane hδ hδ1 z.norm_coe))
      ((h1.comp (f := fun z : Circle => (z : ℂ)) continuous_subtype_val.continuousAt).mul
        (Complex.continuous_conj.comp continuous_subtype_val).continuousAt)
  · have h1 := Complex.norm_mul_exp_arg_mul_I (collapse δ z * (starRingEnd ℂ) z)
    rw [norm_mul, RCLike.norm_conj, norm_collapse hδ hδ1 z.norm_coe, Circle.norm_coe, mul_one,
      Complex.ofReal_one, one_mul] at h1
    rw [h1, mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num

section Auxiliary

open Sutured GaugeAnalysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {Y : Type*} [TopologicalSpace Y]
  [ChartedSpace H Y] [IsManifold I ∞ Y] {oY : Manifold.Orientation I Y}

/-- The auxiliary surface of a closure, if it is an annulus, may be identified with the standard one
in such a way that the logarithm of a map to the circle is the given one on the annuli. -/
theorem exists_auxiliary_log {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (C : γ.Closure oY)
    (e : Fin γ.numAnnuli ≃ Fin 2) {τ₀ : C.T ≃ₜ Circle × unitInterval}
    (hτ₀ : ∀ i z, τ₀ (C.edge i z) = annulusEdge (e i) z) {θ : Y → ℂ} (hθ : Continuous θ)
    (hn : ∀ y, ‖θ y‖ = 1) {a : M → ℝ} (ha : Continuous a)
    (h : ∀ i z, ∀ t ∈ Icc (-1 : ℝ) 1, collapse δ (turnPoint (e i) z) =
      θ (C.inclM (γ.collar i (z, t))) * Complex.exp (a (γ.collar i (z, t)) * Complex.I)) :
    ∃ (τ : C.T ≃ₜ Circle × unitInterval) (b : Icc (-1 : ℝ) 1 × C.T → ℝ),
      (∀ i z, τ (C.edge i z) = annulusEdge (e i) z) ∧ Continuous b ∧
        (∀ i z (t : Icc (-1 : ℝ) 1), a (γ.collar i (z, (t : ℝ))) = b (t, C.edge i z)) ∧
          ∀ q, collapse δ (τ q.2).1 = θ (C.inclT q) * Complex.exp (b q * Complex.I) := by
  obtain ⟨l, hl, hg⟩ := exists_log_collapse hδ hδ1
  have hturn (i) : Continuous (turnPoint i) := continuous_fst.comp (annulusEdge i).continuous
  obtain ⟨k, b, hb, hba, hbθ⟩ := exists_twist_log (g := fun z => collapse δ z) hl hg
    (θ := fun p => θ (C.inclT (p.1, τ₀.symm p.2))) (hθ.comp (C.inclT.continuous.comp (by fun_prop)))
    (fun _ => hn _) (a := fun i q => a (γ.collar (e.symm i) (turnPoint i q.2, (q.1 : ℝ))))
    (fun i => ha.comp ((γ.collar _).contMDiff.continuous.comp (((hturn i).comp
      continuous_snd).prodMk (by fun_prop)))) fun i q => by
    have h1 : τ₀.symm (q.2, sideLevel i) = C.edge (e.symm i) (turnPoint i q.2) := by
      rw [τ₀.symm_apply_eq, hτ₀, e.apply_symm_apply]
      exact Prod.ext (turnPoint_turnPoint i q.2).symm rfl
    have h2 := h (e.symm i) (turnPoint i q.2) q.1 q.1.2
    rw [e.apply_symm_apply, turnPoint_turnPoint] at h2
    rw [h2, h1, C.glue]
  refine ⟨τ₀.trans (twist k), fun q => b (q.1, τ₀ q.2), fun i z => ?_, by fun_prop,
    fun i z t => ?_, fun q => ?_⟩
  · show twist k (τ₀ (C.edge i z)) = _
    rw [hτ₀]
    exact twist_sideLevel k _ _
  · show _ = b (t, τ₀ (C.edge i z))
    rw [hτ₀]
    refine Eq.trans ?_ (hba (e i) (t, turnPoint (e i) z)).symm
    rw [e.symm_apply_apply, turnPoint_turnPoint]
  · refine (hbθ (q.1, τ₀ q.2)).trans ?_
    rw [τ₀.symm_apply_apply]

end Auxiliary

end FurtherProofs.InstantonKnot
