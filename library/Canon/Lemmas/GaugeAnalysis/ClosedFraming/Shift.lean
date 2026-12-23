/-
A shift exists when there are finitely many classes of irreducible critical points.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Grade
import Canon.Lemmas.InstantonFloer.Closed.GradientCovariance
import Canon.Lemmas.Manifold.MFDerivZero

/-!
# Existence of a shift

Just off zero the Hessian at a connection has no eigenvalues, and gauge equivalent connections
have the same eigenvalues. So finitely many classes with injective Hessians leave room for a
shift. At an irreducible connection the Hessian of a non-degenerate critical point is injective: a
parallel imaginary function of constant length one would fix the connection.

## Main results

* `FarTopology.InstantonClosed.eq_zero_of_isNondegenerate`: injectivity at irreducible points.
* `FarTopology.InstantonClosed.exists_isShift`: a shift exists.
-/

open Set Module MeasureTheory Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A parallel imaginary function at an irreducible connection vanishes. -/
theorem eq_zero_of_covDeriv_eq_zero [PreconnectedSpace M] {A : Form M}
    (hirr : IsIrreducible e A) {ξ : M → ℍ[ℝ]} (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ)
    (hre : ∀ x, (ξ x).re = 0) (hpar : covDeriv e A ξ = 0) : ξ = 0 := by
  have hd : ∀ a x, e.deriv a ξ x = ξ x * A a x - A a x * ξ x := fun a x => by
    have h := congrFun (congrFun hpar a) x
    simp only [covDeriv, Pi.zero_apply, Ring.lie_def] at h
    rw [eq_neg_of_add_eq_zero_left h, neg_sub]
  have hξd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ξ x := fun x =>
    (hξ x).mdifferentiableAt (by simp)
  have hsq : ∀ x, ξ x * ξ x = ((-‖ξ x‖ ^ 2 : ℝ) : ℍ[ℝ]) := fun x => by
    have h := Quaternion.normSq_eq_norm_mul_self (ξ x)
    rw [Quaternion.normSq_def', hre x] at h
    ext <;> simp [hre x, sq] <;> linarith
  have hqd : ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => ξ y * ξ y) x := fun x =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).isBoundedBilinearMap.contDiff.comp_contMDiff
      (hξ.prodMk_space hξ) x).mdifferentiableAt (n := ∞) (by simp)
  have hzero : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => ξ y * ξ y) x = 0 := fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [(Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ x)) v).symm, map_sum]
    refine (Finset.sum_eq_zero fun k _ => ?_).trans rfl
    rw [map_smul, e.isFrame.toBasisAt_coe]
    have h : e.deriv k (fun y => ξ y * ξ y) x = 0 := by
      rw [e.deriv_fun_mul k (hξd x) (hξd x), hd]
      simp only [sub_mul, mul_sub]
      rw [mul_assoc (A k x) (ξ x) (ξ x), ← mul_assoc (ξ x) (ξ x) (A k x), hsq x,
        Quaternion.coe_commutes, ← mul_assoc]
      abel
    have h0 : mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun y => ξ y * ξ y) x (e.toFun k x) = 0 := h
    rw [h0]
    exact smul_zero _
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  have hnorm : ∀ x, ‖ξ x‖ = ‖ξ x₀‖ := fun x => by
    have h := Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected isOpen_univ isPreconnected_univ
      (fun y _ => hqd y) (fun y _ => hzero y) (mem_univ x) (mem_univ x₀)
    rw [hsq, hsq, Quaternion.coe_inj, neg_inj] at h
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h
  set r := ‖ξ x₀‖
  have hr : r ≠ 0 := norm_ne_zero_iff.2 hx₀
  have hg : (fun x => r⁻¹ • ξ x) ∈ gaugeGroup M :=
    ⟨(contMDiff_const (I' := 𝓘(ℝ, ℝ)) (c := r⁻¹)).smul hξ, fun x => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), hnorm x, inv_mul_cancel₀ hr]⟩
  have hfix : gaugeTransform e (fun x => r⁻¹ • ξ x) A = A := funext fun a => funext fun x => by
    have hn0 : r⁻¹ • ξ x ≠ 0 := fun h0 => by simpa [h0] using hg.2 x
    rw [gaugeTransform, show (fun y => r⁻¹ • ξ y) = r⁻¹ • ξ from rfl,
      e.deriv_const_smul a _ (hξd x), hd, smul_sub, ← smul_mul_assoc, ← mul_smul_comm,
      mul_sub, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
    abel
  have h1 : ∀ c : ℝ, c ≠ 0 → r⁻¹ • ξ x₀ ≠ (c : ℍ[ℝ]) := fun c hc h0 => hc (by
    simpa [hre x₀] using (congrArg QuaternionAlgebra.re h0).symm)
  rcases hirr _ hg hfix with h | h
  · exact h1 1 one_ne_zero (by simpa using congrFun h x₀)
  · exact h1 (-1) (by norm_num) (by simpa using congrFun h x₀)

variable [MeasurableSpace M] [BorelSpace M] (P : PerturbationFamily e) (π : P.Element)

/-- At an irreducible non-degenerate point the Hessian is injective. -/
theorem eq_zero_of_isNondegenerate [PreconnectedSpace M] {A : Form M}
    (hirr : IsIrreducible e A) (h : IsNondegenerate P π A) {u : Pair M} (hu : IsSmoothPair u)
    (h0 : hessian P π A u = 0) : u = 0 :=
  Prod.ext (eq_zero_of_covDeriv_eq_zero hirr hu.1 hu.2.1 (h u hu h0).2) (h u hu h0).1

variable [CompactSpace M] [T2Space M]

/-- **A shift exists**, if there are finitely many classes and they are non-degenerate. -/
theorem exists_isShift [PreconnectedSpace M] [Finite (IrreducibleCriticalClass P π)]
    (hnd : ∀ A ∈ criticalSet P π, IsIrreducible e A → IsNondegenerate P π A) :
    ∃ δ, IsShift P π δ := by
  have hreg : ∀ {B : Form M} (hB : IsConnection B),
      SpectralFlow.RegularOperator (hessianEnd P π hB) := fun hB =>
    (solvableOperator_hessianEnd P π hB).toRegularOperator
  have hsurj : ∀ c : IrreducibleCriticalClass P π, ∃ B, IrreducibleCriticalClass.mk B = c :=
    fun ⟨_, B, hB⟩ => ⟨B, Subtype.ext hB⟩
  choose rep hrep using hsurj
  have hall := (hreg (isConnection_trivial (M := M))).eventually_forall_eigenspace_eq_bot.and
    (eventually_all.2 fun c => (hreg (rep c).2.1.1).eventually_forall_eigenspace_eq_bot)
  obtain ⟨δ, ⟨h0, hc⟩, hδ⟩ := (hall.and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, fun A μ hA ⟨u, hu, hne, heq⟩ => not_le.1 fun hle => ?_⟩
  obtain ⟨hμ₁, hμ₂⟩ := abs_le.1 hle
  have hno : ∀ {B : Form M} (hB : IsConnection B) {w : Pair M}, IsSmoothPair w →
      SpectralFlow.eigenspace ((hessianEnd P π hB).toPMap ⊤) μ = ⊥ →
        hessian P π B w = μ • w → w = 0 := fun hB w hw hbot hwe => by
    have hv : ofPair e w hw ∈ SpectralFlow.eigenspace ((hessianEnd P π hB).toPMap ⊤) μ := by
      rw [SpectralFlow.mem_eigenspace_toPMap_iff]
      refine toPair_injective ?_
      rw [toPair_hessianEnd, map_smul, toPair_ofPair, hwe]
    rw [hbot, Submodule.mem_bot] at hv
    rw [← toPair_ofPair w hw, hv, map_zero]
  rcases hA with ⟨rfl, hμ⟩ | ⟨hA, hirr⟩
  · exact hne (hno isConnection_trivial hu (h0 μ ⟨hμ₁, hμ₂⟩ hμ) heq)
  obtain rfl | hμ := eq_or_ne μ 0
  · exact hne (eq_zero_of_isNondegenerate P π hirr (hnd A hA hirr) hu
      (heq.trans (zero_smul ℝ u)))
  obtain ⟨g, hg, hgB⟩ := exists_gauge_of_mk_eq P π (B := ⟨A, hA, hirr⟩)
    (hrep (IrreducibleCriticalClass.mk ⟨A, hA, hirr⟩)).symm
  have hw := hno (rep _).2.1.1 (hu.gaugeConj hg) (hc _ μ ⟨hμ₁, hμ₂⟩ hμ) (by
    rw [hgB, hessian_gaugeTransform P π hg hA.1 hu, heq]
    refine Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_) <;>
      simp)
  refine hne (Prod.ext (funext fun x => ?_) (funext fun a => funext fun x => ?_))
  · have h := congrArg (fun w => g x * w * star (g x)) (congrFun (congrArg Prod.fst hw) x)
    simpa [← mul_assoc, mul_star_of_mem_gaugeGroup hg, mul_assoc _ (g x) (star (g x))] using h
  · have h := congrArg (fun w => g x * w * star (g x)) (congrFun (congrFun (congrArg Prod.snd hw) a) x)
    simpa [← mul_assoc, mul_star_of_mem_gaugeGroup hg, mul_assoc _ (g x) (star (g x))] using h

end FarTopology.InstantonClosed

end
