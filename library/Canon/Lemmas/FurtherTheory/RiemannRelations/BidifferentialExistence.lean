/-
The fundamental bidifferential of a canonical system of loops exists.
-/
import Canon.Lemmas.FurtherTheory.RiemannRelations.PolarKernel
import Canon.Lemmas.FurtherTheory.RiemannRelations.SecondKind

/-!
# Existence of the fundamental bidifferential

The forms with a double pole whose periods are those of conjugates of holomorphic forms are a
symmetric bidifferential.  Its periods along the first loops of a canonical system are the dual
forms of these loops, so a symmetric combination of holomorphic forms removes them.

## Main results

* `exists_isSymm_hasDoublePole`: existence of the fundamental bidifferential.
-/

open Set Filter StableMappingClass.Moduli RiemannSurface TopologicalRecursion Complex
open scoped Topology ContDiff Manifold ComplexConjugate Real

noncomputable section

namespace FurtherTheory.RiemannRelations

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- A form with a double pole may be changed by a holomorphic form. -/
theorem HasDoublePole.add {w η : X → ℂ} {p : X} {c : ℂ} (hw : HasDoublePole w p c)
    (hη : ∀ q, AnalyticAt ℂ (chartCoeff η q) (extChartAt 𝓘(ℂ) q q)) :
    HasDoublePole (fun q => w q + η q) p c := by
  obtain ⟨h1, F, hF, h2⟩ := hw
  refine ⟨fun q hq => ((h1 q hq).add (hη q)).congr
    (Eventually.of_forall fun z => (add_mul _ _ _).symm), _, hF.add (hη p), h2.mono fun z hz => ?_⟩
  refine (add_mul _ _ _).trans ((congrArg (· + _) hz).trans (add_assoc _ _ _))

variable [RiemannSurface X] [CompactSpace X] [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X}

/-- **The fundamental bidifferential exists**: a symmetric bidifferential with a double pole on the
diagonal and no other pole, without periods along the first loops. -/
theorem exists_isSymm_hasDoublePole (hg : Module.finrank ℂ (holomorphicOneForms X) = g)
    (h : IsCanonicalLoopSystem A B) :
    ∃ W : X → X → ℂ, (∀ p q, W p q = W q p) ∧ (∀ p, HasDoublePole (W p) p 1) ∧
      ∀ i p, (∀ t, A i t ≠ p) → integralAlong (W p) (A i) = 0 := by
  have hA := fun i => (h.isSimpleLoop_A i).contMDiff
  have hA1 : ∀ i, A i 1 = A i 0 := fun i => by simpa using (h.isSimpleLoop_A i).periodic 0
  have hex : ∀ i, ∃ η : holomorphicOneForms X, IsDualForm η.1 (A i) := fun i => by
    obtain ⟨η, hη⟩ := exists_isDualForm (hA i).continuous
    exact ⟨⟨η, hη.1⟩, hη⟩
  choose a ha using hex
  choose η hη using fun j => (loopPeriods_bijective hg h).2 (Pi.single j 1)
  choose r u F τ ψ hu using fun p : X => exists_isPolarFunction_of_mem_nhds (chartMem p)
    (mem_chart_target ℂ p) 1 univ_mem
  let ev : X → holomorphicOneForms X →ₗ[ℂ] ℂ := fun p =>
    { toFun := fun θ => θ.1 (chartMem p) (chartAt ℂ p p)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let θ : X → holomorphicOneForms X := fun p => ∑ j, ev p (a j) • η j
  have hs : ∀ q : X, (chartMem q).1.symm (chartAt ℂ q q) = q := fun q =>
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  refine ⟨fun p q => del (u p + F p) (chartMem q) (chartAt ℂ q q) + ev q (θ p), fun p q => ?_,
    fun p => ?_, fun i p hp => ?_⟩
  · have hS : ∀ i j, loopIntegral (a j).1 (A i) = loopIntegral (a i).1 (A j) := fun i j => by
      have him : (hermitianProduct X (a i) (a j)).im = 0 := by
        obtain rfl | hij := eq_or_ne i j
        · exact conj_eq_iff_im.1 (conj_hermitianProduct _ _)
        · exact (ha i).im_hermitianProduct_eq_zero (ha j) (hA i) (hA j) (hA1 i) (hA1 j)
            (h.disjoint_A_A i j hij)
      refine mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) ?_
      rw [← (ha i).hermitianProduct_eq (hA i), ← (ha j).hermitianProduct_eq (hA j)]
      exact (conj_eq_iff_im.2 him).symm.trans (conj_hermitianProduct _ _)
    have hev : ∀ p j, ev p (a j) = ∑ i, loopIntegral (a j).1 (A i) * ev p (η i) := fun p j => by
      simp only [← smul_eq_mul, ← map_smul, ← map_sum]
      congr 1
      refine (loopPeriods_bijective hg h).1 ?_
      simp only [map_sum, map_smul, hη]
      funext k
      simp [Pi.single_apply]
      rfl
    have hθ : ev q (θ p) = ev p (θ q) := by
      simp only [θ, map_sum, map_smul, smul_eq_mul, hev, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hS i j]
      ring
    obtain rfl | hpq := eq_or_ne p q
    · rfl
    · have h1 := (hu p).1.del_comm (hu q).1 (by rwa [hs, hs])
      rw [one_mul, one_mul] at h1
      exact congrArg₂ (· + ·) h1 hθ
  · exact (hu p).1.hasDoublePole.add (analyticAt_chartCoeff (θ p).2)
  · have h1 := (hu p).1.hasDoublePole.integralAlong_eq_add (analyticAt_chartCoeff (θ p).2)
      (fun q _ => (add_sub_cancel_left _ _).symm) (hA i) hp
    have h2 : conj (loopIntegral (ψ p) (A i)) = -ev p (a i) := by
      refine mul_left_cancel₀ (ofReal_ne_zero.2 Real.pi_ne_zero) ?_
      have h3 := (ha i).hermitianProduct_eq (θ := ⟨ψ p, (hu p).1.mem_holomorphicOneForms⟩) (hA i)
      rw [← conj_hermitianProduct, hermitianProduct_apply,
        (hu p).1.formPairing_conj_eq (a i).2] at h3
      have h4 := congrArg conj h3
      rw [conj_conj, map_mul, conj_ofReal] at h4
      rw [← h4, mul_one, mul_neg]
      rfl
    have h3 : loopIntegral (θ p).1 (A i) = ev p (a i) := by
      have h4 : loopPeriods hA (θ p) = fun i => ev p (a i) := by
        simp only [θ, map_sum, map_smul, hη]
        funext i
        simp [Pi.single_apply]
      exact congrFun h4 i
    refine h1.trans ?_
    rw [(hu p).1.integralAlong_eq (hA i) (by simpa only [hs] using hp) (hA1 i), h2,
      ← loopIntegral_formOf, formOf_coefficient (θ p).2, h3, neg_add_cancel]

end FurtherTheory.RiemannRelations
