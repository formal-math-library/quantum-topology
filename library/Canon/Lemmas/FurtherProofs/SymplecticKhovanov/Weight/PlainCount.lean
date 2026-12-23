/-
The signed number of the discs over the bigon without pole.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.RigidCount
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TurnFormula

/-!
# The discs over the bigon without pole

Each rigid disc between the corners of the bigon has one translate that lies over the bigon itself,
and the time isolates it.  So these discs have the signed number of the rigid discs.

## Main results

* `SeidelSmith.HasRegularTurns.cutCount_eq_signedCount`
-/

open HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {d : ℕ} {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {O : Set X}
  {O' : Set (X × PlanePair)} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)}
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {F : ℝ → X → X} {L₀ L₁ : Set X}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {deg : X × PlanePair → ℤ}
  {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {E : X × PlanePair → ℂ}
  {s₀ s₁ τ : ℝ} {b b' : ℂ} {x z : ↥(restingSet L₀ ∩ movingSet F L₁)}

/-- **The discs over the bigon without pole** have the signed number of the rigid discs between the
corners of the bigon. -/
theorem HasRegularTurns.cutCount_eq_signedCount
    (h : HasRegularTurns p o A deg O f E s₀ s₁ τ b b') (hA : IsSuspension K O' A) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
    (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
    (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A) (hF : Φ.ExtendsLocally)
    (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥)
    [Finite (SignedOrbits o A (fun x y _ => deg x - deg y = 1) x z)]
    (hx : x.1.2 = corners (true, false)) (hz : z.1.2 = corners (true, true)) :
    cutCount o A (fun u => ![bigonTime u]) (plainSections O f) x z =
      o.signedCount A x z fun _ => deg x - deg z = 1 := by
  have hM := fun {u} {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
    mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  by_cases hxz : deg x - deg z = 1
  · refine SeidelSmith.cutCount_eq_signedCount (P := fun x y _ => deg x - deg y = 1) hp hp' hα hβ hT
      hJ hF h𝒥 (fun _ => hxz) (fun φ u hu => ?_) (fun u hu hO => ?_) fun u hu t ht => ?_
    · obtain ⟨n, hn, hr⟩ := h.exists_index (hM.1 hu.2).1 hu.1
      obtain rfl : n = 1 := by omega
      obtain ⟨g, -, -, hd, hv⟩ := exists_value_eq_bigonTime (d := d)
        (hu.1.1.bigonPlace_eq PointCondition.centre_mem_strip).1
      refine ⟨hr, g, ⟨hd, .of_forall fun v => (hv v).symm⟩, ![1], one_pos, ?_⟩
      simp only [hv, (hu.1.1.translate _).bigonTime_eq]
      exact hasDerivAt_pi.2 fun i => by simpa using hasDerivAt_id' (0 : ℝ)
    · obtain ⟨φ, hO, v, hv, hcut⟩ := hO
      obtain ⟨-, hvm⟩ := GLUB.eq_setOf_isTranslate hO hv
      have hr := hT.isRegularOfIndex hJ hJ.complex.1 x.2 z.2 hvm hp hp' hcut
      have hb := (hA.isOverBigon (hM.1 hvm).1 hx hz).translate (-bigonTime v)
      rw [add_neg_cancel] at hb
      obtain ⟨t, ht⟩ := GLUB.exists_translate_eq
        (hv.trans (GLUB.isTranslate_translate (-bigonTime v) v))
      exact ⟨t, ht ▸ ⟨hb, fun w => h.notMem_zeros (hM.1 hvm).1 hxz hr (diskShift _ w)⟩⟩
    · have h1 := (hu.1.translate t).bigonTime_eq
      rw [ht.1.bigonTime_eq, zero_add] at h1
      rw [← h1, FarFloer.Signs.translate_zero_eq]
  · rw [show o.signedCount A x z (fun _ => deg x - deg z = 1) = 0 from
      finsum_eq_zero_of_forall_eq_zero fun φ => if_neg hxz]
    refine finsum_eq_zero_of_forall_eq_zero fun φ => finsum_mem_eq_zero_of_forall_eq_zero
      fun w hw => by_contra fun hs => hxz ?_
    obtain ⟨n, hn, hr⟩ := h.exists_index (hM.1 hw.2).1 hw.1
    rw [← hn, hr.eq_of_cutSign_ne_zero hp hp' hT hJ hw.2 hs]
    rfl

end SeidelSmith
