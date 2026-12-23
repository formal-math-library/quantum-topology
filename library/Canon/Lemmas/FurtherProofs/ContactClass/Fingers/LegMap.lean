/-
The map that sends an angle, a time and a parameter of a curve in a page to a point of a leg.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegFlow
import Canon.Lemmas.FurtherProofs.ContactClass.PageCoord

/-!
# The leg map

A page turn carries the legs of a curve in a page over all pages.  The resulting map of the
three-dimensional space is an immersion wherever the curve is transverse to the legs.

## Main results

* `FurtherProofs.ContactClass.IsLegFlow.eq_zero_of_mfderiv_eq_zero`: the kernel of the
  differential.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {r c : ℝ} {q : ℝ → M}

/-- The leg map. -/
def legMap (H Φ : ℝ → M → M) (q : ℝ → M) (p : ℝ × ℝ × ℝ) : M := H p.1 (Φ p.2.1 (q p.2.2))

namespace IsLegFlow

/-- The leg map is smooth. -/
theorem contMDiff_legMap (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (h : IsBookPage o π T H j B lam φ)
    (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (legMap H Φ q) :=
  h.contMDiff_turn.comp (contDiff_fst.contMDiff.prodMk (hΦ.contMDiff.comp
    ((contDiff_fst.comp contDiff_snd).contMDiff.prodMk
      (hq.comp (contDiff_snd.comp contDiff_snd).contMDiff))))

/-- The angle on the legs. -/
theorem legMap_angle (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (h : IsBookPage o π T H j B lam φ)
    (hqp : ∀ u, q u ∉ (⋃ i, range (L i)) ∧ π (q u) = -1) (p : ℝ × ℝ × ℝ) :
    legMap H Φ q p ∉ (⋃ i, range (L i)) ∧ π (legMap H Φ q p) = -Complex.exp (p.1 * Complex.I) := by
  obtain ⟨h1, h2⟩ := hΦ.page p.2.1 _ (hqp p.2.2).1 (hqp p.2.2).2
  refine ⟨h.turn_notMem _ h1, ?_⟩
  rw [legMap, h.angle_turn _ _ h1, h2, mul_neg_one]

/-- **The kernel of the leg map.** -/
theorem eq_zero_of_mfderiv_eq_zero (hΦ : IsLegFlow π T j B lam φ V Φ S r c)
    (h : IsBookPage o π T H j B lam φ) (hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ q)
    (hqp : ∀ u, q u ∉ (⋃ i, range (L i)) ∧ π (q u) = -1) {a s x a' s' x' : ℝ}
    (h0 : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (a, s, x) (a', s', x') = 0) :
    a' = 0 ∧ x' • (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q x (1 : ℝ)) +
      s' • (show Space3 from V (q x)) = 0 := by
  have hF := hΦ.contMDiff_legMap h hq
  -- the map along a line has the derivative zero
  have hc : HasDerivAt (fun ε : ℝ => (a + ε * a', s + ε * s', x + ε * x')) (a', s', x') 0 := by
    have h1 : ∀ u v : ℝ, HasDerivAt (fun ε : ℝ => u + ε * v) v 0 := fun u v => by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add u
    exact (h1 a a').prodMk ((h1 s s').prodMk (h1 x x'))
  have hFc : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3)
      (fun ε : ℝ => legMap H Φ q (a + ε * a', s + ε * s', x + ε * x')) 0 0 := by
    have h1 : ∀ p, p = (a, s, x) → HasMFDerivAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) p
        (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (a, s, x)) := by
      rintro _ rfl
      exact (hF.mdifferentiableAt (by simp)).hasMFDerivAt
    refine ((h1 _ (by simp)).comp (0 : ℝ) hc.hasFDerivAt.hasMFDerivAt).congr_mfderiv
      (ContinuousLinearMap.ext_ring (Eq.trans ?_ h0))
    exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (legMap H Φ q) (a, s, x)) (one_smul ℝ _)
  have ha : a' = 0 := by
    have h1 := hΦ.legMap_angle h hqp (a + 0 * a', s + 0 * s', x + 0 * x')
    have h2 := HasMFDerivAt.comp (0 : ℝ)
      ((h.isOpenBook.1 _ h1.1).1.mdifferentiableAt (by simp)).hasMFDerivAt hFc
    have h3 : HasDerivAt (fun ε : ℝ => -Complex.exp ((a + ε * a' : ℝ) * Complex.I))
        (-(Complex.exp (a * Complex.I) * (a' * Complex.I))) 0 := by
      have h4 : HasDerivAt (fun ε : ℝ => ((a + ε * a' : ℝ) : ℂ)) a' 0 := by
        have := (((hasDerivAt_id (0 : ℝ)).mul_const a').const_add a).ofReal_comp
        simpa using this
      simpa using (h4.mul_const Complex.I).cexp.fun_neg
    have h5 : (π ∘ fun ε : ℝ => legMap H Φ q (a + ε * a', s + ε * s', x + ε * x')) =
        fun ε : ℝ => -Complex.exp ((a + ε * a' : ℝ) * Complex.I) :=
      funext fun ε => (hΦ.legMap_angle h hqp _).2
    rw [h5] at h2
    have h6 := h3.unique (HasFDerivAt.hasDerivAt (𝕜 := ℝ) (F := ℂ)
      (hasMFDerivAt_iff_hasFDerivAt.1 h2))
    have h7 : -(Complex.exp (a * Complex.I) * (a' * Complex.I)) = 0 :=
      h6.trans (map_zero (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π _))
    simpa [Complex.exp_ne_zero] using h7
  subst ha
  refine ⟨rfl, ?_⟩
  -- turn back to the curve
  have hΦs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (Φ t) := fun t =>
    hΦ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hHs : ∀ t, ContMDiff (𝓡 3) (𝓡 3) ∞ (H t) := fun t =>
    h.contMDiff_turn.comp (contMDiff_const.prodMk contMDiff_id)
  have h1 := HasMFDerivAt.comp (g := Φ (-s) ∘ H (-a)) (0 : ℝ)
    (((hΦs (-s)).comp (hHs (-a))).mdifferentiableAt (by simp)).hasMFDerivAt hFc
  have h2 : ((Φ (-s) ∘ H (-a)) ∘ fun ε : ℝ => legMap H Φ q (a + ε * 0, s + ε * s', x + ε * x')) =
      fun ε : ℝ => Φ (ε * s') (q (x + ε * x')) := funext fun ε => by
    simp only [comp_apply, legMap, mul_zero, add_zero]
    rw [← h.turn_add, neg_add_cancel, h.turn_zero, ← hΦ.add, neg_add_cancel_left]
  rw [h2] at h1
  have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun ε : ℝ => q (x + ε * x')) 0
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q x).comp ((1 : ℝ →L[ℝ] ℝ).smulRight x')) := by
    have h4 : HasDerivAt (fun ε : ℝ => x + ε * x') x' 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x').const_add x
    have h5 : ∀ y, y = x → HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) q y (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q x) := by
      rintro _ rfl
      exact (hq.mdifferentiableAt (by simp)).hasMFDerivAt
    exact (h5 _ (by simp)).comp (0 : ℝ) h4.hasFDerivAt.hasMFDerivAt
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun ε : ℝ => ε * s') 0 ((1 : ℝ →L[ℝ] ℝ).smulRight s') := by
    have : HasDerivAt (fun ε : ℝ => ε * s') s' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const s'
    exact this.hasFDerivAt.hasMFDerivAt
  have h5 : ∀ p : ℝ × M, p = (0, q x) → HasMFDerivAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3)
      (fun p : ℝ × M => Φ p.1 p.2) p (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3)
        (fun p : ℝ × M => Φ p.1 p.2) (0, q x)) := by
    rintro _ rfl
    exact (hΦ.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have h6 := hasMFDerivAt_unique h1 ((h5 _ (by simp)).comp (0 : ℝ) (h4.prodMk h3))
  let w : Space3 := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q x (1 : ℝ)
  have h7 := mfderiv_prod_eq_add_apply (v := ((s', x' • w) : ℝ × Space3))
    (hΦ.contMDiff.mdifferentiableAt (x := (0, q x)) (by simp))
  have h8 : mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => Φ p.1 p.2) (0, q x)
      ((s', x' • w) : ℝ × Space3) = 0 := by
    refine Eq.trans (congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) (fun p : ℝ × M => Φ p.1 p.2)
      (0, q x)) (Prod.ext (one_smul ℝ s').symm ?_)) ((congrArg (fun A : ℝ →L[ℝ] Space3 => A 1)
        h6).symm.trans (map_zero (mfderiv (𝓡 3) (𝓡 3) (Φ (-s) ∘ H (-a)) _)))
    exact (map_smul (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q x) x' (1 : ℝ)).symm.trans
      (congrArg (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) q x) (mul_comm x' 1))
  have h9 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun z => Φ z (q x)) 0 s' = s' • (show Space3 from V (q x)) := by
    exact (DFunLike.congr_fun (hΦ.isMIntegralCurve (q x) 0).mfderiv s').trans
      (congrArg (fun y => s' • (show Space3 from V y)) (hΦ.zero (q x)))
  have h10 : mfderiv (𝓡 3) (𝓡 3) (fun z => Φ 0 z) (q x) (x' • w) = x' • w := by
    rw [show (fun z => Φ 0 z) = id from funext hΦ.zero, mfderiv_id]
    rfl
  rw [add_comm]
  exact (congrArg₂ (· + ·) h9 h10).symm.trans (h7.symm.trans h8)

end IsLegFlow

end FurtherProofs.ContactClass
