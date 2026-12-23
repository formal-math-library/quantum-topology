/-
Almost every height of a moving segment is regular, for the discs of all classes.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.RegularHeights

/-!
# Regular heights of a moving segment

A segment goes down by the time of the disc.  If the zeros of a function are simple over a range of
heights, then for almost every height in this range the zeros on the segment along a one-manifold of
discs have a sign, and there are none along isolated discs.  The discs may be of any class.

## Main results

* `SeidelSmith.ae_exists_hasMovingHitSign`: the discs of a one-manifold.
* `SeidelSmith.ae_forall_planeForm_ne_zero`: isolated discs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)

noncomputable section

namespace SeidelSmith

/-- **Isolated discs** have no zeros of `E` on the moving segment, for almost every height in a
range where the zeros are simple. -/
theorem ae_forall_planeForm_ne_zero {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    {S : Set C(closedBall (0 : ℂ) 1, X)} (hS : ∀ w ∈ S, ∀ᶠ u in 𝓝[S] w, u = w)
    {T : C(closedBall (0 : ℂ) 1, X) → ℝ} {E : X → ℂ} {I J : Set ℝ}
    (hz : ∀ w ∈ S, ∀ q : ℂ, q.re ∈ J → q.im + T w ∈ I → planeForm E (stripForm w) q = 0 →
      deriv (planeForm E (stripForm w)) q ≠ 0) :
    ∀ᵐ τ : ℝ, τ ∈ I → ∀ w ∈ S, ∀ q ∈ J ×ℂ {τ - T w}, planeForm E (stripForm w) q ≠ 0 := by
  suffices h : ∀ᵐ τ : ℝ, ∀ x ∈ {x : C(closedBall (0 : ℂ) 1, X) × ℂ | x.1 ∈ S ∧
      planeForm E (stripForm x.1) x.2 = 0 ∧ deriv (planeForm E (stripForm x.1)) x.2 ≠ 0},
        x.2.im + T x.1 ≠ τ by
    filter_upwards [h] with τ hτ hτI w hw q hq h0
    have h1 : q.im + T w = τ := by rw [hq.2, sub_add_cancel]
    exact hτ (w, q) ⟨hw, h0, hz w hw q hq.1 (h1 ▸ hτI) h0⟩ h1
  refine ae_forall_mem_of_nhdsWithin fun ⟨w, q⟩ ⟨hw, h0, hd⟩ => ⟨{(w, q)}, ?_, ?_⟩
  · have h1 := eventually_nhdsWithin_iff.1
      ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.eventually_ne (c := 0) hd)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (prod_mem_nhds (eventually_nhdsWithin_iff.1 (hS w hw)) h1)] with x hx hxw
    have h2 : x.1 = w := hxw.1 hx.1
    exact Prod.ext h2 (by_contra fun h3 => hxw.2 h3 (h2 ▸ hx.2.1))
  · filter_upwards [compl_mem_ae_iff.2 (measure_singleton (q.im + T w))] with τ hτ x hx
    rw [mem_singleton_iff.1 hx]
    exact fun h => hτ h.symm

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  {T : C(closedBall (0 : ℂ) 1, X) → ℝ}

/-- **Almost every height of a moving segment is regular**: if conditions cut out a one-manifold of
discs and the zeros of `E` along these discs are simple over a range of heights, then for almost
every height in this range the zeros on the segment have a sign. -/
theorem ae_exists_hasMovingHitSign [SecondCountableTopology X] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hα : IsClosed Tα) (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hG : ∀ φ, IsCutOut J φ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ))
    (hreg : ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ,
      IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hTg : ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ,
      ∃ g : MeanCondition d X 1,
        g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u _ => T u) w)
    {E : X → ℂ} (hE : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ E) {s₀ s₁ : ℝ} (hs₀ : 0 < s₀)
    (hs₁ : s₁ < 1) {I : Set ℝ} (hI : IsOpen I)
    (hz : ∀ w ∈ S, IsDiscBetween Tα Tβ J (a : X) a' w → ∀ q : ℂ, q.re ∈ Icc s₀ s₁ →
      q.im + T w ∈ I → planeForm E (stripForm w) q = 0 →
        deriv (planeForm E (stripForm w)) q ≠ 0) :
    ∀ᵐ τ : ℝ, τ ∈ I → ∀ φ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ,
      ∀ q ∈ Icc s₀ s₁ ×ℂ {τ - T w}, planeForm E (stripForm w) q = 0 →
        ∃ ε ≠ 0, HasMovingHitSign o J φ G T E q w ε := by
  have hM := fun {φ : WhitneyClass Tα Tβ (a : X) a'} {u} =>
    mem_moduliSpace_iff (u := u) hJ.1 a.2 a'.2 (φ := φ)
  suffices h : ∀ᵐ τ : ℝ, ∀ x ∈ {x : C(closedBall (0 : ℂ) 1, X) × ℝ | x.1 ∈ S ∧
      IsDiscBetween Tα Tβ J (a : X) a' x.1 ∧ x.2 ∈ I}, ∀ φ,
        x.1 ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ → x.2 = τ →
          ∀ q ∈ Icc s₀ s₁ ×ℂ {τ - T x.1}, planeForm E (stripForm x.1) q = 0 →
            ∃ ε ≠ 0, HasMovingHitSign o J φ G T E q x.1 ε from
    h.mono fun τ hτ hτI φ w hw => hτ (w, τ) ⟨hw.1, (hM.1 hw.2).1, hτI⟩ φ hw.2 rfl
  refine ae_forall_mem_of_nhdsWithin fun ⟨w, t⟩ ⟨hw, hwd, ht⟩ => ?_
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ > 0, ball t (3 * δ) ⊆ I := by
    obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 hI t ht
    exact ⟨r / 3, by positivity, by rwa [mul_div_cancel₀ r three_ne_zero]⟩
  set φ : WhitneyClass Tα Tβ (a : X) a' := Quot.mk _ ⟨w, hwd.isWhitneyDisk⟩
  have hTc : ∀ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ, ContinuousWithinAt T
      (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) u := fun u hu => by
    obtain ⟨g, hg, hgT⟩ := hTg φ u hu
    exact ((continuous_apply 0).continuousAt.comp
      (MeanCondition.continuousAt_value hg)).continuousWithinAt.congr_of_eventuallyEq
        (hgT.mono fun v hv => congrFun hv 0) (congrFun (hgT.self_of_nhdsWithin hu.2) 0)
  have hnear : ∀ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ, T u ∈ ball (T w) δ →
      ∀ᶠ v in 𝓝[moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ] u, T v ∈ ball (T w) δ :=
    fun u hu huw => hTc u hu (isOpen_ball.mem_nhds huw)
  have hwM : w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ := ⟨hw, hM.2 ⟨hwd, rfl⟩⟩
  have hcut : IsCutOut J φ G {u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ |
      T u ∈ ball (T w) δ} :=
    ⟨fun u hu => hu.1.2, fun u hu => by
      filter_upwards [(hG φ).eventually_mem_iff u hu.1, hnear u hu.1 hu.2] with v hv h1
      exact (and_iff_left h1).trans hv, fun u hu => (hG φ).exists_isGermAt u hu.1⟩
  have key := hcut.ae_exists_hasMovingHitSign (o := o) (θ := T) hp hp' hα hβ hT hJ hF h𝒥
    (fun u hu => hreg φ u hu.1) (fun u hu => hTg φ u hu.1) hE
    (Q := {q | q.re ∈ Icc s₀ s₁ ∧ |q.im + T w - t| < 2 * δ})
    (fun q hq => ⟨hs₀.trans_le hq.1.1, hq.1.2.trans_lt hs₁⟩) fun u hu q hq => by
      refine hz u hu.1.1 (hM.1 hu.1.2).1 q hq.1 (hδI ?_)
      have h1 := abs_add_le (q.im + T w - t) (T u - T w)
      have h2 : |T u - T w| < δ := hu.2
      rw [mem_ball, Real.dist_eq]
      rw [show q.im + T w - t + (T u - T w) = q.im + T u - t by ring] at h1
      linarith [hq.2]
  have hcl := (hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ).eventually_class w hwd.isWhitneyDisk
  refine ⟨_, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (prod_mem_nhds (inter_mem hcl
    (eventually_nhdsWithin_iff.1 (hnear w hwM (mem_ball_self hδ)))) (ball_mem_nhds t hδ))),
      key.mono ?_⟩
  rintro τ hτ ⟨u, _⟩ ⟨⟨huS, hud, -⟩, ⟨hucl, huT⟩, hut⟩ φ' hu' rfl q hq
  obtain rfl : φ' = φ := (hM.1 hu').2.symm.trans (hucl hud.isWhitneyDisk)
  have h1 : |T u - T w| < δ := huT hu'
  have h2 : q.im = _ := hq.2
  refine hτ u ⟨⟨huS, hu'⟩, h1⟩ q ⟨hq.1, ?_⟩ h2
  rw [mem_ball, Real.dist_eq] at hut
  rw [abs_lt] at h1 hut ⊢
  constructor <;> linarith

end SeidelSmith
