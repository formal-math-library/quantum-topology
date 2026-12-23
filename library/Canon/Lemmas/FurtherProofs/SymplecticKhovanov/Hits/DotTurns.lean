/-
The turns at the ends of a one-manifold of discs with a dot that meets the zeros of the function.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.MovingTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.BoundaryEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.WeightedEnds

/-!
# Turns of discs with a dot

Let the discs of a one-manifold have a dot at the centre of the strip.  When the segment passes the
centre, the dot may lie in the zeros of the function `E`, and then the turns of `E` on the segment
jump.  A step of the time jumps there, too, with the same sign.  So the difference sees only the
other zeros of `E`.

## Main definitions

* `SeidelSmith.movingHitCount`: the signed number of the other zeros.

## Main results

* `SeidelSmith.HasMovingHitSign.exists_hasFieldSign`: the sign of a zero at the dot.
* `SeidelSmith.IsCutOut.hasJump_step`: the jump of the step.
* `SeidelSmith.IsCutOut.sum_sign_mul_turnsBetween_sub`: **turns and steps at the ends**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (StripSections IsDiscChart IsSectionOf linearisation)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}

/-- The signed number of the zeros of `E`, other than the dot at the centre, along the holomorphic
discs from `x` to `y` in the set `S`, which the conditions `G` cut out.  Only zeros are counted that
lie in `I` when they are moved by the time `T` of the disc. -/
def movingHitCount (o : CoherentOrientation 𝒥 Tα Tβ) (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)
    (G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ) (T : C(closedBall (0 : ℂ) 1, X) → ℝ)
    (S : Set C(closedBall (0 : ℂ) 1, X)) (E : X → ℂ) (I : Set ℂ) (x y : ↥(Tα ∩ Tβ)) : ℤ :=
  ∑ᶠ φ : WhitneyClass Tα Tβ (x : X) y,
    ∑ᶠ u ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ,
      ∑ᶠ a ∈ {a | a + T u * Complex.I ∈ I ∧ planeForm E (stripForm u) a = 0 ∧ a ≠ 1 / 2},
        movingHitSign o J φ G T E a u

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {o : CoherentOrientation 𝒥 Tα Tβ}
  {a a' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (a : X) a'}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {T : C(closedBall (0 : ℂ) 1, X) → ℝ} {E : X → ℂ}
  {c : ℂ} {w : C(closedBall (0 : ℂ) 1, X)}

/-- The number that counts a zero with a sign is this sign. -/
theorem hasMovingHitSign_movingHitSign (h : ∃ ε ≠ 0, HasMovingHitSign o J φ G T E c w ε) :
    (movingHitSign o J φ G T E c w = 1 ∨ movingHitSign o J φ G T E c w = -1) ∧
      HasMovingHitSign o J φ G T E c w (movingHitSign o J φ G T E c w) := by
  unfold movingHitSign
  split_ifs with h1 h2
  · exact ⟨.inl rfl, h1⟩
  · exact ⟨.inr rfl, h2⟩
  obtain ⟨ε, hε, h3⟩ := h
  obtain ⟨h, g, hh, hg, hs⟩ := id h3
  rcases hs.eq_one_or with rfl | rfl | rfl
  exacts [absurd h3 h1, absurd h3 h2, absurd rfl hε]

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] [T2Space X] {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- **A zero at the dot.**  If the height of a zero does not change where the conditions hold, then
its sign above the moving segment is that of the time. -/
theorem HasMovingHitSign.exists_hasFieldSign
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) {n : ℕ}
    (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w n) {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w)
    (h0 : ∀ v, h.slope (stripForm w) v = 0 → hitHeight E (stripForm w) c v = 0) {ε : ℤ} (hε : ε ≠ 0)
    (hs : HasMovingHitSign o J φ G T E c w ε) : ∃ g : MeanCondition d X 1,
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun w _ => T w) w ∧
        HasFieldSign o J φ w (fun v =>
          Fin.append (h.slope (stripForm w) v) (g.slope (stripForm w) v)) ε := by
  obtain ⟨h', g, hh', hg, hs⟩ := hs
  have hS := hT.isOrbitSetting hJ hα hβ hF hp hp' a.2 a'.2 φ
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p a.2 a'.2 hw.2.1 hw.2.2.2
  obtain ⟨L, -, hL⟩ := h'.hasStrictFDerivAt_value hp hp' hc hξ hh'.1
  obtain ⟨Lg, -, hLg⟩ := g.hasStrictFDerivAt_value hp hp' hc hξ hg.1
  set q := Complex.equivRealProdCLM c with hq
  let A : (Fin d → ℂ) →L[ℝ] ℂ := derivAt (E := Fin d → ℂ) E (stripForm w q)
  let l : StripSections d p →ₗ[ℝ] Fin 1 → ℝ := (LinearMap.pi fun _ =>
    -(Complex.imLm ∘ₗ LinearMap.mulRight ℝ (deriv (planeForm E (stripForm w)) c)⁻¹ ∘ₗ
      (A.comp (GLUB.fibreDeriv Φ (q, CR.rep ξ q))).toLinearMap ∘ₗ
        LinearMap.proj (φ := fun _ => Fin d → ℂ) q ∘ₗ CR.rep)) + Lg.toLinearMap
  have hl : ∀ v, l v = fun i => hitHeight E (stripForm w) c (fun q =>
      GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) + g.slope (stripForm w) (fun q =>
        GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q)) i := fun v => funext fun i => by
    rw [hitHeight, div_eq_mul_inv, ← hLg]
    rfl
  have hLh : ∀ v, linearisation Φ J ξ v = 0 → L v = h.slope (stripForm w) fun q =>
      GLUB.fibreDeriv Φ (q, CR.rep ξ q) (CR.rep v q) := fun v hv =>
    (hL v).trans (hh'.slope_eq hT hJ hS hc hw hξ hreg hh hv)
  obtain ⟨b, hb, hbη⟩ := HasFieldSign.exists_last hp hp' hα hβ hT hJ hF hw hc hξ hε hs
    (L := L.toLinearMap) (Λ' := h.slope (stripForm w)) (l := l) (l' := Lg.toLinearMap) hL hLh hl hLg
  obtain ⟨⟨η, hη⟩, h1⟩ := (HasFieldSign.bijective hT hJ hS hc hw hξ hs hε).2
    (Fin.append 0 fun _ => 1)
  have h2 : L η = 0 := by
    rw [hL]
    exact funext fun i => by simpa using congrFun h1 (Fin.castAdd 1 i)
  have h3 : Lg η 0 = 1 := by
    have h4 := congrFun h1 (Fin.natAdd k 0)
    simp only [Fin.append_right, h0 _ ((hLh η hη).symm.trans h2), zero_add] at h4
    rw [hLg, h4]
  have h4 : l η 0 = 1 := by
    have h5 := hl η
    rw [h0 _ ((hLh η hη).symm.trans h2)] at h5
    refine (congrFun h5 0).trans ((zero_add _).trans ?_)
    rw [← hLg, h3]
  have h5 : Lg η 0 = l η 0 * b := hbη η hη h2
  rw [h3, h4, one_mul] at h5
  rw [← h5, sign_one, SignType.coe_one, one_mul] at hb
  exact ⟨g, hg, hb⟩

variable (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) {S : Set C(closedBall (0 : ℂ) 1, X)}
  (hG : IsCutOut J φ G S)
include h𝒥 hG

/-- **The jump of a step.**  At a disc at which a function is a mean with a sign, the step at its
value jumps by this sign. -/
theorem IsCutOut.hasJump_step (w : S) (hreg : IsRegularOfIndex p Tα Tβ J (a : X) a' w.1 (k + 1))
    {h : MeanCondition d X k}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w.1)
    {g : MeanCondition d X 1}
    (hg : g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun u _ => T u) w.1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (hs : HasFieldSign o J φ w.1 (fun v =>
      Fin.append (h.slope (stripForm w.1) v) (g.slope (stripForm w.1) v)) ε) :
    GLUB.HasJump (positiveCoordinates o J φ G S) (fun u => if T w.1 < T u.1 then 1 else 0) w ε := by
  obtain ⟨c, hc, N, hN, hNc, -, hord⟩ :=
    hG.exists_positiveCoordinate_order hp hp' hα hβ hT hJ hF h𝒥 w hreg hh hg hε hs
  have hw := mem_of_mem_nhds hN
  refine ⟨c, hc, hNc hw, if ε = 1 then 0 else 1, ?_, ?_⟩ <;> filter_upwards [hN] with u hu h1
  · have h2 := (hord u hu w hw).2 h1
    rcases hε with rfl | rfl
    · simpa using h2.le
    · simpa using h2
  · have h2 := (hord w hw u hu).2 h1
    rcases hε with rfl | rfl
    · simpa using h2
    · simpa using h2.le

/-- **Turns and steps at the ends.**  Let the discs of a one-manifold have a dot at the centre of
the strip that lies in the zeros of `E` when the moving segment passes it.  The turns of `E` on the
segment at the ends, less a step at this time, with the signs of the ends, add up to the signed
number of the other zeros. -/
theorem IsCutOut.sum_sign_mul_turnsBetween_sub [SecondCountableTopology X]
    (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a' w (k + 1) ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          h.IsRegularAt p Tα Tβ J (a : X) a' w)
    (hTg : ∀ w ∈ S, ∃ g : MeanCondition d X 1,
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) (fun w _ => T w) w)
    {ι : Type*} [Finite ι] {e : ι → ℝ → S} (he : GLUB.IsEndSystem e) {σ : ι → ℤ}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1)
    (hend : ∀ i, ∀ᶠ t in atTop, GLUB.IsDirectedAt (positiveCoordinates o J φ G S) (e i) (σ i) t)
    (hE : MDifferentiable 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) E) {s₀ s₁ τ : ℝ} (hs₀ : 0 < s₀)
    (hs₀' : s₀ < 1 / 2) (hs₁' : 1 / 2 < s₁) (hs₁ : s₁ < 1)
    (hhit : ∀ w ∈ S, ∀ c ∈ Icc s₀ s₁ ×ℂ {τ - T w}, planeForm E (stripForm w) c = 0 →
      deriv (planeForm E (stripForm w)) c ≠ 0 ∧ ∃ ε ≠ 0, HasMovingHitSign o J φ G T E c w ε)
    (hdot : ∀ w ∈ S, T w = τ → planeForm E (stripForm w) (1 / 2) = 0 ∧
      ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a' φ) G w ∧
          ∀ v, h.slope (stripForm w) v = 0 → hitHeight E (stripForm w) (1 / 2) v = 0)
    {b b' : ℂ} (hb : ∀ w ∈ S, 0 < (planeForm E (stripForm w) ⟨s₀, τ - T w⟩ / b).re)
    (hb' : ∀ w ∈ S, 0 < (planeForm E (stripForm w) ⟨s₁, τ - T w⟩ / b').re) {δ : ι → ℝ → ℂ}
    (hδ : ∀ i, ContinuousOn (δ i) (Icc 0 1) ∧ (∀ t ∈ Icc (0 : ℝ) 1, δ i t ≠ 0) ∧
      0 < (δ i 0 / b).re ∧ 0 < (δ i 1 / b').re ∧ TendstoUniformlyOn
        (fun t s => planeForm E (stripForm (e i t).1) (segmentPoint s₀ s₁ (τ - T (e i t).1) s))
          (δ i) atTop (Icc 0 1))
    {m : ι → ℤ} (hm : ∀ i, ∀ᶠ t in atTop, (if τ < T (e i t).1 then 1 else 0) = m i) :
    ∑ᶠ i, σ i * (turnsBetween b b' (δ i) - m i) =
      ∑ᶠ w ∈ S, ∑ᶠ c ∈ {c | c + T w * Complex.I ∈ Icc s₀ s₁ ×ℂ {τ} ∧
        planeForm E (stripForm w) c = 0 ∧ c ≠ 1 / 2}, movingHitSign o J φ G T E c w := by
  obtain ⟨hfin, hsum⟩ := hG.sum_sign_mul_turnsBetween_moving hp hp' hα hβ hT hJ hF h𝒥 hreg hTg he hσ
    hend hE hs₀ (hs₀'.trans hs₁') hs₁ hhit hb hb' hδ
  obtain ⟨hC, hM⟩ := hG.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg
  have hmid : ∀ w, T w = τ → (1 / 2 : ℂ) ∈ Icc s₀ s₁ ×ℂ {τ - T w} := fun w hw => by
    norm_num [Complex.mem_reProdIm, hw, hs₀'.le, hs₁'.le]
  have hZ : {w : S | T w.1 = τ}.Finite :=
    (hfin.preimage Subtype.val_injective.injOn).subset fun w hw =>
      ⟨w.2, _, hmid _ hw, (hdot w.1 w.2 hw).1⟩
  have hcont := hG.continuous_of_isGermAt hTg
  have hstep := he.sum_sign_mul_eq_sum_jump hM hC hσ hend hZ.toFinset
    (n := fun u => if τ < T u.1 then 1 else 0) (k := fun w => movingHitSign o J φ G T E (1 / 2) w.1)
    (m := m) (fun w hw => ?_) (fun w hw => ?_) hm
  · have hI : ∀ w, ∀ c : ℂ, c + T w * Complex.I ∈ Icc s₀ s₁ ×ℂ {τ} ↔
        c ∈ Icc s₀ s₁ ×ℂ {τ - T w} := fun w c => by
      simp [Complex.mem_reProdIm, eq_sub_iff_add_eq]
    have hF : ∀ w ∈ S, ∑ᶠ c ∈ {c ∈ Icc s₀ s₁ ×ℂ {τ - T w} | planeForm E (stripForm w) c = 0},
        movingHitSign o J φ G T E c w = (∑ᶠ c ∈ {c | c + T w * Complex.I ∈ Icc s₀ s₁ ×ℂ {τ} ∧
          planeForm E (stripForm w) c = 0 ∧ c ≠ 1 / 2}, movingHitSign o J φ G T E c w) +
            if T w = τ then movingHitSign o J φ G T E (1 / 2) w else 0 := fun w hw => by
      have hc := finite_setOf_planeForm_eq_zero hE.continuous hs₀ hs₁ fun c hc h2 =>
        (hhit w hw c hc h2).1
      simp only [hI]
      split_ifs with h1
      · have h2 : {c ∈ Icc s₀ s₁ ×ℂ {τ - T w} | planeForm E (stripForm w) c = 0} = insert (1 / 2)
            {c | c ∈ Icc s₀ s₁ ×ℂ {τ - T w} ∧ planeForm E (stripForm w) c = 0 ∧ c ≠ 1 / 2} := by
          ext c
          refine ⟨fun h3 => ?_, ?_⟩
          · by_cases h4 : c = 1 / 2
            exacts [.inl h4, .inr ⟨h3.1, h3.2, h4⟩]
          · rintro (rfl | h3)
            exacts [⟨hmid w h1, (hdot w hw h1).1⟩, ⟨h3.1, h3.2.1⟩]
        rw [h2, finsum_mem_insert _ (fun h3 => h3.2.2 rfl)
          (hc.subset fun c hc => ⟨hc.1, hc.2.1⟩), add_comm]
      · rw [add_zero]
        congr! 3 with c
        refine ⟨fun h2 => ⟨h2.1, h2.2, ?_⟩, fun h2 => ⟨h2.1, h2.2.1⟩⟩
        rintro rfl
        have h3 : (1 / 2 : ℂ).im = τ - T w := h2.1.2
        norm_num at h3
        exact h1 (by linarith)
    have hown : ∑ᶠ w ∈ S, (if T w = τ then movingHitSign o J φ G T E (1 / 2) w else 0) =
        ∑ w ∈ hZ.toFinset, movingHitSign o J φ G T E (1 / 2) w.1 := by
      rw [← finsum_set_coe_eq_finsum_mem S]
      refine (finsum_eq_sum_of_support_subset _ fun w hw => ?_).trans
        (Finset.sum_congr rfl fun w hw => if_pos (hZ.mem_toFinset.1 hw))
      exact Finset.mem_coe.2 (hZ.mem_toFinset.2 (ite_ne_right_iff.1 hw).1)
    simp only [mul_sub]
    rw [finsum_sub_distrib (toFinite _) (toFinite _), hsum, hstep, finsum_mem_congr rfl hF,
      finsum_mem_add_distrib' (hfin.subset fun w hw => ?_) (hfin.subset fun w hw => ?_), hown,
      add_sub_cancel_right]
    · obtain ⟨c, hc, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero hw.2
      exact ⟨hw.1, c, (hI w c).1 hc.1, hc.2.1⟩
    · have h1 := (ite_ne_right_iff.1 hw.2).1
      exact ⟨hw.1, _, hmid w h1, (hdot w hw.1 h1).1⟩
  · have hw' : T w.1 ≠ τ := fun h => hw (hZ.mem_toFinset.2 h)
    rcases lt_or_gt_of_ne hw' with h | h
    · filter_upwards [(hcont.tendsto w).eventually_lt_const h] with u hu
      rw [if_neg hu.not_gt, if_neg h.not_gt]
    · filter_upwards [(hcont.tendsto w).eventually_const_lt h] with u hu
      rw [if_pos hu, if_pos h]
  · have hw' := hZ.mem_toFinset.1 hw
    obtain ⟨h0, h, hh, hv⟩ := hdot w.1 w.2 hw'
    obtain ⟨h1, h2⟩ := hasMovingHitSign_movingHitSign (hhit w.1 w.2 _ (hmid _ hw') h0).2
    obtain ⟨g, hg, hs⟩ := HasMovingHitSign.exists_hasFieldSign hp hp' hα hβ hT hJ hF (hG.subset w.2)
      (hreg w.1 w.2).1 hh hv (by rcases h1 with h1 | h1 <;> rw [h1] <;> decide) h2
    have h3 := hG.hasJump_step hp hp' hα hβ hT hJ hF h𝒥 w (hreg w.1 w.2).1 hh hg h1 hs
    rwa [show T w.1 = τ from hw'] at h3

end SeidelSmith
