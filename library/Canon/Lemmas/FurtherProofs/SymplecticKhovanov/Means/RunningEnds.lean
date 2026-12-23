/-
The ends of a set of discs with conditions where a disc moves off.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SplicedFilter
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.SplicedSign

/-!
# Ends where a disc moves off

A set of discs is cut out by conditions, one less than the index.  Near two consecutive discs the
conditions are as many as the index of one of them, which stays where it is, and one less than the
index of the other one, which moves off and does not change them.  There the set has one end, and
the product of the signs of the two discs gives its sign.

## Main results

* `SeidelSmith.exists_isSignedEnd_laterDiscs`: the second disc moves off to late times.
* `SeidelSmith.exists_isSignedEnd_earlierDiscs`: the first disc moves off to early times.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis SingularInstanton
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt HasLimits)

noncomputable section

namespace SeidelSmith

variable {d k l : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- Moved conditions are defined at a disc if the conditions are at the translated disc. -/
theorem MeanCondition.isDefinedAt_moved_iff (h : MeanCondition d X k) (c : ℝ)
    (w : C(closedBall (0 : ℂ) 1, X)) :
    (h.moved c).IsDefinedAt (stripForm w) ↔ h.IsDefinedAt (stripForm (translate c w)) := by
  rw [h.isDefinedAt_moved]
  refine forall₂_congr fun q hq => ?_
  rw [Continuation.stripForm_translate c w (h.support_subset_strip hq)]
  simp [Prod.add_def]

/-- Conditions put later by no time. -/
theorem MeanCondition.value_moved_zero (h : MeanCondition d X k) (w : ℝ × ℝ → X) :
    (h.moved 0).value w = h.value w := by
  rw [MeanCondition.value_moved, Prod.mk_zero_zero]
  simp only [add_zero]

/-- The derivative of conditions put later by no time. -/
theorem MeanCondition.slope_moved_zero (h : MeanCondition d X k) (w : ℝ × ℝ → X)
    (κ : ℝ × ℝ → Fin d → ℂ) : (h.moved 0).slope w κ = h.slope w κ := by
  rw [MeanCondition.slope_moved, Prod.mk_zero_zero]
  simp only [add_zero]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {o : CoherentOrientation 𝒥 Tα Tβ} {a a' a'' : ↥(Tα ∩ Tβ)} {F : FramedTori (d := d) Tα Tβ}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {E : Type*} [MetricSpace E]
  {e : X → E} (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα)
  (hβ : IsClosed Tβ) (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J)
  (hF : F.ExtendsLocally) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
  {χ : WhitneyClass Tα Tβ (a : X) a''}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin (k + l) → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  (hG : IsCutOut J χ G S) (hreg : ∀ w ∈ S, IsRegularOfIndex p Tα Tβ J (a : X) a'' w (k + l + 1))
include he hp hp' hα hβ hT hJ hF h𝒥 hG hreg

/-- **The end where a disc moves off**, with the time counted in its direction. -/
theorem exists_isSignedEnd_signed {q r : C(closedBall (0 : ℂ) 1, X)} {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) {x y z : E} (hq : HasLimits (signedCurve e σ q) x y)
    (hr : HasLimits (signedCurve e σ r) y z) (hS : ∀ w ∈ S, HasLimits (signedCurve e σ w) x z)
    (hneq : ∃ s t, signedCurve e σ q s t ≠ x) (hner : ∃ s t, signedCurve e σ r s t ≠ z)
    {f : MeanCondition d X k} (hf : f.IsDefinedAt (stripForm q)) {h : MeanCondition d X l}
    (hh : h.IsDefinedAt (stripForm r)) {g : MeanCondition d X 1} (hg : g.IsDefinedAt (stripForm r))
    (hclock : IsClock e r fun w => g.value (stripForm w) 0) {A : MeanCondition d X (l + 1)}
    (hA : A.IsDefinedAt (stripForm r))
    (hAv : ∀ w : C(closedBall (0 : ℂ) 1, X), h.IsDefinedAt (stripForm w) →
      g.IsDefinedAt (stripForm w) →
        A.value (stripForm w) = Fin.append (h.value (stripForm w)) (g.value (stripForm w)))
    (hex : ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∃ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
        IsSplicedAt (signedCurve e σ q) (signedCurve e σ r) ε 0 T (signedCurve e σ w) ∧
          f.value (stripForm w) = f.value (stripForm q) ∧
          (A.moved (σ * T)).value (stripForm w) = A.value (stripForm r))
    (huniq : ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀,
      ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      ∀ w' ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
        IsSplicedAt (signedCurve e σ q) (signedCurve e σ r) ε 0 T (signedCurve e σ w) →
        IsSplicedAt (signedCurve e σ q) (signedCurve e σ r) ε 0 T (signedCurve e σ w') →
        f.value (stripForm w) = f.value (stripForm q) →
        (A.moved (σ * T)).value (stripForm w) = A.value (stripForm r) →
        f.value (stripForm w') = f.value (stripForm q) →
        (A.moved (σ * T)).value (stripForm w') = A.value (stripForm r) → w = w')
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hsign : ∀ᶠ p in splicedDiscs e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) σ q r,
      HasFieldSign o J χ p.2 (fun κ => Fin.append (f.slope (stripForm p.2) κ)
        ((A.moved (σ * p.1)).slope (stripForm p.2) κ)) ε)
    (hnear : ∀ᶠ p in splicedDiscs e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) σ q r,
      G p.2 = Fin.append (f.value (stripForm p.2)) ((h.moved (σ * p.1)).value (stripForm p.2)) ∧
        (p.2 ∈ S ↔ G p.2 = Fin.append (f.value (stripForm q)) (h.value (stripForm r)))) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G S) (fun ε => {w : S | IsNearVertex
      (signedCurve e σ q) (signedCurve e σ r) ε (signedCurve e σ w.1)}) L (-(σ * ε)) := by
  have : T2Space X := he.t2Space
  have hσ' : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by exact_mod_cast hσ
  have hdef : ∀ᶠ p in splicedDiscs e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) σ q r,
      f.IsDefinedAt (stripForm p.2) ∧ (h.moved (σ * p.1)).IsDefinedAt (stripForm p.2) ∧
        (g.moved (σ * p.1)).IsDefinedAt (stripForm p.2) ∧
          (A.moved (σ * p.1)).IsDefinedAt (stripForm p.2) := by
    obtain ⟨ε₁, hε₁, R₁, h₁⟩ := MeanCondition.exists_forall_isDefinedAt he hf
    obtain ⟨ε₂, hε₂, R₂, h₂⟩ := MeanCondition.exists_forall_isDefinedAt he hh
    obtain ⟨ε₃, hε₃, R₃, h₃⟩ := MeanCondition.exists_forall_isDefinedAt he hg
    obtain ⟨ε₄, hε₄, R₄, h₄⟩ := MeanCondition.exists_forall_isDefinedAt he hA
    filter_upwards [eventually_splicedDiscs_dist_le hσ' hε₁ R₁,
      eventually_splicedDiscs_dist_le hσ' hε₂ R₂, eventually_splicedDiscs_dist_le hσ' hε₃ R₃,
      eventually_splicedDiscs_dist_le hσ' hε₄ R₄] with p d₁ d₂ d₃ d₄
    simp only [MeanCondition.isDefinedAt_moved_iff]
    exact ⟨h₁ _ fun s t ht => (d₁ s t ht).1, h₂ _ fun s t ht => (d₂ s t ht).2,
      h₃ _ fun s t ht => (d₃ s t ht).2, h₄ _ fun s t ht => (d₄ s t ht).2⟩
  have hA' : ∀ᶠ p in splicedDiscs e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ) σ q r,
      (A.moved (σ * p.1)).value (stripForm p.2) = Fin.append ((h.moved (σ * p.1)).value
        (stripForm p.2)) ((g.moved (σ * p.1)).value (stripForm p.2)) := by
    filter_upwards [hdef] with p hp
    simp only [MeanCondition.isDefinedAt_moved_iff] at hp
    simp only [← MeanCondition.value_translate]
    exact hAv _ hp.2.1 hp.2.2.1
  have hord := hG.eventually_order (o := o) hp hp' hα hβ hT hJ hF h𝒥 hreg
    (eventually_eventually_splicedDiscs he.continuous) hdef hA' (hnear.mono fun _ h => h.1) hε hsign
  obtain ⟨δ, hδ, R, hmono, -⟩ := hclock.exists_strictMonoOn_signed hσ'
  obtain ⟨ε₁, hε₁, T₁, hval⟩ := eventually_splicedDiscs.1 (hnear.and hA')
  obtain ⟨ε₂, hε₂, T₂, hord⟩ := eventually_splicedDiscs.1 hord
  have hev : Continuous fun w : S => (⟨e, he.continuous⟩ : C(X, E)).comp w.1 :=
    (ContinuousMap.continuous_postcomp _).comp continuous_subtype_val
  have hσε : -(σ * ε) = 1 ∨ -(σ * ε) = -1 := by
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> simp
  have happ : ∀ {m n : ℕ} {x x' : Fin m → ℝ} {y y' : Fin n → ℝ},
      Fin.append x y = Fin.append x' y' → x = x' ∧ y = y' :=
    fun {m n x x' y y'} h => Prod.ext_iff.1 ((Fin.appendEquiv m n).injective (a₁ := (x, y))
      (a₂ := (x', y')) h)
  -- the time of a disc
  have htime : ∀ (T : ℝ) (w : C(closedBall (0 : ℂ) 1, X)),
      (σ : ℝ) * (g.value (stripForm (translate (σ * T) w)) 0 - g.value (stripForm r) 0) = 0 ↔
        (g.moved (σ * T)).value (stripForm w) = g.value (stripForm r) := fun T w => by
    have h0 : (σ : ℝ) ≠ 0 := by rcases hσ' with h | h <;> rw [h] <;> norm_num
    rw [mul_eq_zero_iff_left h0, sub_eq_zero, MeanCondition.value_translate]
    exact ⟨fun h => funext fun i => by rwa [Subsingleton.elim i 0], fun h => congrFun h 0⟩
  refine exists_isSignedEnd_of_isCentre (π := fun s t => GLUB.stripPointIn s (σ * t)) hev hq hr
    (fun w => hS w.1 w.2) hneq hner (continuous_signedCurve he.continuous _ _)
    (continuous_signedCurve he.continuous _ _) (hclock.isCentre he.injective hσ' S) hδ
    (hmono.imp fun _ h => ⟨h.1, fun w => h.2 w.1⟩) (fun ε' hε' => ?_) ?_ hσε ?_
  · obtain ⟨T₀, hex⟩ := hex (min ε' ε₁) (lt_min hε' hε₁)
    refine ⟨max T₀ T₁, fun T hT => ?_⟩
    obtain ⟨w, hw, hs, hfw, hAw⟩ := hex T ((le_max_left _ _).trans_lt hT)
    obtain ⟨⟨hGw, hwS⟩, hAw'⟩ := hval T ((le_max_right _ _).trans_lt hT) w hw
      (hs.mono (lt_min hε' hε₁) (min_le_right _ _))
    obtain ⟨h1, h2⟩ := happ (hAw'.symm.trans (hAw.trans (hAv r hh hg)))
    exact ⟨⟨w, hwS.2 (by rw [hGw, hfw, h1])⟩, hs.mono (lt_min hε' hε₁) (min_le_left _ _),
      (htime T w).2 h2⟩
  · obtain ⟨ε₃, hε₃, T₃, huniq⟩ := huniq
    refine ⟨min ε₃ ε₁, lt_min hε₃ hε₁, max T₃ T₁, fun T hT w w' hs h0 hs' h0' => Subtype.ext ?_⟩
    have hcond : ∀ w : S, IsSplicedAt (signedCurve e σ q) (signedCurve e σ r) (min ε₃ ε₁) 0 T
        (signedCurve e σ w.1) → (σ : ℝ) * (g.value (stripForm (translate (σ * T) w.1)) 0 -
          g.value (stripForm r) 0) = 0 → f.value (stripForm w.1) = f.value (stripForm q) ∧
            (A.moved (σ * T)).value (stripForm w.1) = A.value (stripForm r) := fun w hs h0 => by
      obtain ⟨⟨hGw, hwS⟩, hAw⟩ := hval T ((le_max_right _ _).trans_lt hT) w.1 (hG.subset w.2)
        (hs.mono (lt_min hε₃ hε₁) (min_le_right _ _))
      obtain ⟨h1, h2⟩ := happ (hGw.symm.trans (hwS.1 w.2))
      exact ⟨h1, by rw [hAw, h2, (htime T w.1).1 h0, hAv r hh hg]⟩
    exact huniq T ((le_max_left _ _).trans_lt hT) w.1 (hG.subset w.2) w'.1 (hG.subset w'.2)
      (hs.mono (lt_min hε₃ hε₁) (min_le_left _ _)) (hs'.mono (lt_min hε₃ hε₁) (min_le_left _ _))
      (hcond w hs h0).1 (hcond w hs h0).2 (hcond w' hs' h0').1 (hcond w' hs' h0').2
  · refine ⟨ε₂, hε₂, T₂, fun T hT w hs h0 => ?_⟩
    obtain ⟨x, hx, hwx, hev⟩ := hord T hT w.1 (hG.subset w.2) hs w.2
    refine ⟨x, hx, hwx, hev.mono fun w' ⟨h1, h2⟩ hlt => ?_⟩
    have h3 := congrFun ((htime T w.1).1 h0) 0
    simp only [MeanCondition.value_translate] at hlt
    rw [← h3] at hlt
    rcases hσ with rfl | rfl <;> rcases hε with rfl | rfl <;> norm_num at h1 h2 hlt ⊢
    · exact h2 hlt
    · exact h1 hlt
    · exact h1 hlt
    · exact h2 hlt

omit he h𝒥 hG hreg in
/-- Conditions with a sign other than zero are transverse. -/
theorem HasFieldSign.isRegularAt {b b' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (b : X) b'} {n : ℕ}
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (b : X) b' φ)
    (hr : IsRegularOfIndex p Tα Tβ J (b : X) b' w n) {m : ℕ} {h : MeanCondition d X m}
    (hh : h.IsDefinedAt (stripForm w)) {ε : ℤ} (hε : ε ≠ 0)
    (hs : HasFieldSign o J φ w (h.slope (stripForm w)) ε) :
    h.IsRegularAt p Tα Tβ J (b : X) b' w := fun Φ Ψ V W ρ R hc ξ hξ => by
  obtain ⟨L, -, hL⟩ := h.hasStrictFDerivAt_value hp hp' hc hξ hh
  have hb := HasFieldSign.bijective hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' b.2 b'.2 φ) hc hw
    hξ hs hε
  simp only [← hL] at hb ⊢
  exact ((bijective_prod_iff_ker (D := (TR.linearisation Φ J ξ).toLinearMap)
    (hr Φ Ψ V W ρ R hc ξ hξ).1 L.toLinearMap).2 hb).2

variable {u v : C(closedBall (0 : ℂ) 1, X)} (hu : IsDiscBetween Tα Tβ J a a' u)
  (hv : IsDiscBetween Tα Tβ J a' a'' v)
  (hχ : χ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩))
  (hneu : ∃ z z', u z ≠ u z') (hnev : ∃ z z', v z ≠ v z')
  {ε₁ ε₂ : ℤ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
include hu hv hχ hneu hnev hε₁ hε₂

/-- **The end where the second disc moves off.**  The disc `u` is cut out by `k` conditions, the
disc `v` up to translation by `l` conditions, and near the two the conditions `G` are these. -/
theorem exists_isSignedEnd_laterDiscs (hru : IsRegularOfIndex p Tα Tβ J (a : X) a' u k)
    (hrv : IsRegularOfIndex p Tα Tβ J (a' : X) a'' v (l + 1))
    {h₁ : MeanCondition d X k} (h₁u : h₁.IsDefinedAt (stripForm u))
    (hs₁ : HasFieldSign o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u (h₁.slope (stripForm u)) ε₁)
    {h₂ : MeanCondition d X l} (hs₂ : HasFreeSign o J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) v h₂ ε₂)
    (hnear : ∃ ε > 0, ∃ T : ℝ, ∀ b > T, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 b (stripCurve e w) →
        G w = Fin.append (h₁.value (stripForm w)) ((h₂.moved b).value (stripForm w)) ∧
        (w ∈ S ↔ G w = Fin.append (h₁.value (stripForm u)) (h₂.value (stripForm v)))) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G S) (laterDiscs e S u v) L (-(ε₁ * ε₂)) := by
  have : T2Space X := he.t2Space
  have hε₁0 : ε₁ ≠ 0 := by rcases hε₁ with rfl | rfl <;> decide
  have hε₂0 : ε₂ ≠ 0 := by rcases hε₂ with rfl | rfl <;> decide
  have hum := (mem_moduliSpace_iff hJ.1 a.2 a'.2).2 ⟨hu, rfl⟩
  have hvm := (mem_moduliSpace_iff hJ.1 a'.2 a''.2).2 ⟨hv, rfl⟩
  obtain ⟨g, A, hclock, hg, hA, hAv, hsA⟩ :=
    hs₂.exists_isClock he hp hp' hα hβ hT hJ hF hvm hrv hnev hε₂0
  obtain ⟨hex, εu, hεu, Tu, huniq⟩ := MeanCondition.exists_gluing he hp hp' hT hJ hu hv hχ hru hrv
    h₁u hA (HasFieldSign.isRegularAt hp hp' hα hβ hT hJ hF hum hru h₁u hε₁0 hs₁)
    (HasFieldSign.isRegularAt hp hp' hα hβ hT hJ hF hvm hrv hA hε₂0 hsA)
  obtain ⟨εs, hεs, Ts, hsign⟩ := exists_hasFieldSign_splice (o := o) he hp hp' hα hβ hT hJ hF h𝒥 hu
    hv hχ hru hrv h₁u hA hε₁0 hε₂0 hs₁ hsA
  have key := exists_isSignedEnd_signed (o := o) he hp hp' hα hβ hT hJ hF h𝒥 hG hreg (q := u)
    (r := v) (σ := 1) (ε := ε₁ * ε₂) (.inl rfl) (x := e a) (y := e a') (z := e a'') (f := h₁)
    (h := h₂) (g := g) (A := A)
  simp only [Int.cast_one, signedCurve_one, one_mul] at key
  refine key (GLUB.hasLimits_stripCurve he.continuous hu.isWhitneyDisk)
    (GLUB.hasLimits_stripCurve he.continuous hv.isWhitneyDisk)
    (fun w hw => GLUB.hasLimits_stripCurve he.continuous (hG.subset hw).2.1)
    (GLUB.exists_stripCurve_ne he.injective hneu _) (GLUB.exists_stripCurve_ne he.injective hnev _)
    h₁u hs₂.1 hg hclock hA hAv (fun ε hε => ?_) ⟨εu, hεu, Tu, fun T hT w hw w' hw' => ?_⟩
    (by rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> simp) ?_ ?_
  · obtain ⟨T₀, hT₀⟩ := hex ε hε
    refine ⟨T₀, fun T hT => ?_⟩
    simpa only [MeanCondition.value_moved_zero] using hT₀ 0 T (by simpa using hT)
  · simpa only [MeanCondition.value_moved_zero] using huniq 0 T (by simpa using hT) w hw w' hw'
  · refine eventually_splicedDiscs.2 ⟨εs, hεs, Ts, fun T hT w hw hs => ?_⟩
    rw [signedCurve_one, signedCurve_one, signedCurve_one] at hs
    simpa only [MeanCondition.slope_moved_zero] using hsign 0 T (by simpa using hT) w hw hs
  · obtain ⟨ε, hε, T₀, hnear⟩ := hnear
    refine eventually_splicedDiscs.2 ⟨ε, hε, T₀, fun T hT w hw hs => hnear T hT w hw ?_⟩
    rwa [signedCurve_one, signedCurve_one, signedCurve_one] at hs

/-- **The end where the first disc moves off.**  The disc `v` is cut out by `k` conditions, the
disc `u` up to translation by `l` conditions, and near the two the conditions `G` are these. -/
theorem exists_isSignedEnd_earlierDiscs (hru : IsRegularOfIndex p Tα Tβ J (a : X) a' u (l + 1))
    (hrv : IsRegularOfIndex p Tα Tβ J (a' : X) a'' v k)
    {h₁ : MeanCondition d X l} (hs₁ : HasFreeSign o J (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) u h₁ ε₁)
    {h₂ : MeanCondition d X k} (h₂v : h₂.IsDefinedAt (stripForm v))
    (hs₂ : HasFieldSign o J (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) v (h₂.slope (stripForm v)) ε₂)
    (hnear : ∃ ε > 0, ∃ T : ℝ, ∀ b > T, ∀ w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (a : X) a'' χ,
      IsSplicedAt (stripCurve e u) (stripCurve e v) ε (-b) 0 (stripCurve e w) →
        G w = Fin.append (h₂.value (stripForm w)) ((h₁.moved (-b)).value (stripForm w)) ∧
        (w ∈ S ↔ G w = Fin.append (h₂.value (stripForm v)) (h₁.value (stripForm u)))) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G S) (earlierDiscs e S u v) L
      ((-1) ^ (k * (l + 1)) * (ε₁ * ε₂)) := by
  have : T2Space X := he.t2Space
  have hε₁0 : ε₁ ≠ 0 := by rcases hε₁ with rfl | rfl <;> decide
  have hε₂0 : ε₂ ≠ 0 := by rcases hε₂ with rfl | rfl <;> decide
  have hum := (mem_moduliSpace_iff hJ.1 a.2 a'.2).2 ⟨hu, rfl⟩
  have hvm := (mem_moduliSpace_iff hJ.1 a'.2 a''.2).2 ⟨hv, rfl⟩
  obtain ⟨g, A, hclock, hg, hA, hAv, hsA⟩ :=
    hs₁.exists_isClock he hp hp' hα hβ hT hJ hF hum hru hneu hε₁0
  obtain ⟨hex, εu, hεu, Tu, huniq⟩ := MeanCondition.exists_gluing he hp hp' hT hJ hu hv hχ hru hrv
    hA h₂v (HasFieldSign.isRegularAt hp hp' hα hβ hT hJ hF hum hru hA hε₁0 hsA)
    (HasFieldSign.isRegularAt hp hp' hα hβ hT hJ hF hvm hrv h₂v hε₂0 hs₂)
  obtain ⟨εs, hεs, Ts, hsign⟩ := exists_hasFieldSign_splice (o := o) he hp hp' hα hβ hT hJ hF h𝒥 hu
    hv hχ hru hrv hA h₂v hε₁0 hε₂0 hsA hs₂
  have hε : (-1 : ℤ) ^ (k * (l + 1)) * (ε₁ * ε₂) = 1 ∨
      (-1 : ℤ) ^ (k * (l + 1)) * (ε₁ * ε₂) = -1 := by
    rcases neg_one_pow_eq_or ℤ (k * (l + 1)) with h | h <;> rcases hε₁ with rfl | rfl <;>
      rcases hε₂ with rfl | rfl <;> simp [h]
  have key := exists_isSignedEnd_signed (o := o) he hp hp' hα hβ hT hJ hF h𝒥 hG hreg (q := v)
    (r := u) (σ := -1) (ε := (-1) ^ (k * (l + 1)) * (ε₁ * ε₂)) (.inr rfl) (x := e a'') (y := e a')
    (z := e a) (f := h₂) (h := h₁) (g := g) (A := A)
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg,
    isSplicedAt_signedCurve_neg_one he.continuous, isNearVertex_signedCurve_neg_one he.continuous]
    at key
  have hlim : ∀ {x y : X} {w : C(closedBall (0 : ℂ) 1, X)}, IsWhitneyDisk Tα Tβ x y w →
      HasLimits (signedCurve e (-1) w) (e y) (e x) := fun hw =>
    hasLimits_signedCurve_neg_one (GLUB.hasLimits_stripCurve he.continuous hw)
  have hne : ∀ {w : C(closedBall (0 : ℂ) 1, X)}, (∃ z z', w z ≠ w z') → ∀ x : X,
      ∃ s t, signedCurve e (-1) w s t ≠ e x := fun hw x => by
    obtain ⟨s, t, h⟩ := GLUB.exists_stripCurve_ne he.injective hw x
    exact ⟨s, -t, by simpa only [signedCurve_neg_one, neg_neg] using h⟩
  refine key (hlim hv.isWhitneyDisk) (hlim hu.isWhitneyDisk) (fun w hw => hlim (hG.subset hw).2.1)
    (hne hnev _) (hne hneu _) h₂v hs₁.1 hg hclock hA hAv (fun ε hε => ?_)
    ⟨εu, hεu, Tu, fun T hT w hw w' hw' => ?_⟩ hε ?_ ?_
  · obtain ⟨T₀, hT₀⟩ := hex ε hε
    refine ⟨T₀, fun T hT => ?_⟩
    obtain ⟨w, hw, hs, h1, h2⟩ := hT₀ (-T) 0 (by simpa using hT)
    exact ⟨w, hw, hs, (h₂.value_moved_zero _).symm.trans h2, h1⟩
  · have h := huniq (-T) 0 (by simpa using hT) w hw w' hw'
    simp only [MeanCondition.value_moved_zero] at h
    exact fun hs hs' h1 h2 h1' h2' => h hs hs' h2 h1 h2' h1'
  · refine eventually_splicedDiscs.2 ⟨εs, hεs, Ts, fun T hT w hw hs => ?_⟩
    rw [isSplicedAt_signedCurve_neg_one he.continuous] at hs
    simpa only [MeanCondition.slope_moved_zero] using
      (hsign (-T) 0 (by simpa using hT) w hw hs).swap
  · obtain ⟨ε, hε, T₀, hnear⟩ := hnear
    refine eventually_splicedDiscs.2 ⟨ε, hε, T₀, fun T hT w hw hs => hnear T hT w hw ?_⟩
    rwa [isSplicedAt_signedCurve_neg_one he.continuous] at hs

end SeidelSmith
