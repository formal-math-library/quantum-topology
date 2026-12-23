/-
Fields that are joined off one disc of a diagram have one class if their pairings agree.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.ClassesOfDegrees
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.DualStep
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FurtherProofs.ContactClass.PeriodicJumps
import Canon.Lemmas.FurtherProofs.ContactClass.SpinClass.Proofs.FactorPairing
import Canon.Lemmas.FurtherProofs.FloerNaturality.Labels.Turns

/-!
# One class from a homotopy off a disc

Let two fields without zeros be joined by a homotopy without zeros on the Heegaard surface, on discs
of all lower circles and on discs of all upper circles but one.  If some periodic domain jumps
across this last circle and has one pairing with both classes, the classes are equal.

## Main results

* `FurtherProofs.ContactClass.mk_eq_mk_of_homotopy_off_disc`: the fields have one class.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric PoleDegree EulerVect FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow FloerAnalysis.SpinPairing HeegaardFloer
  HeegaardFloer.CurveFamily HeegaardFloer.IsGeneratorSpinClass FloerAnalysis
  FloerTheory.GradingAgreement
open FloerTheory.AbsoluteGrading (circleSum_cls)

noncomputable section

namespace FurtherProofs.ContactClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- **One class.** -/
theorem mk_eq_mk_of_homotopy_off_disc (D : AnalyticDiagram o)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u u' : ∀ x : Y, TangentSpace (𝓡 3) x}
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
    {K : Set Y} {n : ℝ × Y → ℝ × ℂ} (hn : ContinuousOn n (Icc 0 1 ×ˢ K))
    (hn0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ K, n p ≠ 0) (h0 : ∀ q ∈ K, n (0, q) = frameCoord he q (u q))
    (h1 : ∀ q ∈ K, n (1, q) = frameCoord he q (u' q)) (hK : range D.inclusion ⊆ K)
    (hl : ∀ i, ∃ d : ℂ → Y, ContinuousOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ D.lowerBody ∩ K) ∧
      ∀ z : Circle, d z = D.inclusion (D.lower i z)) {j₀ : Fin (D.genus + 1 - 1)}
    (hup : ∀ j ≠ j₀, ∃ d : ℂ → Y, ContinuousOn d (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, d z ∈ D.upperBody ∩ K) ∧
      ∀ z : Circle, d z = D.inclusion (D.upper j z)) {P : D.Surface → ℤ}
    (hP : Manifold3.IsPeriodicDomain univ (⋃ k, range (D.lower k)) (⋃ k, range (D.upper k))
      {D.basepoint} P) {θ₀ : ℝ} (hθ₀ : ∀ i, D.upper j₀ (Circle.exp θ₀) ∉ range (D.lower i))
    (hj₀ : ¬ HasJump P (D.upper j₀) θ₀ 0) {m : ℤ}
    (hm : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0)
      (Manifold.VectorFieldClass.mk u hu) m)
    (hm' : HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (extend D.inclusion P 0)
      (Manifold.VectorFieldClass.mk u' hu') m) :
    Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk u' hu' := by
  classical
  have hD := D.isDiagram.isPointed
  have hsp := hD.isHeegaardSplitting
  have : SecondCountableTopology Y := ChartedSpace.secondCountable_of_sigmaCompact R3 Y
  have hι := D.isDiagram.complexStructure
  have hemb := hι.isEmbedding
  obtain ⟨hS, hla, hub, hab⟩ := isAttachingFamily_diagram D
  have : CompactSpace D.Surface := hS.compactSpace
  have ha := hla.isCurveFamily
  have hb := hub.isCurveFamily
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  have hH := hsp.union_eq_univ
  obtain ⟨F, hFb, hFl, hFc⟩ := exists_lowerFlow hw hH
  obtain ⟨G, hGb, hGl, hGc⟩ := exists_lowerFlow (isCompatibleField_neg hw)
    ((union_comm _ _).trans hH)
  have hlev : G.level = F.level := by rw [hGl, hFl, inter_comm]
  have hιl : range D.inclusion = F.level := hι.range_eq.trans hFl.symm
  have hlevel : ∀ p, D.inclusion p ∈ F.level := fun p => hιl.le (mem_range_self p)
  have hlow : ∀ q ∈ F.level, q ∈ D.lowerBody := fun q hq => (hFl.le hq).1
  have hupp : ∀ q ∈ F.level, q ∈ D.upperBody := fun q hq => (hFl.le hq).2
  obtain ⟨τ, hτ, hfac⟩ := exists_factor_pairing D he ho
  obtain ⟨s₁, s₂, hs₁, hs₁n, hs₂, hs₂n, hs⟩ := hfac u hu
  obtain ⟨t₁, t₂, ht₁, ht₁n, ht₂, ht₂n, ht⟩ := hfac u' hu'
  obtain ⟨x, y, hx, hy⟩ := exists_jumps_of_isPeriodicDomain ha hb hab.crosses hP
  have hnull := FloerNaturality.HasTurns.circleSum_add_eq_zero ha hb hab.crosses
    (fun _ => HS.eventually_eq_of_components ((DomainBoundary.isClosed_curves ha).union
      (DomainBoundary.isClosed_curves hb)) (DomainBoundary.eq_on_regions_of_isPeriodicDomain hP))
    hx hy
  have hy₀ : y j₀ ≠ 0 := fun e => hj₀ (e ▸ hy j₀ θ₀ hθ₀)
  have hu0 : ∀ q, frameCoord he q (u q) ≠ 0 := fun q => frameCoord_ne_zero he (hu.2.1 q)
  have hu0' : ∀ q, frameCoord he q (u' q) ≠ 0 := fun q => frameCoord_ne_zero he (hu'.2.1 q)
  -- the lifts carried along the homotopy
  have : Nonempty Y := ⟨D.inclusion D.basepoint⟩
  choose d hd hdK hdc using hl
  choose! d' hd' hdK' hdc' using hup
  set K₁ : Set Y := F.level ∪ ⋃ i, d i '' closedBall 0 1 with hK₁
  set K₂ : Set Y := F.level ∪ ⋃ j : {j // j ≠ j₀}, d' j '' closedBall 0 1 with hK₂
  have hlc : IsCompact F.level := F.isClosed_level.isCompact
  have hK₁c : IsCompact K₁ := hlc.union
    (isCompact_iUnion fun i => (isCompact_closedBall _ _).image_of_continuousOn (hd i))
  have hK₂c : IsCompact K₂ := hlc.union
    (isCompact_iUnion fun j => (isCompact_closedBall _ _).image_of_continuousOn (hd' j j.2))
  have hK₁K : K₁ ⊆ D.lowerBody ∩ K := by
    refine union_subset (fun q hq => ⟨hlow q hq, hK (hιl.ge hq)⟩) (iUnion_subset fun i => ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact hdK i z hz
  have hK₂K : K₂ ⊆ D.upperBody ∩ K := by
    refine union_subset (fun q hq => ⟨hupp q hq, hK (hιl.ge hq)⟩) (iUnion_subset fun j => ?_)
    rintro _ ⟨z, hz, rfl⟩
    exact hdK' j j.2 z hz
  have hsub : K₁ ∪ K₂ ⊆ K := union_subset (fun q hq => (hK₁K hq).2) fun q hq => (hK₂K hq).2
  obtain ⟨r₁, r₂, ℓ, hr₁, hr₁n, hr₂, hr₂n, hℓ, hrel⟩ := exists_transported_lifts hlc hK₁c hK₂c
    subset_union_left subset_union_left (hn.mono (prod_mono le_rfl hsub))
    (fun p hp => hn0 p ⟨hp.1, hsub hp.2⟩) (ht₁.mono fun q hq => (hK₁K hq).1)
    (fun q hq => by rw [h1 q (hK₁K hq).2]; exact ht₁n q (hK₁K hq).1)
    (ht₂.mono fun q hq => (hK₂K hq).1)
    fun q hq => by rw [h1 q (hK₂K hq).2]; exact ht₂n q (hK₂K hq).1
  replace hr₁n : ∀ q ∈ K₁, IsSpinor (frameCoord he q (u q)) (r₁ q) ∧ r₁ q ≠ 0 := fun q hq =>
    h0 q (hK₁K hq).2 ▸ hr₁n q hq
  replace hr₂n : ∀ q ∈ K₂, IsSpinor (frameCoord he q (u q)) (r₂ q) ∧ r₂ q ≠ 0 := fun q hq =>
    h0 q (hK₂K hq).2 ▸ hr₂n q hq
  set X₁ : Y → ℂ := fun q => spinorFactor (s₁ q) (r₁ q)
  set X₂ : Y → ℂ := fun q => spinorFactor (s₂ q) (r₂ q)
  have hX₁ : ContinuousOn X₁ K₁ := continuousOn_spinorFactor (hs₁.mono fun q hq => (hK₁K hq).1) hr₁
    fun q hq => (hs₁n q (hK₁K hq).1).2
  have hX₂ : ContinuousOn X₂ K₂ := continuousOn_spinorFactor (hs₂.mono fun q hq => (hK₂K hq).1) hr₂
    fun q hq => (hs₂n q (hK₂K hq).1).2
  have hX₁0 : ∀ q ∈ K₁, X₁ q ≠ 0 := fun q hq => spinorFactor_ne_zero (hu0 q)
    (hs₁n q (hK₁K hq).1).1 (hs₁n q (hK₁K hq).1).2 (hr₁n q hq).1 (hr₁n q hq).2
  have hX₂0 : ∀ q ∈ K₂, X₂ q ≠ 0 := fun q hq => spinorFactor_ne_zero (hu0 q)
    (hs₂n q (hK₂K hq).1).1 (hs₂n q (hK₂K hq).1).2 (hr₂n q hq).1 (hr₂n q hq).2
  -- directions and their degrees
  have hcg : ∀ {g g' : ℝ → ℂ} {k : ℤ}, Winds g k → (∀ θ, g' θ = g θ) → Winds g' k := fun h h' =>
    (funext h' : _ = _) ▸ h
  have dir : ∀ f : Y → ℂ, ContinuousOn f F.level → (∀ q ∈ F.level, f q ≠ 0) →
      ∃ c : C(F.level, Circle), (∀ q : F.level, f q = ‖f q‖ * c q) ∧
        ∀ γ : C(Circle, F.level), Winds (fun θ => f (γ (Circle.exp θ)))
          (Circle.degree (c.comp γ)) := fun f hf hf0 => by
    obtain ⟨c, hc⟩ := Circle.exists_direction ⟨fun q : F.level => f q, hf.domRestrict⟩
      fun q => hf0 q q.2
    have hc' : ∀ q : F.level, f q = ‖f q‖ * c q := fun q => by
      rw [hc q]
      exact (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hf0 q q.2)))).symm
    refine ⟨c, hc', fun γ => ?_⟩
    simpa using FarFloer.Cosmetic.winds_of_degree (u := c.comp γ) (ρ := 1)
      (f := fun θ => f (γ (Circle.exp θ))) continuous_id (fun θ => by simp)
      (hf.comp_continuous (continuous_subtype_val.comp (γ.continuous.comp Circle.exp.continuous))
        fun θ => (γ _).2) (fun θ => hf0 _ (γ _).2) (fun θ => by simp only [Circle.periodic_exp θ])
      fun θ => hc' (γ (Circle.exp θ))
  have hfc : ∀ {v₁ v₂ : Y → ℂ × ℂ}, ContinuousOn v₁ D.lowerBody → ContinuousOn v₂ D.upperBody →
      (∀ q ∈ D.lowerBody, v₁ q ≠ 0) → ContinuousOn (fun q => spinorFactor (v₁ q) (v₂ q)) F.level :=
    fun h h' h0 => continuousOn_spinorFactor (h.mono hlow) (h'.mono hupp) fun q hq =>
      h0 q (hlow q hq)
  have hs0 : ∀ q ∈ F.level, spinorFactor (s₁ q) (s₂ q) ≠ 0 := fun q hq =>
    spinorFactor_ne_zero (hu0 q) (hs₁n q (hlow q hq)).1 (hs₁n q (hlow q hq)).2
      (hs₂n q (hupp q hq)).1 (hs₂n q (hupp q hq)).2
  have ht0 : ∀ q ∈ F.level, spinorFactor (t₁ q) (t₂ q) ≠ 0 := fun q hq =>
    spinorFactor_ne_zero (hu0' q) (ht₁n q (hlow q hq)).1 (ht₁n q (hlow q hq)).2
      (ht₂n q (hupp q hq)).1 (ht₂n q (hupp q hq)).2
  obtain ⟨c, hc, hcw⟩ := dir _ (hfc hs₁ hs₂ fun q hq => (hs₁n q hq).2) hs0
  obtain ⟨c', hc', hcw'⟩ := dir _ (hfc ht₁ ht₂ fun q hq => (ht₁n q hq).2) ht0
  obtain ⟨x₁, -, hx₁⟩ := dir X₁ (hX₁.mono subset_union_left) fun q hq => hX₁0 q (Or.inl hq)
  obtain ⟨x₂, -, hx₂⟩ := dir X₂ (hX₂.mono subset_union_left) fun q hq => hX₂0 q (Or.inl hq)
  have hdeg : ∀ γ : C(Circle, F.level), Circle.degree (x₁.comp γ) + Circle.degree (c'.comp γ) =
      Circle.degree (c.comp γ) + Circle.degree (x₂.comp γ) := fun γ => by
    have hℓw : Winds (fun θ => Complex.exp (ℓ (γ (Circle.exp θ)))) 0 :=
      ⟨fun θ => ℓ (γ (Circle.exp θ)), hℓ.comp_continuous (continuous_subtype_val.comp
        (γ.continuous.comp Circle.exp.continuous)) fun θ => (γ _).2, fun _ => rfl, by simp⟩
    have h := (((hcw γ).mul (hx₂ γ)).mul hℓw)
    rw [add_zero] at h
    refine ((hx₁ γ).mul (hcw' γ)).unique (hcg h fun θ => ?_)
    have hq := (γ (Circle.exp θ)).2
    set q : Y := (γ (Circle.exp θ)).1
    rw [hrel q hq, ← mul_assoc, spinorFactor_trans (hu0 q) (hs₁n q (hlow q hq)).1
      (hs₁n q (hlow q hq)).2 (hs₂n q (hupp q hq)).1 (hs₂n q (hupp q hq)).2 (hr₂n q (Or.inl hq)).1,
      spinorFactor_trans (hu0 q) (hs₁n q (hlow q hq)).1 (hs₁n q (hlow q hq)).2
        (hr₁n q (Or.inl hq)).1 (hr₁n q (Or.inl hq)).2 (hr₂n q (Or.inl hq)).1]
  -- the circles
  let j : C(D.Surface, F.level) := ⟨fun p => ⟨D.inclusion p, hlevel p⟩,
    hemb.continuous.subtype_mk _⟩
  let a : Fin (D.genus + 1 - 1) → C(Circle, F.level) := fun i => j.comp ⟨D.lower i, ha.continuous i⟩
  let b : Fin (D.genus + 1 - 1) → C(Circle, F.level) := fun i => j.comp ⟨D.upper i, hb.continuous i⟩
  have hball : ∀ θ : ℝ, ((Circle.exp θ : Circle) : ℂ) = rim θ := fun θ => by
    rw [Circle.coe_exp, rim]
  have hxa : ∀ i, Circle.degree (x₁.comp (a i)) = 0 := fun i => by
    have h := winds_of_ne_zero (g := fun z => X₁ (d i z)) (hX₁.comp (hd i) fun z hz =>
      Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩)) fun z hz =>
        hX₁0 _ (Or.inr (mem_iUnion.2 ⟨i, mem_image_of_mem _ hz⟩))
    refine (hx₁ (a i)).unique (hcg h fun θ => ?_)
    rw [← hball, hdc]
    rfl
  have hxb : ∀ i ≠ j₀, Circle.degree (x₂.comp (b i)) = 0 := fun i hi => by
    have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, d' i z ∈ K₂ := fun z hz =>
      Or.inr (mem_iUnion.2 ⟨⟨i, hi⟩, mem_image_of_mem _ hz⟩)
    have h := winds_of_ne_zero (g := fun z => X₂ (d' i z)) (hX₂.comp (hd' i hi) hmem) fun z hz =>
      hX₂0 _ (hmem z hz)
    refine (hx₂ (b i)).unique (hcg h fun θ => ?_)
    rw [← hball, hdc' i hi]
    rfl
  -- the pairings
  have hpair : ∀ {v : Y → ℝ × ℂ} {v₁ v₂ : Y → ℂ × ℂ} {f : C(F.level, Circle)}, (∀ q, v q ≠ 0) →
      (∀ q ∈ D.lowerBody, IsSpinor (v q) (v₁ q) ∧ v₁ q ≠ 0) →
      (∀ q ∈ D.upperBody, IsSpinor (v q) (v₂ q) ∧ v₂ q ≠ 0) →
      (∀ γ : C(Circle, F.level), Winds (fun θ => spinorFactor (v₁ (γ (Circle.exp θ)))
        (v₂ (γ (Circle.exp θ)))) (Circle.degree (f.comp γ))) → ∀ i,
      Winds (fun θ => spinorFactor (v₂ (D.inclusion (D.lower i (Circle.exp θ))))
        (v₁ (D.inclusion (D.lower i (Circle.exp θ))))) (-Circle.degree (f.comp (a i))) :=
    fun {v v₁ v₂ f} hv h₁ h₂ h i => by
      rw [← neg_one_mul]
      refine hcg (winds_zpow (h (a i)) (-1)) fun θ => ?_
      have hq := hlevel (D.lower i (Circle.exp θ))
      set q := D.inclusion (D.lower i (Circle.exp θ))
      have e := spinorFactor_trans (hv q) (h₁ q (hlow q hq)).1 (h₁ q (hlow q hq)).2
        (h₂ q (hupp q hq)).1 (h₂ q (hupp q hq)).2 (h₁ q (hlow q hq)).1
      rw [show spinorFactor (v₁ q) (v₁ q) = 1 by
        simpa using spinorFactor_mul (h₁ q (hlow q hq)).2 1] at e
      exact (inv_eq_of_mul_eq_one_right e).symm.trans (zpow_neg_one _).symm
  have e₁ := SpinAdmissible.hasChernPairing_unique hD hm
    (hs P x y _ hP hx hy (hpair hu0 hs₁n hs₂n hcw))
  have e₂ := SpinAdmissible.hasChernPairing_unique hD hm'
    (ht P x y _ hP hx hy (hpair hu0' ht₁n ht₂n hcw'))
  have hsum : ∑ i, x i * Circle.degree (x₂.comp (a i)) = 0 := by
    have e := e₁.symm.trans e₂
    have hτ0 : (-2 * τ : ℤ) ≠ 0 := by rcases hτ with rfl | rfl <;> norm_num
    have e := mul_left_cancel₀ hτ0 e
    simp only [mul_neg, Finset.sum_neg_distrib, neg_inj] at e
    have h : ∀ i, x i * Circle.degree (x₂.comp (a i)) =
        x i * Circle.degree (c'.comp (a i)) - x i * Circle.degree (c.comp (a i)) := fun i => by
      have := hdeg (a i)
      rw [hxa, zero_add] at this
      rw [this]
      ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_sub_distrib, e, sub_self]
  have hxb₀ : Circle.degree (x₂.comp (b j₀)) = 0 := by
    have h := LinearMap.congr_fun hnull (Bruschlinsky.cls (x₂.comp j))
    rw [LinearMap.add_apply, circleSum_cls, circleSum_cls] at h
    change ∑ i, x i * Circle.degree (x₂.comp (a i)) + ∑ i, y i * Circle.degree (x₂.comp (b i)) = 0
      at h
    rw [hsum, zero_add, Finset.sum_eq_single j₀ (fun i _ hi => by rw [hxb i hi, mul_zero])
      fun h => absurd (Finset.mem_univ _) h] at h
    exact (mul_eq_zero.1 h).resolve_left hy₀
  have hxb' : ∀ i, Circle.degree (x₂.comp (b i)) = 0 := fun i => by
    by_cases hi : i = j₀
    exacts [hi ▸ hxb₀, hxb i hi]
  -- the classes
  have hj : Injective j := fun p q h => hemb.injective (congrArg Subtype.val h)
  refine FarFloer.Cosmetic.mk_eq_mk_of_degreeKer he F G (by rw [hFb, hGb, hH])
    (by rw [hFb, hGb, hFl]) hlev (a := a) (b := b) (fun i => hj.comp (ha.injective i))
    (fun i => hj.comp (hb.injective i)) (fun i => (hFc i).symm) (fun i => (hGc i).symm)
    (hlevel D.basepoint) (fun i h => ?_) (fun i h => ?_) hu hu' (hFb ▸ hs₁) (hGb ▸ hs₂)
    (hFb ▸ ht₁) (hGb ▸ ht₂) (hFb ▸ hs₁n) (hGb ▸ hs₂n) (hFb ▸ ht₁n) (hGb ▸ ht₂n) hc hc'
    (mem_degreeKer.2 hxa) ?_
  · obtain ⟨t, ht⟩ := (hFc i).le h
    exact hla.2.2.2 (mem_iUnion.2 ⟨i, t, hemb.injective ht⟩)
  · obtain ⟨t, ht⟩ := (hGc i).le h
    exact hub.2.2.2 (mem_iUnion.2 ⟨i, t, hemb.injective ht⟩)
  · rw [degreeKer, LinearMap.mem_ker]
    funext i
    have := hdeg (b i)
    rw [hxb'] at this
    simp only [LinearMap.pi_apply, map_sub, Bruschlinsky.degree_cls, Pi.zero_apply]
    linarith

end FurtherProofs.ContactClass

end
