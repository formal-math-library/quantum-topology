/-
The frames along tubes turned in a Whitney model.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.TurnFrames

/-!
# Turned tubes

The turns keep every constant orientation of the model and the exchange of the sheets makes a
model of the two spheres in the other order.  So a class on the frames of the manifold off one
sphere changes on a tube seen in the model, when the normal plane over the middle of the arc on
the other sphere is turned, by the number of turns times the degree of the multiplier.

## Main results

* `HandleCalculus.Wall.preservesAt_doubleTurn`: the turns keep orientations.
* `HandleCalculus.Wall.IsWhitneyModel.comp_sheetSwap`: the model with the sheets exchanged.
* `HandleCalculus.Wall.IsTurnOdd.apply_turned`: the change of a class on a turned tube.
-/

open Set Function Filter Topology Module Canon Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))} {η : ℝ}

/-- A turn keeps every constant orientation. -/
theorem preservesAt_sheetTurn (hη : η ≤ 1 / 4) (i : ℤ) {z : ℂ × ℂ} (hz : z ∈ turnDomain η) :
    (planesOrientation o).PreservesAt (planesOrientation o) (sheetTurn η i) z := by
  obtain ⟨k, hk, -⟩ := exists_hasFDerivAt_sheetTurn hη i hz
  exact Manifold.Orientation.preservesAt_ofModel_of_det_pos o
    (hk.fderiv.symm ▸ det_normalLinear_pos _ _)

/-- The exchange of the sheets carries a constant orientation to one which it carries back. -/
theorem exists_orientation_sheetSwap (o : _root_.Orientation ℝ (ℂ × ℂ) (Fin (finrank ℝ (ℂ × ℂ)))) :
    ∃ o', ∀ z, (planesOrientation o).PreservesAt (planesOrientation o') sheetSwap z ∧
      (planesOrientation o').PreservesAt (planesOrientation o) sheetSwap z := by
  have hs : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ sheetSwap :=
    sheetSwapDiffeo.isLocalDiffeomorph
  have hmd : ∀ z, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) sheetSwap z := fun z =>
    contDiff_sheetSwap.contMDiff.mdifferentiableAt (by simp)
  suffices ∃ o', ∀ z, (planesOrientation o).PreservesAt (planesOrientation o') sheetSwap z by
    obtain ⟨o', h⟩ := this
    refine ⟨o', fun z => ⟨h z, ?_⟩⟩
    have h' := Manifold.Orientation.PreservesAt.of_comp_right (h (sheetSwap z))
      ((show sheetSwap ∘ sheetSwap = id from funext sheetSwap_sheetSwap) ▸
        (planesOrientation o).preservesAt_id (sheetSwap z)) (hmd _) (hmd _)
    rwa [sheetSwap_sheetSwap] at h'
  rcases Manifold.Orientation.preservesAt_or_neg (planesOrientation o) (planesOrientation o)
    ((hs 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨o, Manifold.Orientation.preserves_of_connected hs h⟩
  · refine ⟨-o, Manifold.Orientation.preserves_of_connected hs (x₀ := 0) ?_⟩
    convert h using 1
    rfl

/-- The double turn keeps every constant orientation. -/
theorem preservesAt_doubleTurn (hη : η ≤ 1 / 4) (i j : ℤ) {z : ℂ × ℂ} (hz : z ∈ turnDomain η) :
    (planesOrientation o).PreservesAt (planesOrientation o) (doubleTurn η i j) z := by
  obtain ⟨o', ho'⟩ := exists_orientation_sheetSwap o
  have hsw := fun z => contDiff_sheetSwap.contMDiff.mdifferentiableAt (x := z)
    (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hmd : ∀ k y, y ∈ turnDomain η →
      MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (sheetTurn η k) y := fun k y hy =>
    (isLocalDiffeomorphAt_sheetTurn hη k hy).contMDiffAt.mdifferentiableAt (by simp)
  have h1 := sheetSwap_mem_turnDomain hz
  have h2 := sheetTurn_mem_turnDomain j h1
  exact Manifold.Orientation.PreservesAt.comp
    (preservesAt_sheetTurn hη i (sheetSwap_mem_turnDomain h2))
    (Manifold.Orientation.PreservesAt.comp (ho' _).2
      (Manifold.Orientation.PreservesAt.comp (preservesAt_sheetTurn hη j h1) (ho' z).1
        (hmd j _ h1) (hsw z))
      (hsw _) ((hmd j _ h1).comp z (hsw z)))
    (hmd i _ (sheetSwap_mem_turnDomain h2)) ((hsw _).comp z ((hmd j _ h1).comp z (hsw z)))

/-- The box over the lower arc misses the second sheet. -/
theorem notMem_sheet'_of_mem_turnBox (hη : η ≤ 1 / 4) {z : ℂ × ℂ} (hz : z ∈ turnBox η) :
    z ∉ sheet' := fun h => by
  have h1 : |z.1.im| < η := (Complex.abs_re_le_norm (normalPart z)).trans_lt
    ((le_max_left _ _).trans_lt hz.2)
  have h2 : z.1.im = 1 - z.1.re ^ 2 := h.1
  nlinarith [abs_le.1 hz.1, (abs_lt.1 h1).2]

/-- The turn over the lower arc is not seen by the turn over the upper one. -/
theorem turnMultiplier_sheetTurn' (hη : η ≤ 1 / 4) (j : ℤ) (z : ℂ × ℂ) :
    turnMultiplier η (sheetTurn' η j z) = turnMultiplier η z := by
  rcases sheetTurn_eq_or η j (sheetSwap z) with h | h
  · rw [sheetTurn', h, sheetSwap_sheetSwap]
  · have key : ∀ y, sheetSwap y ∈ turnBox η → turnMultiplier η y = 1 := fun y hy => by
      refine (turnMultiplier_eq_one_or η y).resolve_right fun hb => ?_
      have h1 : y.1.im < η := (abs_lt.1 ((Complex.abs_re_le_norm (normalPart y)).trans_lt
        ((le_max_left _ _).trans_lt hb.2))).2
      have h2 : 1 - y.1.re ^ 2 - y.1.im < η := (abs_lt.1 ((Complex.abs_re_le_norm
        (normalPart (sheetSwap y))).trans_lt ((le_max_left _ _).trans_lt hy.2))).2
      nlinarith [abs_le.1 hb.1]
    rw [key z h, key _ (by rw [sheetTurn', sheetSwap_sheetSwap]; exact sheetTurn_mem_turnBox j h)]

/-- The box over the upper arc is in the neighbourhood. -/
theorem image_turnBox_subset_turnNhd {N : Set (ℂ × ℂ)} (hη0 : 0 < η)
    (he : whitneyEdge ×ˢ {0} ⊆ N) (hb : sheetSwap '' turnBox η ⊆ N) :
    sheetSwap '' turnBox η ⊆ turnNhd N η := by
  have hswap : sheetSwap ((0 : ℂ), (0 : ℂ)) = ((⟨0, 1⟩ : ℂ), (0 : ℂ)) := by
    simp [sheetSwap, Complex.ext_iff]
  have hmid := edge_subset_turnNhd hη0 he (show sheetSwap ((0 : ℂ), (0 : ℂ)) ∈ whitneyEdge ×ˢ {0} by
    rw [hswap]
    exact ⟨⟨⟨zero_le_one, by norm_num⟩, Or.inr (by norm_num)⟩, rfl⟩)
  intro z hz
  rw [turnNhd, connectedComponentIn_eq hmid]
  refine ((isPreconnected_turnBox η).image _ contDiff_sheetSwap.continuous.continuousOn)
    |>.subset_connectedComponentIn (mem_image_of_mem _ ?_) ?_ hz
  · exact ⟨by norm_num, (turnGauge_eq_zero (by simp [sheet]) (by simp)).trans_lt hη0⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨hb ⟨y, hy, rfl⟩, Or.inr (Or.inr (by rw [sheetSwap_sheetSwap]; exact hy.2))⟩

/-- A model on a smaller neighbourhood. -/
theorem IsWhitneyModel.mono {M : ClosedFour} {F F' : SphereModel → M.carrier}
    {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → M.carrier}
    {N N' : Set (ℂ × ℂ)} (h : IsWhitneyModel F F' p q Θ N) (hN' : IsOpen N')
    (he : whitneyEdge ×ˢ {0} ⊆ N') (hs : N' ⊆ N) : IsWhitneyModel F F' p q Θ N' :=
  ⟨hN', he, fun z hz => h.isLocalDiffeomorphAt z (hs hz), h.injOn.mono hs,
    fun z hz => h.mem_core_iff z (hs hz), fun z hz => h.mem_core_iff' z (hs hz), h.apply_left,
    h.apply_right⟩

/-- **The sheets exchanged.** -/
theorem IsWhitneyModel.comp_sheetSwap {M : ClosedFour} {F F' : SphereModel → M.carrier}
    {p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} {Θ : ℂ × ℂ → M.carrier}
    {N : Set (ℂ × ℂ)} (h : IsWhitneyModel F F' p q Θ N) :
    ∃ p' q', IsWhitneyModel F' F p' q' (Θ ∘ sheetSwap) (sheetSwap ⁻¹' N) := by
  have hs : ∀ x : ℂ, x ∈ whitneyEdge → sheetSwap (x, 0) ∈ whitneyEdge ×ˢ ({0} : Set ℂ) :=
    fun x hx => by
    obtain ⟨⟨h0, h1⟩, h2⟩ := hx
    refine ⟨⟨⟨show (0 : ℝ) ≤ 1 - x.re ^ 2 - x.im by linarith,
      show 1 - x.re ^ 2 - x.im ≤ 1 - x.re ^ 2 by linarith⟩, ?_⟩, rfl⟩
    rcases h2 with h2 | h2
    · exact Or.inr (show 1 - x.re ^ 2 - x.im = 1 - x.re ^ 2 by linarith)
    · exact Or.inl (show 1 - x.re ^ 2 - x.im = 0 by linarith)
  have hfix : ∀ s : ℝ, s ^ 2 = 1 → sheetSwap ((s : ℂ), 0) = ((s : ℂ), 0) := fun s hs => by
    refine Prod.ext (Complex.ext rfl ?_) rfl
    show 1 - s ^ 2 - 0 = 0
    linarith
  have hcorner : ∀ z : ℂ × ℂ, z ∈ N → z ∈ sheet' → ∃ p', Θ z = F' (p', 0) := fun z hz hzs => by
    obtain ⟨⟨a, v⟩, hv, hav⟩ := (h.mem_core_iff' z hz).2 hzs
    obtain rfl : v = 0 := hv
    exact ⟨a, hav.symm⟩
  obtain ⟨p', hp'⟩ := hcorner ((-1 : ℂ), 0) (h.edge_subset ⟨⟨⟨by norm_num, by norm_num⟩,
    Or.inl (by norm_num)⟩, rfl⟩) (by simp [sheet'])
  obtain ⟨q', hq'⟩ := hcorner ((1 : ℂ), 0) (h.edge_subset ⟨⟨⟨by norm_num, by norm_num⟩,
    Or.inl (by norm_num)⟩, rfl⟩) (by simp [sheet'])
  refine ⟨p', q', h.isOpen.preimage contDiff_sheetSwap.continuous, fun z hz => ?_,
    fun z hz => IsLocalDiffeomorphAt.comp _ _ (sheetSwapDiffeo.isLocalDiffeomorph z)
      (h.isLocalDiffeomorphAt _ hz),
    fun a ha b hb hab => sheetSwapDiffeo.injective (h.injOn ha hb hab),
    fun z hz => (h.mem_core_iff' _ hz).trans (sheetSwap_mem_iff z).2,
    fun z hz => (h.mem_core_iff _ hz).trans (sheetSwap_mem_iff z).1, ?_, ?_⟩
  · obtain ⟨hx, hy⟩ := hz
    obtain ⟨x, y⟩ := z
    obtain rfl : y = 0 := hy
    exact h.edge_subset (hs x hx)
  · rw [comp_apply, show ((-1 : ℂ), (0 : ℂ)) = (((-1 : ℝ) : ℂ), 0) by simp, hfix _ (by norm_num)]
    simpa using hp'
  · rw [comp_apply, show ((1 : ℂ), (0 : ℂ)) = (((1 : ℝ) : ℂ), 0) by simp, hfix _ (by norm_num)]
    simpa using hq'

/-- A curve of frames over the points of a smaller or larger set. -/
private def reFrames {E H X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I 1 X] {oX : Manifold.Orientation I X} {B C : Set X}
    (γ : C(Circle, ↥(framesOn oX B))) (h : ∀ θ, (footOn oX B (γ θ)).1 ∈ C) :
    C(Circle, ↥(framesOn oX C)) :=
  ⟨fun θ => ⟨(γ θ).1, h θ⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩

/-- **A class on a turned tube** changes by the turns times the degree of the multiplier. -/
theorem IsTurnOdd.apply_turned {M : ClosedFour} {A : Set M.carrier}
    {v : singularHomology 1 ↥(framesOn M.orientation A) →+ ZMod 2} (hv : IsTurnOdd v)
    (hA : IsOpen A) {Θ : ℂ × ℂ → M.carrier} {D : Set (ℂ × ℂ)} (hD : IsOpen D)
    (hd : ∀ z ∈ D, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ Θ z)
    (ho : ∀ z ∈ D, (planesOrientation o).PreservesAt M.orientation Θ z) (hη : η ≤ 1 / 4)
    (hbox : ∀ z ∈ turnBox η, z ∈ D ∧ Θ z ∈ A) {P : CircleModel → ℂ × ℂ}
    (hP : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) ∞ P) (hPD : ∀ x, P x ∈ D)
    (hdom : ∀ θ : Circle, P (0, θ) ∈ turnDomain η) (i : ℤ) (hU : IsCircleTube M (Θ ∘ P))
    (hU' : IsCircleTube M (Θ ∘ sheetTurn η i ∘ P)) (hUA : ∀ θ : Circle, Θ (P (0, θ)) ∈ A)
    (hUA' : ∀ θ : Circle, Θ (sheetTurn η i (P (0, θ))) ∈ A) (m : C(Circle, Circle))
    (hm : ∀ θ : Circle, m θ = turnMultiplier η (P (0, θ))) :
    v (closedCurveClass (hU'.frameLoop hUA')) =
      v (closedCurveClass (hU.frameLoop hUA)) + (i : ZMod 2) * Circle.degree m := by
  let S : Set (ℂ × ℂ) := D ∩ Θ ⁻¹' A
  have hS : IsOpen S :=
    (show ContinuousOn Θ D from fun z hz => (hd z hz).contMDiffAt.continuousAt.continuousWithinAt)
      |>.isOpen_inter_preimage hD hA
  have hdS : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) 1 Θ S := fun z hz =>
    ((hd z hz.1).contMDiffAt.of_le (by simp)).contMDiffWithinAt
  have hPd : ∀ x, MDifferentiableAt ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) P x := fun x =>
    (hP x).contMDiffAt.mdifferentiableAt (by simp)
  have hΘd : ∀ z ∈ D, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Θ z := fun z hz =>
    (hd z hz).contMDiffAt.mdifferentiableAt (by simp)
  have hPo : ∀ x ∈ (univ : Set CircleModel),
      modelOrientation.PreservesAt (planesOrientation o) P x := fun x _ =>
    Manifold.Orientation.PreservesAt.of_comp_left (ho _ (hPD x)) (hU.preserves x)
      (hΘd _ (hPD x)) (hPd x)
  let e₀ : C(Circle, ↥(framesOn (planesOrientation o) univ)) :=
    (pushOn P isOpen_univ (hP.contMDiff.of_le (by simp)).contMDiffOn hPo
      (mapsTo_univ P univ)).comp coreLoop
  let e : C(Circle, ↥(framesOn (planesOrientation o) S)) :=
    reFrames e₀ fun θ => show P (0, θ) ∈ S from ⟨hPD _, hUA θ⟩
  let eD : C(Circle, ↥(framesOn (planesOrientation o) (turnDomain η))) :=
    reFrames e₀ fun θ => show P (0, θ) ∈ turnDomain η from hdom θ
  have hmem : ∀ θ : Circle, sheetTurn η i (P (0, θ)) ∈ S := fun θ => by
    refine ⟨?_, hUA' θ⟩
    rcases sheetTurn_eq_or η i (P (0, θ)) with h | h
    · rw [h]
      exact hPD _
    · exact (hbox _ (sheetTurn_mem_turnBox i h)).1
  let e' : C(Circle, ↥(framesOn (planesOrientation o) S)) :=
    reFrames ((pushOn (sheetTurn η i) (isOpen_turnDomain η)
      (fun z hz => ((isLocalDiffeomorphAt_sheetTurn hη i hz).contMDiffAt.of_le
        (by simp)).contMDiffWithinAt) (fun z hz => preservesAt_sheetTurn hη i hz)
      (mapsTo_univ _ _)).comp eD) fun θ => show sheetTurn η i (P (0, θ)) ∈ S from hmem θ
  let push := pushOn (o' := M.orientation) Θ hS hdS (fun z hz => ho z hz.1)
    (fun z hz => hz.2 : MapsTo Θ S A)
  have h1 : push.comp e = hU.frameLoop hUA := ContinuousMap.ext fun θ =>
    Subtype.ext (Subtype.ext (funext fun k => by
      show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Θ (tangentMap ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) P
          ((coreLoop θ).1.1 k)) = tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (Θ ∘ P) _
      exact (tangentMap_comp_at _ (hΘd _ (hPD _)) (hPd _)).symm))
  have h2 : push.comp e' = hU'.frameLoop hUA' := ContinuousMap.ext fun θ =>
    Subtype.ext (Subtype.ext (funext fun k => by
      show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) Θ (tangentMap 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (sheetTurn η i)
          (tangentMap ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, ℂ × ℂ) P ((coreLoop θ).1.1 k))) =
        tangentMap ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) (Θ ∘ sheetTurn η i ∘ P) ((coreLoop θ).1.1 k)
      have hp : ((coreLoop θ).1.1 k).proj = ((0, θ) : CircleModel) := rfl
      have hst : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) (sheetTurn η i)
          (P ((coreLoop θ).1.1 k).proj) :=
        (isLocalDiffeomorphAt_sheetTurn hη i (hp ▸ hdom θ)).contMDiffAt.mdifferentiableAt (by simp)
      rw [tangentMap_comp_at ((coreLoop θ).1.1 k) (hΘd _ (hp ▸ (hmem θ).1))
        (hst.comp _ (hPd _)), tangentMap_comp_at ((coreLoop θ).1.1 k) hst (hPd _)]))
  have key := (hv.pull hS hdS (fun z hz => ho z hz.1) (fun z hz => hz.2)).apply_sheetTurn hη
    (fun z hz => hbox z hz) i e e' (fun θ => hdom θ) (fun θ k => rfl) m fun θ => hm θ
  simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at key
  rw [← h1, ← h2]
  exact key

end HandleCalculus.Wall
