/-
The discs over the bigon with a dot and one pole of small residue are counted by common zeros.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.FiniteMovingHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.DotTurns
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalHits
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.TotalTurns

/-!
# Counting the discs with a dot and a small residue

In the total space the discs over translates of the bigon with a dot and one pole, at a given height
and with a given small residue, are near discs with a dot and without pole along which the
polynomials of the first row have a common zero at this height, other than the dot.  There is one
such disc near each common zero, so their signed numbers agree.

## Main results

* `SeidelSmith.HasRegularDotTurns.finite_movingHits`: there are finitely many zeros.
* `SymplecticKhovanov.IsPoleTarget.eventually_cutCount_eq_movingHitCount`: **the signed numbers**.
-/

open EmbeddedKahler Filter FloerAnalysis Function HeegaardFloer Metric Set
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.TR (IsRegularDisc)
open Manifold.IsChartExtension (restrictPath)
open scoped ContDiff ENNReal Manifold Topology unitInterval

noncomputable section

namespace SeidelSmith

/-- The bigon meets its corners only at its ends. -/
theorem stripForm_planeBigon_ne_corner (b : Bool) {q : ℝ × ℝ} (hq : q ∈ HeegaardFloer.strip) :
    stripForm planeBigon q ≠ corner b := by
  have h1 := isDiscBetween_planeBigon.isWhitneyDisk
  rw [show stripForm planeBigon q = planeBigon (StripPath.stripPoint (q.2, ⟨q.1, hq.1⟩)) from
    (StripPath.stripArc_eq_stripForm planeBigon q.2 ⟨q.1, hq.1⟩).symm]
  cases b
  · exact fun h => StripPath.stripPoint_ne_bottomPoint _
      (injective_planeBigon (h.trans (h1.1 StripPath.bottomPoint rfl).symm))
  · exact fun h => StripPath.stripPoint_ne_topPoint _
      (injective_planeBigon (h.trans (h1.2.1 StripPath.topPoint rfl).symm))

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

namespace HasRegularDotTurns

variable {d : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [T2Space X] {O : Set X} {f : X → ℂ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair)} {L₀ L₁ : Set X}
  {F : ℝ → X → X} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (X × PlanePair))}
  {o : CoherentOrientation 𝒥 (restingSet L₀) (movingSet F L₁)} {deg : X × PlanePair → ℤ}
  {E : X × PlanePair → ℂ} {s₀ s₁ τ : ℝ} {b b' : ℂ}
  {H : PointCondition (d + (1 + 1)) (X × PlanePair)} {c : ℂ}
  (h : HasRegularDotTurns p o A deg O f E s₀ s₁ τ b b' H c) (hp : 2 < p) (hp' : p ≠ ⊤)
  (hT : IsStraightPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁))
  (hJ : IsTamedPath (restingSet L₀) (movingSet F L₁) A)
include h hp hp' hT hJ

/-- A disc with a dot and without pole that meets the zeros of the function lowers the degree by at
least three. -/
theorem add_three_le {x y : X × PlanePair} {w : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hw : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w)
    (hwP : w ∈ H.discs c ∩ movedPlainSections O f) {a : ℂ}
    (ha : a ∈ Icc s₀ s₁ ×ℂ {τ - bigonTime w})
    (h0 : SymplecticKhovanov.planeForm E (stripForm w) a = 0) : deg y + 3 ≤ deg x := by
  have h1 := h.add_two_le hp hp' hT hJ hw hwP.1 (.inl hwP.2)
  have h2 := mt (h.ne_zero hw hwP) fun h2 => h2 a ha h0
  omega

/-- A dot over the segment is a simple zero of the function. -/
theorem deriv_ne_zero (h0 : s₀ ≤ 1 / 2) (h1 : 1 / 2 ≤ s₁) {x y : X × PlanePair}
    {w : C(closedBall (0 : ℂ) 1, X × PlanePair)}
    (hw : IsDiscBetween (restingSet L₀) (movingSet F L₁) A x y w)
    (hwP : w ∈ H.discs c ∩ movedPlainSections O f) (hwτ : bigonTime w = τ)
    (hxy : deg x ≤ deg y + 3) :
    deriv (SymplecticKhovanov.planeForm E (stripForm w)) (1 / 2) ≠ 0 := by
  obtain ⟨θ, hθ⟩ := hwP.2.1
  have h2 : (1 / 2 : ℂ) ∈ Icc s₀ s₁ ×ℂ {τ - bigonTime w} := by
    rw [hwτ]
    norm_num [Complex.mem_reProdIm, h0, h1]
  have h3 : SymplecticKhovanov.planeForm E (stripForm w) (1 / 2) = 0 := by
    rw [SymplecticKhovanov.planeForm, comp_apply, comp_apply,
      show Complex.equivRealProdCLM (1 / 2) = PointCondition.centre by
        ext <;> norm_num [PointCondition.centre]]
    exact (h.eq_zero _ hwP.1 ((hθ _ PointCondition.centre_mem_strip).trans (by
      rw [← hθ.bigonTime_eq, hwτ, PointCondition.centre, zero_add]))).1
  have h4 := h.add_three_le hp hp' hT hJ hw hwP h2 h3
  exact (h.exists_hasMovingHitSign (x := ⟨x, hw.left_mem⟩) (y := ⟨y, hw.right_mem⟩)
    (φ := Quot.mk _ ⟨w, hw.isWhitneyDisk⟩) (by change deg x - deg y = 3; omega) w
      ⟨hwP, (mem_moduliSpace_iff hJ.1 hw.left_mem hw.right_mem).2 ⟨hw, rfl⟩⟩ _ h2 h3).1

/-- **Finitely many zeros.**  Between two points whose degrees differ by three the discs with a dot
and without pole meet the zeros of the function on the moving segment finitely often. -/
theorem finite_movingHits [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (ht : HasRegularTurns p o A deg O f E s₀ s₁ τ b b') {O' : Set (X × PlanePair)}
    {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (hA : IsSuspension K O' A) (hf : ∀ r, IsPoleFunction (K r) O f)
    (hO : Disjoint (Prod.fst ⁻¹' O) O')
    (hL : ∀ q ∈ restingSet L₀ ∪ movingSet F L₁, ¬(q.1 ∈ O ∧ f q.1 = 0))
    (hα : IsClosed (restingSet L₀)) (hβ : IsClosed (movingSet F L₁))
    {Φ : FramedTori (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁)} (hF : Φ.ExtendsLocally)
    {W : Type*} [MetricSpace W] {e : X × PlanePair → W} (he : Topology.IsEmbedding e)
    (h𝒥 : ∀ K, IsTamedPath (restingSet L₀) (movingSet F L₁) K → K ∈ 𝒥)
    (hE : MDifferentiable 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ) E) (h0 : 0 < s₀) (hs : s₀ < s₁)
    (h1 : s₁ < 1)
    (hc : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ z ∈ restingSet L₀ ∩ movingSet F L₁,
      HasChains (restingSet L₀) (movingSet F L₁) A e x z
        (movedPlainSections O f ∩ {u | IsDiscBetween (restingSet L₀) (movingSet F L₁) A x z u}))
    {x z : ↥(restingSet L₀ ∩ movingSet F L₁)} (hx : x.1.2 = corners (true, false))
    (hz : z.1.2 = corners (true, true)) (hxz : deg x - deg z = 3) :
    {b : C(closedBall (0 : ℂ) 1, X × PlanePair) × ℝ × I |
      b.1 ∈ H.discs c ∩ movedPlainSections O f ∧
        IsDiscBetween (restingSet L₀) (movingSet F L₁) A (x : X × PlanePair) z b.1 ∧
          b.2.1 = τ - bigonTime b.1 ∧ (b.2.2 : ℝ) ∈ Icc s₀ s₁ ∧
            E (stripForm b.1 (b.2.2, b.2.1)) = 0}.Finite := by
  have hM := fun {u} {φ : WhitneyClass (restingSet L₀) (movingSet F L₁) (x : X × PlanePair) z} =>
    mem_moduliSpace_iff (u := u) hJ.1 x.2 z.2 (φ := φ)
  have hstrip : ∀ {s}, s ∈ Icc s₀ s₁ → ∀ t, (s, t) ∈ HeegaardFloer.strip := fun hs _ =>
    ⟨⟨h0.le.trans hs.1, hs.2.trans h1.le⟩, trivial⟩
  -- the zeros over the segment
  let B : Set (X × PlanePair) :=
    {q | E q = 0 ∧ q.2 ∈ (fun s => (rightCorner, stripForm planeBigon (s, τ))) '' Icc s₀ s₁}
  have hcorner : ∀ q a b, q.2 = corners (a, b) → q ∉ B := fun q a b hq ⟨_, s, hs, hqs⟩ =>
    stripForm_planeBigon_ne_corner b (hstrip hs τ)
      ((congrArg Prod.snd hqs).trans (congrArg Prod.snd hq))
  have hcd : ∀ {v}, v ∈ cornerDiscs O f → ¬∃ q ∈ HeegaardFloer.strip, stripForm v q ∈ B := by
    rintro v ⟨⟨b, hb⟩, -⟩ ⟨q, hq, hqB⟩
    rw [← StripPath.stripArc_eq_stripForm v q.2 ⟨q.1, hq.1⟩] at hqB
    exact hcorner _ true b (hb _) hqB
  have hplace : ∀ {v}, v ∈ movedPlainSections O f → (∃ q ∈ HeegaardFloer.strip, stripForm v q ∈ B) →
      ∃ a ∈ Icc s₀ s₁ ×ℂ {τ - bigonTime v}, SymplecticKhovanov.planeForm E (stripForm v) a = 0 := by
    rintro v ⟨⟨θ, hθ⟩, -⟩ ⟨q, hq, hqE, s, hs, hqs⟩
    have h2 := (hθ.bigonPlace_eq hq).2
    rw [bigonPlace, ← hqs, (bigonCoordinate_planeBigon (hstrip hs τ)).2] at h2
    have h3 : s = q.1 := by simpa using congrArg Complex.re h2
    have h4 : τ = q.2 + θ := by simpa using congrArg Complex.im h2
    refine ⟨⟨q.1, q.2⟩, ⟨h3 ▸ hs, ?_⟩, hqE⟩
    rw [hθ.bigonTime_eq, h4, add_sub_cancel_right]
    rfl
  have hlim := h.hasLimits hA hf hO hL ht hp hp' hT hJ he hc
  refine hlim.finite_movingHits (F := Φ) (o := o) (B := B) (G := H.conditions) (T := bigonTime)
    (b := b) (b' := b') two_pos he hp hp' hα hβ hT hJ hF h𝒥 (fun v hv hvd => ⟨hv.1,
      hv.2.resolve_right fun h2 => corners_ne
        (hx.symm.trans ((snd_eq_of_mem_cornerDiscs hvd.isWhitneyDisk h2).trans hz))⟩)
    (hA.isCutOut_dottedPlainSections hf hO hL h.surjective_form) (fun χ w hw => ?_)
    (fun χ w hw => ?_) hE h0 hs h1 ?_ (fun q hq => ?_) (fun {y y' v} hv hvP hvB => ?_)
    (fun {y y' v} hv hvQ hvB => ?_) hxz (fun w hw _ s hs h2 => ⟨h2, s, hs, ?_⟩) fun χ w hw => ?_
  · obtain ⟨⟨n, hn, hr⟩, hg⟩ := h.isRegularAt (hM.1 hw.2).1 ⟨hw.1.1, .inl hw.1.2⟩
    obtain rfl : n = 2 + 1 := by omega
    exact ⟨hr, H.mean, h.isGermAt_mean _ hw.1.1, hg.mean hw.1.1.1⟩
  · obtain ⟨θ, hθ⟩ := hw.1.2.1
    obtain ⟨g, -, -, hg, hgv⟩ := exists_value_eq_bigonTime (d := d)
      (hθ.bigonPlace_eq PointCondition.centre_mem_strip).1
    exact ⟨g, hg, .of_forall fun v => ((hgv v).trans (Matrix.vec_single_eq_const _)).symm⟩
  · exact (isClosed_eq hE.continuous continuous_const).inter
      ((isCompact_Icc.image_of_continuousOn (continuousOn_const.prodMk
        ((StripDisc.continuousOn_stripForm planeBigon).comp (by fun_prop)
          fun s hs => hstrip hs τ))).isClosed.preimage continuous_snd)
  · obtain ⟨⟨a, b⟩, hb, -⟩ := restingSet_inter_movingSet.subset hq
    exact hcorner q a b hb
  · obtain ⟨hvH, hvP | hvP⟩ := hvP
    · obtain ⟨a, ha, h2⟩ := hplace hvP hvB
      have := h.add_three_le hp hp' hT hJ hv ⟨hvH, hvP⟩ ha h2
      omega
    · exact (hcd hvP hvB).elim
  · obtain hvQ | hvQ := hvQ
    · obtain ⟨a, ha, h2⟩ := hplace hvQ hvB
      have := ht.add_two_le hp hp' hT hJ (hv.translate hJ.1 (-bigonTime v))
        (translate_mem_plainSections hvQ) (a := ⟨a.re, τ⟩) ⟨ha.1, rfl⟩ (by
          rw [SymplecticKhovanov.planeForm, comp_apply, comp_apply, Complex.equivRealProdCLM_apply,
            Continuation.stripForm_translate _ _ (hstrip ha.1 τ), ← sub_eq_add_neg,
            ← show a.im = τ - bigonTime v from ha.2]
          exact h2)
      omega
    · exact (hcd hvQ hvB).elim
  · obtain ⟨θ, hθ⟩ := hw.2.1
    have h3 := hθ (s, τ - bigonTime w) (hstrip hs _)
    rw [hθ.bigonTime_eq, sub_add_cancel] at h3
    rw [hθ.bigonTime_eq, h3]
  · obtain ⟨h2, h3⟩ := h.re_pos (hM.1 hw.2).1 hw.1 hxz.le
    exact ⟨h2, h3, h.exists_hasMovingHitSign hxz w hw⟩

end HasRegularDotTurns

end SeidelSmith

namespace SymplecticKhovanov.IsPoleTarget

open SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {n N : ℕ} {M P X : Type} [TopologicalSpace M] [ChartedSpace (Fin (2 * n) → ℂ) M]
  [TopologicalSpace P] [ChartedSpace (Fin (2 * n) → ℂ) P] [TopologicalSpace X]
  [ChartedSpace (Fin (2 * n) → ℂ) X] {ι : M → Slice n} {κ : P → Slice n} {j : M → X} {i : P → X}
  (h : IsPoleTarget ι κ j i)
  (hn : n ≠ 0) {μ : Fin (2 * n) → ℂ} (hY : range ι = fibre n μ)
  (hZ : range κ = poleSet n (fibrePolynomial μ)) {f : X × (Fin N → ℂ) → ℂ}
  (hf : f = fun p => extend i (fun z => poleFunction n (κ z)) 0 p.1) {K : Set M}
  {U : Set (X × (Fin N → ℂ))} (hU : U = {p | p.1 ∈ range i \ j '' K})
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ P]
  [IsManifold 𝓘(ℝ, Fin (2 * n) → ℂ) ∞ X] [Nonempty M] {hι : IsKahlerEmbedding (d := 2 * n) ι}
  (hκ : IsKahlerEmbedding (d := 2 * n) κ) {s : ℝ} (hK : IsClosed (j '' K))
  {C : Set (M × (Fin N → ℂ))} (hCK : ∀ p ∈ C, p.1 ∈ K)
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin (2 * n + N) → ℂ) (M × (Fin N → ℂ))}
  (hJ : ∀ r, IsTamedStructure (planesEmbedding s N ι) C (J r))
  {O : Set ((X × (Fin N → ℂ)) × PlanePair)} (hO : ∀ p ∈ O, p.1 ∈ Prod.map j id '' C)
  [T2Space X] {hs : 0 < s} {L₀ : Set M} {V : Set (M × (Fin N → ℂ))}
  {deg : M × (Fin N → ℂ) → ℤ} (hP : IsShiftedPair hs hι (fibreVolume n) L₀ V deg)
  (hμ : Injective μ) {D : (X × (Fin N → ℂ)) × PlanePair → ℤ}
  (hD : D = extend (Prod.map (Prod.map j id) id) (suspendedDegree fun _ => deg) 0)
  {Tα Tβ : Set ((X × (Fin N → ℂ)) × PlanePair)}
  (hα : Tα = restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
  (hβ : Tβ = movingSet (fun _ => id) (Prod.map j id '' V))
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ) ((X × (Fin N → ℂ)) × PlanePair)}
  (hA : IsSuspension (fun r => (isChartExtension_prodMap (B := Fin N → ℂ)
    h.isChartExtension).extendPath (J r)) O A)
  [IsManifold 𝓘(ℂ, Fin (2 * n) → ℂ) ω X]
  (hreg : ∀ x y u, IsDiscBetween Tα Tβ A x y u → (∃ z, (u z).2 ∉ restRegion) →
      IsRegularDisc 4 A Tα Tβ x y u)
include hn hY hZ hf hU hκ hK hCK hJ hO hP hμ hD hα hβ hA hreg

/-- **The discs with a dot and one pole of small residue** are counted by the common zeros of the
first row along the discs with a dot and without pole, other than the dot, if near the segment the
structure is multiplication by `i`.  Near the middle of the segment the dots are the points whose
first row is in `Z`. -/
theorem eventually_cutCount_eq_movingHitCount [SecondCountableTopology X]
    (hAC : IsComparison J (fun _ => id) (L₀ ×ˢ antidiagonal N) V (fun _ => deg)
      (restrictPath (Prod.map (Prod.map j id) id) A)) (hKc : IsCompact K) {ρ : ℝ}
    (hρ : ∀ x y u, IsDiscBetween Tα Tβ A x y u → ∀ z k, ‖(u z).1.2 k‖ ≤ ρ)
    (hAi : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : (X × (Fin N → ℂ)) × PlanePair, (s, p.2) ∈ middleRegion →
      A s p = complexStructurePath (d := 2 * n + N + (1 + 1)) _ s p)
    {r : X → Fin 2 → Fin n → ℂ} (hr : IsFirstRow ι κ j i r)
    {E : (X × (Fin N → ℂ)) × PlanePair → ℂ} (hE : E = fun q => coeffResultant (r q.1.1))
    {c : ℂ} (hc : c ≠ 0) {g : X × (Fin N → ℂ) → ℂ} (hg : g = c • f)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * n + N + (1 + 1)) → ℂ)
      ((X × (Fin N → ℂ)) × PlanePair))}
    (h𝒥 : ∀ B, IsTamedPath Tα Tβ B → B ∈ 𝒥) {o : CoherentOrientation 𝒥 Tα Tβ} {s₀ s₁ τ : ℝ}
    (h0 : 0 < s₀) (h0' : s₀ < 1 / 2) (h1' : 1 / 2 < s₁) (h1 : s₁ < 1)
    (hτ : ∀ s ∈ Icc s₀ s₁, s + τ * Complex.I ∈ middleStrip) {b b' : ℂ}
    (ht : HasRegularTurns 4 o A D U g E s₀ s₁ τ b b')
    {H : PointCondition (2 * n + N + (1 + 1)) ((X × (Fin N → ℂ)) × PlanePair)} {c₀ : ℂ}
    (htH : HasRegularDotTurns 4 o A D U g E s₀ s₁ τ b b' H c₀)
    (hH : ∀ p ∈ H.fibre c₀, p.1.1 ∈ range j) {Z : Set (Fin 2 → Fin n → ℂ)} (hZc : IsClosed Z)
    (hZ0 : ∀ w ∈ Z, coeffResultant w = 0)
    (hHZ : ∀ᶠ q in 𝓝 ((1 / 2 : ℝ), τ), ∀ m : X × (Fin N → ℂ), m.1 ∈ range j →
      ((m, rightCorner, stripForm planeBigon q) ∈ H.fibre c₀ ↔ r m.1 ∈ Z)) :
    ∀ᶠ δ in 𝓝[>] 0, cutCount o A (fun u => Fin.append (dotConditions H U g τ u) fun _ : Fin 1 =>
        sectionResidue U g u) (H.discs c₀ ∩ movedSections U g τ (Ioo s₀ s₁ ×ˢ {δ})) =
      movingHitCount o A H.conditions bigonTime (H.discs c₀ ∩ movedPlainSections U g) E
        (Icc s₀ s₁ ×ℂ {τ}) := by
  have hjN := isChartExtension_prodMap (n := N) (B := Fin N → ℂ) h.isChartExtension
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hT := isStraightPair_planes (hjN.isStraightPair_image hP.isStraightPair)
  have hAt := hP.isTamedPath h.isChartExtension (fun ζ => hJ (bend ζ)) hA
  obtain ⟨hcl, hcl'⟩ := hP.isClosed_image h.isChartExtension.isOpenEmbedding
  obtain ⟨F, hF⟩ := hP.exists_framedTori_image h.isChartExtension
  obtain ⟨hpf, hUO⟩ := h.isPoleFunction_and_disjoint hn hY hZ hf hU hκ hK hCK hJ hO
  obtain ⟨gα, gβ, hν, hd⟩ := hP.exists_hasDegrees
  obtain ⟨m, e, T⟩ := h.exists_isStripTarget hι hκ (hjN.isStraightPair_image hP.isStraightPair)
    hcl hcl' (by
      rw [← image_inter hjN.isOpenEmbedding.injective]
      exact hP.finite_inter.image _)
  have he := T.isClosedEmbedding.isEmbedding
  have hpole : ∀ {v : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair)},
      (∀ z, ¬((v z).1 ∈ U ∧ g (v z).1 = 0)) ↔ ∀ z, (v z).1.1 ∈ range j := fun {v} =>
    forall_congr' fun z => hg ▸
      (h.mem_and_const_smul_eq_zero_iff hn hY hZ hf hU hc (v z).1).not_left
  -- the index of the discs with one pole
  have hindex : ∀ {x y u P}, IsDiscBetween Tα Tβ A x y u → u ∈ movedSections U g τ P →
      ∃ m : ℕ, (m : ℤ) = D x - D y + 2 ∧ IsRegularOfIndex 4 Tα Tβ A x y u m := by
    rintro x y u P hu ⟨⟨a, s', r', -, hres, -⟩, θ, hθ⟩
    subst hf hg hU
    exact h.exists_isRegularOfIndex_totalSpace hn hκ hY hZ rfl hι hμ hs hP.isStraightPair
      hP.isExactSubset_snd hν hd hD hα hβ (hα ▸ hβ ▸ hAt)
      (h.isLocalDiffeomorph.isOpen_range.sdiff hK) sdiff_subset (h.compl_range_subset K) hp hp' hu
      (hreg _ _ u hu hθ.exists_notMem_restRegion) (hres.of_const_smul hc)
  have hlt : ∀ x y u, IsDiscBetween Tα Tβ A x y u → (∀ z, (u z).1.1 ∈ range j) →
      (∃ z z', u z ≠ u z') → D y < D x := fun x y u hu huj hne => by
    obtain ⟨m, hm, -, hpos⟩ := h.exists_index_of_forall_notMem hn hY hZ hf hU hκ hJ hP hD hα hβ hA
      hu hc hAC (hg ▸ hpole.2 huj)
    have := hpos hne
    omega
  subst hα hβ
  have : Finite ↥(restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)) ∩
      movingSet (fun _ => id) (Prod.map j id '' V)) := inter_comm _ _ ▸ T.finite_inter
  refine (eventually_all.2 fun x => eventually_all.2 fun z => ?_).mono fun δ h => funext₂ h
  have hM := fun {u} {φ : WhitneyClass (restingSet (Prod.map j id '' (L₀ ×ˢ antidiagonal N)))
    (movingSet (fun _ => id) (Prod.map j id '' V)) (x : (X × (Fin N → ℂ)) × PlanePair) z} =>
      mem_moduliSpace_iff (u := u) hAt.1 x.2 z.2 (φ := φ)
  by_cases hxz : D x - D z = 3
  swap
  · refine .of_forall fun δ => (finsum_eq_zero_of_forall_eq_zero fun φ =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu => by_contra fun h2 => ?_).trans
        (htH.movingHitCount_eq_zero hp hp' hT hAt _ hxz).symm
    obtain ⟨m, hm, hr⟩ := hindex (hM.1 hu.2).1 hu.1.2
    have h3 := hr.eq_of_cutSign_ne_zero hp hp' hT hAt hu.2 h2
    omega
  by_cases hc' : x.1.2 = corners (true, false) ∧ z.1.2 = corners (true, true)
  swap
  · exact .of_forall fun δ => Eq.trans (b := 0) (finsum_eq_zero_of_forall_eq_zero fun φ =>
      finsum_mem_eq_zero_of_forall_eq_zero fun u hu =>
        absurd (hu.1.2.2.choose_spec.eq_corners_of_isWhitneyDisk hu.2.2.1) hc')
      (finsum_eq_zero_of_forall_eq_zero fun φ => finsum_mem_eq_zero_of_forall_eq_zero fun u hu =>
        absurd (hu.1.2.1.choose_spec.eq_corners_of_isWhitneyDisk hu.2.2.1) hc').symm
  obtain ⟨hx, hz⟩ := hc'
  have hfin := htH.finite_movingHits hp hp' hT hAt ht hA (fun r => hg ▸ (hpf r).const_smul hc) hUO
    (hg ▸ h.notMem_zeros_of_mem_union hn hY hZ hf hU hc) T.isClosed_one T.isClosed_zero hF he h𝒥
    (hE ▸ (hr.contMDiff_coeffResultant hn).mdifferentiable (by simp)) h0 (h0'.trans h1') h1
    (fun x _ z _ u hu => hAC.hasChains hjN he.continuous x z u fun k => ⟨(hu k).2, fun ζ => by
      obtain ⟨q, hq⟩ := hpole.1 (hu k).1.2 ζ
      exact ⟨(q, (u k ζ).1.2), Prod.ext hq rfl⟩⟩) hx hz hxz
  -- the places of the zeros
  let L : C(closedBall (0 : ℂ) 1, (X × (Fin N → ℂ)) × PlanePair) → Set (ℝ × I) := fun v =>
    {q | q.1 = τ - bigonTime v ∧ (q.2 : ℝ) ∈ Icc s₀ s₁ ∧ E (stripForm v (q.2, q.1)) = 0 ∧
      ((q.2 : ℝ), q.1) ≠ PointCondition.centre}
  refine (eventually_cutCount_eq_finsum (L := L) (S := H.discs c₀ ∩ movedPlainSections U g)
    (ν := fun φ v q => movingHitSign o A φ H.conditions bigonTime E ⟨q.2, q.1⟩ v) hAt.1
      (hfin.subset fun q hq => ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, hq.2.2.2.2.1⟩) ?_
        ?_).mono fun δ h => h.trans ?_
  · rintro v hvS hv ⟨_, t⟩ ⟨rfl, hts, h2, hne⟩
    have hvm := hM.2 ⟨hv, rfl⟩
    have hpos := htH.re_pos hv hvS hxz.le
    have hend : ∀ {s : ℝ} {a : ℂ},
        0 < (planeForm E (stripForm v) ⟨s, τ - bigonTime v⟩ / a).re → (t : ℝ) ≠ s := by
      rintro _ a h3 rfl
      rw [show planeForm E (stripForm v) ⟨t, τ - bigonTime v⟩ = 0 from h2] at h3
      simp at h3
    obtain ⟨hd, hsg⟩ := htH.exists_hasMovingHitSign hxz v ⟨hvS, hvm⟩ ⟨t, τ - bigonTime v⟩ ⟨hts, rfl⟩
      h2
    obtain ⟨hε, hsg⟩ := hasMovingHitSign_movingHitSign hsg
    obtain ⟨h3, D', hD', hDt, hDu⟩ := h.exists_discs_near_hit hn hY hZ hf hU hκ hK hCK hJ hO hP hμ
      hD rfl rfl hA hreg isOpen_middleRegion hAi hr hE hc hg h𝒥 hx hz hvm (hpole.1 hvS.2.2)
      ⟨h0.trans_le hts.1, hts.2.trans_lt h1⟩ (sub_add_cancel _ _)
      (planeBigon_mem_middleRegion ⟨t.2, mem_univ _⟩ (hτ t hts)) hne h2 hd (k := 2) hxz
      (m := H.mean) rfl (PointCondition.isDefinedAt_mean.2 ⟨hvS.1.1, htH.surjective_form _ hvS.1⟩)
      hne (fun u _ => PointCondition.value_mean.symm)
      (by rcases hε with h | h <;> rw [h] <;> decide) hsg
      (Ioo_mem_nhds (hts.1.lt_of_ne (hend hpos.1).symm) (hts.2.lt_of_ne (hend hpos.2)))
    -- these discs have a dot
    have hdot : ∀ᶠ δ in 𝓝[>] 0, stripForm (D' δ) PointCondition.centre ∈ H.source := by
      by_contra h4
      obtain ⟨δ, hδ, h5⟩ := exists_seq_forall_of_frequently (not_eventually.1 h4)
      obtain ⟨k, hk⟩ := ((hDt δ hδ).eventually_forall (K := {PointCondition.centre})
        (P := fun _ p => p ∈ H.source) isCompact_singleton (singleton_subset_iff.2
          PointCondition.centre_mem_strip) hne fun q hq => by
          rw [mem_singleton_iff.1 hq]
          exact continuous_snd.continuousAt.eventually (H.isOpen_source.mem_nhds hvS.1.1)).exists
      exact h5 k (hk _ rfl)
    refine ⟨h3.mono fun u hu δ h4 => hu _ h4.2.1, D', fun φ hφ => ?_, hDt, fun δ u hδ hu hoff =>
      hDu δ u hδ (fun k => ⟨(hu k).2, congrArg PointCondition.parts
        ((hu k).1.1.2.trans hvS.1.2.symm), (movedSections_mono (prod_mono_left (subset_univ _))
          (hu k).1.2).1⟩) hoff⟩
    obtain ⟨-, rfl⟩ := hM.1 hφ
    filter_upwards [hD', hdot] with δ ⟨h4, h5, φ', h6, _, h7⟩ h8
    have h9 := (hM.1 h6).1
    have h10 : D' δ ∈ movedSections U g τ (Ioo s₀ s₁ ×ˢ {δ}) := ⟨h5, _, hA.isOverBigon h9 hx hz⟩
    obtain ⟨m, hm, hr⟩ := hindex h9 h10
    obtain rfl : m = 2 + 2 + 1 := by omega
    refine ⟨φ', ⟨⟨⟨h8, ?_⟩, h10⟩, h6⟩, h7.cutSign_eq hp hp' T.isClosed_one T.isClosed_zero hT hAt hF
      h6 hr⟩
    simp only [PointCondition.parts_apply] at h4
    exact (Complex.ext (congrFun h4 0) (congrFun h4 1)).trans hvS.1.2
  · intro δ u hδ hu
    obtain ⟨B, hB, hVB⟩ := hP.exists_isCompact
    subst hf hg hU hE
    obtain ⟨φ, v, θ, t, hφ, hv, hvj, hvθ, hvD, hts, hne, h2, hoff⟩ := h.exists_tendstoOff_of_dots hr
      hn hι hκ hY hZ hs hKc (fun ζ => ⟨(hJ _).1, (hJ _).2, fun s hs p hp =>
        (hJ _).3 s hs p fun hp' => hp ⟨hCK p hp', mem_univ _⟩⟩) hA (fun p hp => by
          obtain ⟨q, hq, hqp⟩ := hO p hp
          exact ⟨q.1, hCK q hq, congrArg Prod.fst hqp⟩) hP.isStraightPair hP.isExactSubset_fst
      hP.isExactSubset_snd hcl hcl' (hP.isCompact.union hB) (fun p hp => .inl hp.1)
      (fun p hp => .inr (hVB p hp)) hρ T sdiff_subset (h.compl_range_subset K) h0 h1
      (exists_isComplexAt hAi hAt.1.1 isCompact_Icc hτ) hlt hH (fun p hp hpj => htH.mem_fibre p hp
        fun h2 => (h.mem_and_const_smul_eq_zero_iff hn hY hZ rfl rfl hc _).1 h2 hpj) hZc hZ0 hHZ
      (by omega)
      (fun p q v hv hvj hv0 s hs h2 =>
        ht.add_two_le hp hp' hT hAt hv ⟨hv0, hpole.2 hvj⟩ (a := ⟨s, τ⟩) ⟨hs, rfl⟩ h2)
      (fun p q v hv hvj hvb hvD =>
        htH.add_two_le hp hp' hT hAt hv hvD (.inr ⟨hvb, hpole.2 hvj⟩))
      (fun p q v θ hv hvj hvθ hvD s hs _ h2 =>
        htH.add_three_le hp hp' hT hAt hv ⟨hvD, ⟨θ, hvθ⟩, hpole.2 hvj⟩ (a := ⟨s, τ - θ⟩)
          ⟨hs, by rw [hvθ.bigonTime_eq]; rfl⟩ h2)
      (fun p q v hv hvj hvτ hvD hpq =>
        htH.deriv_ne_zero hp hp' hT hAt h0'.le h1'.le hv ⟨hvD, ⟨τ, hvτ⟩, hpole.2 hvj⟩
          hvτ.bigonTime_eq hpq)
      hc (tendsto_nhdsWithin_iff.1 hδ).1 (fun k => (hu k).2) (fun k => (hu k).1.2.2.choose_spec)
      (fun k => (hu k).1.1)
      fun k => (movedSections_mono (prod_mono_left Ioo_subset_Icc_self) (hu k).1.2).1
    exact ⟨φ, hφ, v, ⟨hvD, ⟨θ, hvθ⟩, hpole.2 hvj⟩, hv, (τ - θ, t),
      ⟨by rw [hvθ.bigonTime_eq], hts, h2, hne⟩, hoff⟩
  · refine finsum_congr fun φ => finsum_mem_congr rfl fun v _ => ?_
    have himg : (fun q : ℝ × I => (⟨q.2, q.1⟩ : ℂ)) '' L v = {a | a + bigonTime v * Complex.I ∈
        Icc s₀ s₁ ×ℂ {τ} ∧ planeForm E (stripForm v) a = 0 ∧ a ≠ 1 / 2} := by
      ext a
      constructor
      · rintro ⟨q, ⟨h2, h3, h4, h5⟩, rfl⟩
        refine ⟨⟨by simpa using h3, by simp [h2]⟩, h4, fun h6 => h5 (Prod.ext ?_ ?_)⟩
        exacts [(congrArg Complex.re h6).trans (by norm_num [PointCondition.centre]),
          (congrArg Complex.im h6).trans (by norm_num [PointCondition.centre])]
      · rintro ⟨⟨h2, h3⟩, h4, h5⟩
        have h6 : a.re ∈ Icc s₀ s₁ := by simpa using h2
        have h7 : a.im + bigonTime v = τ := by simpa using h3
        refine ⟨(a.im, ⟨a.re, h0.le.trans h6.1, h6.2.trans h1.le⟩), ⟨eq_sub_of_add_eq h7, h6, h4,
          fun h8 => h5 (Complex.ext ?_ ?_)⟩, rfl⟩
        exacts [(congrArg Prod.fst h8).trans (by norm_num [PointCondition.centre]),
          (congrArg Prod.snd h8).trans (by norm_num [PointCondition.centre])]
    rw [← himg, finsum_mem_image fun q _ q' _ h => ?_]
    exact Prod.ext (congrArg Complex.im h) (Subtype.ext (congrArg Complex.re h))

end SymplecticKhovanov.IsPoleTarget
