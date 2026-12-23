/-
The sum formula for discs with conditions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.BoundaryEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.PairEnds
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Means.Velocity

/-!
# The sum formula

The signs of the ends of the discs with conditions over a class add up to zero.  Summed over the
classes this compares the two products of the matrix of the discs with conditions and that of the
rigid discs with the number of the discs at the boundary of the set of discs.

## Main results

* `SeidelSmith.finsum_pairSign_mul`: the sum over the ends of the pairs, with weights.
* `SeidelSmith.IsCutOut.exists_isSignedEnd_boundary`: the end at a boundary disc.
* `SeidelSmith.sum_signedCount_mul_cutCount_sub`: the sum formula.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis
open FloerAnalysis.Orientation (IsTamedPath FramedTori)
open FloerAnalysis.GLUB (stripCurve IsSplicedAt IsEndSystem IsDirectedAt)

noncomputable section

namespace SeidelSmith

variable {d k : ℕ} {X : Type} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o : CoherentOrientation 𝒥 Tα Tβ}
  {P : ∀ x y : ↥(Tα ∩ Tβ), WhitneyClass Tα Tβ (x : X) y → Prop}
  {G : C(closedBall (0 : ℂ) 1, X) → Fin k → ℝ} {S : Set C(closedBall (0 : ℂ) 1, X)}
  {x z : ↥(Tα ∩ Tβ)} {χ : WhitneyClass Tα Tβ (x : X) z}

/-- The sum over the ends of weights with the signs of the ends. -/
theorem finsum_pairSign_mul [Finite ↥(Tα ∩ Tβ)] (hO : ∀ x y, Finite (SignedOrbits o J P x y))
    (hS : ∀ x y, Finite (SignedDiscs o J G S x y)) {ι : Type*} [Finite ι] (σ ν : ι → ℤ)
    (n : C(closedBall (0 : ℂ) 1, X) → ℤ) :
    ∑ᶠ i, pairSign σ i * Sum.elim (fun t : LatePairs o J P G S χ => n t.1.2.1.1.2)
      (Sum.elim (fun t : EarlyPairs o J P G S χ => n t.1.2.2.1.2) ν) i =
    (-1) ^ k * ∑ᶠ t : EarlyPairs o J P G S χ, o.diskSign J t.1.2.1.1.1 t.1.2.1.1.2 *
        (cutSign o J t.1.2.2.1.1 G t.1.2.2.1.2 * n t.1.2.2.1.2) +
      -1 * ∑ᶠ t : LatePairs o J P G S χ, cutSign o J t.1.2.1.1.1 G t.1.2.1.1.2 *
        n t.1.2.1.1.2 * o.diskSign J t.1.2.2.1.1 t.1.2.2.1.2 + ∑ᶠ i, σ i * ν i := by
  have := Fintype.ofFinite (LatePairs o J P G S χ)
  have := Fintype.ofFinite (EarlyPairs o J P G S χ)
  have := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_sum_type, pairSign, Sum.elim_inl, Sum.elim_inr,
    Finset.mul_sum, ← add_assoc]
  refine congrArg (· + _) ((add_comm _ _).trans (congrArg₂ _ ?_ ?_)) <;>
    exact Finset.sum_congr rfl fun t _ => by ring

variable [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {F : FramedTori (d := d) Tα Tβ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hα : IsClosed Tα) (hβ : IsClosed Tβ)
  (hT : IsStraightPair (d := d) Tα Tβ) (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
include hp hp' hα hβ hT hJ hF

/-- The conditions `G` and a function `f` that have a sign together are means with this sign. -/
theorem HasCutSign.exists_append [T2Space X] {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : w ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)
    {f : C(closedBall (0 : ℂ) 1, X) → ℝ} {ε : ℤ}
    (h : HasCutSign o J χ (fun u => Fin.append (G u) fun _ : Fin 1 => f u) w ε) :
    ∃ (h : MeanCondition d X k) (g : MeanCondition d X 1),
      h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
      g.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) (fun u _ => f u) w ∧
      HasFieldSign o J χ w (fun v => Fin.append (h.slope (stripForm w) v) (g.slope (stripForm w) v))
        ε := by
  obtain ⟨h, hh, hs⟩ := h
  let L : (Fin (k + 1) → ℝ) →L[ℝ] Fin k → ℝ :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd 1 i)
  let L' : (Fin (k + 1) → ℝ) →L[ℝ] Fin 1 → ℝ :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd k i)
  have hL : ∀ y, Fin.append (L y) (L' y) = y := fun y => by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [L, L']
  refine ⟨h.map L, h.map L', ?_, ?_, ?_⟩
  · convert hh.map L using 2 with u
    simp [L]
  · convert hh.map L' using 2 with u
    simp [L']
  · obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ⟩ := hT.exists_sectionChart hJ p x.2 z.2 hw.2.1 hw.2.2.2
    refine HasFieldSign.congr hT hJ (hT.isOrbitSetting hJ hα hβ hF hp hp' x.2 z.2 χ) hc hw hξ hs
      fun v _ => ?_
    rw [h.slope_map hc hξ hh.1, h.slope_map hc hξ hh.1, hL]

variable {E : Type*} [MetricSpace E] {e : X → E}

/-- **The end at a boundary disc**: the sign is minus that of the conditions and the function `f`
together. -/
theorem IsCutOut.exists_isSignedEnd_boundary [T2Space X] (he : Topology.IsEmbedding e)
    (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥) (hG : IsCutOut J χ G S)
    {w : C(closedBall (0 : ℂ) 1, X)} (hw : w ∈ S)
    (hreg : IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1)) {f : C(closedBall (0 : ℂ) 1, X) → ℝ}
    {δ : ℝ} (hδ : f w = δ) {h : MeanCondition d X (k + 1)}
    (hh : h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)
      (fun u => Fin.append (G u) fun _ : Fin 1 => f u) w)
    (hr : h.IsRegularAt p Tα Tβ J (x : X) z w) :
    ∃ L, IsSignedEnd (positiveCoordinates o J χ G {u ∈ S | δ < f u})
      (nearDiscs e {u ∈ S | δ < f u} w) L
        (-cutSign o J χ (fun u => Fin.append (G u) fun _ : Fin 1 => f u) w) := by
  have hwM := hG.subset hw
  obtain ⟨ε, hε, hc⟩ := exists_hasCutSign (o := o) hp hp' hα hβ hT hJ hF h𝒥 hwM hreg hh hr
  obtain ⟨h, g, hh, hg, hs⟩ := hc.exists_append hp hp' hα hβ hT hJ hF hwM
  rw [hc.cutSign_eq hp hp' hα hβ hT hJ hF hwM hreg]
  exact ⟨_, hG.isSignedEnd_boundary hp hp' hα hβ hT hJ hF h𝒥 he hw hreg hh hδ hg hε hs⟩

/-- **The sum formula.**  Let `b` be the signed number of the discs of `S` where `f` is larger than
`δ`, which the `k` conditions `G` isolate, and `d` that of the rigid discs.  Then
`(-1) ^ k d b - b d` is the signed number of the discs where `f` is equal to `δ`. -/
theorem sum_signedCount_mul_cutCount_sub [T2Space X] [SecondCountableTopology X]
    [Fintype ↥(Tα ∩ Tβ)] (he : Topology.IsEmbedding e) (h𝒥 : ∀ K, IsTamedPath Tα Tβ K → K ∈ 𝒥)
    (hP : ∀ x y φ, P x y φ → x ≠ y) (hne : ∀ w ∈ S, ∃ z z', w z ≠ w z')
    {f : C(closedBall (0 : ℂ) 1, X) → ℝ} {δ : ℝ}
    (hO : ∀ x y, Finite (SignedOrbits o J P x y))
    (hS : ∀ x y, Finite (SignedDiscs o J G {u ∈ S | δ < f u} x y))
    (hfin : ∀ χ, ({u ∈ S | f u = δ} ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ).Finite)
    (hG : ∀ χ, IsCutOut J χ G (S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ))
    (hf : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
      ContinuousWithinAt f (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) w)
    (hreg : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ, δ ≤ f w →
      IsRegularOfIndex p Tα Tβ J (x : X) z w (k + 1) ∧ ∃ h : MeanCondition d X k,
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ) G w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    (hbd : ∀ χ, ∀ w ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ, f w = δ →
      ∃ h : MeanCondition d X (k + 1),
        h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ)
          (fun u => Fin.append (G u) fun _ : Fin 1 => f u) w ∧
          h.IsRegularAt p Tα Tβ J (x : X) z w)
    (hlate : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (ψ : WhitneyClass Tα Tβ (y : X) z) u v, IsLatePair k J p P {u ∈ S | δ < f u} φ ψ u v →
        ∃ h : MeanCondition d X k,
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) y φ) G u ∧
            h.IsRegularAt p Tα Tβ J (x : X) y u ∧
            h.IsGermBefore e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z (juxtapose φ ψ)) G
              {u ∈ S | δ < f u} u v)
    (hearly : ∀ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y)
      (ψ : WhitneyClass Tα Tβ (y : X) z) u v, IsEarlyPair k J p P {u ∈ S | δ < f u} φ ψ u v →
        ∃ h : MeanCondition d X k,
          h.IsGermAt (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (y : X) z ψ) G v ∧
            h.IsRegularAt p Tα Tβ J (y : X) z v ∧
            h.IsGermAfter e (moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z (juxtapose φ ψ)) G
              {u ∈ S | δ < f u} u v)
    (hseq : ∀ χ, ∀ w : ℕ → ↥({u ∈ S | δ < f u} ∩
      moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ),
      ∃ j : ℕ → ℕ, StrictMono j ∧
        ((∃ w' ∈ S ∩ moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
          Tendsto (fun n => (w (j n)).1) atTop (𝓝 w')) ∨
        ∃ (y : ↥(Tα ∩ Tβ)) (φ : WhitneyClass Tα Tβ (x : X) y) (ψ : _) (u : _) (v : _),
          juxtapose φ ψ = χ ∧
          ((IsLatePair k J p P {u ∈ S | δ < f u} φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε 0 r (stripCurve e (w (j n)).1)) ∨
            IsEarlyPair k J p P {u ∈ S | δ < f u} φ ψ u v ∧ ∀ ε > 0, ∀ᶠ n in atTop, ∃ r,
              IsSplicedAt (stripCurve e u) (stripCurve e v) ε r 0 (stripCurve e (w (j n)).1)))) :
    (-1) ^ k * ∑ y, o.signedCount J x y (P x y) * cutCount o J G {u ∈ S | δ < f u} y z -
      ∑ y, cutCount o J G {u ∈ S | δ < f u} x y * o.signedCount J y z (P y z) =
        cutCount o J (fun u => Fin.append (G u) fun _ : Fin 1 => f u) {u ∈ S | f u = δ} x z := by
  have key := sum_signedCount_mul_add_sum_mul_signedCount hO hS 1 ((-1) ^ k) (-1)
    (T := fun χ => ∑ᶠ w ∈ {u ∈ S | f u = δ} ∩
      moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ,
        cutSign o J χ (fun u => Fin.append (G u) fun _ : Fin 1 => f u) w) fun χ => ?_
  · simp only [← cutCount_eq_weightedCount, neg_one_mul, ← sub_eq_add_neg] at key
    exact key
  set M := moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ (x : X) z χ
  have hA : {u ∈ S | δ < f u} ∩ M = {u ∈ S ∩ M | δ < f u} := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, and_right_comm]
  have hcut : IsCutOut J χ G ({u ∈ S | δ < f u} ∩ M) :=
    hA ▸ (hG χ).setOf_lt fun u hu _ => hf χ u hu
  have hreg' : ∀ w ∈ {u ∈ S | δ < f u} ∩ M, _ := fun w hw => hreg χ w ⟨hw.1.1, hw.2⟩ hw.1.2.le
  -- the discs of the boundary
  have := (hfin χ).to_subtype
  have hbL : ∀ i : ↥({u ∈ S | f u = δ} ∩ M), ∃ L, IsSignedEnd
      (positiveCoordinates o J χ G ({u ∈ S | δ < f u} ∩ M)) (nearDiscs e _ i.1) L
        (-cutSign o J χ (fun u => Fin.append (G u) fun _ : Fin 1 => f u) i.1) := fun i => by
    have hi : i.1 ∈ S ∩ M := ⟨i.2.1.1, i.2.2⟩
    obtain ⟨h, hh, hr⟩ := hbd χ i.1 hi i.2.1.2
    rw [hA]
    exact (hG χ).exists_isSignedEnd_boundary hp hp' hα hβ hT hJ hF he h𝒥 hi
      (hreg χ i.1 hi i.2.1.2.ge).1 i.2.1.2 hh hr
  choose L hL using hbL
  obtain ⟨hC, hM⟩ := hcut.isOrientingFamily_positiveCoordinates (o := o) hp hp' hα hβ hT hJ hF h𝒥
    hreg'
  obtain ⟨l, hl, hd, -⟩ := exists_isEndSystem_of_pairs hp hp' hα hβ hT hJ hF he h𝒥 hP
    (fun w hw => hne w hw.1) hO hS hcut hreg'
    (fun y φ ψ u v hχ h => by
      subst hχ
      exact hlate y φ ψ u v h)
    (fun y φ ψ u v hχ h => by
      subst hχ
      exact hearly y φ ψ u v h) (fun i => i.2.2.2.1) Subtype.val_injective hL (fun w => by
      obtain ⟨j, hj, ⟨w', hw', h⟩ | h⟩ := hseq χ w
      · have h1 : Tendsto (fun n => f (w (j n)).1) atTop (𝓝 (f w')) :=
          (hf χ w' hw').tendsto.comp
            (tendsto_nhdsWithin_iff.2 ⟨h, .of_forall fun n => (w (j n)).2.2⟩)
        rcases (ge_of_tendsto' h1 fun n => (w (j n)).2.1.2.le).lt_or_eq with h2 | h2
        · exact ⟨j, hj, .inl ⟨⟨w', ⟨hw'.1, h2⟩, hw'.2⟩, tendsto_subtype_rng.2 h⟩⟩
        · exact ⟨j, hj, .inr (.inl ⟨⟨w', ⟨hw'.1, h2.symm⟩, hw'.2⟩, h⟩)⟩
      · exact ⟨j, hj, .inr (.inr h)⟩)
  have hsum := hl.sum_sign_eq_zero hM hC (pairSign_eq_one_or fun i => (hL i).sign) fun i =>
    (eventually_gt_atTop 0).mono (hd i)
  have h1 := finsum_pairSign_mul (χ := χ) hO hS (fun i : ↥({u ∈ S | f u = δ} ∩ M) =>
    -cutSign o J χ (fun u => Fin.append (G u) fun _ : Fin 1 => f u) i.1) 1 1
  rw [finsum_congr fun i => ?_, hsum] at h1
  · simp only [Pi.one_apply, mul_one] at h1
    rw [finsum_neg_distrib, finsum_set_coe_eq_finsum_mem ({u ∈ S | f u = δ} ∩ M)] at h1
    simp only [Pi.one_apply, mul_one]
    exact (add_neg_eq_zero.1 h1.symm)
  · rcases i with i | i | i <;> exact mul_one _

end SeidelSmith
