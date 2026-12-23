/-
The common data of a level with the waves of the injective moves of its bridge.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeChoices
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeInjective
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelSetting

/-!
# The setting of a bridge

Both moves of a step of the bridge are injective in data that serve the small wave of the move
next to the two waves of the step.  Adding these waves to the further diagrams of a level, and
keeping them off the points to be marked, gives data of the level in which every step of the
bridge has injective maps in both directions, the forward one from any corner in the zone of the
step.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_bridgeSetting`: data with injective moves.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

open FurtherProofs.RationalSurgery

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- What holds for four things holds along the list of them. -/
private theorem forall_list {α : Type*} (p : α → Prop) {a b c d : α} (ha : p a) (hb : p b)
    (hc : p c) (hd : p d) : ∀ k, p (![a, b, c, d] k)
  | 0 => ha
  | 1 => hb
  | 2 => hc
  | 3 => hd

/-- **The setting of a bridge exists**: below every width chains of a level exist, and with any
further diagrams and any finitely many points off all their circles there are common data in
which these points are marked and both moves of every step of the bridge are injective. -/
theorem exists_bridgeSetting (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {m a : ℕ} (hm : |n| < q * m) (ha : 0 < a) (hroom : a * q + q ≤ q * m) {w : ℝ} (hw : 0 < w) :
    ∃ C : G.LevelChains m a 0, -C.c + ((a * q : ℕ) + 1) * C.ξ < w ∧
      ∀ {κ : Type} [Finite κ] {nκ : κ → ℕ} (cκ : ∀ e, Fin (nκ e) → Fin (G.t + 1) → Circle → G.S),
        (∀ e i, CurveFamily.IsCurveFamily (cκ e i)) →
        (∀ e (x : G.S), ∃ U ∈ 𝓝 x, ∃ P : Bool × Bool → Set G.S,
          (∀ σ, IsPreconnected (P σ) ∧ P σ ⊆ (⋃ i, ⋃ j, range (cκ e i j))ᶜ) ∧
            U \ (⋃ i, ⋃ j, range (cκ e i j)) ⊆ ⋃ σ, P σ) →
        (∀ e i, G.F.wPoint ∉ circleSet (cκ e i) ∧ G.F.zPoint ∉ circleSet (cκ e i) ∧
          G.p ∉ circleSet (cκ e i)) →
        ∀ {W : Set G.S}, W.Finite → (∀ x ∈ W, x ∉ C.circles) →
        (∀ x ∈ W, ∀ e i, x ∉ circleSet (cκ e i)) →
        ∃ (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
          (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
            fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p),
          C.IsData B V g ∧ W ⊆ B ∧
          (∀ e, ∀ x ∉ ⋃ i, ⋃ j, range (cκ e i j),
            ∃ z ∈ B, z ∈ connectedComponentIn (⋃ i, ⋃ j, range (cκ e i j))ᶜ x) ∧
          (∀ e i, Disjoint (closure V) (torus (range ∘ cκ e i))) ∧
          (∃ J, ∀ e i e' i', IsNearlySymmetric (range ∘ cκ e i) (range ∘ cκ e' i') B V g J) ∧
          (∀ i ≤ a * q, ∀ θ : Gen (waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i))
              (waveFamily G.F (C.bridgeWave (i + 1)) (C.bridgeCurve (i + 1))),
            (∃ x ∈ bridgeZone i, C.bridgeLevel i 0 x = C.bridgeLevel (i + 1) 0 x ∧
              θ.1 = moveTuple G.F (C.bridgeWave i) (C.bridgeWave (i + 1))
                (G.F.band G.F.μ (C.bridgeLevel (i + 1) 0 x, x))) →
            ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
              (range ∘ waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i)) B V g J,
            ∀ h₁₂ : ∃ J, IsNearlySymmetric
              (range ∘ waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i))
              (range ∘ waveFamily G.F (C.bridgeWave (i + 1)) (C.bridgeCurve (i + 1))) B V g J,
            ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
              (range ∘ waveFamily G.F (C.bridgeWave (i + 1)) (C.bridgeCurve (i + 1))) B V g J,
            IsInjectiveTriangle (range ∘ G.F.lower)
              (range ∘ waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i))
              (range ∘ waveFamily G.F (C.bridgeWave (i + 1)) (C.bridgeCurve (i + 1)))
              (fun _ : Fin 1 => G.p) B V g h₀₁ h₁₂ h₀₂ θ) ∧
          ∀ i ≤ a * q, ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
              (range ∘ waveFamily G.F (C.bridgeWave (i + 1)) (C.bridgeCurve (i + 1))) B V g J,
            ∀ h₂₁ : ∃ J, IsNearlySymmetric
              (range ∘ waveFamily G.F (C.bridgeWave (i + 1)) (C.bridgeCurve (i + 1)))
              (range ∘ waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i)) B V g J,
            ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
              (range ∘ waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i)) B V g J,
            ∃ μ', IsInjectiveTriangle (range ∘ G.F.lower)
              (range ∘ waveFamily G.F (C.bridgeWave (i + 1)) (C.bridgeCurve (i + 1)))
              (range ∘ waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i))
              (fun _ : Fin 1 => G.p) B V g h₀₂ h₂₁ h₀₁ μ' := by
  obtain ⟨w₁, hw₁, hinj⟩ := G.exists_bridgeInjective ho BDC.moveInputs
  obtain ⟨C, hwidth, hdata⟩ := G.exists_levelSetting ho hm ha hroom 0 (lt_min hw hw₁)
  refine ⟨C, hwidth.trans_le (min_le_left _ _),
    fun {κ} _ {nκ} cκ hcκ hcover hpκ {W} hWf hWC hWκ => ?_⟩
  have hξw : ((a * q : ℕ) + 1) * C.ξ < w₁ := by
    linarith [hwidth, min_le_right w w₁, C.bridge.shift_neg]
  have hWs : ∀ i < a * q + 1, ∀ k, ∀ x ∈ W, x ∉ circleSet (stepFamilies G.F (C.bridgeWave i)
      (C.bridgeWave (i + 1)) (C.bridgeCurve i) (C.bridgeCurve (i + 1)) k) :=
    fun i hi k x hx h => hWC x hx ((C.circleSet_step_subset k).1 i hi h)
  have hWw : ∀ i ≤ a * q + 1,
      Disjoint W (circleSet (waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i))) :=
    fun i hi => disjoint_left.2 fun x hx h =>
      hWC x hx (Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, hi, h⟩)))
  have hI := fun i : Fin (a * q + 1) => hinj C.bridge hξw hWf hWw i (Nat.lt_succ_iff.1 i.2)
  choose Ω hΩ hwΩ hzΩ hpΩ hWΩ hcovΩ hIΩ using fun i => (hI i).1
  choose Ω' hΩ' hwΩ' hzΩ' hpΩ' hWΩ' hcovΩ' θ' hIΩ' using fun i => (hI i).2
  -- both moves of each step beside the further diagrams
  let n' : κ ⊕ (Fin (a * q + 1) × Bool) → ℕ := Sum.elim nκ fun _ => 4
  let P : Fin (a * q + 1) → ℕ → Fin (G.t + 1) → Circle → G.S := fun i k =>
    waveFamily G.F (C.bridgeWave ((i : ℕ) + k)) (C.bridgeCurve ((i : ℕ) + k))
  let cc : ∀ e, Fin (n' e) → Fin (G.t + 1) → Circle → G.S := fun e =>
    match e with
    | .inl e => cκ e
    | .inr (i, true) => ![G.F.lower, P i 0, P i 1, Ω i]
    | .inr (i, false) => ![G.F.lower, P i 1, P i 0, Ω' i]
  have hpts : ∀ (x : G.S) (i : Fin (a * q + 1)), x ∉ circleSet (Ω i) → x ∉ circleSet (Ω' i) →
      (∀ k, x ∉ circleSet (stepFamilies G.F (C.bridgeWave i) (C.bridgeWave (i + 1))
        (C.bridgeCurve i) (C.bridgeCurve (i + 1)) k)) →
      ∀ (b : Bool) k, x ∉ circleSet (cc (.inr (i, b)) k) := fun x i h h' hs b => by
    have h₀ : x ∉ circleSet G.F.lower := hs 0
    have h₁ : x ∉ circleSet (P i 0) := hs 1
    have h₂ : x ∉ circleSet (P i 1) := hs 2
    cases b
    exacts [forall_list (x ∉ circleSet ·) h₀ h₂ h₁ h', forall_list (x ∉ circleSet ·) h₀ h₁ h₂ h]
  obtain ⟨B, V, g, hD, hWB, hmeet, hcl, J, hJ⟩ := hdata cc
    (fun e => match e with
      | .inl e => hcκ e
      | .inr (i, b) => by
        have D := C.bridge.step i i.2
        have h₀ : CurveFamily.IsCurveFamily G.F.lower := D.isCurveFamily 0
        have h₁ : CurveFamily.IsCurveFamily (P i 0) := D.isCurveFamily 1
        have h₂ : CurveFamily.IsCurveFamily (P i 1) := D.isCurveFamily 2
        cases b
        exacts [forall_list CurveFamily.IsCurveFamily h₀ h₂ h₁ (hΩ' i),
          forall_list CurveFamily.IsCurveFamily h₀ h₁ h₂ (hΩ i)])
    (fun e => match e with
      | .inl e => hcover e
      | .inr (i, true) => hcovΩ i
      | .inr (i, false) => hcovΩ' i)
    (fun e => match e with
      | .inl e => hpκ e
      | .inr (i, b) => fun k =>
        have D := C.bridge.step i i.2
        have r₁ := C.bridge.radius_ne i.2.le
        have r₂ := C.bridge.radius_ne i.2
        ⟨hpts _ i (hwΩ i) (hwΩ' i) (D.wPoint_notMem r₁ r₂) b k,
          hpts _ i (hzΩ i) (hzΩ' i) (D.zPoint_notMem r₁ r₂) b k,
          hpts _ i (hpΩ i) (hpΩ' i) (D.far_notMem G.picture G.gap G.picture.base_mem) b k⟩)
    hWf hWC
    (fun x hx e => match e with
      | .inl e => hWκ x hx e
      | .inr (i, b) => hpts x i (disjoint_left.1 (hWΩ i) hx) (disjoint_left.1 (hWΩ' i) hx)
          (fun k => hWs i i.2 k x hx) b)
  refine ⟨B, V, g, hD, hWB, fun e => hmeet (.inl e), fun e => hcl (.inl e),
    ⟨J, fun e i e' i' => hJ (.inl e) i (.inl e') i'⟩, fun i hi θ hθ _ _ _ => ?_,
    fun i hi _ _ _ => ?_⟩
  · let e : Fin (a * q + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact hIΩ e θ hθ B V g ⟨J, fun k l => hJ (.inr (e, true)) k (.inr (e, true)) l⟩ hD.base_mem
      (hmeet (.inr (e, true))) (hcl (.inr (e, true)))
  · let e : Fin (a * q + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    exact ⟨θ' e, hIΩ' e B V g ⟨J, fun k l => hJ (.inr (e, false)) k (.inr (e, false)) l⟩
      hD.base_mem (hmeet (.inr (e, false))) (hcl (.inr (e, false)))⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
