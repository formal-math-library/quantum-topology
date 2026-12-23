/-
The chains of a level and their common data.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.Proofs.FloerInputs
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelData
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.SeamInjective

/-!
# The setting of a level

For every number of turns and every width one shift of the slots and one shift of a step carry a
bridge from the twisted curve with `a` turns to the one without and a seam of each residue back.
These chains and any further diagrams have common data, in which every step of a seam has a small
wave that makes its map downwards injective: the setting in which the maps of a level are compared.

Ozsváth and Szabó, *Knot Floer homology and integer surgeries*, Section 4; *Knot Floer homology
and rational surgeries*, Section 4.

## Main definitions

* `KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains`: the shift, the bridge and the seams.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains.circles`: the circles of a level.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.LevelChains.IsData`: common data of the diagrams.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_levelSetting`: they exist.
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

/-- *The chains of a level*: the shift `c` of the slots, the shift `ξ` of a step, a bridge of
residue `r` from the twisted curve with `a` turns and, for each residue, a seam that ends at its
class, both constant beyond their last position. -/
structure LevelChains (m a : ℕ) (r : ℤ) where
  /-- The shift of the slots. -/
  c : ℝ
  /-- The shift of a step. -/
  ξ : ℝ
  /-- The waves of the bridge. -/
  bridgeWave : ℕ → ℝ × ℝ
  /-- Its curves. -/
  bridgeCurve : ℕ → Circle → G.S
  /-- Its bases. -/
  bridgeBase : ℕ → ℝ
  /-- Its profiles. -/
  bridgeLevel : ℕ → ℤ → ℝ → ℝ
  /-- The waves of the seams. -/
  seamWave : Fin q → ℕ → ℝ × ℝ
  /-- Their curves. -/
  seamCurve : Fin q → ℕ → Circle → G.S
  /-- Their bases. -/
  seamBase : Fin q → ℕ → ℝ
  /-- Their profiles. -/
  seamLevel : Fin q → ℕ → ℤ → ℝ → ℝ
  le_half : -c ≤ G.ε / 2
  bridge : G.IsBridgeChain m a c ξ r bridgeWave bridgeCurve bridgeBase bridgeLevel
  bridge_const : ∀ i, a * q + 1 ≤ i →
    bridgeWave i = bridgeWave (a * q + 1) ∧ bridgeCurve i = bridgeCurve (a * q + 1)
  seam : ∀ k : Fin q, G.IsSeamChain m a c ξ ((k : ℕ) - ((a * q : ℕ) : ℤ)) (seamWave k) (seamCurve k)
    (seamBase k) (seamLevel k)
  seam_const : ∀ k p, a * q + 1 ≤ p →
    seamWave k p = seamWave k (a * q + 1) ∧ seamCurve k p = seamCurve k (a * q + 1)

namespace LevelChains

variable {G} {m a : ℕ} {r : ℤ} (C : G.LevelChains m a r)

/-- The shift of the top of the bridge. -/
@[reducible] def topShift : ℝ :=
  C.c + 2 * ((a * q : ℕ) * C.ξ)

/-- The shift of the top of the seams. -/
@[reducible] def seamShift : ℝ :=
  C.c - (a * q : ℕ) * C.ξ - C.ξ

include C in
/-- The turns leave room. -/
theorem turns_lt : a < m := by
  nlinarith [C.bridge.room, G.q_pos]

/-- The bounds of the shifts. -/
theorem shift_bounds : C.topShift < 0 ∧ -C.topShift ≤ G.ε / 2 ∧ C.seamShift < 0 ∧
    -C.seamShift ≤ G.ε / 2 := by
  have h0 : (0 : ℝ) ≤ (a * q : ℕ) * C.ξ := mul_nonneg (Nat.cast_nonneg _) C.bridge.pos.le
  unfold topShift seamShift
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    linarith [C.bridge.shift_neg, C.bridge.pos, C.bridge.below, C.bridge.half, C.le_half]

/-- The system at the bottom. -/
theorem bottomSystem : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m 0 G.ε
    G.b C.c G.η G.φ G.γ (G.δ C.c m 0) :=
  G.system _ C.bridge.shift_neg C.le_half _ _ (Nat.zero_lt_of_lt C.turns_lt) C.bridge.slope

/-- The system at the top of the bridge. -/
theorem topSystem : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b
    C.topShift G.η G.φ G.γ (G.δ C.topShift m a) :=
  G.system _ C.shift_bounds.1 C.shift_bounds.2.1 _ _ C.turns_lt C.bridge.slope

/-- The system at the top of the seams. -/
theorem seamSystem : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε
    G.b C.seamShift G.η G.φ G.γ (G.δ C.seamShift m a) :=
  G.system _ C.shift_bounds.2.2.1 C.shift_bounds.2.2.2 _ _ C.turns_lt C.bridge.slope

/-- *The circles of a level*: the lower circles, the cores, the shifted family and the family at
each position of the bridge and of the seams. -/
def circles : Set G.S :=
  circleSet G.F.lower ∪ circleSet G.F.core ∪ circleSet (shiftedFamily G.F G.φ G.γ) ∪
    (⋃ i ∈ Iic (a * q + 1), circleSet (waveFamily G.F (C.bridgeWave i) (C.bridgeCurve i))) ∪
    ⋃ k, ⋃ p ∈ Iic (a * q + 1), circleSet (waveFamily G.F (C.seamWave k p) (C.seamCurve k p))

/-- The families of the three systems lie among the circles. -/
theorem circleSet_families_subset {e : Fin 3} (i : Fin 4) :
    circleSet (IsTwistedSystem.families G.F G.φ G.γ
      (G.δ (![C.topShift, C.c, C.seamShift] e) m (![a, 0, a] e)) i) ⊆ C.circles := by
  intro x hx
  fin_cases i
  · exact Or.inl (Or.inl (Or.inl (Or.inl hx)))
  · exact Or.inl (Or.inl (Or.inr hx))
  · have hfr : ∀ {v : ℝ × ℝ} {δ δ' : Circle → G.S}, v = (1 / 4, 0) → δ' = δ →
        x ∈ circleSet (fractionalFamily G.F δ) → x ∈ circleSet (waveFamily G.F v δ') := by
      rintro _ _ _ rfl rfl h
      rwa [waveFamily_translate]
    fin_cases e
    · exact Or.inl (Or.inr (mem_iUnion₂.2
        ⟨0, Nat.zero_le _, hfr C.bridge.wave_top C.bridge.curve_top hx⟩))
    · exact Or.inl (Or.inr (mem_iUnion₂.2
        ⟨a * q + 1, mem_Iic.2 le_rfl, hfr C.bridge.wave_bottom C.bridge.curve_bottom hx⟩))
    · let k : Fin q := ⟨0, G.q_pos⟩
      exact Or.inr (mem_iUnion.2 ⟨k, mem_iUnion₂.2
        ⟨a * q + 1, mem_Iic.2 le_rfl, hfr (C.seam k).wave_top (C.seam k).curve_top hx⟩⟩)
  · exact Or.inl (Or.inl (Or.inl (Or.inr hx)))

/-- The families of the steps lie among the circles. -/
theorem circleSet_step_subset (i : Fin 4) :
    (∀ j < a * q + 1, circleSet (stepFamilies G.F (C.bridgeWave j) (C.bridgeWave (j + 1))
        (C.bridgeCurve j) (C.bridgeCurve (j + 1)) i) ⊆ C.circles) ∧
      ∀ k, ∀ p ≤ a * q, circleSet (stepFamilies G.F (C.seamWave k (p + 1)) (C.seamWave k p)
        (C.seamCurve k (p + 1)) (C.seamCurve k p) i) ⊆ C.circles := by
  have hb : ∀ j ≤ a * q + 1,
      circleSet (waveFamily G.F (C.bridgeWave j) (C.bridgeCurve j)) ⊆ C.circles :=
    fun j hj x hx => Or.inl (Or.inr (mem_iUnion₂.2 ⟨j, hj, hx⟩))
  have hs : ∀ k, ∀ p ≤ a * q + 1,
      circleSet (waveFamily G.F (C.seamWave k p) (C.seamCurve k p)) ⊆ C.circles :=
    fun k p hp x hx => Or.inr (mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨p, hp, hx⟩⟩)
  have hl : circleSet G.F.lower ⊆ C.circles := fun x hx => Or.inl (Or.inl (Or.inl (Or.inl hx)))
  have hc : circleSet G.F.core ⊆ C.circles := fun x hx => Or.inl (Or.inl (Or.inl (Or.inr hx)))
  constructor
  · intro j hj
    fin_cases i
    exacts [hl, hb j hj.le, hb (j + 1) hj, hc]
  · intro k p hp
    fin_cases i
    exacts [hl, hs k (p + 1) (Nat.succ_le_succ hp), hs k p (hp.trans (Nat.le_succ _)), hc]

/-- *Common data of a level*: marked points `B`, open set `V` and metric `g` that serve the three
twisted systems at the far point, every step in both directions and the pairs of the knot and of
the surgery, and in which every seam step has an injective map downwards. -/
structure IsData (B : Set G.S) (V : Set (SymmetricProductSpace G.S (G.t + 1)))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p) :
    Prop where
  wPoint_mem : G.F.wPoint ∈ B
  zPoint_mem : G.F.zPoint ∈ B
  base_mem : G.p ∈ B
  top : ∃ Δ : MultiAnalyticData
      (C.topSystem.quadruple G.p (C.topSystem.base_notMem G.picture G.gap)),
    Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g
  bottom : ∃ Δ : MultiAnalyticData
      (C.bottomSystem.quadruple G.p (C.bottomSystem.base_notMem G.picture G.gap)),
    Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g
  seamTop : ∃ Δ : MultiAnalyticData
      (C.seamSystem.quadruple G.p (C.seamSystem.base_notMem G.picture G.gap)),
    Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g
  bridgeStep : ∀ i (hi : i < a * q + 1) (x : G.S) (hx : ∀ j, x ∉ circleSet (stepFamilies G.F
      (C.bridgeWave i) (C.bridgeWave (i + 1)) (C.bridgeCurve i) (C.bridgeCurve (i + 1)) j)),
    x ∈ B → ∃ Δ : MultiAnalyticData ((C.bridge.step i hi).quadruple x hx),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g
  bridgeStep_symm : ∀ i (hi : i < a * q + 1) (x : G.S) (hx : ∀ j, x ∉ circleSet (stepFamilies G.F
      (C.bridgeWave (i + 1)) (C.bridgeWave i) (C.bridgeCurve (i + 1)) (C.bridgeCurve i) j)),
    x ∈ B → ∃ Δ : MultiAnalyticData ((C.bridge.step i hi).symm.quadruple x hx),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g
  seamStep : ∀ k p (hp : p ≤ a * q) (x : G.S) (hx : ∀ j, x ∉ circleSet (stepFamilies G.F
      (C.seamWave k (p + 1)) (C.seamWave k p) (C.seamCurve k (p + 1)) (C.seamCurve k p) j)),
    x ∈ B → ∃ Δ : MultiAnalyticData (((C.seam k).step p hp).quadruple x hx),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g
  seamStep_symm : ∀ k p (hp : p ≤ a * q) (x : G.S) (hx : ∀ j, x ∉ circleSet (stepFamilies G.F
      (C.seamWave k p) (C.seamWave k (p + 1)) (C.seamCurve k p) (C.seamCurve k (p + 1)) j)),
    x ∈ B → ∃ Δ : MultiAnalyticData (((C.seam k).step p hp).symm.quadruple x hx),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g
  knot : ∃ A₁ : AnalyticData G.knotPair, A₁.marked = B ∧ A₁.nearDiagonal = V ∧ A₁.metric = g
  surgery : ∃ A : AnalyticData G.surgeryPair, A.marked = B ∧ A.nearDiagonal = V ∧ A.metric = g
  seam_lower : ∀ k, ∀ p ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
    (range ∘ waveFamily G.F (C.seamWave k p) (C.seamCurve k p)) B V g J
  seam_core : ∀ k, ∀ p ≤ a * q + 1, ∃ J, IsNearlySymmetric
    (range ∘ waveFamily G.F (C.seamWave k p) (C.seamCurve k p)) (range ∘ G.F.core) B V g J
  seam_injective : ∀ k, ∀ p ≤ a * q, ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (C.seamWave k p) (C.seamCurve k p)) B V g J,
    ∀ h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (C.seamWave k p) (C.seamCurve k p))
      (range ∘ waveFamily G.F (C.seamWave k (p + 1)) (C.seamCurve k (p + 1))) B V g J,
    ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (C.seamWave k (p + 1)) (C.seamCurve k (p + 1))) B V g J,
    ∃ θ : Gen (waveFamily G.F (C.seamWave k p) (C.seamCurve k p))
        (waveFamily G.F (C.seamWave k (p + 1)) (C.seamCurve k (p + 1))),
      IsInjectiveTriangle (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (C.seamWave k p) (C.seamCurve k p))
        (range ∘ waveFamily G.F (C.seamWave k (p + 1)) (C.seamCurve k (p + 1)))
        (fun _ : Fin 1 => G.F.wPoint) B V g h₀₁ h₁₂ h₀₂ θ

end LevelChains

/-- **The setting of a level exists**: below every width chains of the level exist, and with any
further diagrams off the far point and the points beside the meridian they have common data, in
which any finitely many points off all their circles are marked. -/
theorem exists_levelSetting (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {m a : ℕ} (hm : |n| < q * m) (ha : 0 < a) (hroom : a * q + q ≤ q * m) (r : ℤ) {w : ℝ}
    (hw : 0 < w) :
    ∃ C : G.LevelChains m a r, -C.c + ((a * q : ℕ) + 1) * C.ξ < w ∧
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
          ∃ J, ∀ e i e' i', IsNearlySymmetric (range ∘ cκ e i) (range ∘ cκ e' i') B V g J := by
  obtain ⟨w₁, hw₁, hinj⟩ := G.exists_seamInjective ho BDC.moveInputs
  obtain ⟨c, ξ, v, hc, hc', hcw, hξ, hξP, hξc, hcξ, hv, h⟩ :=
    G.exists_stepChain (a * q) (lt_min hw hw₁)
  obtain ⟨-, γ, hγ, hstep, hlast⟩ := h m hm hroom r
  have hseam : ∀ k : Fin q, _ := fun k => (h m hm hroom ((k : ℕ) - ((a * q : ℕ) : ℤ))).1
  choose γs hγs hsteps hlasts using hseam
  let C : G.LevelChains m a r :=
    { c := c
      ξ := ξ
      bridgeWave := _
      bridgeCurve := _
      bridgeBase := _
      bridgeLevel := _
      seamWave := _
      seamCurve := _
      seamBase := _
      seamLevel := _
      le_half := hc'
      bridge := G.isBridgeChain_of_stepChain hc hξ hξP hcξ hξc hm hroom ha hv hγ hstep
        (hlast a ha le_rfl)
      bridge_const := fun i hi => by
        simp [Nat.sub_eq_zero_of_le hi, Nat.one_le_iff_ne_zero.1 ((Nat.le_add_left 1 _).trans hi)]
      seam := fun k => G.isSeamChain_of_stepChain hc hξ hξP hcξ hm hroom le_rfl hv (hγs k)
        (hsteps k) (hlasts k a ha le_rfl)
      seam_const := fun k p hp => by
        simp [Nat.not_le.2 hp] }
  refine ⟨C, hcw.trans_le (min_le_left _ _), fun {κ} _ {nκ} cκ hcκ hcover hpκ {W} hWf hWC hWκ => ?_⟩
  have hξw : ((a * q : ℕ) + 1) * ξ < w₁ := by linarith [min_le_right w w₁]
  -- the waves of the injective maps
  let S₄ := Σ _ : Fin q, Fin (a * q + 1)
  have hWs : ∀ k, ∀ p ≤ a * q, ∀ i, ∀ x ∈ W, x ∉ circleSet (stepFamilies G.F (C.seamWave k (p + 1))
      (C.seamWave k p) (C.seamCurve k (p + 1)) (C.seamCurve k p) i) :=
    fun k p hp i x hx h => hWC x hx ((C.circleSet_step_subset i).2 k p hp h)
  choose Ω hΩ hwΩ hzΩ hpΩ hWΩ hcovΩ θc hθc hθe θ hθ hI using fun e : S₄ =>
    hinj (C.seam e.1) hc hc' hξ hξw hm e.2 (Nat.lt_succ_iff.1 e.2.2) hWf
      (disjoint_left.2 (hWs e.1 e.2 (Nat.lt_succ_iff.1 e.2.2) 2))
  let n' : κ ⊕ S₄ → ℕ := Sum.elim nκ fun _ => 4
  let cc : ∀ e : κ ⊕ S₄, Fin (n' e) → Fin (G.t + 1) → Circle → G.S := fun e =>
    match e with
    | .inl e => cκ e
    | .inr e => ![G.F.lower, waveFamily G.F (C.seamWave e.1 e.2) (C.seamCurve e.1 e.2),
        waveFamily G.F (C.seamWave e.1 (e.2 + 1)) (C.seamCurve e.1 (e.2 + 1)), Ω e]
  have hpts : ∀ (x : G.S) (e : S₄), x ∉ circleSet (Ω e) →
      (∀ i, x ∉ circleSet (stepFamilies G.F (C.seamWave e.1 (e.2 + 1)) (C.seamWave e.1 e.2)
        (C.seamCurve e.1 (e.2 + 1)) (C.seamCurve e.1 e.2) i)) →
      ∀ i, x ∉ circleSet (cc (.inr e) i) := fun x e hΩx hx i => by
    change Fin 4 at i
    fin_cases i
    exacts [hx 0, hx 2, hx 1, hΩx]
  let hD : ∀ k : Fin 3, IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m
      (![a, 0, a] k) G.ε G.b (![C.topShift, C.c, C.seamShift] k) G.η G.φ G.γ
      (G.δ (![C.topShift, C.c, C.seamShift] k) m (![a, 0, a] k)) := fun k => by
    fin_cases k
    exacts [C.topSystem, C.bottomSystem, C.seamSystem]
  obtain ⟨B, V, g, hWB, hwB, hzB, hpB, hΔ, hbr, hbr', hknot, hsurg, hlo, hco, hss, hss', hmeet, hcl,
      J, hJ⟩ := G.exists_levelData hD (β := Fin (a * q + 1)) (fun i => C.bridge.step i i.2)
    (fun i => C.bridge.radius_ne i.2.le) (fun i => C.bridge.radius_ne i.2) C.seam cc
    (fun e => match e with
      | .inl e => hcκ e
      | .inr e => fun (i : Fin 4) => by
        have D := (C.seam e.1).step e.2 (Nat.lt_succ_iff.1 e.2.2)
        fin_cases i
        exacts [D.isCurveFamily 0, D.isCurveFamily 2, D.isCurveFamily 1, hΩ e])
    (fun e => match e with
      | .inl e => hcover e
      | .inr e => hcovΩ e)
    (fun e => match e with
      | .inl e => hpκ e
      | .inr e => fun i =>
        have hp := Nat.lt_succ_iff.1 e.2.2
        ⟨hpts _ e (hwΩ e) (fun j => ((C.seam e.1).points_notMem hp j).1) i,
          hpts _ e (hzΩ e) (fun j => ((C.seam e.1).points_notMem hp j).2) i,
          hpts _ e (hpΩ e) ((C.seam e.1).base_notMem hp) i⟩)
    hWf
    (fun x hx k i h => hWC x hx (C.circleSet_families_subset (e := k) i h))
    (fun x hx k i h => hWC x hx ((C.circleSet_step_subset i).1 k k.2 h))
    (fun x hx k p hp i => hWs k p hp i x hx)
    (fun x hx e => match e with
      | .inl e => hWκ x hx e
      | .inr e => hpts x e (disjoint_left.1 (hWΩ e) hx)
          fun j => hWs e.1 e.2 (Nat.lt_succ_iff.1 e.2.2) j x hx)
  refine ⟨B, V, g, ?_, hWB, fun e => hmeet (.inl e), fun e => hcl (.inl e), J,
    fun e i e' i' => hJ (.inl e) i (.inl e') i'⟩
  exact
    { wPoint_mem := hwB
      zPoint_mem := hzB
      base_mem := hpB
      top := hΔ 0 G.p _ hpB
      bottom := hΔ 1 G.p _ hpB
      seamTop := hΔ 2 G.p _ hpB
      bridgeStep := fun i hi => hbr ⟨i, hi⟩
      bridgeStep_symm := fun i hi => hbr' ⟨i, hi⟩
      seamStep := hss
      seamStep_symm := hss'
      knot := hknot
      surgery := hsurg
      seam_lower := hlo
      seam_core := hco
      seam_injective := fun k p hp h₀₁ h₁₂ h₀₂ => by
        let e : S₄ := ⟨k, p, Nat.lt_succ_iff.2 hp⟩
        exact ⟨θ e, hI e B V g ⟨J, fun i j => hJ (.inr e) i (.inr e) j⟩ hwB (hmeet (.inr e))
          (hcl (.inr e))⟩ }

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.SurgeryGeometry

end
