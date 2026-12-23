/-
The bridge between the two twisted systems of a level.
-/
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.BridgeAssembly
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.BridgeChoices
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SeamEnds

/-!
# The bridge of the systems of a level

Every bridge may be read with the positions past the bottom repeating it, and then it has finitely
many generators at every position.  Its corners at height zero are the second corners of the two
twisted systems at its ends, so moves along it give the square of a level from the second map of
the system with `a` turns to that of the system without.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain.clamp`: repeating the bottom.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain.exists_levelBridge`: the square.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain.exists_generic_levelBridge`: at
  generic paths and families on common data.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.FlavourLevels (IsHatBijective)
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} {G : SurgeryGeometry T q n} {m a : ℕ} [NeZero m] {c ξ : ℝ} {r : ℤ}
  {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S} {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ}
  (hC : G.IsBridgeChain m a c ξ r v γ b L)
  (hconst : ∀ i, a * q + 1 ≤ i → v i = v (a * q + 1) ∧ γ i = γ (a * q + 1))

include hC

omit [NeZero m] in
/-- **Repeating the bottom**: the bridge with every position after the last one at the last. -/
theorem clamp :
    G.IsBridgeChain m a c ξ r (fun i => v (min i (a * q + 1))) (fun i => γ (min i (a * q + 1)))
      b L where
  shift_neg := hC.shift_neg
  pos := hC.pos
  small := hC.small
  half := hC.half
  below := hC.below
  slope := hC.slope
  room := hC.room
  turns_pos := hC.turns_pos
  curve_top := by simpa using hC.curve_top
  wave_top := by simpa using hC.wave_top
  base_top := hC.base_top
  level_top := hC.level_top
  curve_bottom := by simpa using hC.curve_bottom
  wave_bottom := by simpa using hC.wave_bottom
  base_step := hC.base_step
  level_step := hC.level_step
  step i hi := by
    simp only [min_eq_left hi.le, min_eq_left (Nat.succ_le_of_lt hi)]
    exact hC.step i hi

include hconst

omit [NeZero m] in
/-- Every position crosses the lower circles and the cores in finitely many generators. -/
theorem finite_positions (i : ℕ) :
    Finite (Gen G.F.lower (waveFamily G.F (v i) (γ i))) ∧
      Finite (Gen (waveFamily G.F (v i) (γ i)) G.F.core) := by
  have hle : ∀ j ≤ a * q + 1, Finite (Gen G.F.lower (waveFamily G.F (v j) (γ j))) ∧
      Finite (Gen (waveFamily G.F (v j) (γ j)) G.F.core) := fun j hj => by
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · have D := hC.step 0 (Nat.succ_pos _)
      exact ⟨(finite_generators (D.isCurveFamily 0) (D.isCurveFamily 1)
          (D.crosses 0 1 (by decide))).to_subtype,
        (finite_generators (D.isCurveFamily 1) (D.isCurveFamily 3)
          (D.crosses 1 3 (by decide))).to_subtype⟩
    · obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0.ne'
      have D := hC.step p (by omega)
      exact ⟨(finite_generators (D.isCurveFamily 0) (D.isCurveFamily 2)
          (D.crosses 0 2 (by decide))).to_subtype,
        (finite_generators (D.isCurveFamily 2) (D.isCurveFamily 3)
          (D.crosses 2 3 (by decide))).to_subtype⟩
  rcases le_or_gt i (a * q + 1) with hi | hi
  · exact hle i hi
  · rw [(hconst i hi.le).1, (hconst i hi.le).2]
    exact hle _ le_rfl

/-- **The square of the bridge of a level**, from moves at the corners at height zero. -/
theorem exists_levelBridge (hz : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b
      (c + 2 * ((a * q : ℕ) * ξ)) G.η G.φ G.γ (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a))
    (D₀ : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m 0 G.ε G.b c G.η
      G.φ G.γ (G.δ c m 0))
    {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
    {Hδ H₀ : ℝ → ℝ} (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
    (hHδ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε
      (G.b + (c + 2 * ((a * q : ℕ) * ξ)))
      (twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))))
      (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a) (M G.F.μ) R Hδ)
    (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m 0 G.ε (G.b + c)) (G.δ c m 0) (M G.F.μ) R H₀)
    {N : ℕ} (hN : 0 < N)
    {J Jm Jc : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {Je : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {K K₁ K₃ : ℕ → ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {Jr : ℕ → ℝ × ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {θ : ∀ i, Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1)))}
    {θ' : ∀ i, Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core}
    (hθ' : ∀ i ≤ a * q + 1, ∀ k : Fin q, (θ' i k).1 =
      moveTuple G.F (v i) 0 (G.F.band G.F.μ (L i (k : ℕ) 0, 0)))
    {ℓ : ℕ → Fin q → ZMod m} (hℓ : ∀ k, ∑ i ∈ Finset.range (a * q + 1), ℓ i k = (a : ZMod m))
    {e : ∀ i, Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core → TwistedRing N m}
    (h : ∀ i < a * q + 1,
      ∀ [Fintype (Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1))))]
        [Fintype (Gen (waveFamily G.F (v i) (γ i)) G.F.core)]
        [DecidableEq (Gen (waveFamily G.F (v i) (γ i)) G.F.core)],
      MiddleMoveInputs N m G.F.lower (waveFamily G.F (v i) (γ i))
        (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core (twistedPoints G.F G.p) (J i) (Jm i)
        (Jc (i + 1)) (J (i + 1)) (Jc i) Je (K₁ i) (K (i + 1)) (K₃ i) (K i) (Jr i)
        (fun _ : Unit => θ i) (θ' i) (θ' (i + 1)) (ℓ i) (e i))
    (hbij : ∀ i < a * q + 1, IsHatBijective
      (coefficientsAt (middleDifferential N m G.F.lower (waveFamily G.F (v i) (γ i))
        (twistedPoints G.F G.p) (J i)))
      (coefficientsAt (middleDifferential N m G.F.lower (waveFamily G.F (v (i + 1)) (γ (i + 1)))
        (twistedPoints G.F G.p) (J (i + 1))))
      (coefficientsAt (middleMoveMap N m G.F.lower (waveFamily G.F (v i) (γ i))
        (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) (K₁ i)
        fun _ : Unit => θ i)))
    (hloops : ∀ i < a * q + 1, ∀ j : ℤ,
      ∃ (φ : WhitneyClass (torus (range ∘ waveFamily G.F (v i) (γ i)))
        (torus (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1)))) (θ i).1 (θ i).1) (g : G.S → ℤ),
      IsDomain (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) φ g ∧
      IsMaslovIndex (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) φ 0 ∧ g G.p = 0 ∧
      ∀ x, (∀ k, waveFamily G.F (v i) (γ i) G.F.μ (Circle.exp x) ∉
          range (waveFamily G.F (v (i + 1)) (γ (i + 1)) k)) →
        HasJump g (waveFamily G.F (v i) (γ i) G.F.μ) x j)
    {wt wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod m}
    (hwt : ∀ u k, wt (u, k) = ((a + G.F.coreGrading Hb u.1 : ℤ) : ZMod m))
    (hwt₀ : ∀ u k, wt₀ (u, k) = ((G.F.coreGrading Hb u.1 : ℤ) : ZMod m))
    {M₂ : Gen G.F.lower (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) → ℤ}
    (g₂ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a))) x.1 x'.1)
      (μ e : ℤ),
      IsMaslovIndex (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower)
          (range ∘ fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) G.p φ e →
          M₂ x - M₂ x' = μ - 2 * e)
    {gr : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0)) → ℤ}
    (g₀ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ fractionalFamily G.F (G.δ c m 0))) x.1 x'.1) (μ e : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0)) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0)) G.p
          φ e → gr x - gr x' = μ - 2 * e)
    (A κ : ℤ) {lab₂ : Gen G.F.lower
      (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) → ℤ}
    (hlab₂ : ∀ x, lab₂ x = levelLabel q (n + q * m) A
      (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) (familyLifts G.F M Hδ) x.1 +
        q * κ)
    {lab₀ : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0)) → ℤ}
    (hlab₀ : ∀ x, lab₀ x = levelLabel q (n + q * m) A (fractionalFamily G.F (G.δ c m 0))
      (familyLifts G.F M H₀) x.1 + q * κ) :
    ∃ gm km Hs, ∃ σ₂ : ℤ → ℤ,
      IsNaturalitySquare {j : ℤ | j < N}
        (coefficientsAt (middleDifferential N m G.F.lower
          (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) (twistedPoints G.F G.p)
          (J 0)))
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsInto (secondMap N m G.F.lower
          (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) G.F.core
          (twistedPoints G.F G.p) (K 0) D.secondCorner) wt)
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m 0))
          (twistedPoints G.F G.p) (J (a * q + 1))))
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.core
          (twistedPoints G.F G.p) (K (a * q + 1)) D₀.secondCorner) wt₀) gm km Hs ∧
      IsHatBijective
        (coefficientsAt (middleDifferential N m G.F.lower
          (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) (twistedPoints G.F G.p)
          (J 0)))
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m 0))
          (twistedPoints G.F G.p) (J (a * q + 1)))) gm ∧
      IsHatBijective
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt) km ∧
      (∀ x y j, gm x y j ≠ 0 →
        lab₀ y = lab₂ x ∧ gr y = M₂ x + σ₂ (lab₂ x) + 2 * j) ∧
      ∀ u u' j, km u u' j ≠ 0 → u' = u ∧ j = 0 := by
  classical
  have := fun i => (hC.finite_positions hconst i).1
  have := fun i => (hC.finite_positions hconst i).2
  let : ∀ i, Fintype (Gen G.F.lower (waveFamily G.F (v i) (γ i))) := fun i => Fintype.ofFinite _
  let : ∀ i, Fintype (Gen (waveFamily G.F (v i) (γ i)) G.F.core) := fun i => Fintype.ofFinite _
  have : Finite (Gen G.F.lower G.F.core) := (finite_generators (D₀.isCurveFamily 0)
    (D₀.isCurveFamily 3) (D₀.crosses 0 3 (by decide))).to_subtype
  let : Fintype (Gen G.F.lower G.F.core) := Fintype.ofFinite _
  have hbot : b (a * q + 1) = G.b + c ∧ L (a * q + 1) = twistLevel q n m 0 G.ε (G.b + c) :=
    ⟨by simpa using hC.base_step 0 (Nat.zero_le _),
      (hC.level_step 0 (Nat.zero_le _)).trans (funext fun j => stepLevel_zero j)⟩
  have hθt : ∀ k, (D.secondCorner k).1 = (θ' 0 k).1 := fun k => by
    rw [hθ' 0 (Nat.zero_le _), hC.wave_top, hC.level_top, D.moveTuple_eq_spiral]
    rfl
  have hθb : ∀ k, (D₀.secondCorner k).1 = (θ' (a * q + 1) k).1 := fun k => by
    rw [hθ' _ le_rfl, hC.wave_bottom, hbot.2, D₀.moveTuple_eq_spiral]
    rfl
  obtain ⟨gm, km, Hs, σ₂, hsq, hgm, hkm, hrel, hkeep⟩ := G.exists_bridgeComparison
    (r := fun _ => r) hC.step hM hR
    (fun i _ hi => by
      obtain ⟨h1, h2⟩ := hC.base_mem hi.le
      rw [abs_of_pos (sub_pos.2 h1)]
      linarith)
    (by rwa [hC.base_top, hC.level_top, hC.curve_top])
    (by rwa [hbot.1, hbot.2, hC.curve_bottom])
    (fun i hi => h i hi) hbij hloops hz ho hC.slope hN (Nat.succ_pos _) hC.wave_top hC.wave_bottom
    hC.curve_top hC.curve_bottom hθt hθb hℓ hwt hwt₀ g₂ g₀ A (q * κ)
  refine ⟨gm, km, Hs, σ₂, hsq, hgm, hkm, fun x y j hne => ?_, hkeep⟩
  rw [hlab₂, hlab₀]
  exact hrel x y j hne

/-- **The square of the bridge of a level at generic choices**: on common data of the steps, where
the moves and some moves back are injective at the far basepoint, paths in countably many generic
sets leave generic sets of families at the positions in which every choice gives the square. -/
theorem exists_generic_levelBridge [Fact (1 ≤ (3 : ℝ≥0∞))] (hz : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b
      (c + 2 * ((a * q : ℕ) * ξ)) G.η G.φ G.γ (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a))
    (D₀ : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m 0 G.ε G.b c G.η
      G.φ G.γ (G.δ c m 0))
    {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
    {Hδ H₀ : ℝ → ℝ} (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
    (hHδ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε
      (G.b + (c + 2 * ((a * q : ℕ) * ξ)))
      (twistLevel q n m a G.ε (G.b + (c + 2 * ((a * q : ℕ) * ξ))))
      (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a) (M G.F.μ) R Hδ)
    (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
      (twistLevel q n m 0 G.ε (G.b + c)) (G.δ c m 0) (M G.F.μ) R H₀)
    {B : Set G.S} {V : Set (SymmetricProductSpace G.S (G.t + 1))}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : G.S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h₁ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (v i) (γ i)) B V g J)
    (h₂ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v i) (γ i))
      (range ∘ G.F.core) B V g J)
    (h₃ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower) (range ∘ G.F.core) B V g J)
    (hΔ : ∀ i (hi : i < a * q + 1), ∃ Δ : MultiAnalyticData ((hC.step i hi).quadruple G.p
      ((hC.step i hi).far_notMem G.picture G.gap G.picture.base_mem)),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    (hΔ' : ∀ i (hi : i < a * q + 1), ∃ Δ : MultiAnalyticData ((hC.step i hi).symm.quadruple G.p
      (IsStepSystem.notMem_symm
        ((hC.step i hi).far_notMem G.picture G.gap G.picture.base_mem))),
      Δ.marked = B ∧ Δ.nearDiagonal = V ∧ Δ.metric = g)
    {θ : ∀ i, Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1)))}
    (hθ : ∀ i ≤ a * q, ∃ x ∈ bridgeZone i, L i r x = L (i + 1) r x ∧
      (θ i).1 = moveTuple G.F (v i) (v (i + 1)) (G.F.band G.F.μ (L (i + 1) r x, x)))
    (hinj : ∀ i ≤ a * q, ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∀ h₁₂ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      IsInjectiveTriangle (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i))
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (fun _ : Fin 1 => G.p) B V g
        h₀₁ h₁₂ h₀₂ (θ i))
    (hinj' : ∀ i ≤ a * q, ∀ h₀₂ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) B V g J,
      ∀ h₂₁ : ∃ J, IsNearlySymmetric (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1)))
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∀ h₀₁ : ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v i) (γ i)) B V g J,
      ∃ μ', IsInjectiveTriangle (range ∘ G.F.lower)
        (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) (range ∘ waveFamily G.F (v i) (γ i))
        (fun _ : Fin 1 => G.p) B V g h₀₂ h₂₁ h₀₁ μ')
    (N : ℕ) (hN : 0 < N) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ G₁ G₂ : ℕ → Bool → (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
          Prop,
      ∃ G₃ : ℕ → (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
          Prop,
      (∀ i (hi : i ≤ a * q + 1) β,
        HoldsForGenericPath (h₁ i hi) (G₁ i β) ∧ HoldsForGenericPath (h₂ i hi) (G₂ i β)) ∧
      (∀ i ≤ a * q, HoldsForGenericPath h₃ (G₃ i)) ∧
      ∀ (J Jc : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x),
        ∀ Je ∈ O, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g Je →
        (∀ i ≤ a * q, G₃ i Je) →
        (∀ i ≤ a * q + 1, J i ∈ O ∧
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J i) ∧ ∀ β, G₁ i β (J i)) →
        (∀ i ≤ a * q + 1, Jc i ∈ O ∧
          IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Jc i) ∧ ∀ β, G₂ i β (Jc i)) →
        ∃ F : ℕ → Bool → (ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
            Prop,
        (∀ i ≤ a * q + 1, ∀ β, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ waveFamily G.F (v i) (γ i)) (range ∘ G.F.core) B V g (J i) (Jc i) Je
            (F i β)) ∧
        ∀ K : ℕ → ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
          TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
        (∀ i ≤ a * q + 1, ∀ β, F i β (K i)) →
        ∀ wt wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod m,
        (∀ u k, wt (u, k) = ((a + G.F.coreGrading Hb u.1 : ℤ) : ZMod m)) →
        (∀ u k, wt₀ (u, k) = ((G.F.coreGrading Hb u.1 : ℤ) : ZMod m)) →
        ∀ M₂ : Gen G.F.lower (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) → ℤ,
        (∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
          (torus (range ∘ fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a))) x.1 x'.1)
          (μ e : ℤ),
          IsMaslovIndex (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) φ μ →
            IsClassMultiplicity (range ∘ G.F.lower)
              (range ∘ fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) G.p φ e →
              M₂ x - M₂ x' = μ - 2 * e) →
        ∀ gr : Gen G.F.lower (fractionalFamily G.F (G.δ c m 0)) → ℤ,
        (∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
          (torus (range ∘ fractionalFamily G.F (G.δ c m 0))) x.1 x'.1) (μ e : ℤ),
          IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0)) φ μ →
            IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m 0)) G.p
              φ e → gr x - gr x' = μ - 2 * e) →
        ∀ A κ : ℤ, ∃ gm km Hs, ∃ σ₂ : ℤ → ℤ,
          IsNaturalitySquare {j : ℤ | j < N}
            (coefficientsAt (middleDifferential N m G.F.lower
              (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) (twistedPoints G.F G.p)
              (J 0)))
            (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core
              (twistedPoints G.F G.p)
              Je (ι := Fin q)) wt wt)
            (coefficientsInto (secondMap N m G.F.lower
              (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) G.F.core
              (twistedPoints G.F G.p) (K 0) D.secondCorner) wt)
            (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m 0))
              (twistedPoints G.F G.p) (J (a * q + 1))))
            (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core
              (twistedPoints G.F G.p)
              Je (ι := Fin q)) wt wt)
            (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F (G.δ c m 0)) G.F.core
              (twistedPoints G.F G.p) (K (a * q + 1)) D₀.secondCorner) wt₀) gm km Hs ∧
          IsHatBijective
            (coefficientsAt (middleDifferential N m G.F.lower
              (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a)) (twistedPoints G.F G.p)
              (J 0)))
            (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F (G.δ c m 0))
              (twistedPoints G.F G.p) (J (a * q + 1)))) gm ∧
          IsHatBijective
            (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core
              (twistedPoints G.F G.p)
              Je (ι := Fin q)) wt wt)
            (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core
              (twistedPoints G.F G.p)
              Je (ι := Fin q)) wt wt) km ∧
          (∀ x y j, gm x y j ≠ 0 →
            levelLabel q (n + q * m) A (fractionalFamily G.F (G.δ c m 0))
                (familyLifts G.F M H₀) y.1 + q * κ =
              levelLabel q (n + q * m) A
                (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a))
                (familyLifts G.F M Hδ) x.1 + q * κ ∧
            gr y = M₂ x + σ₂ (levelLabel q (n + q * m) A
              (fractionalFamily G.F (G.δ (c + 2 * ((a * q : ℕ) * ξ)) m a))
              (familyLifts G.F M Hδ) x.1 + q * κ) + 2 * j) ∧
          ∀ u u' j, km u u' j ≠ 0 → u' = u ∧ j = 0 := by
  obtain ⟨θ', hθ'⟩ := hC.exists_coreCorners hconst
  obtain ⟨O, hO, G₁, G₂, G₃, hG, hG₃, hall⟩ :=
    hC.exists_generic_moves ho h₁ h₂ h₃ hΔ hΔ' hθ hθ' hinj hinj' N m hN
  refine ⟨O, hO, G₁, G₂, G₃, hG, hG₃, fun J Jc Je oe pe ge hJ hJc => ?_⟩
  obtain ⟨F, hF, hK⟩ := hall J Jc Je oe pe ge hJ hJc
  refine ⟨F, hF, fun K hKF wt wt₀ hwt hwt₀ M₂ g₂ gr g₀ A κ => ?_⟩
  obtain ⟨Jm, K₁, K₃, Jr, hin, hbij⟩ := hK K hKF
  exact hC.exists_levelBridge hconst hz ho D D₀ hM hR hHδ hH₀ hN hθ'
    (sum_bridgeLabel q m a) hin hbij (fun i hi j => hC.exists_loops ho hΔ hθ hi j) hwt hwt₀ g₂ g₀
    A κ (fun _ => rfl) fun _ => rfl

end KnotFloer.SurgeryFormula.SurgeryGeometry.IsBridgeChain

end
