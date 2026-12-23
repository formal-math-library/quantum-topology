/-
The bridge of a level: the composite square and what it carries.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.BridgeSquares
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.BridgeLevel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLabels
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepChain
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFar

/-!
# The bridge of a level

Steps of shift zero lead on a surgery geometry from the twisted curve with `a` turns to that
without turns.  If every move has its inputs, a map bijective on hat homology and loops of every
turn, and the labels of the products add up to `a` on every corner, the squares of the moves
compose to a square from the second map at the first curve, in the weights `a` plus the level, to
that at the last, in the weights of the levels alone.  Its middle map keeps the label in every
window and changes gradings at the far point by one number on each label and twice the
multiplicity, and its map of the copies keeps each copy.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.familyLifts_eq_wave`: the lifts along a family of translates.
* `KnotFloer.SurgeryFormula.SurgeryGeometry.exists_bridgeComparison`: the bridge.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted
  FloerAnalysis.Diag HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.FlavourLevels (IsHatBijective)
open FloerAnalysis.Degeneration (Gen)
open FloerAnalysis.Isotopy (wave)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- The lifts along a family of translates are those along its waves. -/
theorem familyLifts_eq_wave {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    (F : WindingFrame S (t + 1)) (M : Fin (t + 1) → ℝ × ℝ → ℝ) (Hw : ℝ → ℝ) :
    familyLifts F M Hw = update (fun j s => M j (s, wave (1 / 4, 0) s)) F.μ Hw := by
  have h : wave (1 / 4, 0) = translateHeight := funext fun s => by
    simp [wave, translateHeight]
    ring
  rw [familyLifts, h]

namespace SurgeryGeometry

variable {K₀ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K₀}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n) {m : ℕ} [NeZero m]
  -- the steps
  {P : ℕ} {b : ℕ → ℝ} {L : ℕ → ℤ → ℝ → ℝ} {v : ℕ → ℝ × ℝ} {γ : ℕ → Circle → G.S} {r : ℕ → ℤ}
  {l₁ h₁ l₂ h₂ : ℕ → ℝ}
  (Ds : ∀ i < P, IsStepSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q (n + q * m) G.ε
    (b i) (b (i + 1)) G.η (L i) (L (i + 1)) (v i) (v (i + 1)) (γ i) (γ (i + 1)) 0 (r i) (l₁ i)
    (h₁ i) (l₂ i) (h₂ i))
  -- the lifts
  {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hδ H₀ : ℝ → ℝ}
  (hM : G.F.IsBandLifts Hb M)
  (hR : IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
  (hnear : ∀ i, 0 < i → i < P → |b i - G.F.s₀| + G.ε * q ≤ G.η / 2)
  (hHδ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (b 0) (L 0) (γ 0) (M G.F.μ) R Hδ)
  (hH₀ : IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (b P) (L P) (γ P) (M G.F.μ) R H₀)
  -- the moves
  {N : ℕ}
  [∀ i, Fintype (Gen G.F.lower (waveFamily G.F (v i) (γ i)))]
  [∀ i, Fintype (Gen (waveFamily G.F (v i) (γ i)) G.F.core)]
  [∀ i, DecidableEq (Gen (waveFamily G.F (v i) (γ i)) G.F.core)]
  [Fintype (Gen G.F.lower G.F.core)] [DecidableEq (Gen G.F.lower G.F.core)]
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
  {ℓ : ℕ → Fin q → ZMod m}
  {e : ∀ i, Fin q → Gen (waveFamily G.F (v i) (γ i)) G.F.core → TwistedRing N m}
  (h : ∀ i < P,
    ∀ [Fintype (Gen (waveFamily G.F (v i) (γ i)) (waveFamily G.F (v (i + 1)) (γ (i + 1))))],
    MiddleMoveInputs N m G.F.lower (waveFamily G.F (v i) (γ i))
    (waveFamily G.F (v (i + 1)) (γ (i + 1))) G.F.core (twistedPoints G.F G.p) (J i) (Jm i)
    (Jc (i + 1)) (J (i + 1)) (Jc i) Je (K₁ i) (K (i + 1)) (K₃ i) (K i) (Jr i)
    (fun _ : Unit => θ i) (θ' i) (θ' (i + 1)) (ℓ i) (e i))
  (hbij : ∀ i < P, IsHatBijective
    (coefficientsAt (middleDifferential N m G.F.lower (waveFamily G.F (v i) (γ i))
      (twistedPoints G.F G.p) (J i)))
    (coefficientsAt (middleDifferential N m G.F.lower (waveFamily G.F (v (i + 1)) (γ (i + 1)))
      (twistedPoints G.F G.p) (J (i + 1))))
    (coefficientsAt (middleMoveMap N m G.F.lower (waveFamily G.F (v i) (γ i))
      (waveFamily G.F (v (i + 1)) (γ (i + 1))) (twistedPoints G.F G.p) (K₁ i)
      fun _ : Unit => θ i)))
  (hloops : ∀ i < P, ∀ j : ℤ,
    ∃ (c : WhitneyClass (torus (range ∘ waveFamily G.F (v i) (γ i)))
      (torus (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1)))) (θ i).1 (θ i).1) (g : G.S → ℤ),
    IsDomain (range ∘ waveFamily G.F (v i) (γ i))
      (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) c g ∧
    IsMaslovIndex (range ∘ waveFamily G.F (v i) (γ i))
      (range ∘ waveFamily G.F (v (i + 1)) (γ (i + 1))) c 0 ∧ g G.p = 0 ∧
    ∀ x, (∀ k, waveFamily G.F (v i) (γ i) G.F.μ (Circle.exp x) ∉
        range (waveFamily G.F (v (i + 1)) (γ (i + 1)) k)) →
      HasJump g (waveFamily G.F (v i) (γ i) G.F.μ) x j)

include Ds hM hR hnear hHδ hH₀ h hbij hloops

/-- The bridge between two named families. -/
private theorem exists_bridgeComparison_families (hz : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hm : |n| < q * m) (hN : 0 < N)
    (hP : 0 < P) {top bot : Fin (G.t + 1) → Circle → G.S}
    (etop : waveFamily G.F (v 0) (γ 0) = top) (ebot : waveFamily G.F (v P) (γ P) = bot)
    {Ht Hl : Fin (G.t + 1) → ℝ → ℝ}
    (eHt : update (fun j s => M j (s, wave (v 0) s)) G.F.μ Hδ = Ht)
    (eHl : update (fun j s => M j (s, wave (v P) s)) G.F.μ H₀ = Hl)
    {θt : Fin q → Gen top G.F.core} (hθt : ∀ k, (θt k).1 = (θ' 0 k).1)
    {θb : Fin q → Gen bot G.F.core} (hθb : ∀ k, (θb k).1 = (θ' P k).1)
    {wt wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod m}
    (hwt : ∀ u k, wt (u, k) - ∑ i ∈ Finset.range P, ℓ i k = wt₀ (u, k))
    {M₂ : Gen G.F.lower top → ℤ}
    (g₂ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ top)) x.1 x'.1)
      (μ e : ℤ), IsMaslovIndex (range ∘ G.F.lower) (range ∘ top) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ top) G.p φ e → M₂ x - M₂ x' = μ - 2 * e)
    {gr : Gen G.F.lower bot → ℤ}
    (g₀ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ bot)) x.1 x'.1)
      (μ e : ℤ), IsMaslovIndex (range ∘ G.F.lower) (range ∘ bot) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ bot) G.p φ e → gr x - gr x' = μ - 2 * e)
    (A s : ℤ) :
    ∃ gm km Hs, ∃ σ₂ : ℤ → ℤ,
      IsNaturalitySquare {j : ℤ | j < N}
        (coefficientsAt (middleDifferential N m G.F.lower top (twistedPoints G.F G.p) (J 0)))
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsInto (secondMap N m G.F.lower top G.F.core (twistedPoints G.F G.p) (K 0) θt)
          wt)
        (coefficientsAt (middleDifferential N m G.F.lower bot (twistedPoints G.F G.p) (J P)))
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsInto (secondMap N m G.F.lower bot G.F.core (twistedPoints G.F G.p) (K P) θb)
          wt₀) gm km Hs ∧
      IsHatBijective
        (coefficientsAt (middleDifferential N m G.F.lower top (twistedPoints G.F G.p) (J 0)))
        (coefficientsAt (middleDifferential N m G.F.lower bot (twistedPoints G.F G.p) (J P))) gm ∧
      IsHatBijective
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt) km ∧
      (∀ x y j, gm x y j ≠ 0 →
        levelLabel q (n + q * m) A bot Hl y.1 + s = levelLabel q (n + q * m) A top Ht x.1 + s ∧
        gr y = M₂ x + σ₂ (levelLabel q (n + q * m) A top Ht x.1 + s) + 2 * j) ∧
      ∀ u u' j, km u u' j ≠ 0 → u' = u ∧ j = 0 := by
  subst etop ebot eHt eHl
  obtain rfl : θt = θ' 0 := funext fun k => Subtype.ext (hθt k)
  obtain rfl : θb = θ' P := funext fun k => Subtype.ext (hθb k)
  classical
  have hpos : (0 : ℤ) < n + q * m := by linarith [(abs_lt.1 hm).1]
  -- the surgery at which the steps live
  obtain ⟨Q, hQ⟩ := exists_closed_isOrientedDehnSurgery
    ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Manifold.sphereOrientation 3⟩ T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ))
    fun _ => ((G.bounds m hm).2.1.add_mul_left_right (m : ℤ)).symm
  -- the far point
  have hoff : ∀ i (hi : i < P) k,
      G.p ∉ circleSet (stepFamilies G.F (v i) (v (i + 1)) (γ i) (γ (i + 1)) k) :=
    fun i hi k => (Ds i hi).far_notMem G.picture G.gap G.picture.base_mem k
  have hp₁ : ∀ i ≤ P, G.p ∉ circleSet (waveFamily G.F (v i) (γ i)) := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact hoff i hi 1
    · obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
      exact hoff p (Nat.lt_succ_self p) 2
  have hband : ∀ j, j ≠ G.F.μ → ∀ u : ℝ × ℝ, |u.2| ≤ 1 / 2 → G.F.band j u ≠ G.p :=
    fun j _ u hu e => G.picture.strip j u (hu.trans (by norm_num))
      (Or.inl (e ▸ G.picture.far.subset G.picture.base_mem))
  -- lifts and gradings at every position
  have hlift : ∀ i, ∃ Hw, i ≤ P → i ≠ 0 → i ≠ P →
      IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (b i) (L i) (γ i) (M G.F.μ) R Hw :=
    fun i => by
      by_cases hi : i < P ∧ i ≠ 0
      · obtain ⟨Hw, hHw⟩ := (Ds i hi.1).upper.exists_isFractionalLift G.width_pos
          (hnear i (Nat.pos_of_ne_zero hi.2) hi.1) (hM.continuous G.F.μ) (hM.exp_eq G.F.μ)
          (fun s u => by simp [hM.add_two_pi, WindingFrame.coreDegree]) hR
        exact ⟨Hw, fun _ _ _ => hHw⟩
      · exact ⟨Hδ, fun h1 h2 h3 => absurd ⟨lt_of_le_of_ne h1 h3, h2⟩ hi⟩
  choose Hm hHm using hlift
  let Hw : ℕ → ℝ → ℝ := update (update Hm 0 Hδ) P H₀
  have hHw0 : Hw 0 = Hδ := by simp [Hw, hP.ne]
  have hHwP : Hw P = H₀ := by simp [Hw]
  have hHw : ∀ i ≤ P, IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (b i) (L i) (γ i)
      (M G.F.μ) R (Hw i) := fun i hi => by
    rcases eq_or_ne i P with rfl | hiP
    · rw [hHwP]
      exact hH₀
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hHw0]
      exact hHδ
    simpa [Hw, hiP, hi0] using hHm i hi hi0 hiP
  have hgrad : ∀ i, ∃ Mi : Gen G.F.lower (waveFamily G.F (v i) (γ i)) → ℤ, 0 < i → i ≤ P →
      ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ waveFamily G.F (v i) (γ i))) x.1 x'.1) (μ k : ℤ),
        IsMaslovIndex (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i)) φ μ →
          IsClassMultiplicity (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i)) G.p φ k →
            Mi x - Mi x' = μ - 2 * k := fun i => by
    rcases i with _ | i
    · exact ⟨fun _ => 0, fun h => absurd h (lt_irrefl 0)⟩
    · by_cases hi : i < P
      · obtain ⟨Mi, hMi⟩ := (Ds i hi).exists_grading G.isCollar G.isTunnel G.isHandlebody
          G.oS_eq G.preserves hQ hz hpos.ne' (hoff i hi)
        exact ⟨Mi, fun _ _ => hMi⟩
      · exact ⟨fun _ => 0, fun _ h => absurd h hi⟩
  choose Mm hMm using hgrad
  let Mg : ∀ i, Gen G.F.lower (waveFamily G.F (v i) (γ i)) → ℤ :=
    update (update Mm 0 M₂) P gr
  have hMg0 : Mg 0 = M₂ := by simp [Mg, hP.ne]
  have hMgP : Mg P = gr := by simp [Mg]
  have hMg : ∀ i ≤ P, ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ waveFamily G.F (v i) (γ i))) x.1 x'.1) (μ k : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i)) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ waveFamily G.F (v i) (γ i)) G.p φ k →
          Mg i x - Mg i x' = μ - 2 * k := fun i hi => by
    rcases eq_or_ne i P with rfl | hiP
    · rw [hMgP]
      exact g₀
    rcases eq_or_ne i 0 with rfl | hi0
    · rw [hMg0]
      exact g₂
    simpa [Mg, hiP, hi0] using hMm i (Nat.pos_of_ne_zero hi0) hi
  -- the relation and the square
  obtain ⟨τ, hτ₀, hτ⟩ := exists_bridgeRelation G.isCollar G.isTunnel G.isHandlebody G.oS_eq
    G.preserves hQ hz hpos.ne' Ds (hoff 0 hP 0) hp₁ (hoff 0 hP 3) hband hM hHw hloops hMg
  let lab : ∀ i, Gen G.F.lower (waveFamily G.F (v i) (γ i)) → ZMod (n + q * m).natAbs := fun i x =>
    (q : ZMod (n + q * m).natAbs) * surgeryLabel (n + q * m).natAbs (waveFamily G.F (v i) (γ i))
      (update (fun j s => M j (s, wave (v i) s)) G.F.μ (Hw i)) x.1
  obtain ⟨gm, km, Hs, hsq, hgm, hkm, hrel, hkeep⟩ := exists_bridgeSquare
    (δ := fun i => waveFamily G.F (v i) (γ i)) (κ := fun _ => Unit)
    (θ := fun i _ => θ i) hN hP
    (fun i hi => (finite_generators ((Ds i hi).isCurveFamily 1) ((Ds i hi).isCurveFamily 2)
      ((Ds i hi).crosses 1 2 (by decide))).to_subtype)
    h hbij
    (R := fun i x z j => lab i z = lab 0 x ∧ Mg i z = Mg 0 x + τ i (lab 0 x) + 2 * j)
    (fun x => ⟨rfl, by simp [hτ₀]⟩)
    (fun i hi x z j y l hxz _ t ht _ => hτ i hi x z j y l hxz t.1.1 t.1.2 ht) wt
  rw [show (fun u => wt u - ∑ i ∈ Finset.range P, ℓ i u.2) = wt₀ from
    funext fun u => hwt u.1 u.2] at hsq
  refine ⟨gm, km, Hs, fun l => τ P (-((l - s : ℤ) : ZMod (n + q * m).natAbs)), hsq, hgm, hkm,
    fun x y j hne => ?_, hkeep⟩
  obtain ⟨hlab, hdeg⟩ := hrel x y j hne
  simp only [lab, hHw0, hHwP, hMg0, hMgP] at hlab hdeg
  refine ⟨by rw [levelLabel, levelLabel, hlab], hdeg.trans ?_⟩
  simp only [add_sub_cancel_right, levelLabel_cast hpos, neg_neg]

/-- **The bridge of a level**, from the twisted curve `δt` at the top to the curve `δb` at the
bottom, both with their translates. -/
theorem exists_bridgeComparison (hz : T.IsZeroFramed)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hm : |n| < q * m) (hN : 0 < N)
    (hP : 0 < P) (hv₀ : v 0 = (1 / 4, 0)) (hvP : v P = (1 / 4, 0)) {δt δb : Circle → G.S}
    (hδt : γ 0 = δt) (hδb : γ P = δb)
    {θt : Fin q → Gen (fractionalFamily G.F δt) G.F.core} (hθt : ∀ k, (θt k).1 = (θ' 0 k).1)
    {θb : Fin q → Gen (fractionalFamily G.F δb) G.F.core} (hθb : ∀ k, (θb k).1 = (θ' P k).1)
    {a : ℕ} (hℓ : ∀ k, ∑ i ∈ Finset.range P, ℓ i k = (a : ZMod m))
    {wt wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod m}
    (hwt : ∀ u k, wt (u, k) = ((a + G.F.coreGrading Hb u.1 : ℤ) : ZMod m))
    (hwt₀ : ∀ u k, wt₀ (u, k) = ((G.F.coreGrading Hb u.1 : ℤ) : ZMod m))
    {M₂ : Gen G.F.lower (fractionalFamily G.F δt) → ℤ}
    (g₂ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ fractionalFamily G.F δt)) x.1 x'.1) (μ e : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F δt) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F δt) G.p φ e →
          M₂ x - M₂ x' = μ - 2 * e)
    {gr : Gen G.F.lower (fractionalFamily G.F δb) → ℤ}
    (g₀ : ∀ x x' (φ : WhitneyClass (torus (range ∘ G.F.lower))
      (torus (range ∘ fractionalFamily G.F δb)) x.1 x'.1) (μ e : ℤ),
      IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F δb) φ μ →
        IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F δb) G.p φ e →
          gr x - gr x' = μ - 2 * e)
    (A s : ℤ) :
    ∃ gm km Hs, ∃ σ₂ : ℤ → ℤ,
      IsNaturalitySquare {j : ℤ | j < N}
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F δt)
          (twistedPoints G.F G.p) (J 0)))
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F δt) G.F.core
          (twistedPoints G.F G.p) (K 0) θt) wt)
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F δb)
          (twistedPoints G.F G.p) (J P)))
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsInto (secondMap N m G.F.lower (fractionalFamily G.F δb) G.F.core
          (twistedPoints G.F G.p) (K P) θb) wt₀) gm km Hs ∧
      IsHatBijective
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F δt)
          (twistedPoints G.F G.p) (J 0)))
        (coefficientsAt (middleDifferential N m G.F.lower (fractionalFamily G.F δb)
          (twistedPoints G.F G.p) (J P))) gm ∧
      IsHatBijective
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt)
        (coefficientsBetween (labelledDifferential N m G.F.lower G.F.core (twistedPoints G.F G.p)
          Je (ι := Fin q)) wt wt) km ∧
      (∀ x y j, gm x y j ≠ 0 →
        levelLabel q (n + q * m) A (fractionalFamily G.F δb) (familyLifts G.F M H₀) y.1 + s =
          levelLabel q (n + q * m) A (fractionalFamily G.F δt) (familyLifts G.F M Hδ) x.1 + s ∧
        gr y = M₂ x + σ₂ (levelLabel q (n + q * m) A (fractionalFamily G.F δt)
          (familyLifts G.F M Hδ) x.1 + s) + 2 * j) ∧
      ∀ u u' j, km u u' j ≠ 0 → u' = u ∧ j = 0 := by
  subst hδt hδb
  exact G.exists_bridgeComparison_families Ds hM hR hnear hHδ hH₀ h hbij hloops hz ho hm hN hP
    (by rw [hv₀, waveFamily_translate]) (by rw [hvP, waveFamily_translate])
    (by rw [hv₀, familyLifts_eq_wave]) (by rw [hvP, familyLifts_eq_wave]) hθt hθb
    (fun u k => by rw [hwt, hwt₀, hℓ]; push_cast; ring) g₂ g₀ A s

end SurgeryGeometry

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
