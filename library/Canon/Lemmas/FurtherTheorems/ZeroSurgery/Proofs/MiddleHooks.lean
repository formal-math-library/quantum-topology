/-
The hat homology of the labels of a middle complex.
-/
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.BridgeSetting
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelBridge
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelEnds
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelHookLow
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelKnotBounds
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelTargetSquare
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SeamClassMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.SeamGeneric
import Canon.Lemmas.KnotFloer.ZeroSurgery.TriangleCount

/-!
# The hooks of the middle complex

The middle complex of a twisted system has in each label away from the ends of the window the hat
homology of a hook of the knot.  The bridge to the system without left turns keeps the labels and
is bijective on hat homology, and there each such label maps to the complex of the knot, bijectively
on the homology of its hook.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `FurtherTheorems.ZeroSurgery.hatRank_colour`: one colour in a square of counts.
* `FurtherTheorems.ZeroSurgery.exists_middleHooks`: the labels of the middle complex.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag FloerAnalysis.FlavourLevels
  HeegaardFloer HeegaardFloer.CurveFamily KnotFloer KnotFloer.SurgeryFormula Finsupp Module

open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherTheorems.ZeroSurgery

section Algebra

variable {X Y : Type*} [Finite X] [Finite Y] {c : X → X → ℤ → ZMod 2} {c' : Y → Y → ℤ → ZMod 2}
  {f : X → Y → ℤ → ZMod 2}

/-- Counts that are bijective on hat homology keep the hat rank. -/
private theorem hatRank_eq_of_isHatBijective (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hf : ∀ x y n, n < 0 → f x y n = 0)
    (hcomm : ∀ x y, convolve c f x y 0 = convolve f c' x y 0) (h : IsHatBijective c c' f) :
    hatRank c = hatRank c' := by
  have e : Plus.hatMap f ∘ₗ Plus.hatMap c = Plus.hatMap c' ∘ₗ Plus.hatMap f :=
    LinearMap.ext fun v => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, Plus.hatMap_hatMap hc hf,
        Plus.hatMap_hatMap hf hc', Plus.hatMap, Plus.hatMap, levelMap_hat_congr hcomm]
  refine (LinearEquiv.ofBijective (homologyMap _ e) ⟨(injective_iff_map_eq_zero _).2 fun a ha => ?_,
    fun b => ?_⟩).finrank_eq
  · obtain ⟨⟨v, hv⟩, rfl⟩ := homologyMk_surjective _ a
    obtain ⟨v, rfl⟩ := (Plus.hatEquiv X).surjective v
    rw [homologyMap_homologyMk, homologyMk_eq_zero_iff] at ha
    obtain ⟨w, hw⟩ := ha
    obtain ⟨w, rfl⟩ := (Plus.hatEquiv Y).surjective w
    rw [LinearMap.mem_ker, Plus.hatMap_hatEquiv, LinearEquiv.map_eq_zero_iff] at hv
    simp only [Plus.hatMap_hatEquiv, EmbeddingLike.apply_eq_iff_eq] at hw
    obtain ⟨u, hu⟩ := h.1 v hv ⟨w, hw⟩
    exact homologyMk_eq_zero_iff.2 ⟨Plus.hatEquiv X u, by rw [Plus.hatMap_hatEquiv, hu]⟩
  · obtain ⟨⟨w, hw⟩, rfl⟩ := homologyMk_surjective _ b
    obtain ⟨w, rfl⟩ := (Plus.hatEquiv Y).surjective w
    rw [LinearMap.mem_ker, Plus.hatMap_hatEquiv, LinearEquiv.map_eq_zero_iff] at hw
    obtain ⟨v, hv, u, hu⟩ := h.2 w hw
    refine ⟨homologyMk _ ⟨Plus.hatEquiv X v, by
      rw [LinearMap.mem_ker, Plus.hatMap_hatEquiv, hv, map_zero]⟩, ?_⟩
    rw [homologyMap_homologyMk, homologyMk_eq_iff]
    exact ⟨Plus.hatEquiv Y u, by simp only [Plus.hatMap_hatEquiv, hu, map_sub]⟩

/-- **One colour in a square.**  When the left map of a square is bijective on hat homology and all
counts on the left keep the colours, one colour of the first complex has the homology of the part of
multiplicity zero of the same colour in the second. -/
theorem hatRank_colour {Q Q' L : Type*} {D : Set ℤ} {d : Q → Q → ℤ → ZMod 2}
    {d' : Q' → Q' → ℤ → ZMod 2} {e : X → Q → ℤ → ZMod 2} {e' : Y → Q' → ℤ → ZMod 2}
    {k : Q → Q' → ℤ → ZMod 2} {H : X → Q' → ℤ → ZMod 2}
    (S : IsNaturalitySquare D c d e c' d' e' f k H) (h0 : (0 : ℤ) ∈ D) (h : IsHatBijective c c' f)
    {u : X → L} {v : Y → L} (kc : ∀ x y n, c x y n ≠ 0 → u x = u y)
    (kc' : ∀ x y n, c' x y n ≠ 0 → v x = v y) (kf : ∀ x y n, f x y n ≠ 0 → v y = u x) {l : L}
    {P : Y → Prop} (hP : ∀ y, v y = l ↔ P y)
    {δ : ({y // P y} →₀ ZMod 2) →ₗ[ZMod 2] ({y // P y} →₀ ZMod 2)}
    (hδ : ∀ x y, δ (single x 1) y = c' x y 0) :
    hatRank (fun x y : {x // u x = l} => c x y) = finrank (ZMod 2) (differentialHomology δ) := by
  have hc : ∀ x y n, n < 0 → c x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using S.neg_source (.inl x) (.inl y) n hn
  have hc' : ∀ x y n, n < 0 → c' x y n = 0 := fun x y n hn => by
    simpa [coneCoeff] using S.neg_target (.inl x) (.inl y) n hn
  have k₁ : KeepsClass (Subtype.val : {x // u x = l} → X) (Subtype.val : {x // u x = l} → X) c :=
    fun x y n hn => ⟨⟨y, (kc _ _ n hn).symm.trans x.2⟩, rfl⟩
  have k₂ : KeepsClass (Subtype.val : {y // v y = l} → Y) (Subtype.val : {y // v y = l} → Y) c' :=
    fun x y n hn => ⟨⟨y, (kc' _ _ n hn).symm.trans x.2⟩, rfl⟩
  have k₃ : KeepsClass (Subtype.val : {x // u x = l} → X) (Subtype.val : {y // v y = l} → Y) f :=
    fun x y n hn => ⟨⟨y, (kf _ _ n hn).trans x.2⟩, rfl⟩
  refine (hatRank_eq_of_isHatBijective (f := comapCoeff Subtype.val Subtype.val f)
    (fun x y n => hc _ _ n) (fun x y n => hc' _ _ n)
    (fun x y n => S.neg_square (.inl x.1) (.inl y.1) n) (fun x y => ?_)
    (isHatBijective_comapCoeff Subtype.val_injective Subtype.val_injective h k₁ k₂ k₃
      (fun x y n hn => ⟨⟨y, (kc _ _ n hn).trans x.2⟩, rfl⟩)
      (fun x y n hn => ⟨⟨y, (kc' _ _ n hn).trans x.2⟩, rfl⟩)
      fun x y n hn => ⟨⟨y, (kf _ _ n hn).symm.trans x.2⟩, rfl⟩)).trans
    (hatRank_eq_finrank (fun x y n => hc' _ _ n) (Equiv.subtypeEquivRight hP) fun x y => hδ _ _)
  exact (convolve_comapCoeff Subtype.val_injective f k₁ x y 0).trans
    ((S.comm_left x.1 y.1 0 h0).trans (convolve_comapCoeff Subtype.val_injective c' k₃ x y 0).symm)

end Algebra

section Generic

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A generic property of the paths of two families, read at equal families and data. -/
private theorem holdsForGenericPath_congr {a a' b b' : Fin d → Set S} {B' : Set S}
    {V' : Set (SymmetricProductSpace S d)}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (ha : a = a') (hb : b = b') (hB : B = B') (hV : V = V') (hg : g = g')
    {h : ∃ J, IsNearlySymmetric a b B V g J} {h' : ∃ J, IsNearlySymmetric a' b' B' V' g' J}
    {P : (ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) → Prop}
    (hP : HoldsForGenericPath h P) : HoldsForGenericPath h' P := by
  subst ha hb hB hV hg
  exact hP

end Generic

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The grading** of the middle pair of a twisted system at the basepoint. -/
private theorem exists_middleGrading (ho : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hz : T.IsZeroFramed) {c : ℝ} {m a : ℕ}
    (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η
      G.φ G.γ (G.δ c m a)) :
    ∃ M₂ : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) → ℤ,
      ∀ x x' (φ' : WhitneyClass (torus (range ∘ G.F.lower))
        (torus (range ∘ fractionalFamily G.F (G.δ c m a))) x.1 x'.1) (μ k : ℤ),
        IsMaslovIndex (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m a)) φ' μ →
          IsClassMultiplicity (range ∘ G.F.lower) (range ∘ fractionalFamily G.F (G.δ c m a)) G.p
              φ' k →
            M₂ x - M₂ x' = μ - 2 * k := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hp := D.base_notMem G.picture G.gap
  obtain ⟨Y, _, _, _, o, h⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T ho
    (p := fun _ => n + q * m) (q := fun _ => (q : ℤ)) fun _ => D.second.strands.coprime.symm
  have := h.1
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  let P := (D.quadruple G.p hp).pair 0 2 (by decide)
  have : Subsingleton (Fin P.k) := inferInstanceAs (Subsingleton (Fin 1))
  obtain ⟨M₂, g₂⟩ := P.exists_grading_of_periodic_null (⟨0, one_pos⟩ : Fin 1) fun f hf =>
    (D.isDiagramOf_second G.isCollar G.isTunnel G.isHandlebody G.oS_eq G.preserves hp
      h).eq_zero_of_forall_isNull rfl (isNull_of_isRationalHomologySphere
        (h.isRationalHomologySphere hz D.middleSlope_pos.ne')) hf
  exact ⟨M₂, fun x x' φ' μ k h h' => (g₂ x x' φ' μ k h h').symm⟩

-- One choice serves the bridge, the ends and the hooks: the proof is one long chain of `obtain`s
-- over large dependent types.
set_option maxHeartbeats 800000 in
/-- **The hooks of the middle complex.**  One bound `B` serves all systems: each label over `B`
from both ends of the window has in the middle complex the hat homology of a hook of the knot. -/
theorem exists_middleHooks [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    {Hb H : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (hM : G.F.IsBandLifts Hb M)
    (hR : IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
    (κ : ℤ) {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι) :
    ∃ B : ℤ, ∀ (m a : ℕ) [NeZero m], 0 < a → a < m → |n| < q * (m : ℤ) →
      ∀ (A : ℤ) (I : Finset ℤ),
      (∀ l ∈ I, l ∈ Ico A (A + (n + q * m)) ∧ B < q * (a : ℤ) + l ∧
        q * (a : ℤ) + l + B < q * (m : ℤ)) → ∀ w > (0 : ℝ),
      ∃ (c : ℝ) (D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε
          G.b c G.η G.φ G.γ (G.δ c m a)) (Hδ : ℝ → ℝ),
        -c < w ∧
        IsFractionalLift G.F G.a₀ G.δ₀ q (n + q * m) G.ε (G.b + c)
          (twistLevel q n m a G.ε (G.b + c)) (G.δ c m a) (M G.F.μ) R Hδ ∧
      ∃ Δ : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap)),
        G.F.wPoint ∈ Δ.marked ∧
      ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))),
      ∃ S : ∀ i j : Fin 4, i < j →
          (D.quadruple G.p (D.base_notMem G.picture G.gap)).PathOn → Prop,
        (∀ i j (h : i < j), (Δ.pairData i j h.ne).HoldsForGenericPath (S i j h)) ∧
        ∀ J : Fin 4 → Fin 4 → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
            TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
          (∀ i j (h : i < j),
            J i j ∈ O ∧ (Δ.pairData i j h.ne).IsPath (J i j) ∧ S i j h (J i j)) →
          (∀ x y j, coefficientsAt (middleDifferential 1 m G.F.lower
              (fractionalFamily G.F (G.δ c m a)) (twistedPoints G.F G.p) (J 0 2)) x y j ≠ 0 →
            levelLabel q (n + q * m) A (fractionalFamily G.F (G.δ c m a))
                (familyLifts G.F M Hδ) x.1 =
              levelLabel q (n + q * m) A (fractionalFamily G.F (G.δ c m a))
                (familyLifts G.F M Hδ) y.1) →
        ∀ (A₂ : AnalyticData G.knotPair) (C : KnotComplex (Gen G.F.lower G.F.core)),
          IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint (J 0 3) C →
          (∀ v, C.alexander v = G.F.coreGrading Hb v.1 + κ) →
        ∀ l ∈ I, hatRank (fun x y : {x : Gen G.F.lower (fractionalFamily G.F (G.δ c m a)) //
              levelLabel q (n + q * m) A (fractionalFamily G.F (G.δ c m a))
                (familyLifts G.F M Hδ) x.1 = l} =>
            coefficientsAt (middleDifferential 1 m G.F.lower (fractionalFamily G.F (G.δ c m a))
              (twistedPoints G.F G.p) (J 0 2)) x.1 y.1) =
          finrank (ZMod 2) (differentialHomology (constantPart
            (hookDifferential (l / (q : ℤ) + κ) C))) := by
  classical
  have : NeZero q := ⟨G.q_pos.ne'⟩
  have hq : (0 : ℤ) < q := by exact_mod_cast G.q_pos
  obtain ⟨Bw, hwindow⟩ := G.exists_windowData hW hM hR
  refine ⟨q * Bw + |n|, fun m a _ ha ham hnm A I hI w hw => ?_⟩
  have hm : 0 < m := ha.trans ham
  have hroom : a * q + q ≤ q * m := by
    have : q * (a + 1) ≤ q * m := Nat.mul_le_mul_left _ ham
    linarith [this]
  -- the chains and their common data
  obtain ⟨Ch, hwidth, hdata⟩ := G.exists_bridgeSetting ho hnm ha hroom hw
  obtain ⟨hc, hc', hcs, hcs'⟩ := Ch.shift_bounds
  have hc₀ : Ch.c < 0 := Ch.bridge.shift_neg
  obtain ⟨Hδ, -, hHδ, -, -, -⟩ := hwindow _ hc hc' m a ham hnm
  obtain ⟨H₀, -, hH₀, -, -, -⟩ := hwindow _ hc₀ Ch.le_half m 0 hm hnm
  obtain ⟨Hs, x₀, hHs, hx₀, hcut, hwin⟩ := hwindow _ hcs hcs' m a ham hnm
  obtain ⟨Bm, V, g, hD, -, -, -, -, hinj, hinj'⟩ := hdata (κ := Empty) (nκ := fun _ => 0)
    (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (fun e => e.elim) (W := ∅) finite_empty
    (fun _ h => h.elim) (fun _ h => h.elim)
  obtain ⟨Δ, hΔB, hΔV, hΔg⟩ := hD.top
  obtain ⟨Δ₀, hΔ₀B, hΔ₀V, hΔ₀g⟩ := hD.bottom
  obtain ⟨Δs, hΔsB, hΔsV, hΔsg⟩ := hD.seamTop
  -- the pairs of the bridge
  have hns : ∀ i, i ≤ a * q → ∀ k l : Fin 4, ∃ J, IsNearlySymmetric
      (range ∘ stepFamilies G.F (Ch.bridgeWave i) (Ch.bridgeWave (i + 1)) (Ch.bridgeCurve i)
        (Ch.bridgeCurve (i + 1)) k)
      (range ∘ stepFamilies G.F (Ch.bridgeWave i) (Ch.bridgeWave (i + 1)) (Ch.bridgeCurve i)
        (Ch.bridgeCurve (i + 1)) l) Bm V g J := fun i hi k l => by
    obtain ⟨Δi, e₁, e₂, e₃⟩ := hD.bridgeStep i (Nat.lt_succ_iff.2 hi) G.p
      ((Ch.bridge.step i (Nat.lt_succ_iff.2 hi)).far_notMem G.picture G.gap G.picture.base_mem)
      hD.base_mem
    rw [← e₁, ← e₂, ← e₃]
    exact Δi.exists_isNearlySymmetric.imp fun _ h => h k l
  have h₁ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (Ch.bridgeWave i) (Ch.bridgeCurve i)) Bm V g J := fun i hi => by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    exacts [hns i (Nat.lt_succ_iff.1 hi) 0 1, hns _ le_rfl 0 2]
  have h₂ : ∀ i ≤ a * q + 1, ∃ J, IsNearlySymmetric
      (range ∘ waveFamily G.F (Ch.bridgeWave i) (Ch.bridgeCurve i)) (range ∘ G.F.core) Bm V g J :=
    fun i hi => by
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      exacts [hns i (Nat.lt_succ_iff.1 hi) 1 3, hns _ le_rfl 2 3]
  have hk₃ := hns 0 (Nat.zero_le _) 0 3
  have hpair : ∀ k l : Fin 4,
      ∃ J, IsNearlySymmetric (range ∘ IsTwistedSystem.families G.F G.φ G.γ (G.δ Ch.c m 0) k)
        (range ∘ IsTwistedSystem.families G.F G.φ G.γ (G.δ Ch.c m 0) l) Bm V g J := fun k l => by
    rw [← hΔ₀B, ← hΔ₀V, ← hΔ₀g]
    exact Δ₀.exists_isNearlySymmetric.imp fun _ h => h k l
  have hk₁₀ := hpair 0 2
  have hk₂₀ := hpair 2 3
  have htop : waveFamily G.F (Ch.bridgeWave 0) (Ch.bridgeCurve 0) =
      fractionalFamily G.F (G.δ Ch.topShift m a) := by
    rw [Ch.bridge.wave_top, Ch.bridge.curve_top, waveFamily_translate]
  have hbottom : waveFamily G.F (Ch.bridgeWave (a * q + 1)) (Ch.bridgeCurve (a * q + 1)) =
      fractionalFamily G.F (G.δ Ch.c m 0) := by
    rw [Ch.bridge.wave_bottom, Ch.bridge.curve_bottom, waveFamily_translate]
  -- the hooks at the bottom
  have hN' : 0 < n + q * (m : ℤ) := by linarith [neg_abs_le n]
  have hNc : ((n + q * (m : ℤ)).natAbs : ℤ) = n + q * m := Int.natAbs_of_nonneg hN'.le
  choose hrange E hE using fun o : {l // l ∈ I} => hwin _ o.1 hNc (hI _ o.2).2.1 (hI _ o.2).2.2
  let ks : {l // l ∈ I} → Fin q := fun o => ⟨(o.1 % q).toNat, by
    have := Int.emod_nonneg o.1 hq.ne'
    have := Int.emod_lt_of_pos o.1 hq
    omega⟩
  have hks : ∀ o : {l // l ∈ I}, o.1 % (q : ℤ) = ((ks o : ℕ) : ℤ) := fun o =>
    (Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')).symm
  have hfin : Finite (Gen G.F.lower G.F.core) :=
    (finite_generators (Ch.bottomSystem.isCurveFamily 0) (Ch.bottomSystem.isCurveFamily 3)
      (Ch.bottomSystem.crosses 0 3 (by decide))).to_subtype
  choose N hN using fun o : {l // l ∈ I} => (finite_range fun v : Gen G.F.lower G.F.core =>
    (G.F.coreGrading Hb v.1 - o.1 / q).toNat).bddAbove
  choose θ₀ hθ₀ Oh hOh Q₁ Q₂ Q₃ hQ₁ hQ₂ hQ₃ hhook using fun o : {l // l ∈ I} =>
    (Ch.seam (ks o)).exists_seamHook ho hz hnm ham hcs hcs' hW hM hR hH₀ hHs hx₀ hcut (hrange o)
      (hks o) (sub_add_cancel _ _) (E o) (hE o) (Ch.seam_const _) (hD.seam_lower _)
      (hD.seam_core _) hk₃ (fun p hp => hD.seamStep _ p hp _ _ hD.wPoint_mem)
      (fun p hp => hD.seamStep_symm _ p hp _ _ hD.wPoint_mem) Δs hΔsB hΔsV hΔsg (N o).succ_pos
      (fun v => by exact_mod_cast Nat.lt_succ_of_le (hN o (mem_range_self v)))
      (hD.seam_injective _) hk₁₀ hk₂₀
  have hOh' : ⋂ o, Oh o ∈ 𝓝 (complexStructurePath (SymmetricProductSpace G.S (G.t + 1))) :=
    iInter_mem.2 hOh
  -- the generic sets
  obtain ⟨θc, hθc⟩ := Ch.bridge.exists_moveCorners Ch.bridge_const
  obtain ⟨Om, hOm, P₁, P₂, P₃, hP₁₂, hP₃, hmoves⟩ := Ch.bridge.exists_generic_levelBridge
    Ch.bridge_const hz ho Ch.topSystem Ch.bottomSystem hM hR hHδ hH₀ h₁ h₂ hk₃
    (fun i hi => hD.bridgeStep i hi G.p
      ((Ch.bridge.step i hi).far_notMem G.picture G.gap G.picture.base_mem) hD.base_mem)
    (fun i hi => hD.bridgeStep_symm i hi G.p _ hD.base_mem) hθc
    (fun i hi => hinj i hi (θc i) (hθc i hi)) hinj' 1 one_pos
  obtain ⟨E₁, E₂, E₃, hE₁, hE₂, hE₃, hends⟩ := G.exists_generic_levelEnds ho hz hc₀ Ch.le_half hm
    hnm hW Δ₀ (hΔ₀B.symm.subset hD.wPoint_mem)
  -- the condition of the bottom quadruple on plain paths, so that the kernel does not compare the
  -- diagrams of the top and the bottom
  obtain ⟨E₃', hE₃'⟩ : ∃ E : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
      Prop, E = E₃ := ⟨E₃, rfl⟩
  have hE₃g : HoldsForGenericPath hk₃ E₃' := by
    rw [hE₃']
    exact holdsForGenericPath_congr rfl rfl hΔ₀B hΔ₀V hΔ₀g hE₃
  let Ih := {l // l ∈ I} × ℕ × Fin 3
  refine ⟨Ch.topShift, Ch.topSystem, Hδ, ?_, hHδ, Δ, hΔB.symm.subset hD.wPoint_mem,
    Om ∩ ⋂ o, Oh o, inter_mem hOm hOh',
    fun i j _ J => (i = 0 → j = 2 → ∀ β, P₁ 0 β J) ∧ (i = 2 → j = 3 → ∀ β, P₂ 0 β J) ∧
      (i = 0 → j = 3 →
        (∀ o : Fin (a * q + 1), P₃ o J) ∧ E₃' J ∧ ∀ o : Ih, Q₃ o.1 o.2 J), ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ ((a * q : ℕ) : ℝ) * Ch.ξ :=
      mul_nonneg (Nat.cast_nonneg _) Ch.bridge.pos.le
    linarith [hwidth, Ch.bridge.pos]
  · -- the sets are generic
    intro i j hij
    by_cases e₀₂ : i = 0 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := e₀₂
      obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData 0 2 hij.ne).holdsForGenericPath_forall
        (P := P₁ 0) fun β => holdsForGenericPath_congr rfl (congrArg (range ∘ ·) htop) hΔB.symm
          hΔV.symm hΔg.symm (hP₁₂ 0 (Nat.zero_le _) β).1
      exact ⟨U, hU, hd, fun J hJ => ⟨fun _ _ => hUP J hJ, fun h => absurd h (by decide),
        fun _ h => absurd h (by decide)⟩⟩
    by_cases e₂₃ : i = 2 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := e₂₃
      obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData 2 3 hij.ne).holdsForGenericPath_forall
        (P := P₂ 0) fun β => holdsForGenericPath_congr (congrArg (range ∘ ·) htop) rfl hΔB.symm
          hΔV.symm hΔg.symm (hP₁₂ 0 (Nat.zero_le _) β).2
      exact ⟨U, hU, hd, fun J hJ => ⟨fun h => absurd h (by decide), fun _ _ => hUP J hJ,
        fun h => absurd h (by decide)⟩⟩
    by_cases e₀₃ : i = 0 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := e₀₃
      obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData 0 3 hij.ne).holdsForGenericPath_forall
        (ι := Fin (a * q + 1) ⊕ Option Ih)
        (P := Sum.elim (fun o : Fin (a * q + 1) => P₃ o) fun o => o.elim E₃' fun o => Q₃ o.1 o.2)
        fun o => by
          rcases o with o | _ | o
          exacts [holdsForGenericPath_congr rfl rfl hΔB.symm hΔV.symm hΔg.symm
              (hP₃ o (Nat.lt_succ_iff.1 o.2)),
            holdsForGenericPath_congr rfl rfl hΔB.symm hΔV.symm hΔg.symm hE₃g,
            holdsForGenericPath_congr rfl rfl hΔB.symm hΔV.symm hΔg.symm (hQ₃ o.1 o.2)]
      exact ⟨U, hU, hd, fun J hJ => ⟨fun _ h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ _ => ⟨fun o => hUP J hJ (Sum.inl o),
          hUP J hJ (Sum.inr none), fun o => hUP J hJ (Sum.inr (some o))⟩⟩⟩
    exact HS.holdsForGenericPath_of_forall _ fun J => ⟨fun a b => absurd ⟨a, b⟩ e₀₂,
      fun a b => absurd ⟨a, b⟩ e₂₃, fun a b => absurd ⟨a, b⟩ e₀₃⟩
  intro J hJ hkeep₂ A₂ C hCK hA l hl
  obtain ⟨o₀₂, p₀₂, s₀₂⟩ := hJ 0 2 (by decide)
  obtain ⟨o₂₃, p₂₃, s₂₃⟩ := hJ 2 3 (by decide)
  obtain ⟨o₀₃, p₀₃, s₀₃⟩ := hJ 0 3 (by decide)
  obtain ⟨g₃P, g₃E, g₃Q⟩ := s₀₃.2.2 rfl rfl
  have q₀₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J 0 2) := by
    rw [← hΔV, ← hΔg]
    exact p₀₂
  have q₂₃ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J 2 3) := by
    rw [← hΔV, ← hΔg]
    exact p₂₃
  have q₀₃ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (J 0 3) := by
    rw [← hΔV, ← hΔg]
    exact p₀₃
  -- the paths after the top
  let key : (Fin (a * q + 1) × Bool × Bool) ⊕ Bool ⊕ (Bool × Ih) → ℕ × Bool :=
    Sum.elim (fun e => ((e.1 : ℕ) + 1, e.2.1))
      (Sum.elim (fun e => (a * q + 1, e)) fun e => (a * q + 1, e.1))
  have hVopen : IsOpen V := hΔV ▸ (Δ.pairData (0 : Fin 4) 2 (by decide)).isOpen_nearDiagonal
  have hVdiag : SymmetricProductSpace.mk '' {p : Fin (G.t + 1) → G.S | ¬ Injective p} ⊆ V :=
    hΔV ▸ (Δ.pairData (0 : Fin 4) 2 (by decide)).diagonal_subset
  obtain ⟨Jp, hJp, hJpP⟩ := HS.exists_paths_of_common_data (g := g) hVopen hVdiag
    (inter_mem hOm hOh') key
    (P := Sum.elim (fun e => cond e.2.1 (P₂ ((e.1 : ℕ) + 1) e.2.2) (P₁ ((e.1 : ℕ) + 1) e.2.2))
      (Sum.elim (fun e => cond e E₂ E₁)
        fun e => cond e.1 (Q₂ e.2.1 e.2.2) (Q₁ e.2.1 e.2.2)))
    (a := Sum.elim (fun e => cond e.2.1
        (range ∘ waveFamily G.F (Ch.bridgeWave (e.1 + 1)) (Ch.bridgeCurve (e.1 + 1)))
        (range ∘ G.F.lower))
      (Sum.elim (fun e => cond e (range ∘ fractionalFamily G.F (G.δ Ch.c m 0))
        (range ∘ G.F.lower)) fun e => cond e.1 (range ∘ fractionalFamily G.F (G.δ Ch.c m 0))
          (range ∘ G.F.lower)))
    (b := Sum.elim (fun e => cond e.2.1 (range ∘ G.F.core)
        (range ∘ waveFamily G.F (Ch.bridgeWave (e.1 + 1)) (Ch.bridgeCurve (e.1 + 1))))
      (Sum.elim (fun e => cond e (range ∘ G.F.core)
        (range ∘ fractionalFamily G.F (G.δ Ch.c m 0))) fun e => cond e.1 (range ∘ G.F.core)
          (range ∘ fractionalFamily G.F (G.δ Ch.c m 0))))
    (B := fun _ => Bm)
    (fun e => by
      rcases e with ⟨i, _ | _, β⟩ | (_ | _) | ⟨_ | _, o⟩
      exacts [h₁ _ i.2, h₂ _ i.2, hk₁₀, hk₂₀, hk₁₀, hk₂₀])
    (fun e => by
      rcases e with ⟨i, _ | _, β⟩ | (_ | _) | ⟨_ | _, o⟩
      exacts [(hP₁₂ _ i.2 β).1, (hP₁₂ _ i.2 β).2,
        holdsForGenericPath_congr rfl rfl hΔ₀B hΔ₀V hΔ₀g hE₁,
        holdsForGenericPath_congr rfl rfl hΔ₀B hΔ₀V hΔ₀g hE₂, hQ₁ o.1 o.2, hQ₂ o.1 o.2])
  let Jl : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x :=
    fun i => if i = 0 then J 0 2 else Jp (i, false)
  let Jr : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x :=
    fun i => if i = 0 then J 2 3 else Jp (i, true)
  have hJl : ∀ i ≤ a * q + 1, Jl i ∈ Om ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Jl i) ∧ ∀ β, P₁ i β (Jl i) := by
    rintro (_ | i) hi
    · exact ⟨o₀₂.1, q₀₂, s₀₂.1 rfl rfl⟩
    · exact ⟨(hJp _).1.1, (hJp _).2, fun β =>
        hJpP (Sum.inl (⟨i, Nat.lt_of_succ_le hi⟩, false, β))⟩
  have hJr : ∀ i ≤ a * q + 1, Jr i ∈ Om ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Jr i) ∧ ∀ β, P₂ i β (Jr i) := by
    rintro (_ | i) hi
    · exact ⟨o₂₃.1, q₂₃, s₂₃.2.1 rfl rfl⟩
    · exact ⟨(hJp _).1.1, (hJp _).2, fun β =>
        hJpP (Sum.inl (⟨i, Nat.lt_of_succ_le hi⟩, true, β))⟩
  obtain ⟨F, hF, hmove⟩ := hmoves Jl Jr (J 0 3) o₀₃.1 q₀₃
    (fun i hi => g₃P ⟨i, Nat.lt_succ_iff.2 hi⟩) hJl hJr
  have e₁ : Jl (a * q + 1) = Jp (a * q + 1, false) := if_neg (Nat.succ_ne_zero _)
  have e₂ : Jr (a * q + 1) = Jp (a * q + 1, true) := if_neg (Nat.succ_ne_zero _)
  obtain ⟨hgood, hd₀, -, hFends⟩ := hends (Jl (a * q + 1)) (Jr (a * q + 1)) (J 0 3)
    (by rw [e₁]; show IsNearlySymmetricPathFor _ Δ₀.nearDiagonal Δ₀.metric _
        rw [hΔ₀V, hΔ₀g]; exact (hJp _).2)
    (by rw [e₂]; show IsNearlySymmetricPathFor _ Δ₀.nearDiagonal Δ₀.metric _
        rw [hΔ₀V, hΔ₀g]; exact (hJp _).2)
    (by show IsNearlySymmetricPathFor _ Δ₀.nearDiagonal Δ₀.metric _
        rw [hΔ₀V, hΔ₀g]; exact q₀₃)
    (by rw [e₁]; exact hJpP (Sum.inr (Sum.inl false)))
    (by rw [e₂]; exact hJpP (Sum.inr (Sum.inl true))) ((congrFun hE₃' _).mp g₃E)
  -- the families
  let o : {l // l ∈ I} := ⟨l, hl⟩
  obtain ⟨Fh, hFh, hhk⟩ := hhook o (Jl (a * q + 1)) (e₁ ▸ mem_iInter.1 (hJp _).1.2 o)
    (Jr (a * q + 1)) (e₂ ▸ mem_iInter.1 (hJp _).1.2 o) (J 0 3) (mem_iInter.1 o₀₃.2 o)
    (hJl _ le_rfl).2.1 (hJr _ le_rfl).2.1 q₀₃
    (fun i => e₁ ▸ hJpP (Sum.inr (Sum.inr (false, o, i))))
    (fun i => e₂ ▸ hJpP (Sum.inr (Sum.inr (true, o, i)))) fun i => g₃Q (o, i)
  obtain ⟨Lb, hLb⟩ := exists_family_forall hk₁₀ hk₂₀ (hJl _ le_rfl).2.1 (hJr _ le_rfl).2.1 q₀₃
    (ι := Option (Bool ⊕ Bool)) (F := fun o L => o.elim
      (∀ (s : ℤ) (r : Fin q), LevelTriangles.HasCounts (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ Ch.c m 0)) (range ∘ G.F.core) G.F.wPoint
        G.F.zPoint (G.F.coreGrading Hb) s (Jl (a * q + 1)) (Jr (a * q + 1)) (J 0 3) L
        (Ch.bottomSystem.secondCorner r))
      fun o => Sum.elim (fun β => F (a * q + 1) β) Fh o L) fun o => by
    have hFb : ∀ β, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ Ch.c m 0)) (range ∘ G.F.core) Bm V g
        (Jl (a * q + 1)) (Jr (a * q + 1)) (J 0 3) (F (a * q + 1) β) := fun β => by
      have h' := hF _ le_rfl β
      rw [hbottom] at h'
      exact h'
    rcases o with _ | β | β
    · rw [← hΔ₀B, ← hΔ₀V, ← hΔ₀g]
      intro τ hτ
      obtain ⟨hne, U, hU, hUd, hUF⟩ := hFends τ hτ
      exact ⟨hne, U, hU, hUd, fun L hL => (hUF L hL).2⟩
    · exact hFb β
    · exact hFh β
  have hcounts := hLb none
  have hmid : ∀ i, ∃ L' : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
      i ≤ a * q → ∀ β, F i β L' := fun i => by
    by_cases hi : i ≤ a * q
    · obtain ⟨L', hL'⟩ := exists_family_forall (h₁ i (hi.trans (Nat.le_succ _)))
        (h₂ i (hi.trans (Nat.le_succ _))) (hJl i (hi.trans (Nat.le_succ _))).2.1
        (hJr i (hi.trans (Nat.le_succ _))).2.1 q₀₃ (F := F i) (hF i (hi.trans (Nat.le_succ _)))
      exact ⟨L', fun _ => hL'⟩
    · exact ⟨Lb, fun h => absurd h hi⟩
  choose Lm hLm using hmid
  have hKf : ∀ i ≤ a * q + 1, ∀ β, F i β (update Lm (a * q + 1) Lb i) := fun i hi β => by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    · rw [update_of_ne hi.ne]
      exact hLm i (Nat.lt_succ_iff.1 hi) β
    · rw [Function.update_self]
      exact hLb (some (Sum.inl β))
  -- the class maps and the bridge
  have hdiff := G.differential_eq_minusDifferential hCK
  obtain ⟨gr, Ψ, δU, g₀, -, hkeep, -, hclass⟩ := G.exists_classMaps ho hz hc₀ Ch.le_half hm
    hnm hW hM hH₀ Δ₀ hgood (A := A) (κ := κ) (fun t _ r _ => hcounts _ r) hA hdiff
    (G.maslov_relative hCK) fun _ => rfl
  obtain ⟨M₂, g₂⟩ := exists_middleGrading G ho hz Ch.topSystem
  obtain ⟨gm, _, _, _, hS, hgm, -, hgl, -⟩ := hmove _ hKf
    (fun u => ((a + G.F.coreGrading Hb u.1.1 : ℤ) : ZMod m))
    (fun u => ((G.F.coreGrading Hb u.1.1 : ℤ) : ZMod m)) (fun _ _ => rfl) (fun _ _ => rfl) M₂ g₂ gr
    g₀ A κ
  have eJ₀ : Jl 0 = J 0 2 := if_pos rfl
  rw [eJ₀] at hS hgm
  have hmiddle := Ch.bottomSystem.coefficientsAt_middle_wPoint G (hd₀ 1)
  -- the hat homology of the label
  have hfinite : ∀ {c : ℝ} {a : ℕ}, IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ
      q n m a G.ε G.b c G.η G.φ G.γ (G.δ c m a) →
      Finite (Gen G.F.lower (fractionalFamily G.F (G.δ c m a))) := fun D =>
    (finite_generators (D.isCurveFamily 0) (D.isCurveFamily 2)
      (D.crosses 0 2 (by decide))).to_subtype
  have := hfinite Ch.topSystem
  have := hfinite Ch.bottomSystem
  have et : (l + q * κ) / (q : ℤ) = l / q + κ := Int.add_mul_ediv_left _ _ hq.ne'
  have hθ : θ₀ o = Ch.bottomSystem.secondCorner (ks o) := Subtype.ext <| by
    rw [hθ₀ o, ← Ch.bottomSystem.moveTuple_eq_secondCorner G.q_pos (ks o) (-a)]
    push_cast
    ring_nf
  have hb := hhk Lb (fun β => hLb (some (Sum.inr β))) hA hdiff _ (l + q * κ)
    (fun x => (add_left_inj _).trans (levelLabel_eq_iff hN' (hI l hl).1))
    (fun x y j => ((hclass (l + q * κ)).2.1 x y j).symm) (et ▸ (hclass (l + q * κ)).1)
    (hclass (l + q * κ)).2.2.1 fun x v j => by
      rw [(hclass (l + q * κ)).2.2.2.2 (ks o) (by rw [Int.add_mul_emod_self_left]; exact hks o),
        et, add_sub_cancel_right, hθ]
  refine (hatRank_colour hS (by norm_num) hgm hkeep₂
    (fun x y j hne => add_right_cancel (hkeep x y j
      (hmiddle x y (lt_of_twistedCoeff_ne_zero hne) ▸ hne)))
    (fun x y j hne => add_right_cancel (hgl x y j hne).1)
    (fun x => (add_left_inj (q * κ : ℤ)).symm) fun x y => ?_).trans
    (LinearEquiv.ofBijective _ hb).finrank_eq
  rw [hmiddle x.1 y.1 (by norm_num), constantPart_single, constantTerms,
    Finsupp.mapRange.addMonoidHom_apply, mapRange_apply]
  exact (((hclass (l + q * κ)).2.1 x y 0).trans (by rw [single_zero]; rfl)).symm

end FurtherTheorems.ZeroSurgery

end
