/-
The choices of data, paths and families of every level.
-/
import Canon.Lemmas.FloerAnalysis.HS.GenericChoice
import Canon.Lemmas.FloerAnalysis.TRI.FamilyTaming
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.BridgeSetting
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelBridge
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelEnds
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelHooks
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelKnotBounds
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelSetting
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelSweep
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelTargetExists
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.LevelTargets
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SeamClassMaps
import Canon.Lemmas.KnotFloer.SurgeryFormula.Proofs.SweepProducer
import Canon.Lemmas.KnotFloer.SurgeryFormula.SeamGeneric

/-!
# The targets of all levels

For the numbers of every level the chains of the level have common data with the small waves of
their injective moves and the diagrams of the sweeps.  At generic paths of these data the bridge
leaves generic families at each of its positions, and at its bottom one family also has the ends,
the counts, the hooks and the sweeps: so every level has its targets.

Ozsváth and Szabó, *Knot Floer homology and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.SurgeryGeometry.hasLevelTargets`: the targets of all levels.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag FloerAnalysis.FlavourLevels
  HeegaardFloer HeegaardFloer.CurveFamily KnotFloer Finsupp

open FloerAnalysis.Degeneration (Gen existsUnique_mult)

noncomputable section

namespace KnotFloer.SurgeryFormula

section Generic

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}

/-- A generic property of the paths of two families, read at equal families and data. -/
private theorem holdsForGenericPath_eq {a a' b b' : Fin d → Set S} {B' : Set S}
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

namespace SurgeryGeometry

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} (G : SurgeryGeometry T q n)

/-- **The Maslov grading less twice the Alexander grading is relative at `z`.** -/
private theorem maslov_sub_alexander_relative
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι}
    {A₂ : AnalyticData G.knotPair}
    {J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x}
    {C : KnotComplex (Gen G.F.lower G.F.core)}
    (hC : IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint J C) (v v' : Gen G.F.lower G.F.core)
    (φ : WhitneyClass (torus (range ∘ G.F.lower)) (torus (range ∘ G.F.core)) v.1 v'.1) (μ l : ℤ)
    (hμ : IsMaslovIndex (range ∘ G.F.lower) (range ∘ G.F.core) φ μ)
    (hl : IsClassMultiplicity (range ∘ G.F.lower) (range ∘ G.F.core) G.F.zPoint φ l) :
    C.maslov v - 2 * C.alexander v - (C.maslov v' - 2 * C.alexander v') = μ - 2 * l := by
  obtain ⟨k, hk, -⟩ := existsUnique_mult φ (WindingFrame.mid_mem_offCurves
    (G.F.notMem_lower (by norm_num)) (G.F.notMem_core (by norm_num) (by norm_num)) :
      G.F.wPoint ∈ offCurves (range ∘ G.F.lower) (range ∘ G.F.core))
  have h₁ := G.maslov_relative hC v v' φ μ k hμ hk
  obtain ⟨_, _, h⟩ := hC
  linarith [h.relative.2 v v' φ k l hk hl]

-- One choice serves the bridge, the ends, the hooks and the sweeps: the proof is one long chain
-- of `obtain`s over large dependent types.
set_option maxHeartbeats 800000 in
/-- **The targets of all levels.** -/
theorem hasLevelTargets [Fact (1 ≤ (3 : ℝ≥0∞))]
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed) (hn : n ≠ 0)
    {Hb H : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (hM : G.F.IsBandLifts Hb M) (hH : ∀ Hw, update H G.F.μ Hw = familyLifts G.F M Hw)
    (hR : IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
      (M G.F.μ) R Hw)
    (κ : ℤ) {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι) :
    HasLevelTargets G M R Hb κ hc₁ := by
  classical
  have : NeZero q := ⟨G.q_pos.ne'⟩
  obtain ⟨Bh, hhooks⟩ := G.exists_levelHooks ho hz hW hM hR hH
  obtain ⟨Bd, hBd, hdeg⟩ := G.exists_degreeBound (hc₁ := hc₁) ho Hb κ
  obtain ⟨_, hwindow⟩ := G.exists_windowData hW hM hR
  refine ⟨max (max Bh Bd) (Nat.card (Gen G.F.lower (shiftedFamily G.F G.φ G.γ))),
    fun Cb Kj W' Bs N₁ hCb hBs hCb₀ hBs₀ hW' ν _ w hw => ?_⟩
  have hW'₀ : 0 ≤ W' := hBd.trans ((le_max_right _ _).trans ((le_max_left _ _).trans hW'))
  have hN : 0 < ν.N := ν.level_pos.trans_le ν.level_le
  have ha : 0 < ν.a := hN.trans_le ν.level_le_left
  have hm : 0 < ν.m := ν.size_pos
  have hq1 : 1 ≤ q := G.q_pos
  have ham : ν.a < ν.m := by have := ν.left_add_le; omega
  have hnm : |n| < (q : ℤ) * ν.m := by
    have h1 := ν.right
    have h2 := hBs₀ ν.N
    have h3 : (ν.m : ℤ) ≤ q * ν.m := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hq1)
    have h4 : (0 : ℤ) ≤ ν.a := Int.natCast_nonneg _
    linarith [abs_nonneg n]
  have hroom : ν.a * q + q ≤ q * ν.m := by
    have : q * (ν.a + 1) ≤ q * ν.m := Nat.mul_le_mul_left _ ham
    linarith [this]
  have hqn : (q : ℤ) < n + q * ν.m := by
    have h₁ : (q : ℤ) * (2 * |n| + 2) ≤ q * ν.m := by
      refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg q)
      linarith [ν.right, hBs₀ ν.N, (Int.natCast_nonneg ν.a : (0 : ℤ) ≤ ν.a)]
    have h₂ : 1 * |n| ≤ (q : ℤ) * |n| :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hq1) (abs_nonneg n)
    linarith [neg_abs_le n, abs_nonneg n, (by exact_mod_cast hq1 : (1 : ℤ) ≤ q)]
  -- the chains and their common data
  obtain ⟨Ch, hwidth, hdata⟩ := G.exists_bridgeSetting ho hnm ha hroom hw
  obtain ⟨hc, hc', hcs, hcs'⟩ := Ch.shift_bounds
  have hc₀ : Ch.c < 0 := Ch.bridge.shift_neg
  obtain ⟨Hδ, -, hHδ, -, -, -⟩ := hwindow _ hc hc' ν.m ν.a ham hnm
  obtain ⟨H₀, -, hH₀, -, -, -⟩ := hwindow _ hc₀ Ch.le_half ν.m 0 hm hnm
  obtain ⟨ck, W, hck, hckcov, hckpt, hWf, hWC, hWk, hproducer⟩ :=
    Ch.exists_sweepProducer ho hqn hM hH₀
  obtain ⟨Bm, V, g, hD, hWB, hmeet, hcl, hJck, hinj, hinj'⟩ :=
    hdata ck hck hckcov hckpt hWf hWC hWk
  obtain ⟨Os, hOs, _, _, _, Sa, S₀, Sc, ⟨hSa, hS₀, hSc⟩, hsweeps⟩ :=
    hproducer Bm V g hD hWB hmeet hcl hJck
  obtain ⟨Δ, hΔB, hΔV, hΔg⟩ := hD.top
  obtain ⟨Δ₀, hΔ₀B, hΔ₀V, hΔ₀g⟩ := hD.bottom
  obtain ⟨Δs, hΔsB, hΔsV, hΔsg⟩ := hD.seamTop
  -- the pairs of the bridge
  have hns : ∀ i, i ≤ ν.a * q → ∀ k l : Fin 4, ∃ J, IsNearlySymmetric
      (range ∘ stepFamilies G.F (Ch.bridgeWave i) (Ch.bridgeWave (i + 1)) (Ch.bridgeCurve i)
        (Ch.bridgeCurve (i + 1)) k)
      (range ∘ stepFamilies G.F (Ch.bridgeWave i) (Ch.bridgeWave (i + 1)) (Ch.bridgeCurve i)
        (Ch.bridgeCurve (i + 1)) l) Bm V g J := fun i hi k l => by
    obtain ⟨Δi, e₁, e₂, e₃⟩ := hD.bridgeStep i (Nat.lt_succ_iff.2 hi) G.p
      ((Ch.bridge.step i (Nat.lt_succ_iff.2 hi)).far_notMem G.picture G.gap G.picture.base_mem)
      hD.base_mem
    rw [← e₁, ← e₂, ← e₃]
    exact Δi.exists_isNearlySymmetric.imp fun _ h => h k l
  have h₁ : ∀ i ≤ ν.a * q + 1, ∃ J, IsNearlySymmetric (range ∘ G.F.lower)
      (range ∘ waveFamily G.F (Ch.bridgeWave i) (Ch.bridgeCurve i)) Bm V g J := fun i hi => by
    rcases Nat.lt_or_eq_of_le hi with hi | rfl
    exacts [hns i (Nat.lt_succ_iff.1 hi) 0 1, hns _ le_rfl 0 2]
  have h₂ : ∀ i ≤ ν.a * q + 1, ∃ J, IsNearlySymmetric
      (range ∘ waveFamily G.F (Ch.bridgeWave i) (Ch.bridgeCurve i)) (range ∘ G.F.core) Bm V g J :=
    fun i hi => by
      rcases Nat.lt_or_eq_of_le hi with hi | rfl
      exacts [hns i (Nat.lt_succ_iff.1 hi) 1 3, hns _ le_rfl 2 3]
  have hk₃ := hns 0 (Nat.zero_le _) 0 3
  have hpair : ∀ {c : ℝ} {a : ℕ} {D : IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀
      G.σ q n ν.m a G.ε G.b c G.η G.φ G.γ (G.δ c ν.m a)}
      (Δ' : MultiAnalyticData (D.quadruple G.p (D.base_notMem G.picture G.gap))),
      Δ'.marked = Bm → Δ'.nearDiagonal = V → Δ'.metric = g → ∀ k l : Fin 4,
      ∃ J, IsNearlySymmetric (range ∘ IsTwistedSystem.families G.F G.φ G.γ (G.δ c ν.m a) k)
        (range ∘ IsTwistedSystem.families G.F G.φ G.γ (G.δ c ν.m a) l) Bm V g J :=
    fun Δ' e₁ e₂ e₃ k l => by
      rw [← e₁, ← e₂, ← e₃]
      exact Δ'.exists_isNearlySymmetric.imp fun _ h => h k l
  have hk₁₀ := hpair Δ₀ hΔ₀B hΔ₀V hΔ₀g 0 2
  have hk₂₀ := hpair Δ₀ hΔ₀B hΔ₀V hΔ₀g 2 3
  have htop : waveFamily G.F (Ch.bridgeWave 0) (Ch.bridgeCurve 0) =
      fractionalFamily G.F (G.δ Ch.topShift ν.m ν.a) := by
    rw [Ch.bridge.wave_top, Ch.bridge.curve_top, waveFamily_translate]
  have hbottom : waveFamily G.F (Ch.bridgeWave (ν.a * q + 1)) (Ch.bridgeCurve (ν.a * q + 1)) =
      fractionalFamily G.F (G.δ Ch.c ν.m 0) := by
    rw [Ch.bridge.wave_bottom, Ch.bridge.curve_bottom, waveFamily_translate]
  -- the generic sets
  obtain ⟨θc, hθc⟩ := Ch.bridge.exists_moveCorners Ch.bridge_const
  have hΔi := fun i (hi : i < ν.a * q + 1) => hD.bridgeStep i hi G.p
    ((Ch.bridge.step i hi).far_notMem G.picture G.gap G.picture.base_mem) hD.base_mem
  obtain ⟨Om, hOm, P₁, P₂, P₃, hP₁₂, hP₃, hmoves⟩ := Ch.bridge.exists_generic_levelBridge
    Ch.bridge_const hz ho Ch.topSystem Ch.bottomSystem hM hR hHδ hH₀ h₁ h₂ hk₃ hΔi
    (fun i hi => hD.bridgeStep_symm i hi G.p _ hD.base_mem) hθc
    (fun i hi => hinj i hi (θc i) (hθc i hi)) hinj' ν.N hN
  obtain ⟨E₁, E₂, E₃, hE₁, hE₂, hE₃, hends⟩ := G.exists_generic_levelEnds ho hz hc₀ Ch.le_half hm
    hnm hW Δ₀ (hΔ₀B.symm.subset hD.wPoint_mem)
  obtain ⟨Oh, hOh, Q₁, Q₂, Q₃, hQ₁, hQ₂, hQ₃, hhook⟩ := hhooks ν
    ((le_max_left _ _).trans ((le_max_left _ _).trans hW')) hCb₀ (hBs₀ _) hc₀ Ch.le_half hnm hcs
    hcs' ham Ch.seam Ch.seam_const hD.seam_lower hD.seam_core
    (fun k p hp => hD.seamStep k p hp _ _ hD.wPoint_mem)
    (fun k p hp => hD.seamStep_symm k p hp _ _ hD.wPoint_mem) Δs hΔsB hΔsV hΔsg hD.seam_injective
    hH₀ hk₁₀ hk₂₀ hk₃ Δ₀ hΔ₀B hΔ₀V hΔ₀g
  -- the condition of the bottom quadruple on plain paths and plain families, so that the kernel
  -- does not compare the diagrams of the top and the bottom
  obtain ⟨E₃', hE₃'⟩ : ∃ E : (ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x) →
      Prop, E = E₃ := ⟨E₃, rfl⟩
  have hE₃g : HoldsForGenericPath hk₃ E₃' := by
    rw [hE₃']
    exact holdsForGenericPath_eq rfl rfl hΔ₀B hΔ₀V hΔ₀g hE₃
  refine ⟨Ch.topShift, Ch.topSystem, Hδ, ?_, hHδ, Δ, hΔB.symm.subset hD.wPoint_mem, Om ∩ Oh ∩ Os,
    inter_mem (inter_mem hOm hOh) hOs,
    fun i j _ J => (i = 0 → j = 2 → ∀ β, P₁ 0 β J) ∧ (i = 2 → j = 3 → ∀ β, P₂ 0 β J) ∧
      (i = 0 → j = 3 →
        (∀ o : Fin (ν.a * q + 1), P₃ o J) ∧ E₃' J ∧ Sc J ∧ ∀ o, Q₃ o J), ?_, ?_⟩
  · have h0 : (0 : ℝ) ≤ ((ν.a * q : ℕ) : ℝ) * Ch.ξ :=
      mul_nonneg (Nat.cast_nonneg _) Ch.bridge.pos.le
    linarith [hwidth, Ch.bridge.pos]
  · -- the sets are generic
    intro i j hij
    by_cases e₀₂ : i = 0 ∧ j = 2
    · obtain ⟨rfl, rfl⟩ := e₀₂
      obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData 0 2 hij.ne).holdsForGenericPath_forall
        (P := P₁ 0) fun β => holdsForGenericPath_eq rfl (congrArg (range ∘ ·) htop) hΔB.symm
          hΔV.symm hΔg.symm (hP₁₂ 0 (Nat.zero_le _) β).1
      exact ⟨U, hU, hd, fun J hJ => ⟨fun _ _ => hUP J hJ, fun h => absurd h (by decide),
        fun _ h => absurd h (by decide)⟩⟩
    by_cases e₂₃ : i = 2 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := e₂₃
      obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData 2 3 hij.ne).holdsForGenericPath_forall
        (P := P₂ 0) fun β => holdsForGenericPath_eq (congrArg (range ∘ ·) htop) rfl hΔB.symm
          hΔV.symm hΔg.symm (hP₁₂ 0 (Nat.zero_le _) β).2
      exact ⟨U, hU, hd, fun J hJ => ⟨fun h => absurd h (by decide), fun _ _ => hUP J hJ,
        fun h => absurd h (by decide)⟩⟩
    by_cases e₀₃ : i = 0 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := e₀₃
      obtain ⟨U, hU, hd, hUP⟩ := (Δ.pairData 0 3 hij.ne).holdsForGenericPath_forall
        (ι := Fin (ν.a * q + 1) ⊕ Option (Option _))
        (P := Sum.elim (fun o : Fin (ν.a * q + 1) => P₃ o) fun o =>
          o.elim E₃' fun o => o.elim Sc Q₃) fun o => by
          rcases o with o | _ | _ | o
          exacts [holdsForGenericPath_eq rfl rfl hΔB.symm hΔV.symm hΔg.symm
              (hP₃ o (Nat.lt_succ_iff.1 o.2)),
            holdsForGenericPath_eq rfl rfl hΔB.symm hΔV.symm hΔg.symm hE₃g,
            holdsForGenericPath_eq rfl rfl hΔB.symm hΔV.symm hΔg.symm hSc,
            holdsForGenericPath_eq rfl rfl hΔB.symm hΔV.symm hΔg.symm (hQ₃ o)]
      exact ⟨U, hU, hd, fun J hJ => ⟨fun _ h => absurd h (by decide),
        fun h => absurd h (by decide), fun _ _ => ⟨fun o => hUP J hJ (Sum.inl o),
          hUP J hJ (Sum.inr none), hUP J hJ (Sum.inr (some none)),
          fun o => hUP J hJ (Sum.inr (some (some o)))⟩⟩⟩
    exact HS.holdsForGenericPath_of_forall _ fun J => ⟨fun a b => absurd ⟨a, b⟩ e₀₂,
      fun a b => absurd ⟨a, b⟩ e₂₃, fun a b => absurd ⟨a, b⟩ e₀₃⟩
  intro J hJ A₂ C hC hA₂B hA₂V hA₂g hCK hcol hrow hA
  obtain ⟨o₀₂, p₀₂, s₀₂⟩ := hJ 0 2 (by decide)
  obtain ⟨o₂₃, p₂₃, s₂₃⟩ := hJ 2 3 (by decide)
  obtain ⟨o₀₃, p₀₃, s₀₃⟩ := hJ 0 3 (by decide)
  obtain ⟨g₃P, g₃E, g₃S, g₃Q⟩ := s₀₃.2.2 rfl rfl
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
  let Ih := {t : ℤ // t ∈ Set.Ico ((n.natAbs : ℤ) * ν.aw) (n.natAbs * (ν.aw + (ν.k + n.sign))) ∧
    t < (n.natAbs : ℤ) * ν.hi} × ℕ × Fin 3
  let key : (Fin (ν.a * q + 1) × Bool × Bool) ⊕ (Bool × Bool) ⊕ (Bool × Ih) → ℕ × Bool :=
    Sum.elim (fun e => ((e.1 : ℕ) + 1, e.2.1))
      (Sum.elim (fun e => (ν.a * q + 1, e.1)) fun e => (ν.a * q + 1, e.1))
  have hVopen : IsOpen V := hΔV ▸ (Δ.pairData (0 : Fin 4) 2 (by decide)).isOpen_nearDiagonal
  have hVdiag : SymmetricProductSpace.mk '' {p : Fin (G.t + 1) → G.S | ¬ Injective p} ⊆ V :=
    hΔV ▸ (Δ.pairData (0 : Fin 4) 2 (by decide)).diagonal_subset
  obtain ⟨Jp, hJp, hJpP⟩ := HS.exists_paths_of_common_data (g := g) hVopen hVdiag
    (inter_mem (inter_mem hOm hOh) hOs) key
    (P := Sum.elim (fun e => cond e.2.1 (P₂ ((e.1 : ℕ) + 1) e.2.2) (P₁ ((e.1 : ℕ) + 1) e.2.2))
      (Sum.elim (fun e => cond e.1 (cond e.2 E₂ S₀) (cond e.2 E₁ Sa))
        fun e => cond e.1 (Q₂ e.2) (Q₁ e.2)))
    (a := Sum.elim (fun e => cond e.2.1
        (range ∘ waveFamily G.F (Ch.bridgeWave (e.1 + 1)) (Ch.bridgeCurve (e.1 + 1)))
        (range ∘ G.F.lower))
      (Sum.elim (fun e => cond e.1 (range ∘ fractionalFamily G.F (G.δ Ch.c ν.m 0))
        (range ∘ G.F.lower)) fun e => cond e.1 (range ∘ fractionalFamily G.F (G.δ Ch.c ν.m 0))
          (range ∘ G.F.lower)))
    (b := Sum.elim (fun e => cond e.2.1 (range ∘ G.F.core)
        (range ∘ waveFamily G.F (Ch.bridgeWave (e.1 + 1)) (Ch.bridgeCurve (e.1 + 1))))
      (Sum.elim (fun e => cond e.1 (range ∘ G.F.core)
        (range ∘ fractionalFamily G.F (G.δ Ch.c ν.m 0))) fun e => cond e.1 (range ∘ G.F.core)
          (range ∘ fractionalFamily G.F (G.δ Ch.c ν.m 0))))
    (B := fun _ => Bm)
    (fun e => by
      rcases e with ⟨i, _ | _, β⟩ | ⟨_ | _, b⟩ | ⟨_ | _, o⟩
      exacts [h₁ _ i.2, h₂ _ i.2, hk₁₀, hk₂₀, hk₁₀, hk₂₀])
    (fun e => by
      rcases e with ⟨i, _ | _, β⟩ | ⟨_ | _, _ | _⟩ | ⟨_ | _, o⟩
      exacts [(hP₁₂ _ i.2 β).1, (hP₁₂ _ i.2 β).2, hSa,
        holdsForGenericPath_eq rfl rfl hΔ₀B hΔ₀V hΔ₀g hE₁, hS₀,
        holdsForGenericPath_eq rfl rfl hΔ₀B hΔ₀V hΔ₀g hE₂, hQ₁ o, hQ₂ o])
  let Jl : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x :=
    fun i => if i = 0 then J 0 2 else Jp (i, false)
  let Jr : ℕ → ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x :=
    fun i => if i = 0 then J 2 3 else Jp (i, true)
  have hJl : ∀ i ≤ ν.a * q + 1, Jl i ∈ Om ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Jl i) ∧
      ∀ β, P₁ i β (Jl i) := by
    rintro (_ | i) hi
    · exact ⟨o₀₂.1.1, q₀₂, s₀₂.1 rfl rfl⟩
    · exact ⟨(hJp _).1.1.1, (hJp _).2, fun β =>
        hJpP (Sum.inl (⟨i, Nat.lt_of_succ_le hi⟩, false, β))⟩
  have hJr : ∀ i ≤ ν.a * q + 1, Jr i ∈ Om ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (Jr i) ∧
      ∀ β, P₂ i β (Jr i) := by
    rintro (_ | i) hi
    · exact ⟨o₂₃.1.1, q₂₃, s₂₃.2.1 rfl rfl⟩
    · exact ⟨(hJp _).1.1.1, (hJp _).2, fun β =>
        hJpP (Sum.inl (⟨i, Nat.lt_of_succ_le hi⟩, true, β))⟩
  obtain ⟨F, hF, hmove⟩ := hmoves Jl Jr (J 0 3) o₀₃.1.1 q₀₃
    (fun i hi => g₃P ⟨i, Nat.lt_succ_iff.2 hi⟩) hJl hJr
  have e₁ : Jl (ν.a * q + 1) = Jp (ν.a * q + 1, false) := if_neg (Nat.succ_ne_zero _)
  have e₂ : Jr (ν.a * q + 1) = Jp (ν.a * q + 1, true) := if_neg (Nat.succ_ne_zero _)
  obtain ⟨hgood, hd₀, hd₃, hFends⟩ := hends (Jl (ν.a * q + 1)) (Jr (ν.a * q + 1)) (J 0 3)
    (by rw [e₁]; show IsNearlySymmetricPathFor _ Δ₀.nearDiagonal Δ₀.metric _
        rw [hΔ₀V, hΔ₀g]; exact (hJp _).2)
    (by rw [e₂]; show IsNearlySymmetricPathFor _ Δ₀.nearDiagonal Δ₀.metric _
        rw [hΔ₀V, hΔ₀g]; exact (hJp _).2)
    (by show IsNearlySymmetricPathFor _ Δ₀.nearDiagonal Δ₀.metric _
        rw [hΔ₀V, hΔ₀g]; exact q₀₃)
    (by rw [e₁]; exact hJpP (Sum.inr (Sum.inl (false, true))))
    (by rw [e₂]; exact hJpP (Sum.inr (Sum.inl (true, true)))) ((congrFun hE₃' _).mp g₃E)
  -- the families
  obtain ⟨K₀, hK₀⟩ := Δ.exists_isNearlySymmetric
  refine ⟨fun L => ∀ β, F 0 β L, ?_, fun τ₀ L hL hF₀ wt hwt L₁ L₃ L₄ Jr₀ hin Ω _ tie hT M₂ Me g₂
    g₃ => ?_⟩
  · refine holdsForGenericTriangleFamily_forall (hK₀ 0 2).1 (hK₀ 2 3).1 p₀₂ p₂₃ p₀₃ fun β => ?_
    have h' := hF 0 (Nat.zero_le _) β
    rw [htop, ← hΔB, ← hΔV, ← hΔg] at h'
    exact h'
  obtain ⟨Fs, hFs, hsw⟩ := hsweeps (Jl (ν.a * q + 1)) (e₁ ▸ (hJp _).1.2) (Jr (ν.a * q + 1))
    (e₂ ▸ (hJp _).1.2) (J 0 3) o₀₃.2 (hJl _ le_rfl).2.1 (hJr _ le_rfl).2.1 q₀₃
    (e₁ ▸ hJpP (Sum.inr (Sum.inl (false, false))))
    (e₂ ▸ hJpP (Sum.inr (Sum.inl (true, false)))) g₃S
  obtain ⟨Lb, hLb, hhk⟩ := hhook (Jl (ν.a * q + 1)) (e₁ ▸ (hJp _).1.1.2) (Jr (ν.a * q + 1))
    (e₂ ▸ (hJp _).1.1.2) (J 0 3) o₀₃.1.2 (hJl _ le_rfl).2.1 (hJr _ le_rfl).2.1 q₀₃
    (fun o => e₁ ▸ hJpP (Sum.inr (Sum.inr (false, o))))
    (fun o => e₂ ▸ hJpP (Sum.inr (Sum.inr (true, o)))) g₃Q
    (fun L => ∀ o : Option (Option (Bool ⊕ _)), o.elim
      (∃ τ, IsTriangleFamily (range ∘ G.F.lower)
        (range ∘ fractionalFamily G.F (G.δ Ch.c ν.m 0)) (range ∘ G.F.core) Bm
        V g (Jl (ν.a * q + 1)) (Jr (ν.a * q + 1)) (J 0 3) τ L)
      fun o => o.elim
        ((∀ N : ℕ, TriangleEnds (baseValue N) G.F.lower
            (fractionalFamily G.F (G.δ Ch.c ν.m 0)) G.F.core (twistedPoints G.F G.p)
            (Jl (ν.a * q + 1)) (Jr (ν.a * q + 1)) (J 0 3) L) ∧
          ∀ (s : ℤ) (r : Fin q), LevelTriangles.HasCounts (range ∘ G.F.lower)
            (range ∘ fractionalFamily G.F (G.δ Ch.c ν.m 0)) (range ∘ G.F.core) G.F.wPoint
            G.F.zPoint (G.F.coreGrading Hb) s (Jl (ν.a * q + 1)) (Jr (ν.a * q + 1)) (J 0 3) L
            (Ch.bottomSystem.secondCorner r))
        fun o => Sum.elim (fun β => F (ν.a * q + 1) β) Fs o L)
    (by
      obtain ⟨Ka, hKa⟩ := hk₁₀
      obtain ⟨Kb, hKb⟩ := hk₂₀
      refine holdsForGenericTriangleFamily_forall hKa.1 hKb.1 (hJl _ le_rfl).2.1
        (hJr _ le_rfl).2.1 q₀₃ fun o => ?_
      have hFb : ∀ β, HoldsForGenericTriangleFamily (range ∘ G.F.lower)
          (range ∘ fractionalFamily G.F (G.δ Ch.c ν.m 0)) (range ∘ G.F.core) Bm
          V g (Jl (ν.a * q + 1)) (Jr (ν.a * q + 1)) (J 0 3)
          (F (ν.a * q + 1) β) := fun β => by
        have h' := hF _ le_rfl β
        rw [hbottom] at h'
        exact h'
      rcases o with _ | _ | β | i
      · exact fun τ hτ => ⟨(hFb false τ hτ).1, univ, IsGδ.univ, dense_univ,
          fun L _ => ⟨τ, L.2⟩⟩
      · rw [← hΔ₀B, ← hΔ₀V, ← hΔ₀g]
        exact hFends
      · exact hFb β
      · exact hFs i)
  obtain ⟨τb, hτb⟩ := hLb none
  obtain ⟨htends, hcounts⟩ := hLb (some none)
  have hmid : ∀ i, ∃ L' : ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x,
      i ≤ ν.a * q → ∀ β, F i β L' := fun i => by
    by_cases hi : i ≤ ν.a * q
    · obtain ⟨L', hL'⟩ := exists_family_forall (h₁ i (hi.trans (Nat.le_succ _)))
        (h₂ i (hi.trans (Nat.le_succ _))) (hJl i (hi.trans (Nat.le_succ _))).2.1
        (hJr i (hi.trans (Nat.le_succ _))).2.1 q₀₃ (F := F i) (hF i (hi.trans (Nat.le_succ _)))
      exact ⟨L', fun _ => hL'⟩
    · exact ⟨L, fun h => absurd h hi⟩
  choose Lm hLm using hmid
  let Kf : ℕ → ℂ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
      TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x :=
    fun i => if i = 0 then L else if i = ν.a * q + 1 then Lb else Lm i
  have hKf : ∀ i ≤ ν.a * q + 1, ∀ β, F i β (Kf i) := by
    intro i hi β
    simp only [Kf]
    split_ifs with h0 h1
    · subst h0; exact hF₀ β
    · subst h1; exact hLb (some (some (Sum.inl β)))
    · exact hLm i (by omega) β
  -- the knot
  set A : ℤ := (n.natAbs : ℤ) * ν.aw - q * κ
  have hAκ : A + q * κ = (n.natAbs : ℤ) * ν.aw := sub_add_cancel _ _
  have hfin := fun s r => (hcounts s r).finite_discs.2.2
  have hdiff := G.differential_eq_minusDifferential hCK
  have hmas := G.maslov_relative hCK
  have hcount := G.count_wPoint_eq hCK (hfin 0 ⟨0, G.q_pos⟩)
  have hnn := fun s r => (hcounts s r).nonneg_discs.2.2
  -- the labels and the class maps
  let lab₀ : Gen G.F.lower (fractionalFamily G.F (G.δ Ch.c ν.m 0)) → ℤ := fun x =>
    levelLabel q (n + q * ν.m) A (fractionalFamily G.F (G.δ Ch.c ν.m 0))
      (familyLifts G.F M H₀) x.1 + q * κ
  obtain ⟨gr, Ψ, δU, g₀, hbgr, hkeep, hsq, hclass⟩ := G.exists_classMaps ho hz hc₀ Ch.le_half hm
    hnm hW hM hH₀ Δ₀ hgood (A := A) (κ := κ) (fun t _ r _ => hcounts _ r) hA hdiff hmas
    (lab := lab₀) fun _ => rfl
  -- the bridge
  let wt₀ : Gen G.F.lower G.F.core × Fin q → ZMod ν.m := fun u =>
    ((G.F.coreGrading Hb u.1.1 : ℤ) : ZMod ν.m)
  obtain ⟨gm, km, Hs, σ₂, hS, hgm, hkm, hgl, hkl⟩ :=
    hmove Kf hKf _ wt₀ hwt (fun _ _ => rfl) M₂ g₂ gr g₀ A κ
  have eK₀ : Kf 0 = L := if_pos rfl
  have eK₁ : Kf (ν.a * q + 1) = Lb := (if_neg (Nat.succ_ne_zero _)).trans (if_pos rfl)
  have eJ₀ : Jl 0 = J 0 2 := if_pos rfl
  rw [eK₀, eK₁, eJ₀] at hS
  rw [eJ₀] at hgm
  -- the degree of the knot and the hooks
  obtain ⟨σ, hσ⟩ := G.exists_maslov_eq ho hCK Me g₃
  have hBd' : Bd ≤ (ν.N : ℤ) := ((le_max_right _ _).trans ((le_max_left _ _).trans hW')).trans
    ν.bound_le_level
  obtain ⟨hhigh, hlow⟩ := hhk hA hdiff (lab := lab₀) (fun _ => rfl) (Ψ := Ψ) (δU := δU)
    (fun t => (hclass t).2.1) (fun t _ r _ => hcounts _ r)
    (fun t r hr => (hclass t).2.2.2.2 r hr) (fun t => (hclass t).1) (fun t => (hclass t).2.2.1)
  have hL' : IsTriangleFamily
      (range ∘ (Ch.bottomSystem.quadruple G.p
        (Ch.bottomSystem.base_notMem G.picture G.gap)).curve 0)
      (range ∘ (Ch.bottomSystem.quadruple G.p
        (Ch.bottomSystem.base_notMem G.picture G.gap)).curve 2)
      (range ∘ (Ch.bottomSystem.quadruple G.p
        (Ch.bottomSystem.base_notMem G.picture G.gap)).curve 3) Δ₀.marked Δ₀.nearDiagonal
      Δ₀.metric (Jl (ν.a * q + 1)) (Jr (ν.a * q + 1)) (J 0 3) τb Lb := by
    rw [hΔ₀B, hΔ₀V, hΔ₀g]
    exact hτb
  -- the sweeps
  have hsweep := G.exists_levelSweep ν hn Ch.bottomSystem hM hH₀ hL' (htends ν.N)
    (wt₀ := wt₀) (fun _ _ => rfl) hCb (hBs ν.N _ _ _ Ch.bottomSystem) (lab₀ := lab₀)
    (fun _ => rfl) hkeep hA (Ψ := Ψ)
    (fun x v j r hr => (hclass _).2.2.2.2 r hr ⟨x, rfl⟩ v j)
    fun r r' hr => hsw Lb (fun i => hLb (some (some (Sum.inr i)))) r r' hr ν.N
      (Mw := C.maslov) (Mz := fun v => C.maslov v - 2 * C.alexander v)
      (fun v v' φ μ k hμ hk => (G.maslov_relative hCK v v' φ μ k hμ hk).symm)
      (G.maslov_sub_alexander_relative hCK)
  have : Finite (Gen G.F.lower (shiftedFamily G.F G.φ G.γ)) :=
    (finite_generators (Ch.topSystem.isCurveFamily 0) (Ch.topSystem.isCurveFamily 1)
      (Ch.topSystem.crosses 0 1 (by decide))).to_subtype
  refine G.nonempty_levelTarget ν hn hW'₀ Ch.topSystem Ch.bottomSystem hW hM hHw hHδ hH₀ hin hL hL'
    (hd₀ ν.N) (htends ν.N) hwt (fun _ _ => rfl) hCb (hBs ν.N _ _ _ Ch.topSystem)
    (hBs ν.N _ _ _ Ch.bottomSystem) ((le_max_right _ _).trans hW') hT (lab₀ := lab₀)
    (fun _ => rfl) hbgr hkeep hsq hC (fun t => (hclass t).1) (fun t => (hclass t).2.1)
    (fun t => (hclass t).2.2.1) (fun t => (hclass t).2.2.2.1)
    (fun x v j r hr => (hclass _).2.2.2.2 r hr ⟨x, rfl⟩ v j) hhigh hlow hcount
    (cz := DiscLevels.count G.F.lower G.F.core G.F.zPoint (J 0 3))
    (fun _ _ _ hj => DiscLevels.count_of_neg _ _ hj)
    (G.count_zPoint_eq hCK (hfin 0 ⟨0, G.q_pos⟩) (hnn 0 ⟨0, G.q_pos⟩))
    (hdeg A₂ (J 0 3) C hCK hA ν.N hBd') hσ hcol hrow hsweep hS hgm hkm hgl hkl

end SurgeryGeometry

end KnotFloer.SurgeryFormula

end
