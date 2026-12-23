/-
The comparisons of all classes from targets of the levels.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.AlexanderLevel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FormulaOfComparisons
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelComparisons
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelKnotData
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelLeadGeometry
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelTargets
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelTwisted
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.LevelWindow
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedGradings

/-!
# The comparisons of the classes from targets of the levels

The numbers of a level fix the twisted system; at paths that are generic for its triangle, for the
target of its second map, for the diagram of the surgery and for the knot complex, the data of
every residue follow.  So the classes of the surgery compare with the cones at arbitrarily high
levels as soon as every level has targets.

Ozsváth and Szabó, *Knot Floer homology and integer surgeries*, Theorem 4.1; *Knot Floer homology
and rational surgeries*, Section 4.

## Main results

* `KnotFloer.SurgeryFormula.hasClassComparisons_of_targets`: the comparisons of all classes.
-/

open scoped Manifold ContDiff Topology Real ENNReal
open Set Filter Function Metric Manifold Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted FloerAnalysis.Diag
  HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {q : ℕ} {n : ℤ} {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ChartedSpace E3 Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- The numbers and bounds of one level give its data. -/
theorem hasLevelComparisons_of_numbers (G : SurgeryGeometry T q n) (hz : T.IsZeroFramed)
    (hn : n ≠ 0) (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o)
    {Hb : Fin (G.t + 1) → ℝ → ℝ} {M : Fin (G.t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ} {Hw : ℝ → ℝ}
    {H : Fin (G.t + 1) → ℝ → ℝ}
    (hW : IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
      G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H)
    (hM : G.F.IsBandLifts Hb M)
    (hHw : IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ) G.γ
      (M G.F.μ) R Hw)
    {κ : ℤ}
    (hκ : ∀ (M' A : ↥(torus (range ∘ G.F.lower) ∩ torus (range ∘ G.F.core)) → ℤ)
      (J : ℝ → ∀ x : SymmetricProductSpace G.S (G.t + 1),
        TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (G.t + 1) → ℂ) x)
      δ pieces F, IsKnotFilteredComplex (range ∘ G.F.lower) (range ∘ G.F.core) G.F.wPoint
        G.F.zPoint J K M' A δ pieces F → ∀ v, A v = G.F.coreGrading Hb v.1 + κ)
    {A₁ : AnalyticData G.knotPair} {A : AnalyticData G.surgeryPair}
    {H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι)
    {U₁ U₂ : Set Y} {j : G.S → Y}
    (hc : IsComplexHeegaardDiagram o (G.t + 1) 1 U₁ U₂
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ G.F.lower i)
      (fun i : Fin (G.t + 1 + 1 - 1) => j ∘ shiftedFamily G.F G.φ G.γ i) (fun _ => j G.p) j)
    (hK : IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint)
    (htargets : HasLevelTargets G M R Hb κ hc₁)
    {P : KnotComplex (G.knotDiagram A₁ hc₁).Generator → Prop}
    (hP : ∀ A₂ : AnalyticData G.knotPair,
      SurgeryFormula.HoldsForKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint P)
    {gr : (G.surgeryDiagram A hc).Generator → ℤ}
    (hgr : ∀ S, (G.surgeryDiagram A hc).IsRelativeGrading S gr) (N₁ : ℕ) :
    HasLevelComparisons G M Hw A₁ A hc₁ hc P gr κ N₁ := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have ho : T.PreservesOrientation (Manifold.sphereOrientation 3) := hY.2.1
  have hcore : Nonempty (Gen G.F.lower G.F.core) := G.nonempty_generator A₁ hc₁
  -- the bounds before the numbers
  have : Finite (Gen G.F.lower G.F.core) :=
    (finite_generators ((G.F.tripleW 0 0).isCurveFamily_curve 0)
      ((G.F.tripleW 0 0).isCurveFamily_curve 2)
      ((G.F.tripleW 0 0).transverse 0 2 (by decide))).to_subtype
  obtain ⟨Cb, hCb⟩ := Finite.exists_le fun v : Gen G.F.lower G.F.core =>
    |G.F.coreGrading Hb v.1|
  choose B₀ hB₀ using fun N => G.picture.exists_hasRadiusBound N
  set B : ℕ → ℤ := fun N => max (B₀ N) 0
  have hB : ∀ (N : ℕ) (c : ℝ) (m a : ℕ),
      IsTwistedSystem T G.φT (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ q n m a G.ε G.b c G.η G.φ
        G.γ (G.δ c m a) → HasRadiusBound G.F (G.δ c m a) G.p N (B N) :=
    fun N c m a D _ _ _ _ h h' e =>
    (hB₀ N D G.gap h h' e).imp (Icc_subset_Icc le_rfl (le_max_left _ _) ·)
      (Icc_subset_Icc le_rfl (le_max_left _ _) ·)
  obtain ⟨w, hw, Kj, htwisted⟩ := G.exists_twistedSide (IsBandLifts.of_frame hM) hHw
  obtain ⟨W, htargets⟩ := htargets
  obtain ⟨ν⟩ := exists_levelNumbers G.q_pos hn κ (Cb := Cb) (Kj := max Kj 0) (W := max W 0)
    ((abs_nonneg _).trans (hCb (Classical.choice hcore))) (le_max_right _ _) (le_max_right _ _)
    (fun N => le_max_right (B₀ N) 0) N₁
  have : NeZero ν.m := ⟨ν.size_pos.ne'⟩
  -- the system, its data and the generic sets
  obtain ⟨c, D, Hδ, hcw, hHδ, Δ, hmark, O₁, hO₁, S₁, hS₁, htarget⟩ :=
    htargets Cb (max Kj 0) (max W 0) B N₁ hCb hB
      ((abs_nonneg _).trans (hCb (Classical.choice hcore))) (fun N => le_max_right (B₀ N) 0)
      (le_max_left _ _) ν w hw
  set wt : Gen G.F.lower G.F.core × Fin q → ZMod ν.m :=
    fun u => ((ν.a + G.F.coreGrading Hb u.1.1 : ℤ) : ZMod ν.m)
  obtain ⟨O₂, hO₂, S₂, hS₂, htriangle⟩ := htwisted c ν.m ν.a hcw D Δ wt
  obtain ⟨k, M₀, A₀, δ₀, hall⟩ := exists_invariant_self (exists_knotComplex_model K)
  obtain ⟨A₂, hmarked, hnear, hmetric, O₃, hO₃, hknot⟩ :=
    G.exists_knotData D Δ hmark hc₁ (A₁ := A₁)
    (P := fun C => P C ∧ HasSphereColumn C ∧ HasSphereRow C) fun A₂ =>
      holdsForGenericPath_mono (FlavourLevels.holdsForGenericPath_and _ (hP A₂)
          (hall (G.knotDiagram A₂ hc₁) G.F.zPoint G.t.succ_pos hK)) fun J hJ =>
        ⟨hJ.1.1, fun C hC => ⟨hJ.1.2 C hC, (hJ.2.2 C hC).2.1, (hJ.2.2 C hC).2.2⟩⟩
  obtain ⟨A', -, -, -, hregular⟩ := G.exists_surgeryData D Δ
  -- the paths
  obtain ⟨J, hJ⟩ := HS.exists_paths Δ (inter_mem (inter_mem hO₁ hO₂) hO₃)
    (fun (e : Fin 4) i j h J => ![S₁ i j h J, S₂ i j h J,
      i = 0 → j = 3 → J ∈ O₃ → ∃ C : KnotComplex (G.knotDiagram A₁ hc₁).Generator,
        IsKnotComplex K (G.knotDiagram A₂ hc₁) G.F.zPoint J C ∧
          (P C ∧ HasSphereColumn C ∧ HasSphereRow C),
      i = 0 → j = 1 → FlavourLevels.IsPlusRegular A' J] e) fun e i j h => by
    fin_cases e
    · exact hS₁ i j h
    · exact hS₂ i j h
    · by_cases e' : i = 0 ∧ j = 3
      · obtain ⟨rfl, rfl⟩ := e'
        obtain ⟨U, hU, hd, hUP⟩ := hknot
        exact ⟨U, hU, hd, fun J hJ _ _ => hUP J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun _ a b => absurd ⟨a, b⟩ e'
    · by_cases e' : i = 0 ∧ j = 1
      · obtain ⟨rfl, rfl⟩ := e'
        obtain ⟨U, hU, hd, hUP⟩ := hregular
        exact ⟨U, hU, hd, fun J hJ _ _ => hUP J hJ⟩
      · exact HS.holdsForGenericPath_of_forall _ fun _ a b => absurd ⟨a, b⟩ e'
  obtain ⟨o₀₃, p₀₃, s₀₃⟩ := hJ 0 3 (by decide)
  obtain ⟨o₀₁, p₀₁, s₀₁⟩ := hJ 0 1 (by decide)
  obtain ⟨C, hCJ, hPC, hcol, hrow⟩ := s₀₃ 2 rfl rfl o₀₃.2
  obtain ⟨pieces, F, hCF⟩ := hCJ
  have hA : ∀ v, C.alexander v = G.F.coreGrading Hb v.1 + κ :=
    hκ C.maslov C.alexander (J 0 3) C.differential pieces F hCF
  obtain ⟨F₂, hF₂, hlevel⟩ := htarget J
    (fun i j h => ⟨(hJ i j h).1.1.1, (hJ i j h).2.1, (hJ i j h).2.2 0⟩) A₂ C
    (hasFlipEquivalence hcol hrow) hmarked hnear hmetric ⟨pieces, F, hCF⟩ hcol hrow hA
  -- the triangle
  obtain ⟨L, Jr, lev, hFL, hL, hin, hT, hsrc⟩ := htriangle J
    (fun i j h => ⟨(hJ i j h).1.1.2, (hJ i j h).2.1, (hJ i j h).2.2 1⟩) ν.N
    (ν.level_pos.trans_le ν.level_le) ν.level_le_left ν.left_add_le F₂ hF₂
  obtain ⟨τ₀, hτ⟩ := hL 0 2 3 (by decide) (by decide)
  obtain ⟨-, M₂, Me, -, g₂, g₃⟩ := G.exists_twistedGradings ho hz hn D
  -- the comparisons
  refine G.hasLevelComparisons_of_target D hW hM hHw hHδ hin hτ (fun v i => rfl) hT g₂ g₃
    (IsTwistedSystem.base_band_ne G.picture) (G.exists_degree_eq_sum_cores D ho)
    (G.exists_corner_arcs D Δ (IsBandLifts.of_frame hM) hHw hHδ) (hB ν.N c ν.m ν.a D) ν.right hCb
    hn ν.size_eq
    ν.le_level ν.level_pos ν.level_le ν.dvd_size hc₁ hc hPC hA (s₀₁ 3 rfl rfl)
    (G.sub_eq_of_isRelativeGrading hn hz hY hc hgr) hcore (Kj := max Kj 0)
    (fun x => by
      obtain ⟨e, he, hd⟩ := hsrc Hδ hHδ gr x
      exact ⟨e, he.trans (le_max_left _ _), hd⟩)
    (hB ν.n' c ν.m ν.a D) ν.left ν.right' ν.left' (le_max_right _ _) ν.window ν.window_top
    ν.window' ν.window_top' ν.turns_low ν.turns_high ν.turns_lt ν.lo_mem ν.lo_lt_hi ν.hi_mem
    ν.hi_lt ν.lo_le ν.le_hi ν.seen_low ν.degree_low ν.exact_low ν.seen_high ν.degree_high
    ν.exact_high (hlevel τ₀ _ hτ hFL wt (fun v i => rfl) _ _ _ _ hin _ _ hT M₂ Me g₂ g₃)

/-- **The comparisons of all classes from targets of the levels**, for either family of labels. -/
theorem hasClassComparisons_of_targets (hz : T.IsZeroFramed) (hn : n ≠ 0)
    (hY : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => n)
      (fun _ => (q : ℤ)) o) {s : ℕ → ℤ → ℤ} (hs : ∀ i k, s i k = ((i : ℤ) + n * k) / q)
    (htargets : ∀ (G : SurgeryGeometry T q n) (Hb H : Fin (G.t + 1) → ℝ → ℝ)
      (M : Fin (G.t + 1) → ℝ × ℝ → ℝ) (R : ℝ × ℝ → ℝ) (κ : ℤ),
      IsWindingData (G.F.band G.F.μ) G.F.lower G.F.core G.F.longFamily (G.F.level G.F.μ)
        G.F.μ G.F.s₀ (fun _ => id) G.F.map Hb H → G.F.IsBandLifts Hb M →
      (∀ Hw, Function.update H G.F.μ Hw = familyLifts G.F M Hw) →
      IsGapLift T (level G.collar ∘ G.Φ) G.F G.a₀ G.δ₀ G.σ G.η (M G.F.μ) R →
      (∃ Hw, IsFractionalLift G.F G.a₀ G.δ₀ q n G.ε G.b (fun j θ => G.b + turnLevel q n G.ε j θ)
        G.γ (M G.F.μ) R Hw) →
      ∀ (A₁ : AnalyticData G.knotPair) (H₁ H₂ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (ι : G.S → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (hc₁ : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) (G.t + 1) 1 H₁ H₂
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.lower i)
          (fun i : Fin (G.t + 1 + 1 - 1) => ι ∘ G.F.core i) (fun _ => ι G.F.wPoint) ι),
        IsSecondBasepoint K (G.knotDiagram A₁ hc₁) G.F.zPoint →
        HasLevelTargets G M R Hb κ hc₁) :
    HasClassComparisons T q n s o := by
  refine hasClassComparisons_of_levels hz hn hY hs fun G _ M R Hw hM₀ hR hHw => ?_
  obtain ⟨Hb, H, -, hW, hM, hH, -⟩ := G.exists_bandWindow hM₀ hR
  obtain ⟨κ, hκ⟩ := G.exists_alexanderShift hY.2.1 hW
  exact ⟨κ, fun A₁ A H₁ H₂ ι hc₁ U₁ U₂ j hc hK _ P hP gr hgr N₁ =>
    hasLevelComparisons_of_numbers G hz hn hY hW hM hHw hκ hc₁ hc hK
      (htargets G Hb H M R κ hW hM hH hR ⟨Hw, hHw⟩ A₁ H₁ H₂ ι hc₁ hK) hP hgr N₁⟩

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
