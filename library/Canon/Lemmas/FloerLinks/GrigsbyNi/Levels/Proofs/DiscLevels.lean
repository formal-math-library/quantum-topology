/-
The levels of the resolution of a straight pair as discs.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.Discs
import Canon.Lemmas.FloerLinks.GrigsbyNi.Levels.Proofs.ReducedEdge
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.SheetMul

/-!
# The levels of the resolution of a straight pair

For a reduced straight pair with Euler bounds adding up to at most `2 k (n - 1)` and a small
window, every whole level of a level map has in the closed unit cylinder a part of Euler
characteristic one that is horizontal near the side and crossed once by every core: the levels are
discs.

## Main definitions

* `FloerLinks.GrigsbyNi.LiftedExterior.IsDiscLevels`

## Main results

* `FloerLinks.GrigsbyNi.LiftedExterior.IsStraightPair.exists_isDiscLevels`
* `FloerLinks.GrigsbyNi.LiftedExterior.IsDiscLevels.mem_of_path`
-/

noncomputable section

open Set Metric Function Topology Filter Real
open scoped Manifold ContDiff

namespace FloerLinks

namespace GrigsbyNi

open Canon Canon.Sutured Manifold3.DoubleSum

namespace LiftedExterior

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {n : ℕ}
  (X : LiftedExterior N n) {φ ψ : N → ℂ} {k a b : ℕ} {ε : ℤ} {w : ℝ} {G : ℂ × ℝ → ℝ}

/-- Parts `A m` of the whole levels of `G` in the closed unit cylinder: compact, connected, open
in the level, regular, of Euler characteristic one, horizontal rings at evenly spaced heights near
the side, each crossed once by every core. -/
structure IsDiscLevels (k : ℕ) (G : ℂ × ℝ → ℝ) (A : ℤ → Set (ℂ × ℝ)) : Prop where
  subset : ∀ m, A m ⊆ {p | ‖p.1‖ ≤ 1 ∧ G p = m}
  isCompact : ∀ m, IsCompact (A m)
  exists_isOpen : ∀ m : ℤ, ∃ W, IsOpen W ∧ A m = {p | ‖p.1‖ ≤ 1 ∧ G p = m} ∩ W
  isConnected : ∀ m, IsConnected (A m)
  fderiv_ne_zero : ∀ m, ∀ p ∈ A m, fderiv ℝ G p ≠ 0
  hasEulerChar : ∀ m, HasEulerChar (A m) 1
  contDiff : ContDiff ℝ ∞ G
  ring : ∃ r < (1 : ℝ), ∃ c : ℝ, X.radius < r ∧
    (∀ (z : ℂ) (t : ℝ), r ≤ ‖z‖ → G (z, t) = 2 * k * t + c) ∧
    ∀ (m : ℤ) (p : ℂ × ℝ), r ≤ ‖p.1‖ → ‖p.1‖ ≤ 1 → G p = m → p ∈ A m
  core : ∀ i (m : ℤ) (s : ℝ), X.tube i (s, 0) ∈ A m ↔ G (X.tube i (s, 0)) = m

namespace IsDiscLevels

variable {X} {A : ℤ → Set (ℂ × ℝ)} (hA : X.IsDiscLevels k G A)
include hA

/-- A path of a level in the closed unit cylinder that starts at the side stays in the disc. -/
theorem mem_of_path {m : ℤ} {f : ℝ → ℂ × ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfm : ∀ s ∈ Icc (0 : ℝ) 1, ‖(f s).1‖ ≤ 1 ∧ G (f s) = m)
    (h0 : ‖(f 0).1‖ = 1) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : f s ∈ A m := by
  obtain ⟨W, hW, hAW⟩ := hA.exists_isOpen m
  set F := {p : ℂ × ℝ | ‖p.1‖ ≤ 1 ∧ G p = m}
  have hG : Continuous G := hA.contDiff.continuous
  have hFc : IsClosed F :=
    (isClosed_le continuous_fst.norm continuous_const).inter (isClosed_eq hG continuous_const)
  by_contra hn
  obtain ⟨r, hr, c, -, -, hring⟩ := hA.ring
  have hf0 : f 0 ∈ A m :=
    hring m _ (h0.symm ▸ hr.le) h0.le (hfm 0 ⟨le_rfl, zero_le_one⟩).2
  obtain ⟨p, -, hp, hp'⟩ := isPreconnected_closed_iff.1 (isPreconnected_Icc.image f hf)
    (A m) (F ∩ Wᶜ) (hA.isCompact m).isClosed (hFc.inter hW.isClosed_compl)
    (by
      rintro _ ⟨u, hu, rfl⟩
      by_cases h : f u ∈ W
      · exact Or.inl (hAW.superset ⟨hfm u hu, h⟩)
      · exact Or.inr ⟨hfm u hu, h⟩)
    ⟨f 0, mem_image_of_mem f ⟨le_rfl, zero_le_one⟩, hf0⟩
    ⟨f s, mem_image_of_mem f hs, hfm s hs, fun h => hn (hAW.superset ⟨hfm s hs, h⟩)⟩
  exact hp'.2 (hAW.subset hp).2

end IsDiscLevels

variable {X} [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The filled levels of a resolution with small Euler bound are discs. -/
theorem IsLevelMap.isDiscLevels (hG : X.IsLevelMap φ ψ k w G) (hk : 0 < k)
    (hN : IsOrientableManifold 3 N) (hZ : IsSideSheet X.side (resolved w φ ψ)) {c : ℕ}
    (hc : EulerBound (sheet X.side (resolved w φ ψ)) c)
    (hcn : (c : ℤ) ≤ 2 * k * ((n : ℤ) - 1)) :
    X.IsDiscLevels k G (X.filledPart φ ψ w G) := by
  obtain ⟨r, hr, c₀, hrr, hlin⟩ := hG.outer
  exact ⟨X.filledPart_subset φ ψ w G, hG.isCompact_filledPart hk hZ,
    hG.exists_isOpen_filledPart hk hZ, hG.isConnected_filledPart hk hZ,
    fun m p hp => hG.fderiv_ne_zero hZ hp,
    fun m => hG.hasEulerChar_filledPart hk hZ (hG.hasEulerChar_mainPart hZ hk hN hc hcn m),
    hG.contDiff, ⟨r, hr, c₀, hrr, hlin,
      fun m p h1 h2 h3 => Or.inr ⟨(hrr.trans_le h1).le, h2, h3⟩⟩,
    fun i m s => X.core_mem_filledPart_iff φ ψ w G m i s⟩

/-- **The levels of a straight pair are discs**: with Euler bounds adding up to at most
`2 k (n - 1)` a straight pair can be reduced so that for every small window the levels of every
level map are discs. -/
theorem IsStraightPair.exists_isDiscLevels (hN : IsOrientableManifold 3 N)
    (h : X.IsStraightPair φ ψ k ε)
    (hjoin : ∀ φ' ψ' e, X.IsStraightPair φ' ψ' k e → X.IsJoined φ' ψ')
    (ha : EulerBound (sheet X.side φ) a) (hb : EulerBound (sheet X.side ψ) b)
    (hab : (a : ℤ) + b ≤ 2 * k * ((n : ℤ) - 1)) :
    ∃ φ' ψ' : N → ℂ, X.IsStraightPair φ' ψ' k ε ∧ ∃ w₀ > (0 : ℝ), ∀ w ∈ Ioo 0 w₀,
      IsWindow w ∧ ∀ G, X.IsLevelMap φ' ψ' k w G →
        X.IsDiscLevels k G (X.filledPart φ' ψ' w G) := by
  obtain ⟨φ', ψ', hs, ha', hb', hr, hr'⟩ := h.exists_isReduced hN hjoin ha hb
  obtain ⟨ε₀, hε₀, hres⟩ := hr.exists_eulerBound_resolved hr' hN hs.isCrossing ha' hb'
  refine ⟨φ', ψ', hs, min ε₀ (1 / 40), lt_min hε₀ (by norm_num), fun w hw =>
    ⟨⟨hw.1, (hw.2.trans_le (min_le_right _ _)).le⟩, fun G hG => ?_⟩⟩
  obtain ⟨hZ, hc⟩ := hres w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  exact hG.isDiscLevels hs.pos hN hZ hc (by push_cast; exact hab)

end LiftedExterior

end GrigsbyNi

end FloerLinks

end
