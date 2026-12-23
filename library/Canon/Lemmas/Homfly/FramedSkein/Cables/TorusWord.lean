/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.LoopBands
import Canon.Lemmas.Homfly.FramedSkein.Spanning.ConfLoopClosure
import Canon.Lemmas.Braid.ClosedBraid.TorusKnot
import Canon.Lemmas.Homfly.FramedSkein.CoreFraming
import Canon.Lemmas.Homfly.FramedSkein.Cables.Writhe
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.CrossingWord

/-!
# The torus loops with one twist as closed braids

The loop of `m` strands on a circle of the half-plane which advance by one step in a turn is the
closed braid of all generators in decreasing order.  Closed braids of conjugate braids have one
class, so it is also the closed curve with `m - 1` positive crossings.  The mirror loop is the
closed curve with `m - 1` negative crossings.

## Main results

* `Homfly.LoopBands.wordClass_eq_of_isConj`: conjugate braids have isotopic closed braids.
* `Homfly.LoopBands.loopClass_torus`, `Homfly.LoopBands.loopClass_torus_neg`.
* `Homfly.LoopBands.mk_band_of_loopClass_eq`, `Homfly.LoopBands.totalLinkingIntegral_band`: the
  bands of a loop of the class of a closed braid.
-/

noncomputable section

namespace Homfly.LoopBands

open Braid Braid.ClosedBraid FramedAnnulus Skein Set
open scoped Manifold ContDiff

variable {n : ℕ}

/-- **Closed braids of conjugate braids are isotopic.** -/
theorem wordClass_eq_of_isConj {w w' : List (Fin (n - 1) × Bool)}
    (h : IsConj (BraidGroup.mk n (FreeGroup.mk w)) (BraidGroup.mk n (FreeGroup.mk w'))) :
    wordClass w = wordClass w' := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  obtain ⟨u, rfl⟩ := exists_word c
  have hcl : ∀ {x y : List (Fin (n - 1) × Bool)},
      BraidGroup.mk n (FreeGroup.mk x) = BraidGroup.mk n (FreeGroup.mk y) →
        wordClass x = wordClass y := fun hxy => by
    rw [← mk_band_eq_wordClass, ← mk_band_eq_wordClass]
    exact mk_band_eq_of_mk_eq hxy
  rw [← hcl (x := u ++ w ++ FreeGroup.invRev u) (y := w') (by
      rw [← hc, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_mul,
        map_inv]),
    BraidGroup.wordInvariant_rotate wordClass wordClass_rotate (u ++ w) (FreeGroup.invRev u)]
  exact hcl (by
    rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, ← FreeGroup.inv_mk, map_mul, map_mul, map_inv,
      inv_mul_cancel_left])

/-- The loop with the opposite heights. -/
theorem isConfLoop_neg {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (h : IsConfLoop π r z) :
    IsConfLoop π r (-z) where
  contDiff_r := h.contDiff_r
  contDiff_z a := (h.contDiff_z a).neg
  pos := h.pos
  inj θ a b hr hz := h.inj θ a b hr (neg_injective hz)
  shift_r := h.shift_r
  shift_z a θ := congrArg Neg.neg (h.shift_z a θ)

/-- Homotopic loops stay homotopic under the mirror. -/
theorem confHomotopic_neg {π : Equiv.Perm (Fin n)} {r z r' z' : Fin n → ℝ → ℝ}
    (h : ConfHomotopic π r z r' z') : ConfHomotopic π r (-z) r' (-z') := by
  obtain ⟨R, Z, hR, hZ, hc, rfl, rfl, rfl, rfl⟩ := h
  exact ⟨R, fun u => -Z u, hR, fun a => (hZ a).neg, fun u hu => isConfLoop_neg (hc u hu),
    rfl, rfl, rfl, rfl⟩

/-- The loop of the torus with one twist is homotopic to the closed braid of all generators in
decreasing order. -/
theorem exists_confHomotopic_torus {m : ℕ} (hm : 2 ≤ m) :
    ∃ W : List (Fin (m - 1) × Bool),
      W = (List.finRange (m - 1)).reverse.map (fun i => (i, true)) ∧
      finRotate m ^ 1 = strandPerm W ∧
      ConfHomotopic (finRotate m ^ 1) (torusRadius m 1 0 0) (torusHeight m 1 0 0)
        (fun k θ => (strandPos W k θ).1) (fun k θ => (strandPos W k θ).2) := by
  have hm0 : 0 < m := by omega
  have ha0 := trackParam_nonneg (torusWidth_pos hm0).le (torusWidth_le hm0)
  have ha1 := trackParam_lt_one (torusWidth_pos hm0) (torusWidth_le hm0)
  obtain ⟨W, hW, hstep⟩ := exists_readsOn_torus_step (q := 1) hm one_pos
  have hread : ReadsOn (torusRadius m 1 (trackParam (torusWidth m)) Real.pi)
      (torusHeight m 1 (trackParam (torusWidth m)) Real.pi) W (Equiv.refl _) 0
      (2 * Real.pi) := by
    simpa using hstep
  have hc := isConfLoop_torus hm0 one_pos ha0 ha1 Real.pi
  have hπ := TorusLoop.perm_eq_of_readsOn hc hread
  refine ⟨W, (List.map_injective_iff (f := fun a : Fin (m - 1) × Bool => (a.1.val, a.2))).2
    (fun x y e => Prod.ext (Fin.ext (congrArg Prod.fst e :)) (congrArg Prod.snd e :))
    (hW.trans (List.ext_getElem (by simp) fun i h1 h2 => by simp)), hπ, ?_⟩
  have h1 := (confHomotopic_torus hm0 one_pos ha0 ha1 0).trans
    (confHomotopic_torus_phase hm0 one_pos ha0 ha1)
  rw [hπ] at hc h1 ⊢
  obtain ⟨Φ, hΦ, hΦs, H⟩ :=
    ReadsOn.confHomotopic hc (isConfLoop_strandPos W) hread (readsOn_strandPos W)
  exact h1.trans (H.trans (ConfHomotopic.comp_reparam (isConfLoop_strandPos W) hΦ hΦs).symm)

/-- The braid of the closed curve with positive crossings only. -/
theorem mk_crossingWord_pred (m : ℕ) :
    BraidGroup.mk m (FreeGroup.mk (crossingWord m (m - 1))) = torusBraid m 1 := by
  rw [torusBraid_one_right, ← mk_map_true_eq_prod]
  refine congrArg (fun l => BraidGroup.mk m (FreeGroup.mk l)) ?_
  simp only [crossingWord, List.ofFn_eq_map]
  exact List.map_congr_left fun l _ => by simp

/-- The braid of a word of inverse generators. -/
theorem mk_map_false (l : List (Fin (n - 1))) :
    BraidGroup.mk n (FreeGroup.mk (l.map fun i => (i, false))) =
      (l.reverse.map BraidGroup.σ).prod⁻¹ := by
  rw [← mk_map_true_eq_prod, ← map_inv, FreeGroup.inv_mk]
  simp [FreeGroup.invRev, List.map_reverse, Function.comp_def]

/-- **The torus loop with one twist is the curve with positive crossings only.** -/
theorem loopClass_torus {m : ℕ} (hm : 2 ≤ m)
    (h : IsConfLoop (finRotate m ^ 1) (torusRadius m 1 0 0) (torusHeight m 1 0 0)) :
    loopClass h = wordClass (crossingWord m (m - 1)) := by
  obtain ⟨W, hW, hπ, hh⟩ := exists_confHomotopic_torus hm
  have hconj : IsConj (BraidGroup.mk m (FreeGroup.mk W))
      (BraidGroup.mk m (FreeGroup.mk (crossingWord m (m - 1)))) := by
    rw [hW, mk_map_true_eq_prod, ← dualGarside_eq_prod, mk_crossingWord_pred]
    simpa using (isConj_torusBraid_dualGarside_zpow m 1).symm
  rw [← wordClass_eq_of_isConj hconj]
  clear hconj
  revert h hh
  rw [hπ]
  intro h hh
  exact loopClass_eq_of_confHomotopic hh h (isConfLoop_strandPos W)

/-- **The mirror of the torus loop is the curve with negative crossings only.** -/
theorem loopClass_torus_neg {m : ℕ} (hm : 2 ≤ m)
    (h : IsConfLoop (finRotate m ^ 1) (torusRadius m 1 0 0) (-torusHeight m 1 0 0)) :
    loopClass h = wordClass (crossingWord m 0) := by
  obtain ⟨W, hW, hπ, hh⟩ := exists_confHomotopic_torus hm
  have key : loopClass h = wordClass (W.map fun a => (a.1, !a.2)) := by
    have hh' := confHomotopic_neg hh
    rw [show (fun k θ => (strandPos W k θ).1) =
        fun k θ => (strandPos (W.map fun a => (a.1, !a.2)) k θ).1 from by
          funext k θ; rw [strandPos_map_not],
      show -(fun k θ => (strandPos W k θ).2) =
        fun k θ => (strandPos (W.map fun a => (a.1, !a.2)) k θ).2 from by
          funext k θ; rw [strandPos_map_not]; rfl] at hh'
    rw [← strandPerm_map_not W] at hπ
    revert h hh'
    rw [hπ]
    intro h hh'
    exact loopClass_eq_of_confHomotopic hh' h (isConfLoop_strandPos _)
  rw [key, show crossingWord m 0 = (List.finRange (m - 1)).map fun i => (i, false) from by
    simp [crossingWord, List.ofFn_eq_map]]
  refine wordClass_eq_of_isConj ?_
  rw [hW, List.map_map, mk_map_false]
  show IsConj (BraidGroup.mk m (FreeGroup.mk
    ((List.finRange (m - 1)).reverse.map fun i => (i, false)))) _
  rw [mk_map_false, List.reverse_reverse, ← torusBraid_one_right, ← dualGarside_eq_prod]
  have hc : IsConj (torusBraid m 1) (dualGarside m) := by
    simpa using isConj_torusBraid_dualGarside_zpow m 1
  obtain ⟨c, hc⟩ := isConj_iff.1 hc
  exact isConj_iff.2 ⟨c, by rw [← hc]; group⟩

/-- The closed curves `A_(i,j)` have one component. -/
theorem numCycles_crossingWord {m i : ℕ} (hm : 0 < m) :
    numCycles (strandPerm (crossingWord m i)) = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 1 := ⟨m - 1, by omega⟩
  set ρ := strandPerm (crossingWord (d + 1) i)
  have hall : ∀ j (c : Fin (d + 1)), c.val = j → ρ.SameCycle c 0 := by
    intro j
    induction j with
    | zero => exact fun c hc => by rw [show c = 0 from Fin.ext hc]
    | succ j ih =>
      intro c hc
      have h := TorusLoop.strandPerm_crossingWord (i := i) c
      rw [if_neg (by omega), hc] at h
      exact Equiv.Perm.sameCycle_apply_left.1 (ih (ρ c) (by simpa using h))
  have : Subsingleton (Fin (numCycles ρ)) := ⟨fun c c' =>
    (existsUnique_sameCycle_cycleMin ρ 0).unique (hall _ _ rfl) (hall _ _ rfl)⟩
  have h1 : numCycles ρ ≤ 1 := Fin.subsingleton_iff_le_one.1 this
  have h2 := (existsUnique_sameCycle_cycleMin ρ 0).exists.choose.isLt
  omega

/-- The exponent sum of `A_(i,j)` with positive crossings only. -/
theorem exponentSum_crossingWord_pred (m : ℕ) :
    Multiplicative.toAdd (BraidGroup.exponentSum m
      (BraidGroup.mk m (FreeGroup.mk (crossingWord m (m - 1))))) = ((m - 1 : ℕ) : ℤ) := by
  simp [BraidGroup.toAdd_exponentSum_mk, crossingWord, List.ofFn_eq_map, List.countP_map,
    Function.comp_def]

/-- The exponent sum of `A_(i,j)` with negative crossings only. -/
theorem exponentSum_crossingWord_zero (m : ℕ) :
    Multiplicative.toAdd (BraidGroup.exponentSum m
      (BraidGroup.mk m (FreeGroup.mk (crossingWord m 0)))) = -((m - 1 : ℕ) : ℤ) := by
  simp [BraidGroup.toAdd_exponentSum_mk, crossingWord, List.ofFn_eq_map, List.countP_map,
    Function.comp_def]

variable {π : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} {w : List (Fin (n - 1) × Bool)}
  {ε : ℝ} {f : Fin 1 → Fin n}

/-- The band of a loop of the class of a closed braid is that closed braid. -/
theorem mk_band_of_loopClass_eq {R : Type*} [CommRing R] (a c δ : R) (h : IsConfLoop π r z)
    (hε : IsWidth r z ε) (hf : IsBase π f) (he : loopClass h = wordClass w) :
    FramedSkein.mk (thickenedOrientation annulusOrientation) a c δ
        (fun i => band π r z ε (f i)) (isBandFamily h hε hf) =
      FramedAnnulus.closure a c δ w :=
  FramedSkein.mk_congr _ a c δ
    ((mk_eq_loopClass h hε hf).trans (he.trans (mk_band_eq_wordClass w).symm))

/-- The band of a loop of the class of a closed braid of one component links itself in space by
the exponent sum. -/
theorem totalLinkingIntegral_band (h : IsConfLoop π r z) (hε : IsWidth r z ε) (hf : IsBase π f)
    (he : loopClass h = wordClass w) (hw : numCycles (strandPerm w) = 1) :
    totalLinkingIntegral (fun i p => unknotTube (band π r z ε (f i) p)) =
      4 * Real.pi * ((Multiplicative.toAdd (BraidGroup.exponentSum n
        (BraidGroup.mk n (FreeGroup.mk w))) : ℤ) : ℝ) := by
  rw [← Cables.totalLinkingIntegral_braidBands w hw]
  exact FramedSkein.totalLinkingIntegral_comp_eq_of_isotopic contMDiff_unknotTube
    injective_unknotTube preserves_unknotTube
    (L := ⟨_, _, isBandFamily h hε hf⟩) (L' := ⟨_, _, isBandFamily_braidBands w⟩)
    (Quotient.exact ((mk_eq_loopClass h hε hf).trans (he.trans (mk_band_eq_wordClass w).symm)))

end Homfly.LoopBands
