/-
The classes of cups and caps.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Cup
import Canon.Lemmas.FurtherTheorems.NormalTangle.Space.Arcs
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# The classes of cups and caps

## Main results

* `FurtherTheorems.FramedCurves.exists_isCup`: a cup has the class of a cup, and its mirror image has
  the class of a cap.
-/

open Set TangleB TangleB.Curve

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {a b : List Bool} {M : FramedCurves 1 a b} {g : FramedHom a b} {s top : Bool}
  {T : FramedTangleB 1 0}

theorem mem_Icc_of_bendArc {t : ℝ} (h : (bendArc (1 / 2) 1 top t).2.2 ∈ Icc (0 : ℝ) 1) :
    t ∈ Icc (0 : ℝ) 1 := by
  have h1 : 0 ≤ smoothHump t := by
    cases top
    · exact h.1
    · have h2 : 1 - smoothHump t ≤ 1 := h.2
      linarith
  constructor
  · by_contra h2
    rw [smoothHump_of_le (by linarith)] at h1
    exact h2 h1
  · by_contra h2
    rw [smoothHump_of_ge (by linarith)] at h1
    linarith

/-- The class of a planar arc with one turning point. -/
theorem hasClass_of_bend (hg : g.IsClassOf T) (hW : T.width = 2) (hH : T.height = 1)
    (hA : T.arc = fun _ => directed s (bendArc (1 / 2) 1 top))
    (hF : ∀ i t, T.arcFrame i t = (0, -1, 0))
    (hM : M.carrier = range fun t =>
      place (2⁻¹ * (bendArc (1 / 2) 1 top t).1) (bendArc (1 / 2) 1 top t).2.2)
    (hf : ∀ t,
      M.frameAt (place (2⁻¹ * (bendArc (1 / 2) 1 top t).1) (bendArc (1 / 2) 1 top t).2.2) =
        ![EuclideanSpace.single (depth 0) 1, (if s then (1 : ℝ) else -1) •
          ((2⁻¹ * (deriv (bendArc (1 / 2) 1 top) t).1) • up 1 -
            (deriv (bendArc (1 / 2) 1 top) t).2.2 • along 1)]) : M.HasClass g := by
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, (if s then t else 1 - t) ∈ Icc (0 : ℝ) 1 := fun t ht => by
    cases s
    · exact ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
    · exact ht
  have hs' : ∀ t : ℝ,
      (if s then (if s then t else 1 - t) else 1 - (if s then t else 1 - t)) = t := fun t => by
    cases s <;> simp
  refine hasClass_of_arcs hg hH (fun i t => ⟨hF i t, by rw [hA]; rfl⟩) (fun x hx => ?_)
    fun i t ht => ?_
  · rw [hM, hA, hW]
    constructor
    · rintro ⟨t, rfl⟩
      simp only [place_height] at hx
      refine ⟨0, if s then t else 1 - t, hs t (mem_Icc_of_bendArc hx), ?_⟩
      simp only [directed, hs']
    · rintro ⟨-, t, ht, rfl⟩
      exact ⟨if s then t else 1 - t, rfl⟩
  · rw [hA, hW, deriv_directed]
    refine (hf (if s then t else 1 - t)).trans ?_
    rw [smul_sub, smul_smul, smul_smul, mul_left_comm]
    rfl

theorem hasClass_cup (s : Bool) : (cup 1 s).HasClass (FramedHom.cup s) := by
  have hc : ∀ t, place (2⁻¹ * (bendArc (1 / 2) 1 true t).1) (bendArc (1 / 2) 1 true t).2.2 =
      cupCurve 1 t := fun t => by
    change place (2⁻¹ * (1 / 2 + 1 * smoothStep t)) (1 - smoothHump t) = _
    rw [cupCurve]
    congr 1
    ring
  refine hasClass_of_bend (s := s) (top := true) (T := FramedTangleB.cup s) ⟨_, rfl⟩ rfl rfl rfl
    (fun _ _ => rfl) (by simp_rw [hc]; rfl) fun t => ?_
  rw [hc, cup_frameAt, (bendArc_hasDerivAt _ _ _ t).deriv]
  funext j
  induction j using Fin.lastCases with
  | last =>
    rw [cupFrame_last]
    change _ = (if s then (1 : ℝ) else -1) • ((2⁻¹ * (1 * deriv smoothStep t)) • up 1 -
      (-deriv smoothHump t) • along 1)
    cases s <;> simp only [cond_false, cond_true, Bool.false_eq_true, if_false, if_true] <;> module
  | cast j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [cupFrame_castSucc]
    rfl

theorem mapCoord_place {k : ℕ} (r t : ℝ) :
    mapCoord height (1 - ·) (place r t : EuclideanSpace ℝ (Fin (k + 2))) = place r (1 - t) := by
  refine ext_coords (by simp) ?_ fun j => ?_
  · rw [mapCoord_of_ne (Fin.castSucc_ne_last _), place_row, place_row]
  · rw [mapCoord_of_ne (Fin.castSucc_ne_last _), place_depth, place_depth]

/-- The mirror image of a cup has the class of a cap. -/
theorem IsMirror.hasClass_cap' {N : FramedCurves 1 [s, !s] []} (hN : N.IsMirror (cup 1 s)) :
    N.HasClass (FramedHom.cap' s) := by
  obtain ⟨hN, hf⟩ := hN
  have h1 : (FramedHom.cap' s).IsClassOf (FramedTangleB.cap (!s)) := by
    cases s <;> exact ⟨_, rfl⟩
  have hr : ∀ x : EuclideanSpace ℝ (Fin (1 + 2)),
      mapCoord height (1 - ·) (mapCoord height (1 - ·) x) = x := fun x => by
    rw [mapCoord_mapCoord]
    refine ext_coords (by simp) ?_ fun j => ?_ <;> exact mapCoord_of_ne (Fin.castSucc_ne_last _) _
  have hc : ∀ t, place (2⁻¹ * (bendArc (1 / 2) 1 false t).1) (bendArc (1 / 2) 1 false t).2.2 =
      mapCoord height (1 - ·) (cupCurve 1 t) := fun t => by
    rw [cupCurve, mapCoord_place, sub_sub_cancel]
    change place (2⁻¹ * (1 / 2 + 1 * smoothStep t)) (smoothHump t) = _
    congr 1
    ring
  have hm : N.carrier = range fun t => mapCoord height (1 - ·) (cupCurve 1 t) := by
    rw [hN]
    ext x
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, (congrArg _ ht).trans (hr x)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, (hr _).symm⟩
  refine hasClass_of_bend (s := !s) (top := false) h1 rfl rfl rfl (fun _ _ => rfl)
    (by simp_rw [hc]; exact hm) fun t => ?_
  rw [hc, (bendArc_hasDerivAt _ _ _ t).deriv]
  have h2 : mapCoord height (1 - ·) (cupCurve 1 t) ∈ N.carrier := hm ▸ ⟨t, rfl⟩
  funext j
  have h3 : N.frameAt (mapCoord height (1 - ·) (cupCurve 1 t)) j =
      coordReflection height (cupFrame 1 s t j) := by
    rw [N.frameAt_eq h2, hf, ← cup_frameAt, ← (cup 1 s).frameAt_eq]
    simp only [hr]
  rw [h3, coordReflection_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [cupFrame_last]
    have h4 : ((bif s then 1 else -1 : ℝ) • (deriv smoothHump t • along 1 +
        (1 / 2 * deriv smoothStep t) • up 1)) height =
        (bif s then 1 else -1 : ℝ) * (1 / 2 * deriv smoothStep t) := by
      simp [along, up, row, height, Fin.ext_iff]
    rw [h4]
    change _ - _ • up 1 = (if !s then (1 : ℝ) else -1) •
      ((2⁻¹ * (1 * deriv smoothStep t)) • up 1 - deriv smoothHump t • along 1)
    cases s <;> simp only [cond_false, cond_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, if_false, if_true] <;> module
  | cast j =>
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have h4 : (EuclideanSpace.single (depth 0) 1 : EuclideanSpace ℝ (Fin (1 + 2))) height = 0 := by
      simp [height, depth, Fin.ext_iff]
    rw [cupFrame_castSucc, h4, mul_zero, zero_smul, sub_zero]
    rfl

/-- **Cups and caps.** -/
theorem exists_isCup (s : Bool) :
    ∃ (M : FramedCurves 1 [] [s, !s]) (N : FramedCurves 1 [s, !s] []),
      M.IsCup ∧ M.HasClass (FramedHom.cup s) ∧ N.IsMirror M ∧ N.HasClass (FramedHom.cap' s) := by
  obtain ⟨N, hN⟩ := exists_isMirror (cup 1 s)
  exact ⟨_, N, isCup_cup s, hasClass_cup s, hN, hN.hasClass_cap'⟩

end FurtherTheorems.FramedCurves
