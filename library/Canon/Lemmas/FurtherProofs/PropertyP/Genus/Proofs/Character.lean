/-
Twists of a half of a twisted space by characters.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.SheetTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.TorusPart
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfMap

/-!
# Characters

A neck around a surface of genus `k + 1` in a twisted space contains `k` tori.  Their complement has
characters with any given signs on the circles around the tori, if the product of the signs is one.
They are given by gauge transformations up to a sign.

## Main results

* `FurtherProofs.PropertyP.BandedSurface.exists_isSignedField`
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Function Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {k : ℕ} [NeZero k]

namespace BandedSurface

open Canon.IsAnnularBand (dualMap)

variable (B : BandedSurface) {n : Fin 2 → ℤ} {X : TwistedSpace}
  {κ : B.piece isPlaneFun_one k → X.toPiece} {φ : (torusHalf (.whole k) n).toPiece → X.toPiece}
  {Ψ : rootsOfUnity k ℂ → (Fin 2 → ℝ) × ℂ → B.piece isPlaneFun_one k} {l : ℤˣ} {a : ℤ}
  {L : TwistedHalf (slicesFrame k) (slicesTurn n) fun _ => unitI} {j ρ : L.toPiece → X.toPiece}

omit [NeZero k] in
/-- The points of the plane at a given time have coordinates near the torus. -/
private theorem exists_tubePoint_fst_eq {S : Type*} (e : ℝ × ℝ → S) {ζ : ℂ} (h : |planeTime ζ| ≤ 3)
    (t b : ℝ) : ∃ r : ℝ, tubePoint e l a (![r, t], ⟨b, planeTime ζ⟩) = (ζ, e (t, b)) := by
  have h1 := one_add_tubeTime_pos (planeTime ζ)
  have h2 : 1 + tubeTime (planeTime ζ) / 8 = ‖ζ‖ ^ 2 := by
    rw [tubeTime_eq_self h, planeTime]
    ring
  have h0 : ζ ≠ 0 := fun h0 => by
    rw [h2, h0, norm_zero] at h1
    norm_num at h1
  refine ⟨(l : ℤ) * (ζ.arg / (2 * Real.pi) - a * t), Prod.ext ?_ rfl⟩
  refine Eq.trans (congrArg Complex.exp (Complex.ext ?_ ?_)) (Complex.exp_log h0)
  · show logRadius (planeTime ζ) = _
    rw [logRadius, h2, Real.log_pow, Complex.log_re]
    simp
  · show 2 * Real.pi * ((l : ℤ) * ((l : ℤ) * (ζ.arg / (2 * Real.pi) - a * t)) + a * t) = _
    have h3 : ((l : ℤ) : ℝ) * (l : ℤ) = 1 := by
      rcases Int.units_eq_one_or l with rfl | rfl <;> simp
    rw [← mul_assoc ((l : ℤ) : ℝ), h3, Complex.log_im]
    field_simp
    ring

/-- The tori in the piece. -/
private theorem exists_base_eq {y : B.piece isPlaneFun_one k}
    (hy : (B.base isPlaneFun_one k y).root ^ k = -1) (ht : |B.time isPlaneFun_one k y| ≤ 3) :
    ∃ (ξ : rootsOfUnity k ℂ) (r t : ℝ), (B.base isPlaneFun_one k y).proj =
        tubePoint B.band l a (![r, t], ⟨0, B.time isPlaneFun_one k y⟩) ∧
      (B.base isPlaneFun_one k y).root =
        (ξ : ℂˣ) * Complex.exp (2 * Real.pi * Canon.Band.step 0 / k * Complex.I) := by
  have h1 : (dualMap B.band (B.base isPlaneFun_one k y).proj.2 : ℂ) = -1 := by
    rw [← hy, RootSpace.root_pow, B.hole_one_apply]
    rfl
  obtain ⟨t, h2⟩ := B.isAnnularBand.dualMap_eq_exp_pi_iff.1 (Circle.ext (h1.trans (by simp)))
  obtain ⟨r, h3⟩ := exists_tubePoint_fst_eq (l := l) (a := a) B.band ht t 0
  have h4 : Complex.exp (2 * Real.pi * Canon.Band.step 0 / k * Complex.I) ^ k = -1 := by
    have h5 := NeZero.ne (k : ℂ)
    rw [← Complex.exp_nat_mul, Canon.Band.step_eq_half_iff.2 rfl, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have h5 := Complex.exp_ne_zero (2 * Real.pi * Canon.Band.step 0 / k * Complex.I)
  refine ⟨⟨Units.mk0 _ (div_ne_zero (B.base isPlaneFun_one k y).root_ne_zero h5),
    (mem_rootsOfUnity' k _).2 ?_⟩, r, t, Eq.trans (Prod.ext rfl h2.symm :
      (B.base isPlaneFun_one k y).proj = (_, B.band (t, 0))) h3.symm, ?_⟩
  · rw [Units.val_mk0, div_pow, hy, h4, div_self (neg_ne_zero.2 one_ne_zero)]
  · exact (div_mul_cancel₀ _ h5).symm

/-- The sign of the turn across sheets on the neck of a torus. -/
private theorem exists_isSignedTurn_neck (hκ : Piece.IsPart κ) (hφ : Piece.IsPart φ)
    (hφΨ : ∀ ξ p, φ (sheetCoordinates n ξ p) = κ (Ψ ξ p))
    (hΨ : ∀ ξ p, (B.base isPlaneFun_one k (Ψ ξ p)).proj = tubePoint B.band l a p ∧
      (B.base isPlaneFun_one k (Ψ ξ p)).root =
        (ξ : ℂˣ) * Complex.exp (2 * Real.pi * Canon.Band.step p.2.re / k * Complex.I))
    {S : Set ℂ} {d : B.piece isPlaneFun_one k → ℍ[ℝ]} (hd : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ d)
    (hdq : IsTwisted pairTwist d) (hd1 : ∀ x, (d x).re = 0 ∧ ‖d x‖ = 1) {ξ : rootsOfUnity k ℂ}
    {σ : ℤˣ} (hσ : σ = 1 ↔ (((ξ : ℂˣ) : ℂ) ∈ S ↔
      ((ξ : ℂˣ) : ℂ) * Complex.exp (2 * Real.pi * Complex.I / k) ∈ S)) :
    ∃ u, IsSignedTurn σ u ∧ ∀ x, ∃ y, κ y =
        φ ((torusHalf (.whole k) n).neck (1 / 4, slicePoint ξ x)) ∧
      (B.sheetTurn S d y = u x ∨ B.sheetTurn S d y = -u x) := by
  let q : (Fin 3 → ℝ) → (Fin 2 → ℝ) × ℂ := fun x =>
    (fun i => 2 * x i.castSucc, PuncturedPlane.outerPoint ⟨1 / 4, x 2⟩)
  have hq : ContDiff ℝ ∞ q :=
    (contDiff_pi.2 fun i => contDiff_const.mul (contDiff_apply ℝ ℝ _)).prodMk
      (PuncturedPlane.contDiff_outerPoint.comp
        (endPlane.contDiff.comp (contDiff_const.prodMk contDiff_id)))
  have h1 (x) : κ (Ψ ξ (q x)) = φ (sheetCoordinates n ξ (q x)) := (hφΨ ξ _).symm
  have h2 : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 4) ∞ fun x => κ (Ψ ξ (q x)) := by
    simp only [h1]
    exact hφ.contMDiff.comp
      (((isTorusAtlas_sheetCoordinates n).isLocalDiffeomorph ξ).contMDiff.comp hq.contMDiff)
  have h7 (x) : (q x).2 =
      ⟨3 * Real.exp (2 * Real.pi * (1 / 4 + 2)) * Real.cos (2 * Real.pi * x 2),
        3 * Real.exp (2 * Real.pi * (1 / 4 + 2)) * Real.sin (2 * Real.pi * x 2)⟩ := by
    refine (PuncturedPlane.outerPoint_eq _).trans ?_
    rw [PuncturedPlane.norm_outerPoint]
    refine Complex.ext ?_ ?_ <;> simp [Complex.exp_re, Complex.exp_im]
  have h4 (g : Fin 2 → ℤˣ) (x) : Ψ ξ (q fun i => x i + halfShift g i) = g • Ψ ξ (q x) := by
    have h0 := h1 fun i => x i + halfShift g i
    refine hκ.injective (h0.trans (Eq.trans ?_ (hκ.map_smul g _).symm))
    rw [h1, ← hφ.map_smul, smul_sheetCoordinates]
    refine congrArg (fun p => φ (sheetCoordinates n ξ p)) (Prod.ext (funext fun i => ?_) ?_)
    · show 2 * (x i.castSucc + halfShift g i.castSucc) =
        2 * x i.castSucc + if g i = 1 then 0 else 1
      rw [halfShift_castSucc]
      split_ifs <;> ring
    · exact congrArg (fun s => PuncturedPlane.outerPoint ⟨1 / 4, s⟩) (add_zero (x 2))
  have h5 (x) : q (x + Pi.single 2 1) = q x := by
    refine Prod.ext (funext fun i => ?_) ((PuncturedPlane.outerPoint_eq_iff _ _).2 ⟨1, ?_⟩)
    · show 2 * (x i.castSucc + (Pi.single 2 1 : Fin 3 → ℝ) i.castSucc) = 2 * x i.castSucc
      fin_cases i <;> simp
    · refine Complex.ext ?_ ?_ <;> simp
  have h6 : (1 : ℝ) ≤ Real.exp (2 * Real.pi * (1 / 4 + 2)) := Real.one_le_exp (by positivity)
  obtain ⟨u, hu, hu1⟩ := exists_isSignedTurn_sheetTurn (S := S) (n := d) (ξ := ((ξ : ℂˣ) : ℂ))
    (Ψ := fun x => Ψ ξ (q x)) (r := 3 * Real.exp (2 * Real.pi * (1 / 4 + 2))) hd hdq hd1
    ((mem_rootsOfUnity' k _).1 ξ.2)
    (fun x => (hκ.isLocalDiffeomorph _).contMDiffAt_lift
      (hκ.isOpenEmbedding.isInducing.continuous_iff.2 h2.continuous).continuousAt (h2 x))
    h4 (fun x => congrArg (Ψ ξ) (h5 x)) (by linarith)
    (fun x => by rw [(hΨ ξ (q x)).2, h7])
    (fun x => by rw [time, (hΨ ξ (q x)).1, planeTime_tubePoint, h7]) hσ
  refine ⟨u, hu, fun x => ⟨Ψ ξ (q x), ?_, hu1 x⟩⟩
  rw [neck_torusHalf_whole n ξ (by norm_num), hφΨ]

/-- **Characters.**  The maps `Ψ ξ` are coordinates around the tori in a neck, and `L` is the
complement of the tori. -/
theorem exists_isSignedField (hκ : Piece.IsPart κ) (hφ : Piece.IsPart φ)
    (hφΨ : ∀ ξ p, φ (sheetCoordinates n ξ p) = κ (Ψ ξ p))
    (hΨ : ∀ ξ p, (B.base isPlaneFun_one k (Ψ ξ p)).proj = tubePoint B.band l a p ∧
      (B.base isPlaneFun_one k (Ψ ξ p)).root =
        (ξ : ℂˣ) * Complex.exp (2 * Real.pi * Canon.Band.step p.2.re / k * Complex.I))
    (hρ : L.IsHalfMap j φ ρ) {σ : rootsOfUnity k ℂ → ℤˣ} (hσ : ∏ᶠ ζ, σ ζ = 1) :
    ∃ w : L.toPiece → ℍ[ℝ], IsSignedField (𝓡 4) pairTwist univ w ∧
      (∀ ζ, ∃ u, IsSignedTurn (σ ζ) u ∧ ∀ t x, 2 ≤ t →
        w (L.neck (t, slicePoint ζ x)) = u x ∨ w (L.neck (t, slicePoint ζ x)) = -u x) ∧
      ∀ x, ρ x ∉ κ '' {y | |B.time isPlaneFun_one k y| ≤ 1 / 2} → w x = 1 ∨ w x = -1 := by
  obtain ⟨S, hS⟩ := exists_arcs hσ
  obtain ⟨d, hd, hdq, hd1⟩ := B.exists_direction (k := k)
  have hw := (isSignedField_sheetTurn (S := S) hd hdq hd1).extend_of_isPart hκ
    (isCompact_abs_time_le (by norm_num)) fun x hx => sheetTurn_eq_or (not_le.1 hx)
  refine ⟨extend κ (B.sheetTurn S d) 1 ∘ ρ, hw.comp hρ.contMDiff hρ.map_smul ?_, fun ζ => ?_,
    fun x hx => ?_⟩
  · rintro x - ⟨y, hy, hxy⟩
    obtain ⟨hy1, hy2⟩ := not_or.1 hy
    rw [not_not] at hy1
    rw [not_lt] at hy2
    obtain ⟨ξ, r, t, h1, h2⟩ := exists_base_eq B (l := l) (a := a) hy1 (hy2.trans (by norm_num))
    let p : (Fin 2 → ℝ) × ℂ := (![r, t], ⟨0, B.time isPlaneFun_one k y⟩)
    obtain ⟨g, hg⟩ : ∃ g : Fin 2 → ℤˣ, g • Ψ ξ p = y := IsLabelling.base_eq_iff.1
      (RootSpace.ext ((hΨ ξ p).1.trans h1.symm) ((hΨ ξ p).2.trans h2.symm))
    have h3 : (torusHalf (.whole k) n).neckTime (g • sheetCoordinates n ξ p) = -1 := by
      rw [(torusHalf (.whole k) n).isNeckTimeFunction.smul, neckTime_sheetCoordinates]
      refine PuncturedPlane.outerTime_of_le ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
      show |0| + |B.time isPlaneFun_one k y| ≤ 3
      rw [abs_zero, zero_add]
      exact hy2.trans (by norm_num)
    refine hρ.apply_ne hφ x (h3.trans_le (by norm_num)) ?_
    rw [hφ.map_smul, hφΨ, ← hκ.map_smul, hg, hxy]
  · obtain ⟨u, hu, hu1⟩ := B.exists_isSignedTurn_neck hκ hφ hφΨ hΨ hd hdq hd1 (hS ζ)
    refine ⟨u, hu, fun t x ht => ?_⟩
    obtain ⟨y, hy, hyu⟩ := hu1 x
    obtain ⟨s, -, hs, h1⟩ := hρ.exists_apply_neck t (slicePoint ζ x) (by linarith)
    rw [hs ht, ← hy] at h1
    rwa [comp_apply, h1, hκ.injective.extend_apply]
  · by_cases h1 : ρ x ∈ range κ
    · obtain ⟨y, hy⟩ := h1
      rw [comp_apply, ← hy, hκ.injective.extend_apply]
      exact sheetTurn_eq_or (not_le.1 fun h => hx ⟨y, h, hy⟩)
    · exact Or.inl (extend_apply' _ _ _ h1)

end BandedSurface

end FurtherProofs.PropertyP
