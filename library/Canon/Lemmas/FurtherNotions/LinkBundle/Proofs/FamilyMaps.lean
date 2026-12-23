import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.SmoothFamilies
import Canon.Lemmas.FurtherNotions.LinkBundle.Proofs.MovedWalls

/-!
# Smooth families of maps of vectors

The maps of points and vectors of `ℝ^∞` that the maps of a smooth family give depend continuously
on the parameter; they compose, and so do collar maps.

## Main results

* `FurtherNotions.LinkBundle.continuousOn_vectorMap`: the joint continuity.
* `FurtherNotions.LinkBundle.vectorMap_comp`: the composition.
-/

open CobordismSingularities CobordismSingularities.StrataSmoothing HigherBord Set

open scoped ContDiff

noncomputable section

namespace FurtherNotions.LinkBundle

variable {r r' R R' k : ℕ} {ε δ : ℝ}

/-- Cutting off a sequence and extending it by zero are continuous. -/
theorem continuous_extendZero (r : ℕ) : Continuous (extendZero r) := continuous_pi fun c => by
  by_cases hc : c < r
  · simp only [extendZero, dif_pos hc]
    exact continuous_apply _
  · simp only [extendZero, dif_neg hc]
    exact continuous_const

/-- **The maps of vectors of a smooth family** depend continuously on the parameter. -/
theorem continuousOn_vectorMap {A : Type} [TopologicalSpace A] {U : Set A}
    {Ψ : A → (Fin r → ℝ) → Fin r' → ℝ} (h : IsSmoothFamily U Ψ) :
    ContinuousOn (fun p : A × PointVector => vectorMap (Ψ p.1) p.2) (U ×ˢ univ) := by
  have h0 := isSmoothFamily_iff_subtype.1 h
  have h1 : Continuous fun q : (Fin r → ℝ) × U => Ψ q.2 q.1 := continuousOn_univ.1 h0.continuousOn
  have h2 : Continuous fun q : (Fin r → ℝ) × U => fderiv ℝ (Ψ q.2) q.1 :=
    continuousOn_univ.1 (h0.fibreDeriv isOpen_univ).continuousOn
  have hcut : Continuous fun e : ℕ → ℝ => fun c : Fin r => e c :=
    continuous_pi fun c => continuous_apply _
  rw [continuousOn_iff_continuous_domRestrict]
  have ha : Continuous fun p : ↥(U ×ˢ (univ : Set PointVector)) => (⟨p.1.1, p.2.1⟩ : U) :=
    (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have hy : Continuous fun p : ↥(U ×ˢ (univ : Set PointVector)) => fun c : Fin r => p.1.2.1 c :=
    hcut.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have hv : Continuous fun p : ↥(U ×ˢ (univ : Set PointVector)) => fun c : Fin r => p.1.2.2 c :=
    hcut.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))
  exact ((continuous_extendZero r').comp (h1.comp (hy.prodMk ha))).prodMk
    ((continuous_extendZero r').comp ((h2.comp (hy.prodMk ha)).clm_apply hv))

/-- **The maps of vectors compose.** -/
theorem vectorMap_comp {ψ : (Fin r → ℝ) → Fin r' → ℝ} {θ : (Fin R → ℝ) → Fin R' → ℝ}
    (hψ : Differentiable ℝ ψ) (hθ : Differentiable ℝ θ) (y : PointVector) :
    vectorMap θ (vectorMap ψ y) = vectorMap (fun e => θ (padTo r' R (ψ e))) y := by
  have hpad : ∀ v : Fin r' → ℝ, (fun c : Fin R => extendZero r' v c) = padTo r' R v := fun v =>
    funext fun c => (padTo_apply v c).symm
  have hd := (hθ (padTo r' R (ψ fun c => y.1 c))).hasFDerivAt.comp (fun c : Fin r => y.1 c)
    ((padTo r' R).hasFDerivAt.comp _ (hψ fun c => y.1 c).hasFDerivAt)
  have hd' : fderiv ℝ (fun e => θ (padTo r' R (ψ e))) (fun c : Fin r => y.1 c) = _ := hd.fderiv
  simp only [vectorMap, hpad, hd']
  rfl

/-- A map of `ℝ^r` to `ℝ^{r'}` as one of `ℝ^R` to `ℝ^{R'}`. -/
def padMap (R R' : ℕ) (ψ : (Fin r → ℝ) → Fin r' → ℝ) (e : Fin R → ℝ) : Fin R' → ℝ :=
  padTo r' R' (ψ (padTo R r e))

/-- In more coordinates a map gives the same map of vectors. -/
theorem vectorMap_padMap {ψ : (Fin r → ℝ) → Fin r' → ℝ} (hψ : Differentiable ℝ ψ) (hr : r ≤ R)
    (hr' : r' ≤ R') : vectorMap (padMap R R' ψ) = vectorMap ψ := by
  funext y
  have hcut : ∀ e : ℕ → ℝ, padTo R r (fun c : Fin R => e c) = fun c : Fin r => e c := fun e =>
    funext fun c => by simp [padTo_apply, extendZero, c.isLt.trans_le hr]
  have hd := (padTo r' R').hasFDerivAt.comp (fun c : Fin R => y.1 c)
    ((hψ (padTo R r fun c => y.1 c)).hasFDerivAt.comp _ (padTo R r).hasFDerivAt)
  have hd' : fderiv ℝ (padMap R R' ψ) (fun c : Fin R => y.1 c) = _ := hd.fderiv
  have h2 : ((padTo r' R').comp ((fderiv ℝ ψ (padTo R r fun c => y.1 c)).comp (padTo R r)))
      (fun c : Fin R => y.2 c) = padTo r' R' (fderiv ℝ ψ (fun c => y.1 c) fun c => y.2 c) := by
    simp only [ContinuousLinearMap.comp_apply, hcut]
  simp only [vectorMap, hd', h2]
  simp only [padMap, hcut, extendZero_padTo_of_le hr']

namespace IsCollarMap

variable {ψ φ : (Fin R → ℝ) → Fin R → ℝ}

/-- A collar map is one for smaller values. -/
theorem mono (h : IsCollarMap k ε ψ) (hδ : δ ≤ ε) : IsCollarMap k δ ψ :=
  ⟨h.keep, fun p p' hp => h.const p p' fun c hc =>
    ⟨(hp c hc).1, (hp c hc).2.1.trans_le hδ, (hp c hc).2.2.trans_le hδ⟩⟩

/-- Collar maps compose. -/
theorem comp (hφ : IsCollarMap k ε φ) (h : IsCollarMap k ε ψ) :
    IsCollarMap k ε fun e => φ (ψ e) := by
  refine ⟨fun p c hc => (hφ.keep _ c hc).trans (h.keep p c hc), fun p p' hp => hφ.const _ _ ?_⟩
  intro c hc
  rcases lt_or_ge (c : ℕ) k with hk | hk
  · rw [h.keep p c hk, h.keep p' c hk] at hc ⊢
    exact hp c hc
  · exact absurd (h.const p p' hp c hk) hc

/-- A collar map is one in more coordinates. -/
theorem padMap (h : IsCollarMap k ε ψ) (hk : k ≤ R) (hR : R ≤ R') :
    IsCollarMap k ε (padMap R' R' ψ) := by
  have hcut : ∀ (p : Fin R' → ℝ) (c : Fin R), padTo R' R p c = p ⟨c, c.isLt.trans_le hR⟩ :=
    fun p c => by simp [padTo_apply, extendZero, c.isLt.trans_le hR]
  refine ⟨fun p c hc => ?_, fun p p' hp c hc => ?_⟩
  · simp only [LinkBundle.padMap, padTo_apply, extendZero, dif_pos (hc.trans_le hk)]
    rw [h.keep _ _ hc, hcut]
  · simp only [LinkBundle.padMap, padTo_apply, extendZero]
    split_ifs with hcR
    · refine h.const _ _ (fun d hd => ?_) _ hc
      rw [hcut, hcut] at hd ⊢
      exact hp _ hd
    · rfl

end IsCollarMap

end FurtherNotions.LinkBundle
