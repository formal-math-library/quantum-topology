/-
Moving the ends of framed tangles.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Mirror

/-!
# Moving the ends of framed tangles

## Main statements

* `FurtherTheorems.FramedCurves.exists_runs_ends`: every framed tangle is isotopic to one that ends in
  given points and is vertical near its ends.
-/

open Set Filter Topology HigherBord
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheorems.FramedCurves

variable {k : ℕ} {a b w : List Bool} {p : Fin w.length → ℝ} {s s' : Set ℝ}

/-- The upper ends of a tangle can be moved to any other row. -/
theorem exists_runs_top (M : FramedCurves k a b) {r : Fin b.length → ℝ} (hr : StrictMono r)
    (hr01 : ∀ i, r i ∈ Ioo (0 : ℝ) 1) : ∃ M' : FramedCurves k a b, M.IsIsotopic M' ∧
      Runs M'.carrier M'.frameAt (Ici 1) b r ∧ ∀ q : Fin a.length → ℝ,
        Runs M.carrier M.frameAt (Iic 0) a q → Runs M'.carrier M'.frameAt (Iic 0) a q := by
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  have e0 : s 0 = 0 := Real.smoothTransition.zero
  have e1 : s 1 = 1 := Real.smoothTransition.one
  obtain ⟨p, hp, hM⟩ := (M.isFamily_still.top 0).exists_runs
  have hp01 : ∀ i, p i ∈ Ioo (0 : ℝ) 1 := hM.mem_Ioo M.isFamily_still self_mem_Ici
  have hconv : ∀ {l m : ℝ} (z : ℝ), 0 < l → 0 < m → 0 < (1 - s z) * l + s z * m :=
    fun {l m} z hl hm => by
    rcases (hs0 z).eq_or_lt with h0 | h0
    · rw [← h0]
      simpa using hl
    · have := mul_nonneg (sub_nonneg.2 (hs1 z)) hl.le
      have := mul_pos h0 hm
      linarith
  obtain ⟨J, j, hJ, hJr, hJM⟩ := exists_bend (p := fun i _ => p i)
    (r := fun i u => (1 - s u) * p i + s u * r i) M.isFamily_still (fun i => contDiff_const)
    (fun _ => hp)
    (fun _ => hM)
    (fun i => ((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_const))
    (fun u i j hij => by
      have := hconv u (sub_pos.2 (hp hij)) (sub_pos.2 (hr hij))
      simp only
      linarith) fun i u => ⟨hconv u (hp01 i).1 (hr01 i).1, by
      have := hconv u (sub_pos.2 (hp01 i).2) (sub_pos.2 (hr01 i).2)
      linarith⟩
  refine ⟨hJ.curves 1, .trans ?_ (hJ.isIsotopic (hJ.has_curves 0) (hJ.has_curves 1)), ?_,
    fun q hq => ?_⟩
  · exact isIsotopic_raise contDiff_lower (fun t ht => by simp only [lower]; linarith)
      (fun t ht => by simp only [lower]; linarith) (fun t _ => by simp [fderiv_lower]) hJ fun x =>
        hJM x 0 (.inr fun i => by simp [e0])
  · refine Runs.congr (S := {x | (x, (1 : ℝ)) ∈ J}) (g := fun x => j (x, 1)) ?_ fun x _ =>
      ⟨Iff.rfl, fun hx => hJ.curves_frameAt hx⟩
    have := (hJr 1).mono (s' := Ici 1) fun t ht =>
      lt_of_lt_of_le (by norm_num : (5 / 9 : ℝ) < 1) ht
    simpa [e1] using this
  · refine Runs.congr (hq.raise (ψ := lower) (u := 1) (s' := Iic 0) fun t ht => ?_) fun x hx => ?_
    · simp only [lower, mem_Iic] at ht ⊢
      linarith
    · obtain ⟨h1, h2⟩ := hJM x 1 (.inl (le_trans hx (by norm_num)))
      exact ⟨h1, fun h => (hJ.curves_frameAt (h1.2 h)).trans (h2 (h1.2 h))⟩

variable {M : FramedCurves k a b} {N : FramedCurves k b a}

theorem IsMirror.runs (h : M.IsMirror N) (hN : Runs N.carrier N.frameAt s' w p)
    (hs : ∀ t ∈ s, 1 - t ∈ s') :
    Runs M.carrier M.frameAt s w p := by
  obtain ⟨e, hM⟩ := h
  intro x hx
  set x' := mapCoord height (1 - ·) x with hx'
  have hrow : SameRow x' x := fun i => mapCoord_of_ne (Fin.castSucc_ne_last i) _
  have hm : x ∈ M.carrier ↔ x' ∈ N.carrier := Set.ext_iff.1 e x
  obtain ⟨h1, h2⟩ := hN x' (by rw [hx', mapCoord_self]; exact hs _ hx)
  refine ⟨hm.trans (h1.trans (exists_congr fun i => hrow.eq_place)), fun i hi => funext fun j => ?_⟩
  have hi' := hrow.eq_place.2 hi
  have hxN := h1.2 ⟨i, hi'⟩
  rw [M.frameAt_eq (hm.2 hxN), hM ⟨x, hm.2 hxN⟩ j, ← N.frameAt_eq hxN, h2 i hi',
    coordReflection_apply,
    signFrame_height, mul_zero, zero_smul, sub_zero]

/-- The ends of a tangle can be moved to any other rows. -/
theorem exists_runs_ends (M : FramedCurves k a b) {q : Fin a.length → ℝ} {r : Fin b.length → ℝ}
    (hq : StrictMono q) (hq01 : ∀ i, q i ∈ Ioo (0 : ℝ) 1) (hr : StrictMono r)
    (hr01 : ∀ i, r i ∈ Ioo (0 : ℝ) 1) :
    ∃ M' : FramedCurves k a b, M.IsIsotopic M' ∧ Runs M'.carrier M'.frameAt (Iic (1 / 4)) a q ∧
      Runs M'.carrier M'.frameAt (Ici (3 / 4)) b r := by
  obtain ⟨M₁, h₁, t₁, -⟩ := M.exists_runs_top hr hr01
  obtain ⟨N₁, hN₁⟩ := exists_isMirror M₁
  obtain ⟨N₂, h₂, t₂, b₂⟩ := N₁.exists_runs_top hq hq01
  obtain ⟨M₂, hM₂⟩ := exists_isMirror N₂
  have h₃ := hN₁.symm.isIsotopic hM₂ h₂
  have b₃ : Runs M₂.carrier M₂.frameAt (Iic 0) a q := hM₂.runs t₂ fun t ht => by
    simp only [mem_Iic, mem_Ici] at ht ⊢
    linarith
  have t₃ : Runs M₂.carrier M₂.frameAt (Ici 1) b r := hM₂.runs (b₂ r (hN₁.runs t₁ fun t ht => by
    simp only [mem_Iic, mem_Ici] at ht ⊢
    linarith)) fun t ht => by
      simp only [mem_Iic, mem_Ici] at ht ⊢
      linarith
  let θ : ℝ × ℝ → ℝ := fun z => 2 * z.1 - 1 / 2
  have hθ : ContDiff ℝ ∞ θ := (contDiff_const.mul contDiff_fst).sub contDiff_const
  have hd : ∀ z, fderiv ℝ θ z (1, 0) = 2 := fun z => by
    have h : HasFDerivAt θ ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
      (hasFDerivAt_fst.const_mul 2).sub_const (1 / 2)
    rw [h.fderiv]
    simp
  have hT := M₂.isFamily_still.raise hθ contDiff_id (fun t ht _ => by simp only [θ]; linarith)
    (fun t ht _ => by simp only [θ]; linarith) fun y _ h => by
      rw [hd] at h
      norm_num at h
  refine ⟨hT.curves 0,
    (h₁.trans h₃).trans (isIsotopic_raise hθ (fun t ht => by simp only [θ]; linarith)
    (fun t ht => by simp only [θ]; linarith) (fun t _ => by simp [hd]) hT fun x =>
    ⟨Iff.rfl, fun _ => rfl⟩), ?_, ?_⟩
  · exact (b₃.raise (ψ := θ) (u := 0) (s' := Iic (1 / 4)) fun t ht => by
      simp only [θ, mem_Iic] at ht ⊢
      linarith).congr fun x hx => ⟨Iff.rfl, fun hx => hT.curves_frameAt hx⟩
  · exact (t₃.raise (ψ := θ) (u := 0) (s' := Ici (3 / 4)) fun t ht => by
      simp only [θ, mem_Ici] at ht ⊢
      linarith).congr fun x hx => ⟨Iff.rfl, fun hx => hT.curves_frameAt hx⟩

end FurtherTheorems.FramedCurves
