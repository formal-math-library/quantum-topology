/-
Motions of the children along a family of sheets.
-/
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.MovedCopies

/-!
# The children along a family of sheets

Along a family of sheets a motion carries the cuts of one small width, and each child of the first
sheet to one of the last.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_childMotion`
-/

noncomputable section

open Set Function Topology Filter Canon Canon.Sutured Canon.Sutured.Piece
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- A diffeomorphism of one cut onto another that keeps the signs and the filled ends of the films
carries each child to a child. -/
private theorem exists_child_comap {P Q P' : Piece N} {φ ψ : N → ℂ} {ε : ℝ} (hψ : Q.IsSheet ψ)
    (hε : Q.IsAdmissibleWidth ψ ε) (hc : P.IsChildOfWidth φ ε P') {f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N}
    (hkey : ∀ x, (0 ≤ Q.cutHeight ψ ε (f x) ↔ 0 ≤ P.cutHeight φ ε x) ∧
      (Q.cutHeight ψ ε (f x) = 0 ↔ P.cutHeight φ ε x = 0) ∧
      (P.cutHeight φ ε x = 0 →
        (Q.cutSign ψ (f x) = 0 ↔ P.cutSign φ x = 0) ∧
        (0 < Q.cutSign ψ (f x) ↔ 0 < P.cutSign φ x)))
    (hends : ∀ x, P.cutHeight φ ε x = 0 → P.cutSign φ x = 0 →
      (Q.EndsFilled ψ ε (f x) ↔ P.EndsFilled φ ε x)) :
    ∃ Q', Q.IsChildOfWidth ψ ε Q' ∧ P'.HasSameSets (Q'.comap f) := by
  obtain ⟨x₀, hx₀, hside⟩ := hc.2.1
  obtain ⟨Q', hQ', hQside⟩ := hψ.exists_isChildOfWidth hε ((hkey x₀).1.2 hx₀)
  have hs : (Q'.comap f).side = P'.side := by
    rw [comap_side, hQside, hside, ← connectedComponentIn_preimage]
    exact congrArg (connectedComponentIn · x₀) (Set.ext fun x => (hkey x).1)
  have he : ∀ x, f x ∈ Q'.edge ↔ x ∈ P'.edge := fun x => by
    rw [hQ'.edge_eq, hc.edge_eq, ← hs]
    exact and_congr_right' (hkey x).2.1
  have hsign : ∀ x ∈ P'.edge, (Q.cutSign ψ (f x) = 0 ↔ P.cutSign φ x = 0) ∧
      (0 < Q.cutSign ψ (f x) ↔ 0 < P.cutSign φ x) := fun x hx =>
    (hkey x).2.2 (hc.edge_eq.le hx).2
  refine ⟨Q', hQ', hs, Set.ext fun x => ?_, Set.ext fun x => ?_, Set.ext fun x => ?_⟩
  · rw [comap_rPlus, mem_preimage, hQ'.rPlus_eq, hc.rPlus_eq]
    refine (and_congr_left' (he x)).trans (and_congr_right fun hx => ?_)
    simp only [mem_ofPred_eq, le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), hsign x hx]
  · rw [comap_rMinus, mem_preimage, hQ'.rMinus_eq, hc.rMinus_eq]
    refine (and_congr_left' (he x)).trans (and_congr_right fun hx => ?_)
    simp only [mem_ofPred_eq, ← not_lt, hsign x hx]
  have hsut : f x ∈ Q'.sutures ↔ x ∈ P'.sutures := by
    rw [hQ'.sutures_eq, hc.sutures_eq]
    exact (and_congr_left' (he x)).trans (and_congr_right fun hx => (hsign x hx).1)
  by_cases hx : x ∈ P'.sutures
  · obtain ⟨hxe, hxs⟩ := hc.sutures_eq.le hx
    rw [comap_filled, mem_preimage, hQ'.mem_filled_iff (hsut.2 hx), hc.mem_filled_iff hx]
    exact hends x (hc.edge_eq.le hxe).2 hxs
  · exact iff_of_false (fun hf => hx (hsut.1 (Q'.filled_subset hf)))
      fun hf => hx (P'.filled_subset hf)

/-- **Moved children.**  Along a family of sheets a motion carries the cuts of one small width, and
each child of the first sheet to one of the last. -/
theorem exists_childMotion {P : ℝ → Piece N} {Φ : ℝ → N → ℂ} (h : IsSheetFamily P Φ) {η : ℝ}
    (hη : 0 < η) :
    ∃ ε₀ ∈ Ioc 0 η, ∀ ε ∈ Ioc 0 ε₀, ∃ B : ℝ → (N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N),
      (Continuous fun p : ℝ × N => B p.1 p.2) ∧ (∀ x, B 0 x = x) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ (P 0).cutHeight (Φ 0) ε x →
        0 ≤ (P t).cutHeight (Φ t) ε (B t x)) ∧
      ∀ P', (P 0).IsChildOfWidth (Φ 0) ε P' →
        ∃ Q', (P 1).IsChildOfWidth (Φ 1) ε Q' ∧ P'.HasSameSets (Q'.comap (B 1)) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one⟩
  obtain ⟨r, -, hr', -, -, hr⟩ := h.exists_endMotion isOpen_univ (subset_univ _)
  obtain ⟨O₁, O₂, hO₁, hO₂, hd, h₁, h₂⟩ := (h.isSheet 0).exists_separated
  obtain ⟨ε₀, hε₀, hall⟩ := h.exists_endsFilled_iff hr' (fun t ht x =>
    have ⟨hrim, hs, _, hf⟩ := (hr t ht).1.filmEnd_iff (hr t ht).2.1 x
    ⟨or_congr hs hrim, hf⟩) hO₁ hO₂ hd h₁ h₂ hη
  refine ⟨ε₀, hε₀, fun ε hε => ?_⟩
  have hadm : ∀ t ∈ Icc (0 : ℝ) 1, (P t).IsAdmissibleWidth (Φ t) ε := fun t ht =>
    (hall t ht).1.mono hε
  obtain ⟨B, hB, -, hB0, -, hBS⟩ := h.exists_cutMotion isOpen_univ (subset_univ _)
    (w := fun _ => ε) contDiff_const hadm
  refine ⟨B, hB, hB0, fun t ht x hx => (hBS t ht x).1.2 hx, fun P' hc =>
    exists_child_comap (h.isSheet 1) (hadm 1 h01.2) hc (hBS 1 h01.2) fun z hz0 hzs => ?_⟩
  -- the path of a suture point, brought back, stays near the filled ends or near the others
  have hends : ∀ t ∈ Icc (0 : ℝ) 1, (r t).symm (B t z) ∈ O₁ ∪ O₂ ∧
      ((P t).EndsFilled (Φ t) ε (B t z) ↔ (r t).symm (B t z) ∈ O₁) := fun t ht => by
    obtain ⟨-, b2, b3⟩ := hBS t ht z
    have hBz := mem_sutureFilm hε.1 (b2.2 hz0) ((b3 hz0).1.2 hzs)
    have hy := sutureFilm_mono hε.2 hBz
    obtain ⟨hO, hiff⟩ := (hall t ht).2 _ hy
    exact ⟨hO, ((hall t ht).1.endsFilled_iff (h.isSheet t) hε (mem_connectedComponentIn hy)
      hBz).trans hiff⟩
  have hγ : IsPreconnected ((fun t => (r t).symm (B t z)) '' Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image _ (hr'.comp (continuous_id.prodMk
      (hB.comp (continuous_id.prodMk continuous_const)))).continuousOn
  have hsame : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (r s).symm (B s z) ∈ O₁ → (r t).symm (B t z) ∈ O₁ := fun s hs t ht hsO =>
    hγ.subset_left_of_subset_union hO₁ hO₂ hd (image_subset_iff.2 fun t ht => (hends t ht).1)
      ⟨_, mem_image_of_mem _ hs, hsO⟩ (mem_image_of_mem _ ht)
  have h0 := (hends 0 h01.1).2
  rw [hB0] at h0
  exact (hends 1 h01.2).2.trans (.trans ⟨hsame 1 h01.2 0 h01.1, hsame 0 h01.1 1 h01.2⟩
    (by rw [hB0]; exact h0.symm))

end FurtherTheorems.ZeroSurgery

end
