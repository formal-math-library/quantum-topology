/-
The rotation numbers of the curves of two colours when the colours are exchanged.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.TraceFoamDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.WebToColumnsResolution

/-!
# Rotation numbers of exchanged colours

The curves of two colours are directed along the web where they carry the first.  When the colours
are exchanged they are turned round, and their rotation number changes its sign.

## Main results

* `FoamCat.KhRTwo.bichromeRotation_comm`.
-/

open GlFoam GlFoam.PlaneWeb

namespace FoamCat.KhRTwo

variable {N : ℕ} {Γ : PlaneWeb} {γ : Fin Γ.numEdges → Finset (Fin N)} {i j : Fin N}

open Classical in
/-- Passages forwards and backwards, for directions that are not opposite. -/
theorem tiltPassage_add_neg {ε : ℝ} {u v : ℝ × ℝ} (hu : level ε u ≠ 0) (hv : level ε v ≠ 0)
    (hcr : planeCross u v = 0 → (0 < level ε u ↔ 0 < level ε v)) :
    tiltPassage ε u v + tiltPassage ε (-v) (-u) =
      (if 0 < level ε v then 1 else 0) - if 0 < level ε u then 1 else 0 := by
  have hc : planeCross (-v) (-u) = -planeCross u v := by simp [planeCross]; ring
  have hl : ∀ w : ℝ × ℝ, level ε (-w) = -level ε w := fun w => by simp [level]; ring
  unfold tiltPassage
  rw [hc, hl, hl]
  rcases lt_or_gt_of_ne hu with h₁ | h₁ <;> rcases lt_or_gt_of_ne hv with h₂ | h₂ <;>
    rcases lt_trichotomy (planeCross u v) 0 with h | h | h <;>
    simp [h₁, h₂, h, h₁.not_gt, h₂.not_gt, h.not_gt] <;>
    exact absurd (hcr h) (by simp [h₁, h₂, h₁.not_gt, h₂.not_gt])

open Classical in
/-- **Exchanged colours turn the curves round.** -/
theorem bichromeRotation_comm (h : Γ.IsColouring γ) (i j : Fin N) :
    Γ.bichromeRotation γ j i = -Γ.bichromeRotation γ i j := by
  obtain ⟨ε, -, hinj⟩ := Γ.exists_injOn_level
  have hε : ∀ e, level ε (Γ.tail e) ≠ level ε (Γ.head e) := fun e he =>
    Γ.tail_ne_head e (hinj (tail_mem_points e) (head_mem_points e) he)
  rw [bichromeRotation_eq_tiltRotation h hε, bichromeRotation_eq_tiltRotation h hε,
    eq_neg_iff_add_eq_zero, add_comm]
  set v := fun e => Γ.bichromeTarget γ i e - Γ.bichromeSource γ i e with hv
  set P : Fin Γ.numEdges → Fin Γ.numEdges → Prop := fun e e' =>
    e ≠ e' ∧ Γ.IsBichrome γ i j e ∧ Γ.IsBichrome γ i j e' ∧
      Γ.bichromeTarget γ i e = Γ.bichromeSource γ i e' with hP
  have hends : ∀ e, Γ.IsBichrome γ i j e → Γ.bichromeSource γ j e = Γ.bichromeTarget γ i e ∧
      Γ.bichromeTarget γ j e = Γ.bichromeSource γ i e := fun e he => by
    by_cases hi : i ∈ γ e <;> by_cases hj : j ∈ γ e <;>
      simp_all [IsBichrome, bichromeSource, bichromeTarget]
  have hlev : ∀ e, level ε (v e) ≠ 0 := fun e h0 => by
    rcases bichrome_vector γ i e with hd | hd <;>
      simp only [hv, hd, level, Prod.fst_sub, Prod.snd_sub] at h0 <;>
      exact hε e (by unfold level; linarith)
  have hpass : ∀ e e', P e e' → tiltPassage ε (v e) (v e') + tiltPassage ε (-v e') (-v e) =
      (if 0 < level ε (v e') then 1 else 0) - if 0 < level ε (v e) then 1 else 0 := by
    intro e e' ⟨hne, _, _, hj⟩
    refine tiltPassage_add_neg (hlev e) (hlev e') fun hcr => ?_
    obtain ⟨t, ht⟩ : ∃ t : ℝ, v e' = t • v e := by
      refine ⟨level ε (v e') / level ε (v e), ?_⟩
      simp only [planeCross] at hcr
      have h0 := hlev e
      simp only [level] at h0 ⊢
      ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      · rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination -1 * hcr
      · rw [div_mul_eq_mul_div, eq_div_iff h0]; linear_combination (-ε) * hcr
    have ht0 : 0 < t := by
      rcases lt_trichotomy 0 t with h1 | h1 | h1
      · exact h1
      · exact absurd (by rw [ht, ← h1, zero_smul]; simp [level]) (hlev e')
      · exact absurd (show v e' = -((-t) • v e) by rw [ht]; module)
          (not_opposite hne hj (neg_pos.2 h1))
    rw [ht, show level ε (t • v e) = t * level ε (v e) by
      simp only [level, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring,
      mul_pos_iff_of_pos_left ht0]
  have hback : Γ.tiltRotation ε γ j i =
      ∑ e, ∑ e', if P e e' then tiltPassage ε (-v e') (-v e) else 0 := by
    rw [tiltRotation, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    by_cases hb : Γ.IsBichrome γ i j e ∧ Γ.IsBichrome γ i j e'
    · rw [(hends e hb.1).1, (hends e hb.1).2, (hends e' hb.2).1, (hends e' hb.2).2]
      refine if_congr ?_ (by simp only [hv, neg_sub]) rfl
      simp only [hP, IsBichrome, iff_comm (a := j ∈ _)]
      exact ⟨fun ⟨a, b, d, f⟩ => ⟨a.symm, d, b, f.symm⟩, fun ⟨a, b, d, f⟩ => ⟨a.symm, d, b, f.symm⟩⟩
    · rw [if_neg, if_neg]
      · exact fun hPe => hb ⟨hPe.2.1, hPe.2.2.1⟩
      · rintro ⟨-, b, d, -⟩
        exact hb ⟨fun x => d x.symm, fun x => b x.symm⟩
  have hin : ∀ e, (∑ e', if P e' e then if 0 < level ε (v e) then (1 : ℤ) else 0 else 0) =
      if Γ.IsBichrome γ i j e then if 0 < level ε (v e) then 1 else 0 else 0 := fun e => by
    by_cases he : Γ.IsBichrome γ i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_previous he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, hx.2.1, he, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.2.1]
  have hout : ∀ e, (∑ e', if P e e' then if 0 < level ε (v e) then (1 : ℤ) else 0 else 0) =
      if Γ.IsBichrome γ i j e then if 0 < level ε (v e) then 1 else 0 else 0 := fun e => by
    by_cases he : Γ.IsBichrome γ i j e
    · obtain ⟨x, hx, hu⟩ := h.exists_next he
      rw [Finset.sum_eq_single x (fun y _ hy => if_neg fun hPy =>
        hy (hu y ⟨hPy.1, hPy.2.2.1, hPy.2.2.2⟩)) (fun hn => absurd (Finset.mem_univ x) hn),
        if_pos ⟨hx.1, he, hx.2.1, hx.2.2⟩, if_pos he]
    · rw [if_neg he, Finset.sum_eq_zero fun y _ => if_neg fun hPy => he hPy.2.1]
  rw [hback, tiltRotation, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (show ∑ e, ∑ e',
    ((if P e e' then if 0 < level ε (v e') then (1 : ℤ) else 0 else 0) -
      if P e e' then if 0 < level ε (v e) then (1 : ℤ) else 0 else 0) = 0 from ?_)
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e' _ => ?_
    by_cases hPe : P e e'
    · rw [if_pos hPe, if_pos hPe, if_pos hPe, if_pos (show _ ∧ _ ∧ _ ∧ _ from hPe)]
      exact hpass e e' hPe
    · rw [if_neg hPe, if_neg hPe, if_neg hPe, if_neg (show ¬ (_ ∧ _ ∧ _ ∧ _) from hPe)]
      rfl
  · simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp only [hin, hout, sub_self]

end FoamCat.KhRTwo
