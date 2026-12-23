import Canon.KnotContact.LinkChord
import Canon.Lemmas.KnotContact.MorseChords
import Canon.Lemmas.KnotContact.OvalChords
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Basic
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Jet

/-!
# Chords read from jets

A chord of the Legendrian link of a knot and a point is determined by its ends.  So the chords,
their degeneracy and the lines that meet the link three times are read from the jets of the knot at
the parameters of the ends.

## Main results

* `KnotContact.finite_linkChord_of_finite`: the chords are finitely many if their parameters are.
* `KnotContact.hasMorseLinkChords_iff`: nondegeneracy in terms of jets.
* `KnotContact.hasSimpleLines_of_forall_ne`: lines that meet the link three times.
-/

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot} {p : Space}

/-- Every point of a knot has a parameter between `0` and `2π`, with the same derivative. -/
private theorem exists_mem_Ico (K : SpaceKnot) (s : ℝ) :
    ∃ t ∈ Ico 0 (2 * Real.pi), K 0 t = K 0 s ∧ deriv (K 0) t = deriv (K 0) s := by
  obtain ⟨t, ht, e⟩ := (K.periodic 0).exists_mem_Ico₀ Real.two_pi_pos s
  refine ⟨t, ht, e.symm, ?_⟩
  rw [← (deriv_parameter K t).1, ← e, (deriv_parameter K s).1]

/-- The chords of the link are finitely many if their parameters are. -/
theorem finite_linkChord_of_finite
    (h : {x ∈ Ico 0 (2 * Real.pi) ×ˢ Ico 0 (2 * Real.pi) | x.1 ≠ x.2 ∧
      (flatMap (jet (K 0) x.1, jet (K 0) x.2)).1 = 0}.Finite)
    (h' : {s ∈ Ico 0 (2 * Real.pi) | (footMap (jet (K 0) s, p)).1 = 0}.Finite) :
    Finite (LinkChord K p) := by
  let f (c : LinkChord K p) : Space × Space := (c.start.1, c.finish.1)
  have hn (c : LinkChord K p) : ‖c.start.2‖ = 1 :=
    c.start_mem.elim (fun h => h.choose_spec.2.1) And.right
  have hd (c : LinkChord K p) : c.finish.1 - c.start.1 = c.length • c.start.2 :=
    add_sub_cancel_left _ _
  have hl (c : LinkChord K p) : c.length = ‖c.finish.1 - c.start.1‖ := by
    rw [hd, norm_smul, hn, mul_one, Real.norm_of_nonneg c.length_pos.le]
  have hne (c : LinkChord K p) : c.finish.1 ≠ c.start.1 := fun e =>
    c.length_pos.ne' (by rw [hl, e, sub_self, norm_zero])
  have hf : Function.Injective f := fun c c' e => by
    have e₁ : c.start.1 = c'.start.1 := (Prod.ext_iff.1 e).1
    have e₂ : c.finish.1 = c'.finish.1 := (Prod.ext_iff.1 e).2
    have e₃ : c.length = c'.length := by rw [hl, hl, e₁, e₂]
    refine LinkChord.ext (Prod.ext e₁ (smul_right_injective _ c.length_pos.ne' ?_)) e₃
    change c.length • c.start.2 = c.length • c'.start.2
    rw [← hd, e₃, ← hd, e₁, e₂]
  refine Set.finite_univ_iff.1 (Finite.of_finite_image (((h.image fun x => (K 0 x.1, K 0 x.2)).union
    ((h'.image fun s => (K 0 s, p)).union (h'.image fun s => (p, K 0 s)))).subset ?_) hf.injOn)
  rintro _ ⟨c, -, rfl⟩
  have hc {q : Space} (hq : (q, c.start.2) ∈ unitConormal K ∪ unitFibre p) :
      (∃ s ∈ Ico 0 (2 * Real.pi), K 0 s = q ∧ ⟪c.start.2, deriv (K 0) s⟫ = 0) ∨ q = p :=
    hq.imp (fun ⟨s, e, _, e'⟩ => by
      obtain ⟨t, ht, e₁, e₂⟩ := exists_mem_Ico K s
      exact ⟨t, ht, e₁.trans e, e₂ ▸ e'⟩) And.left
  have hi {v : Space} (e : ⟪c.start.2, v⟫ = 0) : ⟪c.finish.1 - c.start.1, v⟫ = 0 := by
    rw [hd, real_inner_smul_left, e, mul_zero]
  have hi' {v : Space} (e : ⟪c.start.2, v⟫ = 0) : ⟪c.start.1 - c.finish.1, v⟫ = 0 := by
    rw [← neg_sub, inner_neg_left, hi e, neg_zero]
  rcases hc c.start_mem with ⟨s, hs, e, e'⟩ | e <;> rcases hc c.finish_mem with ⟨t, ht, a, a'⟩ | a
  · refine Or.inl ⟨(s, t), ⟨⟨hs, ht⟩, fun q => hne c ?_, Prod.ext ?_ ?_⟩, Prod.ext e a⟩
    · exact a.symm.trans ((congrArg (K 0) q).symm.trans e)
    · exact (congrArg₂ (fun x y => ⟪x - y, deriv (K 0) s⟫) e a).trans (hi' e')
    · exact (congrArg₂ (fun x y => ⟪x - y, deriv (K 0) t⟫) e a).trans (hi' a')
  · exact Or.inr (Or.inl ⟨s, ⟨hs, (congrArg₂ (fun x y => ⟪x - y, deriv (K 0) s⟫) e a.symm).trans
      (hi' e')⟩, Prod.ext e a.symm⟩)
  · exact Or.inr (Or.inr ⟨t, ⟨ht, (congrArg₂ (fun x y => ⟪x - y, deriv (K 0) t⟫) a e.symm).trans
      (hi a')⟩, Prod.ext e.symm a⟩)
  · exact absurd (a.trans e.symm) (hne c)

/-- The chords of the link are nondegenerate exactly if the point is off the knot and the conditions
on jets for a degenerate chord hold nowhere. -/
theorem hasMorseLinkChords_iff :
    HasMorseLinkChords K p ↔ (∀ s, K 0 s ≠ p) ∧
      (∀ s t, K 0 s ≠ K 0 t → chordMap (jet (K 0) s, jet (K 0) t) ≠ 0) ∧
        ∀ s, footMap (jet (K 0) s, p) ≠ 0 := by
  have hH (c : ReebChord K) {s t : ℝ} (hs : K 0 s = c.start.1) (ht : K 0 t = c.finish.1) :
      c.hessian.det = (chordMap (jet (K 0) s, jet (K 0) t)).2.2 := by
    rw [ReebChord.hessian, ← hs, ← ht, Matrix.det_fin_two_of, (deriv_parameter K s).1,
      (deriv_parameter K s).2, (deriv_parameter K t).1, (deriv_parameter K t).2, neg_mul_neg,
      ← sq]
    rfl
  have hF (s : ℝ) : footHessian K p (K 0 s) = (footMap (jet (K 0) s, p)).2 := by
    rw [footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2]
    rfl
  refine ⟨fun H => ⟨H.notMem, fun s t hst e => ?_, fun s e => ?_⟩, fun ⟨h₁, h₂, h₃⟩ =>
    ⟨h₁, fun c e => ?_, fun s e e' => h₃ s (Prod.ext e ((hF s).symm.trans e'))⟩⟩
  · -- the chord from `K s` to `K t`
    have hr : 0 < ‖K 0 t - K 0 s‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hst))
    have hf : (reebFlow ‖K 0 t - K 0 s‖ (K 0 s, ‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s))).1 =
        K 0 t := by
      simp [reebFlow, smul_smul, hr.ne']
    have hi {v : Space} (e : ⟪K 0 s - K 0 t, v⟫ = 0) :
        ⟪‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s), v⟫ = 0 := by
      rw [real_inner_smul_left, ← neg_sub, inner_neg_left, e, neg_zero, mul_zero]
    have hv : ‖‖K 0 t - K 0 s‖⁻¹ • (K 0 t - K 0 s)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne']
    exact H.pure ⟨(K 0 s, _), _, hr, ⟨s, rfl, hv, hi (congrArg Prod.fst e)⟩,
      ⟨t, hf.symm, hv, hi (congrArg (fun x => x.2.1) e)⟩⟩
        ((hH _ rfl hf.symm).trans (congrArg (fun x => x.2.2) e))
  · exact H.mixed s (congrArg Prod.fst e) ((hF s).trans (congrArg Prod.snd e))
  · obtain ⟨s, hs, hn, es⟩ := c.start_mem
    obtain ⟨t, ht, -, et⟩ := c.finish_mem
    have hd : K 0 s - K 0 t = -c.length • c.start.2 := by
      rw [hs, ht]
      simp [reebFlow]
    have hi {v : Space} (e : ⟪c.start.2, v⟫ = 0) : ⟪K 0 s - K 0 t, v⟫ = 0 := by
      rw [hd, real_inner_smul_left, e, mul_zero]
    refine h₂ s t (fun q => ?_) (Prod.ext (hi es) (Prod.ext (hi et) ((hH c hs ht).symm.trans e)))
    rw [q, sub_self, eq_comm, smul_eq_zero, neg_eq_zero] at hd
    exact hd.elim c.length_pos.ne' fun e => by simp [e] at hn

/-- No line of the Reeb flow meets the link three times if the conditions on values and derivatives
for such a line hold nowhere. -/
theorem hasSimpleLines_of_forall_ne
    (h : ∀ (x : Fin 3 → ℝ) (r : ℝ), Function.Injective (fun i => K 0 (x i)) →
      lineMap ((fun i => K 0 (x i), fun i => deriv (K 0) (x i)), r) ≠ 0)
    (h' : ∀ (x : Fin 2 → ℝ) (r : ℝ), Function.Injective (fun i => K 0 (x i)) →
      pointLineMap ((fun i => K 0 (x i), fun i => deriv (K 0) (x i)), p, r) ≠ 0) :
    HasSimpleLines (unitConormal K ∪ unitFibre p) := by
  intro x hx σ τ hσ hτ hσx hτx
  by_contra hne
  have hx0 : x.2 ≠ 0 := fun e => by
    have : ‖x.2‖ = 1 := hx.elim (fun h => h.choose_spec.2.1) And.right
    simp [e] at this
  let α : Fin 3 → ℝ := ![0, σ, τ]
  have hα : Function.Injective α := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp_all [α, hσ.ne, hτ.ne, hσ.ne', hτ.ne', eq_comm]
  let q (i : Fin 3) : Space := x.1 + α i • x.2
  have hq : Function.Injective q := fun i j e =>
    hα (smul_left_injective ℝ hx0 (add_left_cancel e))
  have hd (i j : Fin 3) : q i - q j = (α i - α j) • x.2 := by
    rw [add_sub_add_left_eq_sub, sub_smul]
  have hl {i j k : Fin 3} (e : j ≠ i) :
      q k - q i - ((α k - α i) / (α j - α i)) • (q j - q i) = 0 := by
    rw [hd, hd, smul_smul, div_mul_cancel₀ _ (sub_ne_zero.2 (hα.ne e)), sub_self]
  have hi {i j : Fin 3} {v : Space} (e : ⟪x.2, v⟫ = 0) : ⟪q i - q j, v⟫ = 0 := by
    rw [hd, real_inner_smul_left, e, mul_zero]
  have hm (i : Fin 3) : (q i, x.2) ∈ unitConormal K ∪ unitFibre p := by
    fin_cases i
    · simpa [q, α] using hx
    · exact hσx
    · exact hτx
  have hm (i : Fin 3) : (∃ s, K 0 s = q i ∧ ⟪x.2, deriv (K 0) s⟫ = 0) ∨ q i = p :=
    (hm i).imp (fun ⟨s, e, _, e'⟩ => ⟨s, e, e'⟩) And.left
  by_cases hp : ∃ k, q k = p
  · obtain ⟨k, hk⟩ := hp
    choose s hs hs' using fun j => (hm (k.succAbove j)).resolve_right fun e =>
      k.succAbove_ne j (hq (e.trans hk.symm))
    refine h' s ((α k - α (k.succAbove 0)) / (α (k.succAbove 1) - α (k.succAbove 0))) ?_ ?_
    · simp only [hs]
      exact hq.comp Fin.succAbove_right_injective
    · simp only [hs, ← hk]
      exact Prod.ext (hl (Fin.succAbove_right_injective.ne one_ne_zero))
        (funext fun j => hi (hs' j))
  · choose s hs hs' using fun i => (hm i).resolve_right fun e => hp ⟨i, e⟩
    refine h s ((α 2 - α 0) / (α 1 - α 0)) (by simpa only [hs] using hq) ?_
    simp only [hs]
    exact Prod.ext (hl one_ne_zero) (funext fun j => hi (hs' j))

end KnotContact

end
