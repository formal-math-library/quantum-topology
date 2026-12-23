/-
Cluster families across a birth or a death between labelled braids.
-/
import Canon.Lemmas.Grid.Concordance.Birth
import Canon.Lemmas.Grid.Concordance.BirthBlock
import Canon.Lemmas.Grid.Concordance.BraidSaddle
import Canon.Lemmas.Grid.Concordance.Death
import Canon.Lemmas.Grid.Concordance.Invariance

/-!
# Births and deaths between labelled braids

Let the labelled braids of two grid diagrams be, up to labelled Markov moves, a word and the same
word with one straight strand more, of a new label.  Then labelled grid moves join the diagrams to
a diagram and to that diagram with a small unknot next to a column of a prescribed label, the
unknot in either of its two positions.  So a birth carries cluster families to the level one higher,
and a death of a component that shares its cluster to the level one lower.

* `Braid.LMarkovEquiv.range_eq`: labelled Markov moves keep the set of the labels.
* `Grid.Diagram.exists_strandLabel_eq`: every component has a strand.
* `Grid.Diagram.IsBraidBirth`: the situation, the second diagram having one component more.
* `Grid.Diagram.IsBraidBirth.exists_splitUnknot`: the diagrams with the small unknots.
* `Grid.Diagram.IsBraidBirth.birth`, `Grid.Diagram.IsBraidBirth.death`: the families.
-/

namespace Braid

/-- Labelled Markov moves keep the set of the labels. -/
theorem LMarkovEquiv.range_eq {ι : Type*} {x y : (n : ℕ) × BraidGroup n × (Fin n → ι)}
    (h : LMarkovEquiv x y) : Set.range x.2.2 = Set.range y.2.2 := by
  induction h with
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | rel x y h =>
    have hstab : ∀ {a b : (n : ℕ) × BraidGroup n × (Fin n → ι)}, IsLabelledStabilisation a b →
        Set.range a.2.2 = Set.range b.2.2 := by
      rintro a b ⟨i, -, rfl | rfl⟩ <;>
        simp [Fin.range_snoc, Set.insert_eq_of_mem (Set.mem_range_self i)]
    rcases h with ⟨α, rfl⟩ | h | h
    · exact ((EquivLike.range_comp x.2.2 _)).symm
    · exact hstab h
    · exact (hstab h).symm

end Braid

namespace Grid

namespace Diagram

variable {n n' l : ℕ}

/-- In a validly labelled diagram some strand of the braid has a given label: the link turns back
in the rightmost column of a component. -/
theorem exists_strandLabel_eq (G : Diagram n) {lab : Fin n → Fin l} (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) (t : Fin l) : ∃ a, G.strandLabel lab a = t := by
  obtain ⟨c₀, hc₀⟩ := G.exists_label_eq e he t
  obtain ⟨c, hc, hmax⟩ := (Finset.univ.filter fun c => lab c = t).exists_maximal ⟨c₀, by simpa⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc hmax
  have hlab : lab (G.next c) = t := by rw [← he, G.comp_next, he, hc]
  have hle : G.next c ≤ c := le_of_not_gt fun h => absurd (hmax hlab h.le) (not_le.2 h)
  have hne : G.next c ≠ c := fun h => by
    have h' := congrArg G.X h
    rw [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h'
    exact G.O_ne_X c h'
  have hmem : G.O c ∈ G.rowsBefore 0 := by
    simp only [rowsBefore, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact Or.inr ⟨Fin.lt_def.1 (lt_of_le_of_ne hle hne), Or.inr (Nat.zero_le _)⟩
  exact ⟨_, (G.strandLabel_rankBefore lab hmem).trans (by rw [Equiv.symm_apply_apply, hc])⟩

/-- The two new columns of a small unknot are a component of their own. -/
theorem comp_splitUnknot_succAbove_ne (G : Diagram n) (p r : Fin (n + 1)) (b : Bool) (i : Fin n) :
    (G.splitUnknot p r b).comp (p.succ.succAbove (p.succAbove i)) ≠
      (G.splitUnknot p r b).comp p.succ := by
  set D := G.splitUnknot p r b with hD
  have h1 : D.next p.succ = p.castSucc := by
    rw [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    have hp : p.castSucc = p.succ.succAbove p := (Fin.succAbove_succ_self p).symm
    cases b <;> simp only [hD, splitUnknot, Bool.false_eq_true, ↓reduceIte] <;>
      rw [hp, insertPoint_apply_succAbove, insertPoint_apply_self, insertPoint_apply_self] <;>
      simp
  have h2 : D.next p.castSucc = p.succ := by
    rw [next, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq]
    have hp : p.castSucc = p.succ.succAbove p := (Fin.succAbove_succ_self p).symm
    cases b <;> simp only [hD, splitUnknot, Bool.false_eq_true, ↓reduceIte] <;>
      rw [hp, insertPoint_apply_succAbove, insertPoint_apply_self, insertPoint_apply_self] <;>
      simp
  intro h
  obtain ⟨k, -, hk⟩ := (Equiv.Perm.SameCycle.symm (Quotient.exact h)).exists_pow_eq'
  have horbit : ∀ k : ℕ, (D.next ^ k) p.succ = p.succ ∨ (D.next ^ k) p.succ = p.castSucc := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with ih | ih <;> rw [ih]
      exacts [Or.inr h1, Or.inl h2]
  rcases horbit k with h' | h' <;> rw [hk] at h'
  · exact Fin.succAbove_ne _ _ h'
  · rw [← Fin.succAbove_succ_self p] at h'
    exact Fin.succAbove_ne _ _ (Fin.succAbove_right_injective h')

/-- The labelled braids of the two labelled diagrams are, up to labelled Markov moves, a word and
the same word with one straight strand more, labelled `j₀`, the labels of the first being carried
past `j₀`. -/
def IsBraidBirth (G : Diagram n) (lab : Fin n → Fin l) (G' : Diagram n')
    (lab' : Fin n' → Fin (l + 1)) (j₀ : Fin (l + 1)) : Prop :=
  ∃ (s : ℕ) (w : List (Fin (s - 1) × Bool)) (f : Fin s → Fin l),
    (∀ k, f (Braid.strandPerm w k) = f k) ∧
      Braid.LMarkovEquiv
        (⟨G.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G.braidWord), G.strandLabel lab⟩ :
          (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l))
        ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w), f⟩ ∧
      Braid.LMarkovEquiv
        (⟨G'.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk G'.braidWord),
          G'.strandLabel lab'⟩ : (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin (l + 1)))
        ⟨s + 1, Braid.BraidGroup.inclSucc s (Braid.BraidGroup.mk s (FreeGroup.mk w)),
          Fin.snoc (α := fun _ => Fin (l + 1)) (j₀.succAbove ∘ f) j₀⟩

/-- **The diagrams with small unknots of a birth between labelled braids.**  The unknots lie next
to a column of a prescribed label `t`. -/
theorem IsBraidBirth.exists_splitUnknot {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin l}
    {lab' : Fin n' → Fin (l + 1)} {j₀ : Fin (l + 1)} (h : IsBraidBirth G lab G' lab' j₀)
    (e : G.Component ≃ Fin l) (he : ∀ c, e (G.comp c) = lab c)
    (e' : G'.Component ≃ Fin (l + 1)) (he' : ∀ c, e' (G'.comp c) = lab' c) (t : Fin l) :
    ∃ (N : ℕ) (H : Diagram N) (μ : Fin N → Fin l) (ε : H.Component ≃ Fin l) (c j : Fin N),
      (∀ i, ε (H.comp i) = μ i) ∧ μ c = t ∧ H.X c = j ∧ G.LMoveEquiv lab H μ ∧
      ∀ b : Bool, ∃ (ν : Fin (N + 2) → Fin (l + 1))
          (ε' : (H.splitUnknot c.succ (if b then j.succ else j.castSucc) b).Component ≃
            Fin (l + 1)),
        (∀ i, ε' ((H.splitUnknot c.succ (if b then j.succ else j.castSucc) b).comp i) = ν i) ∧
        (∀ i, ν (c.succ.succ.succAbove (c.succ.succAbove i)) = j₀.succAbove (μ i)) ∧
        ν c.succ.castSucc = j₀ ∧ ν c.succ.succ = j₀ ∧
        G'.LMoveEquiv lab' (H.splitUnknot c.succ (if b then j.succ else j.castSucc) b) ν := by
  obtain ⟨s, w, f, hf, hG, hG'⟩ := h
  obtain ⟨a, ha⟩ := G.exists_strandLabel_eq e he t
  obtain ⟨k, hk⟩ : t ∈ Set.range f := hG.range_eq ▸ ⟨a, ha⟩
  obtain ⟨N, H, μ, c, j, hμc, hj, hμ, hσ, hb⟩ :=
    exists_birthBlock w (j₀.succAbove ∘ f) (fun i => congrArg j₀.succAbove (hf i)) k j₀
  have : Nonempty (Fin l) := ⟨t⟩
  have hinv : Function.LeftInverse (Function.invFun j₀.succAbove) j₀.succAbove :=
    Function.leftInverse_invFun Fin.succAbove_right_injective
  set r := Function.invFun j₀.succAbove with hr
  have hσr : (⟨H.braidStrands, Braid.BraidGroup.mk _ (FreeGroup.mk H.braidWord),
      H.strandLabel (r ∘ μ)⟩ : (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l)) =
      ⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w), f⟩ := by
    have h := congrArg (fun x : (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin (l + 1)) =>
      (⟨x.1, x.2.1, r ∘ x.2.2⟩ : (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l))) hσ
    have hf' : r ∘ (j₀.succAbove ∘ f) = f := funext fun i => hinv (f i)
    exact h.trans (congrArg (fun g => (⟨s, Braid.BraidGroup.mk s (FreeGroup.mk w), g⟩ :
      (k : ℕ) × Braid.BraidGroup k × (Fin k → Fin l))) hf')
  have hlab : ∀ c, lab (G.next c) = lab c := fun c => by rw [← he, ← he, comp_next]
  have hlab' : ∀ c, lab' (G'.next c) = lab' c := fun c => by rw [← he', ← he', comp_next]
  have hm : G.LMoveEquiv lab H (r ∘ μ) := G.lMoveEquiv_of_lMarkovEquiv H lab (r ∘ μ) hlab
    (fun i => congrArg r (hμ i)) (by rw [hσr]; exact hG)
  obtain ⟨ε, hε⟩ := hm.exists_equiv e he
  have main : ∀ b : Bool, ∃ (ν : Fin (N + 2) → Fin (l + 1))
      (ε' : (H.splitUnknot c.succ (if b then j.succ else j.castSucc) b).Component ≃ Fin (l + 1)),
      (∀ i, ε' ((H.splitUnknot c.succ (if b then j.succ else j.castSucc) b).comp i) = ν i) ∧
      (∀ i, ν (c.succ.succ.succAbove (c.succ.succAbove i)) = μ i) ∧
      ν c.succ.castSucc = j₀ ∧ ν c.succ.succ = j₀ ∧
      G'.LMoveEquiv lab' (H.splitUnknot c.succ (if b then j.succ else j.castSucc) b) ν := by
    intro b
    obtain ⟨ν, hνold, hν₁, hν₂, hν, hσ'⟩ := hb b
    have hm' := G'.lMoveEquiv_of_lMarkovEquiv _ lab' ν hlab' hν (by rw [hσ']; exact hG')
    obtain ⟨ε', hε'⟩ := hm'.exists_equiv e' he'
    exact ⟨ν, ε', hε', hνold, hν₁, hν₂, hm'⟩
  have hne : ∀ i, μ i ≠ j₀ := fun i hi => by
    obtain ⟨ν, ε', hε', hold, -, hν₂, -⟩ := main false
    refine H.comp_splitUnknot_succAbove_ne c.succ _ false i (ε'.injective ?_)
    rw [hε', hε', hold, hν₂, hi]
  have hμr : ∀ i, j₀.succAbove (r (μ i)) = μ i := fun i =>
    Function.invFun_eq (Fin.exists_succAbove_eq (hne i))
  refine ⟨N, H, r ∘ μ, ε, c, j, hε, ?_, hj, hm, fun b => ?_⟩
  · rw [Function.comp_apply, hμc, Function.comp_apply, hinv, hk]
  · simpa only [Function.comp_apply, hμr] using main b

section Families

variable {G : Diagram n} {G' : Diagram n'} {lab : Fin n → Fin l} {lab' : Fin n' → Fin (l + 1)}
  {j₀ : Fin (l + 1)}
  {P : ∀ {n l : ℕ}, Diagram n → (Fin l → Fin n) → (Fin l → ℕ) → ℤ → Prop}

/-- **A birth carries cluster families to the level one higher**, the new component a cluster
of its own. -/
theorem IsBraidBirth.birth (h : IsBraidBirth G lab G' lab' j₀) (hP : IsFamilyKind P) (hl : 0 < l)
    (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) (e' : G'.Component ≃ Fin (l + 1))
    (he' : ∀ c, e' (G'.comp c) = lab' c) {m : Fin l → Fin n}
    (hm : ∀ t, lab (m t) = t) {m' : Fin (l + 1) → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin l → ℕ} {k : ℕ} (hc : ∀ t, cl t ≠ k) {L : ℤ} (hF : P G m cl L) :
    P G' m' (Fin.insertNth j₀ k cl) (L + 1) := by
  obtain ⟨N, H, μ, ε, c, j, hε, -, rfl, hH, hb⟩ := h.exists_splitUnknot e he e' he' ⟨0, hl⟩
  obtain ⟨ν, ε', hε', hold, hν, -, hH'⟩ := hb false
  obtain ⟨mH, hmH⟩ := H.exists_marking ε hε
  let mH' : Fin (l + 1) → Fin (N + 2) :=
    Fin.insertNth j₀ c.succ.castSucc fun t => c.succ.succ.succAbove (c.succ.succAbove (mH t))
  have hmH' : ∀ t, ν (mH' t) = t := fun t => by
    induction t using Fin.succAboveCases j₀ with
    | x => simp only [mH', Fin.insertNth_apply_same, hν]
    | p t => simp only [mH', Fin.insertNth_apply_succAbove, hold, hmH]
  refine (hP.lMove hH' e' he' hm' hmH' _ _).2 ?_
  obtain ⟨Φ, hΦ⟩ := H.exists_familyMap_splitUnknot_false (m := mH) (m' := mH') (cl := cl)
    (cl' := Fin.insertNth j₀ k cl) c j₀
    (fun t => Fin.insertNth_apply_succAbove ..) (fun t => Fin.insertNth_apply_succAbove ..)
    fun t => by simpa using hc t
  exact hP.map hΦ ((hP.lMove hH e he hm hmH _ _).1 hF)

/-- **A death of a component that shares its cluster carries cluster families to the level one
lower.** -/
theorem IsBraidBirth.death (h : IsBraidBirth G lab G' lab' j₀) (hP : IsFamilyKind P)
    (e : G.Component ≃ Fin l)
    (he : ∀ c, e (G.comp c) = lab c) (e' : G'.Component ≃ Fin (l + 1))
    (he' : ∀ c, e' (G'.comp c) = lab' c) {m : Fin l → Fin n}
    (hm : ∀ t, lab (m t) = t) {m' : Fin (l + 1) → Fin n'} (hm' : ∀ t, lab' (m' t) = t)
    {cl : Fin (l + 1) → ℕ} {a : Fin l} (hi : cl (j₀.succAbove a) = cl j₀) {L : ℤ}
    (hF : P G' m' cl L) :
    P G m (cl ∘ j₀.succAbove) (L - 1) := by
  obtain ⟨N, H, μ, ε, c, j, hε, hμc, rfl, hH, hb⟩ := h.exists_splitUnknot e he e' he' a
  obtain ⟨ν, ε', hε', hold, hν, -, hH'⟩ := hb true
  obtain ⟨mH₀, hmH₀⟩ := H.exists_marking ε hε
  let mH := Function.update mH₀ a (H.O.symm (H.X c))
  have hmH : ∀ t, μ (mH t) = t := fun t => by
    rcases eq_or_ne t a with rfl | ht
    · simp only [mH, Function.update_self]
      rw [← hε, ← H.comp_next (H.O.symm (H.X c)), next, Equiv.Perm.mul_apply,
        Equiv.apply_symm_apply, Equiv.Perm.inv_def, Equiv.symm_apply_apply, hε, hμc]
    · simp only [mH, Function.update_of_ne ht, hmH₀]
  let mH' : Fin (l + 1) → Fin (N + 2) :=
    Fin.insertNth j₀ c.succ.castSucc fun t => c.succ.succ.succAbove (c.succ.succAbove (mH t))
  have hmH' : ∀ t, ν (mH' t) = t := fun t => by
    induction t using Fin.succAboveCases j₀ with
    | x => simp only [mH', Fin.insertNth_apply_same, hν]
    | p t => simp only [mH', Fin.insertNth_apply_succAbove, hold, hmH]
  refine (hP.lMove hH e he hm hmH _ _).2 ?_
  obtain ⟨Φ, hΦ⟩ := H.exists_familyMap_splitUnknot_true (m := mH) (m' := mH') (cl' := cl) j₀ a
    (fun t => Fin.insertNth_apply_succAbove ..) (Or.inl (Fin.insertNth_apply_same ..))
    (Function.update_self ..) hi
  rw [sub_eq_add_neg]
  exact hP.map hΦ ((hP.lMove hH' e' he' hm' hmH' _ _).1 hF)

end Families

end Diagram

end Grid
