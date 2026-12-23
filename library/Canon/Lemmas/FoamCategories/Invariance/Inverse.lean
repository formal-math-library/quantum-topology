/-
A crossing is undone by the opposite one, from slides along a passage.
-/
import Canon.Lemmas.FoamCategories.Invariance.InverseExtremal
import Canon.Lemmas.FoamCategories.Invariance.Passages

/-!
# A crossing is undone by the opposite crossing

Let a label `n` stand right of the node `i`.  The passage that brings it next to the node and the
exchange with the right label lead, by thin letters `E_j` with `i < j`, to a weight that is
extremal at `i`, and the passage back gives a non-zero multiple of the identity.  So the composite
of the two opposite Rickard complexes is the identity as soon as it commutes along these letters.

* `FoamCat.nonempty_homotopyEquiv_of_not_unitSurvives`: where the identity is killed, any two
  complexes are homotopy equivalent.
* `FoamCat.nonempty_killedCrossingPair_identity`: the composite is the identity.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody QuantumGroup Limits

noncomputable section

namespace FoamCat

variable {k : Type u} [Field k] {n m : ℕ}

/-- If the identity of a weight is killed, any two complexes at it are homotopy equivalent. -/
theorem nonempty_homotopyEquiv_of_not_unitSurvives (lam : Fin m → ℤ)
    (h : ¬ UnitSurvives k n lam)
    (X Y : BoundedHomComplex (killedWeight (k := k) n lam) (killedWeight n lam)) :
    Nonempty (HomotopyEquiv X.1 Y.1) := by
  obtain ⟨t, ht⟩ := not_forall_not.1 h
  have hunit : 𝟙 (𝟙 (killedWeight (k := k) n lam)) = 0 := by
    obtain ⟨e⟩ := nonempty_killedWord_comp (k := k) (n := n) [] [] lam lam lam rfl rfl rfl t (-t)
    have hz : IsZero (killedWord (k := k) n [] lam lam rfl t) := (IsZero.iff_id_eq_zero _).2 ht
    have hz' : IsZero (killedWord (k := k) n [] lam lam rfl t ≫
        killedWord n [] lam lam rfl (-t)) := (IsZero.iff_id_eq_zero _).2 (by
      rw [← id_whiskerRight, (IsZero.iff_id_eq_zero _).1 hz]
      exact left_eq_add.1 ((congrArg (· ▷ _) (add_zero _).symm).trans
        (LocallyPreadditive.add_whiskerRight 0 0 _)))
    refine (IsZero.iff_id_eq_zero _).1 (hz'.of_iso ?_)
    exact eqToIso (by rw [add_neg_cancel]; exact (killedWord_nil lam).symm) ≪≫ e.symm
  have hall : ∀ P : killedWeight (k := k) n lam ⟶ killedWeight n lam, IsZero P := fun P =>
    (IsZero.iff_id_eq_zero _).2 (by
      have h₀ : ∀ (f g : killedWeight (k := k) n lam ⟶ killedWeight n lam),
          P ◁ (0 : f ⟶ g) = 0 := fun f g =>
        left_eq_add.1 ((congrArg (P ◁ ·) (add_zero _).symm).trans
          (LocallyPreadditive.whiskerLeft_add P 0 0))
      rw [← (ρ_ P).inv_hom_id, ← Category.id_comp (ρ_ P).hom, ← whiskerLeft_id, hunit, h₀,
        zero_comp, comp_zero])
  exact ⟨.ofIso (HomologicalComplex.Hom.isoOfComponents (fun p => (hall _).iso (hall _))
    fun _ _ _ => (hall _).eq_of_src _ _)⟩

/-- The thin letters of a word whose divided powers have one sign. -/
theorem mem_plainWord_nodeWord {w : List (ℤˣ × ℕ × ℕ)} {σ : ℤˣ} {j : ℕ}
    (hw : ∀ e ∈ w, (e.1 = σ ∨ e.2.2 = 0) ∧ j ≤ e.2.1) {l : Letter (Fin (m - 1))}
    (hl : l ∈ plainWord (nodeWord m w)) : l.1 = σ ∧ j ≤ (l.2 : ℕ) := by
  simp only [plainWord, List.mem_flatMap, nodeWord, List.mem_filterMap] at hl
  obtain ⟨x, ⟨e, he, hx⟩, hl⟩ := hl
  obtain ⟨h₁, h₂⟩ := hw e he
  obtain ⟨hr, rfl⟩ := List.mem_replicate.1 hl
  split at hx <;> cases hx
  exact ⟨h₁.resolve_right hr, h₂⟩

/-- A label `n` that moves leftwards raises. -/
theorem sign_transposeLetter_left {i c : ℕ} (hc : c ≤ n) :
    (transposeLetter i c n).1 = 1 ∨ (transposeLetter i c n).2.2 = 0 := by
  rcases hc.lt_or_eq with h | rfl
  · simp [transposeLetter, not_le_of_gt h]
  · simp [transposeLetter]

/-- **A crossing is undone by the opposite one.**  Let the weight have labels
`A, a, b, cs, n, B`, the crossing at the node between `a` and `b`, and let the composite of the
two Rickard complexes commute along the raising thin letters right of the node.  Then it is
homotopy equivalent to the identity. -/
theorem nonempty_killedCrossingPair_identity (i : Fin (m - 1)) (inverse : Bool)
    (A cs B : List ℕ) (a b : ℕ) (hA : A.length = i)
    (hlen : (A ++ a :: b :: cs ++ n :: B).length = m)
    (hle : ∀ c ∈ A ++ a :: b :: cs ++ n :: B, c ≤ n)
    (hcomm : ∀ j : Fin (m - 1), (i : ℕ) < j → ∀ (nu nu' : Fin m → ℤ)
      (hl : wordAct (act (glRoot m)) [((1 : ℤˣ), j)] nu = nu'),
      CommutesAlong (killedCrossingPair k n i inverse nu) (killedCrossingPair k n i inverse nu')
        (killedWord n [((1 : ℤˣ), j)] nu nu' hl 0)) :
    Nonempty (HomotopyEquiv (killedCrossingPair k n i inverse
        (fun x : Fin m => (((A ++ a :: b :: cs ++ n :: B).getD x 0 : ℕ) : ℤ))).1
      (identityComplex (killedWeight n
        (fun x : Fin m => (((A ++ a :: b :: cs ++ n :: B).getD x 0 : ℕ) : ℤ)))).1) := by
  set l := A ++ a :: b :: cs ++ n :: B with hl'
  set lam : Fin m → ℤ := fun x : Fin m => ((l.getD x 0 : ℕ) : ℤ) with hlam
  by_cases h0 : UnitSurvives k n lam
  swap
  · exact nonempty_homotopyEquiv_of_not_unitSurvives lam h0 _ _
  have hb : b ≤ n := hle b (by simp [l])
  have hcs : ∀ c ∈ cs, c ≤ n := fun c hc => hle c (by simp [l, hc])
  set L := leftwardWord n (A ++ [a, b]).length cs with hL
  set R := rightwardWord n (A ++ [a, b]).length cs with hR
  set u := transposeLetter (A ++ [a]).length b n :: L with hu
  set v := R ++ [transposeLetter (A ++ [a]).length n b] with hv
  have h₁ : wordLabels n L l = some ((A ++ [a, b]) ++ n :: cs ++ B) := by
    rw [hL, ← wordLabels_leftwardWord n le_rfl (A ++ [a, b]) cs B hcs, hl']
    simp
  have h₂ : wordLabels n u l = some (A ++ a :: n :: b :: cs ++ B) := by
    rw [hu, wordLabels_cons, h₁, Option.bind_some,
      show A ++ [a, b] ++ n :: cs ++ B = A ++ [a] ++ b :: n :: (cs ++ B) by simp,
      rungLabels_transposeLetter (A ++ [a]) (cs ++ B) b n hb le_rfl]
    simp
  have h₃ : wordLabels n (v ++ u) l = some l := by
    rw [wordLabels_append, h₂, Option.bind_some, hv, wordLabels_append, wordLabels_cons,
      wordLabels_nil, Option.bind_some]
    have e := rungLabels_transposeLetter (n := n) (A ++ [a]) (cs ++ B) n b le_rfl hb
    simp only [List.append_assoc, List.cons_append, List.nil_append] at e ⊢
    rw [e, Option.bind_some, hR, hl']
    simpa using wordLabels_rightwardWord n le_rfl (A ++ [a, b]) cs B hcs
  have hm : HasFactorialMultiplicity k n lam (v ++ u) := by
    have a₁ := HasFactorialMultiplicity.insertPassage h0 hlen rfl (Or.inr rfl) (A ++ [a, b]) cs B
      [] [] hcs (by simp [l]) (hasFactorialMultiplicity_nil n lam)
    have a₂ := HasFactorialMultiplicity.insertTranspose_labels h0 hlen rfl R L
      (A := A ++ [a]) (B := cs ++ B) (c := b) (d := n) le_rfl (by omega)
      (by simpa using h₁) (by simpa [hR, hL] using a₁)
    simpa [hu, hv] using a₂
  set mu : Fin m → ℤ := fun x : Fin m => (((A ++ a :: n :: b :: cs ++ B).getD x 0 : ℕ) : ℤ)
    with hmu
  have hw : wordAct (act (glRoot m)) (plainWord (nodeWord m u)) lam = mu :=
    wordAct_plainWord_nodeWord u hlen rfl h₂
  have hback : wordAct (act (glRoot m)) (plainWord (nodeWord m v)) mu = lam := by
    have := wordAct_plainWord_nodeWord (lam := lam) _ hlen rfl h₃
    rw [← hw]
    simp only [nodeWord_append, plainWord, List.flatMap_append, wordAct_append] at this
    exact this
  refine nonempty_homotopyEquiv_identity_of_word
    (fun nu => killedCrossingPair k n i inverse nu) lam mu v u hw hback ?_ ?_ hm
  · refine nonempty_killedCrossingPair_identity_of_extremal i inverse mu ?_ ?_
    · refine fun x => ⟨by simp [hmu], ?_⟩
      have hx : (A ++ a :: n :: b :: cs ++ B).getD x 0 ∈ A ++ a :: n :: b :: cs ++ B := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by simp [l] at hlen ⊢; omega), Option.getD_some]
        exact List.getElem_mem _
      refine Int.ofNat_le.2 ?_
      revert hx
      generalize (A ++ a :: n :: b :: cs ++ B).getD x 0 = y
      intro hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with (h | h | h | h | h) | h
      · exact hle _ (by simp [l, h])
      · exact h ▸ hle a (by simp [l])
      · exact h.le
      · exact h ▸ hb
      · exact hcs _ h
      · exact hle _ (by simp [l, h])
    · refine Or.inr (Or.inr (Or.inr ?_))
      simp [hmu, List.getD_eq_getElem?_getD, ← hA]
  · intro p x r hp nu nu' hstep _
    obtain ⟨hx₁, hx₂⟩ := mem_plainWord_nodeWord (σ := (1 : ℤˣ)) (j := (i : ℕ) + 1) (w := u)
      (fun e he => by
      simp only [hu, hL, List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨sign_transposeLetter_left hb, by unfold transposeLetter; split_ifs <;> simp [← hA]⟩
      · obtain ⟨t, ht, rfl⟩ := List.mem_mapIdx.1 he
        exact ⟨sign_transposeLetter_left (hcs _ (List.getElem_mem ht)),
          by unfold transposeLetter; split_ifs <;> simp [← hA] <;> omega⟩)
      (l := x) (by rw [hp]; simp)
    obtain ⟨σ, j⟩ := x
    obtain rfl : σ = 1 := hx₁
    exact hcomm j hx₂ nu nu' hstep

end FoamCat

end
