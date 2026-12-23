/-
The reduction of a closure statement for the normal forms at one word.
-/
import Canon.Lemmas.KacMoody.Spanning.Order

/-!
# Closure of the normal forms at one word

`KacMoody.Spanning.NF.of_spanOp_at` is the form of `KacMoody.Spanning.NF.of_spanOp_of_closed`
used in the induction on words: to show that a family of operators of spans of diagrams that
ends at a word `w'` sends the normal forms at `w'` to normal forms, given that it does so at
all smaller words, it is enough to treat, at the word `w'` itself, the normal forms of a word
`F_b E_x` and the sideways crossings and caps that meet the operator.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}

/-- To show that a family of operators of spans of diagrams from a word `d` to a word `c`
sends the normal forms at a word `w'` to normal forms, given that it does so at all the words
smaller than `w'`, it is enough to treat, at `w'`, the normal forms of a word `F_b E_x` and
the sideways crossings and caps at two letters that meet the word `c`. -/
theorem NF.of_spanOp_at {a : X}
    {Z : List (Letter I) → List (Letter I) → Module.End k (UFam k α R a)}
    {d c : List (Letter I)} (hZ : IsSpanOp a Z d c) (w' : List (Letter I))
    (hlt : ∀ (ur v : List (Letter I)) (f : UFam k α R a), Lt (ur.reverse ++ c ++ v) w' →
      NF a (ur.reverse ++ c ++ v) f → NF a (ur.reverse ++ d ++ v) (Z ur v f))
    (hbase : ∀ (ur v : List (Letter I)) (br x : List I) (T B : Module.End k (UFam k α R a)),
      ur.reverse ++ c ++ v = w' → ur.reverse ++ c ++ v = (Fword br).reverse ++ Eword x →
      PosOp a (Fword br) x br T → B ∈ Algebra.adjoin k (farBub k α R a) →
      NF a (ur.reverse ++ d ++ v) (Z ur v (T (capsOp a br (B (seed k α R a))))))
    (hsigma : ∀ (ur v ur' : List (Letter I)) (i j : I) (v' : List (Letter I))
      (f : UFam k α R a), ur.reverse ++ c ++ v = w' →
      ur.reverse ++ c ++ v = ur'.reverse ++ (1, i) :: (-1, j) :: v' →
      ur'.length < ur.length + c.length → ur.length < ur'.length + 2 →
      NF a (ur'.reverse ++ (-1, j) :: (1, i) :: v') f →
      NF a (ur.reverse ++ d ++ v) (Z ur v (Zsigma a ur' i j v' f)))
    (hcap : ∀ (ur v ur' : List (Letter I)) (i : I) (v' : List (Letter I)) (t : ℕ)
      (f : UFam k α R a), ur.reverse ++ c ++ v = w' →
      ur.reverse ++ c ++ v = ur'.reverse ++ (1, i) :: (-1, i) :: v' →
      ur'.length < ur.length + c.length → ur.length < ur'.length + 2 →
      NF a (ur'.reverse ++ v') f →
      NF a (ur.reverse ++ d ++ v) (Z ur v (Zcap a ur' i t v' f)))
    (ur v : List (Letter I)) (hw : ur.reverse ++ c ++ v = w') (f : UFam k α R a)
    (hf : NF a w' f) : NF a (ur.reverse ++ d ++ v) (Z ur v f) := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀, w₀ = w' := ⟨w', rfl⟩
  rw [← hw₀] at hf
  induction hf with
  | base br x T B hT hB => exact hbase ur v br x T B hw (hw.trans hw₀.symm) hT hB
  | sigma ur' i j v' f hf _ =>
    by_cases h1 : ur.length + c.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · refine NF.step_of_disjoint hZ (isCellOp_sigma a i j).isSpanOp
        (fun ur₀ v₀ g hg => (NF.sigma ur₀ i j v₀ g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw.trans hw₀.symm)
        (fun ur₁ v₁ h => hlt ur₁ v₁ f ?_ (hf.congr (by simpa using h.symm))) h1
      rw [h, ← hw₀]
      simpa using lt_swap ur'.reverse i j v'
    · exact hsigma ur v ur' i j v' f hw (hw.trans hw₀.symm) (by omega) (by omega) hf
  | cap ur' i v' t f hf _ =>
    by_cases h1 : ur.length + c.length ≤ ur'.length ∨ ur'.length + 2 ≤ ur.length
    · refine NF.step_of_disjoint hZ (isCellOp_cap a i t).isSpanOp
        (fun ur₀ v₀ g hg => (NF.cap ur₀ i v₀ t g (hg.congr (by simp))).congr (by simp))
        ur v ur' v' f (by simpa using hw.trans hw₀.symm)
        (fun ur₁ v₁ h => hlt ur₁ v₁ f ?_ (hf.congr (by simpa using h.symm))) h1
      rw [h, ← hw₀]
      simpa using lt_remove ur'.reverse (1, i) (-1, i) v'
    · exact hcap ur v ur' i v' t f hw (hw.trans hw₀.symm) (by omega) (by omega) hf
  | add w f g _ _ ihf ihg =>
    rw [map_add]
    exact NF.add _ _ _ (ihf hw₀) (ihg hw₀)
  | smul w r f _ ih =>
    rw [map_smul]
    exact NF.smul _ r _ (ih hw₀)
  | zero w =>
    rw [map_zero]
    exact NF.zero _

end Spanning

end KacMoody
