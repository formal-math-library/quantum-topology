/-
The normal forms are stable under the bubbles.
-/
import Canon.Lemmas.KacMoody.Spanning.Base
import Canon.Lemmas.KacMoody.Brundan.InvSeries

/-!
# Stability of the normal forms under the bubbles

* `KacMoody.Spanning.NF.proj`: a normal form at a word is concentrated at this word.
* `KacMoody.Spanning.stab a w`: the algebra of the operators that keep the normal forms at the
  word `w`.
* `KacMoody.Spanning.closed_bub`: given the bubble slide through one strand
  (`KacMoody.Spanning.BubbleSlide`), the normal forms at a word that are stable under the dots
  on its letters are stable under the bubbles in its regions: a bubble is moved to the far right
  of the word, where it is absorbed by the bubbles of the normal forms
  (`KacMoody.Spanning.NF.far`).
* `KacMoody.Spanning.NF.ccwBub`: normal forms stable under the bubbles of a region are stable
  under the counterclockwise bubbles of a given degree, real or fake, of this region.
-/

universe u v w

open PresentedBicategory

namespace KacMoody

/-- The coefficients of the inverse power series `KacMoody.invSeries` of a family of elements
of a subalgebra are in the subalgebra. -/
theorem invSeries_mem {k : Type*} [CommRing k] {B : Type*} [Ring B] [Algebra k B]
    (S : Subalgebra k B) (c : k) {q : ℕ → B} (hq : ∀ b, q b ∈ S) (n a : ℕ) :
    invSeries k c q n a ∈ S := by
  induction n generalizing a with
  | zero => exact S.zero_mem
  | succ n ih =>
    rw [invSeries_succ]
    by_cases ha : a = n
    · subst ha
      rw [Function.update_self]
      split_ifs with h0
      · exact S.algebraMap_mem c
      · exact S.neg_mem (S.smul_mem (S.sum_mem fun b _ => S.mul_mem (ih b) (hq _)) c)
    · rw [Function.update_of_ne ha]
      exact ih a

namespace Spanning

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {c : X → I → kˣ} {a : X}

/-- A normal form at a word is concentrated in the entries at this word. -/
theorem NF.proj {w : List (Letter I)} {f : UFam k α R a} (hf : NF a w f)
    (ur v : List (Letter I)) (hw : ur.reverse ++ v = w) : P a ur v f = f := by
  induction hf generalizing ur v with
  | base br x T B hT hB =>
    have e := hT.proj (capsOp a br (B (seed k α R a)))
    rw [P] at e ⊢
    rw [hw]
    exact e
  | sigma ur' i j v' f _ _ => exact P_Zsigma a ur' ur i j v' v hw _
  | cap ur' i v' t f _ _ =>
    rw [P_Zdot_pow a ur' ur i _ v hw, P_Zcounit a ur' ur i v' v hw]
  | add w f g _ _ ihf ihg => rw [map_add, ihf ur v hw, ihg ur v hw]
  | smul w r f _ ih => rw [map_smul, ih ur v hw]
  | zero w => rw [map_zero]

/-- The algebra of the operators that keep the normal forms at the word `w`. -/
def stab (a : X) (w : List (Letter I)) : Subalgebra k (Module.End k (UFam k α R a)) where
  carrier := {D | ∀ f, NF a w f → NF a w (D f)}
  mul_mem' := fun hD hD' f hf => hD _ (hD' f hf)
  add_mem' := fun hD hD' f hf => NF.add w _ _ (hD f hf) (hD' f hf)
  algebraMap_mem' := fun r f hf => by
    rw [Module.algebraMap_end_apply]
    exact NF.smul w r f hf

/-- Given the bubble slide through one strand, the normal forms at a word that are stable under
the dots on its letters are stable under the bubbles in its regions. -/
theorem closed_bub (hS : BubbleSlide k α R a) (w : List (Letter I))
    (hdot : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)),
      ur.reverse ++ (1, i) :: v = w → ∀ f : UFam k α R a, NF a w f → NF a w (Zdot a ur i v f))
    (hdotF : ∀ (ur : List (Letter I)) (i : I) (v : List (Letter I)),
      ur.reverse ++ (-1, i) :: v = w → ∀ f : UFam k α R a, NF a w f → NF a w (ZdotF a ur i v f))
    (ur : List (Letter I)) (i : I) (m : ℕ) (v : List (Letter I)) (hw : ur.reverse ++ v = w)
    (f : UFam k α R a) (hf : NF a w f) :
    NF a w (ZbubCW a ur i m v f) ∧ NF a w (ZbubCCW a ur i m v f) := by
  have key : ∀ (v ur : List (Letter I)), ur.reverse ++ v = w →
      ∀ B ∈ bubAt k α R a ur i v, B ∈ stab a w := by
    intro v
    induction v with
    | nil =>
      intro ur hw B hB f hf
      have hur : ur = w.reverse := by
        rw [← hw]
        simp
      obtain ⟨m, rfl | rfl⟩ := hB
      · rw [hur]
        exact NF.far (isSpanOp_bubCW a i m) (Algebra.subset_adjoin ⟨i, m, Or.inl rfl⟩) hf
      · rw [hur]
        exact NF.far (isSpanOp_bubCCW a i m) (Algebra.subset_adjoin ⟨i, m, Or.inr rfl⟩) hf
    | cons l v ih =>
      intro ur hw B hB f hf
      obtain ⟨D, hD, e⟩ := hS ur i l v B hB
      rw [e, hf.proj ur (l :: v) hw]
      refine (Algebra.adjoin_le (S := stab a w) ?_ hD) f hf
      rintro D' (rfl | hD')
      · obtain ⟨s, j⟩ := l
        rcases Int.units_eq_one_or s with rfl | rfl
        · intro f hf
          rw [ZdotL, if_pos rfl]
          exact hdot ur j v hw f hf
        · intro f hf
          have hne : ¬((-1 : ℤˣ) = 1) := by decide
          rw [ZdotL, if_neg hne]
          exact hdotF ur j v hw f hf
      · exact ih (l :: ur) (by simpa using hw) D' hD'
  exact ⟨key v ur hw _ ⟨m, Or.inl rfl⟩ f hf, key v ur hw _ ⟨m, Or.inr rfl⟩ f hf⟩

/-- Normal forms stable under the bubbles of a region are stable under the counterclockwise
bubbles of a given degree, real or fake, of this region. -/
theorem NF.ccwBub {w : List (Letter I)} {ur : List (Letter I)} {i : I} {v : List (Letter I)}
    (hbub : ∀ (m : ℕ) (f : UFam k α R a), NF a w f →
      NF a w (ZbubCW a ur i m v f) ∧ NF a w (ZbubCCW a ur i m v f))
    (hw : ur.reverse ++ v = w) (n : ℕ) {f : UFam k α R a} (hf : NF a w f) :
    NF a w (ZccwBub h c a ur i n v f) := by
  by_cases hn : 0 ≤ -h i (wordAct (act α) v a) - 1 + n
  · rw [ZccwBub_of_nonneg a ur i n v hn]
    exact (hbub _ f hf).2
  · rw [ZccwBub_of_neg a ur i n v (not_le.1 hn), Module.End.mul_apply]
    have hq := invSeries_mem (stab a w) (((c (wordAct (act α) v a) i)⁻¹ : kˣ) : k)
      (q := fun b => ZbubCW a ur i (h i (wordAct (act α) v a) - 1 + b).toNat v)
      (fun b f hf => (hbub _ f hf).1) (n + 1) n f hf
    rwa [hq.proj ur v hw]

end Spanning

end KacMoody
