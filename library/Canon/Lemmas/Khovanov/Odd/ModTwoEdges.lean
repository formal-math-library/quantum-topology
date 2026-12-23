/-
The odd edge maps with `2 = 0` are, on labelled wedges, the even multiplication and
comultiplication.
-/
import Canon.Lemmas.Khovanov.Odd.LabelBasis
import Canon.Khovanov.Basic

/-!
# Odd merge and split maps modulo two

Over a ring with `2 = 0` the algebra map that identifies two basis vectors `a₁`, `a₂` acts on
labelled wedges by the structure constants `KhovanovB.mulCoeff`, and the map
`ω ↦ (a₁ - a₂) ω̃`, `ω̃` the preimage of `ω` given by a section of such a map, by the structure
constants `KhovanovB.comulCoeff`.  These are Khovanov's maps for `R[a_z] / (a_z ^ 2)`.
-/

namespace KhovanovOdd

open Module ExteriorAlgebra KhovanovB

variable {R : Type*} [CommRing R] {M M' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M']
  [Module R M'] {Z Z' : Type*} [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z']
  (b : Basis Z R M) (b' : Basis Z' R M')

omit [Fintype Z] [DecidableEq Z] [Fintype Z'] [DecidableEq Z'] in
/-- A map of circles in which exactly the circles `a₁` and `a₂` are identified. -/
theorem injOn_iff_of_pair {f : Z → Z'} {a₁ a₂ : Z} (hne : a₁ ≠ a₂) (hfa : f a₁ = f a₂)
    (hf : ∀ z z', f z = f z' → z = z' ∨ (z = a₁ ∨ z = a₂) ∧ (z' = a₁ ∨ z' = a₂)) (l : Z → Bool) :
    Set.InjOn f {z | l z = true} ↔ ¬ (l a₁ = true ∧ l a₂ = true) := by
  constructor
  · rintro h ⟨h1, h2⟩
    exact hne (h h1 h2 hfa)
  · intro h z hz z' hz' e
    rcases hf z z' e with rfl | ⟨h1, h2⟩
    · rfl
    · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · rfl
      · exact absurd ⟨hz, hz'⟩ h
      · exact absurd ⟨hz', hz⟩ h
      · rfl

/-- The merge map modulo two, on labelled wedges, is the multiplication of the even theory. -/
theorem repr_merge_labelBasis (h2 : (2 : R) = 0)
    (F : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M') {f : Z → Z'}
    (hF : ∀ z, F (ι R (b z)) = ι R (b' (f z))) {a₁ a₂ : Z} (hne : a₁ ≠ a₂) (hfa : f a₁ = f a₂)
    (hsurj : Function.Surjective f)
    (hf : ∀ z z', f z = f z' → z = z' ∨ (z = a₁ ∨ z = a₂) ∧ (z' = a₁ ∨ z' = a₂))
    (l : Z → Bool) (l' : Z' → Bool) :
    (labelBasis b').repr (F (labelBasis b l)) l' =
      if ∀ z, z ≠ a₁ → z ≠ a₂ → l' (f z) = l z then
        ((mulCoeff (l a₁) (l a₂) (l' (f a₁)) : ℤ) : R) else 0 := by
  obtain ⟨hinj, hnot⟩ := algHom_labelBasis b h2 b' F f hF l
  by_cases hboth : l a₁ = true ∧ l a₂ = true
  · have h := (injOn_iff_of_pair hne hfa hf l).not.2 (not_not_intro hboth)
    rw [hnot h, map_zero, Finsupp.zero_apply, hboth.1, hboth.2]
    cases l' (f a₁) <;> simp [mulCoeff]
  · rw [hinj ((injOn_iff_of_pair hne hfa hf l).2 hboth), Basis.repr_self, Finsupp.single_apply]
    have hm : ((mulCoeff (l a₁) (l a₂) (l' (f a₁)) : ℤ) : R) =
        if l' (f a₁) = (l a₁ || l a₂) then 1 else 0 := by
      revert hboth
      cases l a₁ <;> cases l a₂ <;> cases l' (f a₁) <;> simp [mulCoeff]
    rw [hm, ← ite_and]
    refine if_congr ?_ rfl rfl
    have hother : ∀ z, z ≠ a₁ → z ≠ a₂ →
        decide (∃ y, l y = true ∧ f y = f z) = l z := by
      intro z h1 h2'
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      refine ⟨?_, fun h => ⟨z, h, rfl⟩⟩
      rintro ⟨y, hy, e⟩
      rcases hf y z e with rfl | ⟨-, hz⟩
      · exact hy
      · exact absurd hz (by simp [h1, h2'])
    have hpair : decide (∃ y, l y = true ∧ f y = f a₁) = (l a₁ || l a₂) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bool.or_eq_true]
      refine ⟨?_, ?_⟩
      · rintro ⟨y, hy, e⟩
        rcases hf y a₁ e with rfl | ⟨hy', -⟩
        · exact Or.inl hy
        · rcases hy' with rfl | rfl
          · exact Or.inl hy
          · exact Or.inr hy
      · rintro (h | h)
        · exact ⟨a₁, h, rfl⟩
        · exact ⟨a₂, h, hfa.symm⟩
    constructor
    · intro h
      refine ⟨fun z h1 h2' => ?_, ?_⟩
      · rw [← h]
        exact hother z h1 h2'
      · rw [← h]
        exact hpair
    · rintro ⟨h1, h2'⟩
      funext z'
      obtain ⟨z, rfl⟩ := hsurj z'
      by_cases e1 : z = a₁
      · rw [e1, h2']
        exact hpair
      · by_cases e2 : z = a₂
        · rw [e2, ← hfa, h2']
          exact hpair
        · rw [h1 z e1 e2]
          exact hother z e1 e2

/-- The split map modulo two, on labelled wedges, is the comultiplication of the even theory:
`g` identifies the new circles `a₁`, `a₂`, and `F` is the algebra map of a section `h` of `g`
that picks `a₁` over them. -/
theorem repr_split_labelBasis (h2 : (2 : R) = 0)
    (F : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M') {g : Z' → Z} {h : Z → Z'}
    (hF : ∀ z, F (ι R (b z)) = ι R (b' (h z))) {a₁ a₂ : Z'} (hne : a₁ ≠ a₂)
    (hga : g a₁ = g a₂) (hgh : ∀ z, g (h z) = z) (h1 : h (g a₁) = a₁)
    (hg : ∀ z z', g z = g z' → z = z' ∨ (z = a₁ ∨ z = a₂) ∧ (z' = a₁ ∨ z' = a₂))
    (l : Z → Bool) (l' : Z' → Bool) :
    (labelBasis b').repr (ι R (b' a₁ - b' a₂) * F (labelBasis b l)) l' =
      if ∀ z', z' ≠ a₁ → z' ≠ a₂ → l' z' = l (g z') then
        ((comulCoeff (l (g a₁)) (l' a₁) (l' a₂) : ℤ) : R) else 0 := by
  -- the image of the labelling puts the label of the circle on `a₁`
  obtain ⟨m, hm⟩ : ∃ m : Z' → Bool, ∀ z', m z' = if z' = a₂ then false else l (g z') :=
    ⟨_, fun _ => rfl⟩
  have hm1 : m a₁ = l (g a₁) := by rw [hm, if_neg hne]
  have hm2 : m a₂ = false := by rw [hm, if_pos rfl]
  have hsec : ∀ z', z' ≠ a₂ → h (g z') = z' := by
    intro z' hz'
    rcases hg _ _ (hgh (g z')) with e | ⟨-, e | e⟩
    · exact e
    · rw [e, h1]
    · exact absurd e hz'
  have hlift : F (labelBasis b l) = labelBasis b' m := by
    have hinj : Set.InjOn h {z | l z = true} := fun z _ w _ e => by rw [← hgh z, e, hgh]
    rw [(algHom_labelBasis b h2 b' F h hF l).1 hinj]
    congr 1
    funext z'
    rw [Bool.eq_iff_iff, decide_eq_true_eq, hm]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [if_neg ?_, hgh]
      · exact hz
      · intro e
        have e' : z = g a₁ := by rw [← hgh z, e, hga]
        exact hne (by rw [← h1, ← e', e])
    · intro hz
      split_ifs at hz with e
      exact ⟨g z', hz, hsec z' e⟩
  have hsub : ι R (b' a₁ - b' a₂) = ι R (b' a₁) + ι R (b' a₂) := by
    rw [map_sub, sub_eq_add_neg]
    congr 1
    exact neg_eq_of_add_eq_zero_left (by rw [← two_smul R (ι R (b' a₂)), h2, zero_smul])
  rw [hlift, hsub, add_mul, ι_mul_labelBasis b' h2, ι_mul_labelBasis b' h2]
  have hrest : ∀ u : Z' → Bool, (∀ z', z' ≠ a₁ → z' ≠ a₂ → u z' = l (g z')) →
      (l' = u ↔ (∀ z', z' ≠ a₁ → z' ≠ a₂ → l' z' = l (g z')) ∧
        l' a₁ = u a₁ ∧ l' a₂ = u a₂) := by
    intro u hu
    constructor
    · rintro rfl
      exact ⟨hu, rfl, rfl⟩
    · rintro ⟨h1, h3, h4⟩
      funext z'
      by_cases e1 : z' = a₁
      · rw [e1, h3]
      by_cases e2 : z' = a₂
      · rw [e2, h4]
      rw [h1 z' e1 e2, hu z' e1 e2]
  have hu1 : ∀ z', z' ≠ a₁ → z' ≠ a₂ → Function.update m a₁ true z' = l (g z') := by
    intro z' e1 e2
    rw [Function.update_of_ne e1, hm, if_neg e2]
  have hu2 : ∀ z', z' ≠ a₁ → z' ≠ a₂ → Function.update m a₂ true z' = l (g z') := by
    intro z' e1 e2
    rw [Function.update_of_ne e2, hm, if_neg e2]
  rw [hm1, hm2, if_neg (Bool.false_ne_true), map_add, Finsupp.add_apply, Basis.repr_self,
    Finsupp.single_apply]
  have e2 : (Function.update m a₂ true = l') ↔ _ :=
    eq_comm.trans (hrest _ hu2)
  rw [if_congr e2 rfl rfl, Function.update_self, Function.update_of_ne hne, hm1]
  cases hl : l (g a₁)
  · rw [if_neg Bool.false_ne_true, Basis.repr_self, Finsupp.single_apply,
      if_congr (eq_comm.trans (hrest _ hu1)) rfl rfl, Function.update_self,
      Function.update_of_ne hne.symm, hm2]
    by_cases hall : ∀ z', z' ≠ a₁ → z' ≠ a₂ → l' z' = l (g z')
    · rw [if_pos hall]
      simp only [and_iff_right hall]
      cases l' a₁ <;> cases l' a₂ <;> simp [comulCoeff]
    · rw [if_neg hall, if_neg (fun h => hall h.1), if_neg (fun h => hall h.1), add_zero]
  · rw [if_pos rfl, map_zero, Finsupp.zero_apply, zero_add]
    by_cases hall : ∀ z', z' ≠ a₁ → z' ≠ a₂ → l' z' = l (g z')
    · rw [if_pos hall]
      simp only [and_iff_right hall]
      cases l' a₁ <;> cases l' a₂ <;> simp [comulCoeff]
    · rw [if_neg hall, if_neg (fun h => hall h.1)]

/-- The split map modulo two, whatever part the section picks and whichever way the difference
of the two parts is taken. -/
theorem repr_split_pair_labelBasis (h2 : (2 : R) = 0)
    (F : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M') {g : Z' → Z} {h : Z → Z'}
    (hF : ∀ z, F (ι R (b z)) = ι R (b' (h z))) {a₁ a₂ p q : Z'} (hne : a₁ ≠ a₂)
    (hga : g a₁ = g a₂) (hgh : ∀ z, g (h z) = z)
    (hg : ∀ z z', g z = g z' → z = z' ∨ (z = a₁ ∨ z = a₂) ∧ (z' = a₁ ∨ z' = a₂))
    (hpq : p = a₁ ∧ q = a₂ ∨ p = a₂ ∧ q = a₁) (l : Z → Bool) (l' : Z' → Bool) :
    (labelBasis b').repr ((ι R (b' p) - ι R (b' q)) * F (labelBasis b l)) l' =
      if ∀ z', z' ≠ a₁ → z' ≠ a₂ → l' z' = l (g z') then
        ((comulCoeff (l (g a₁)) (l' a₁) (l' a₂) : ℤ) : R) else 0 := by
  have hneg : ∀ y : ExteriorAlgebra R M', -y = y := fun y =>
    neg_eq_of_add_eq_zero_left (by rw [← two_smul R y, h2, zero_smul])
  have hd : ι R (b' p) - ι R (b' q) = ι R (b' a₁ - b' a₂) := by
    rw [map_sub]
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [← neg_sub, hneg]
  rw [hd]
  by_cases h1 : h (g a₁) = a₁
  · exact repr_split_labelBasis b b' h2 F hF hne hga hgh h1 hg l l'
  · have h1' : h (g a₂) = a₂ := by
      rcases hg _ _ (hgh (g a₁)) with e | ⟨e | e, -⟩
      · exact absurd e h1
      · exact absurd e h1
      · rw [← hga, e]
    have hswap : ι R (b' a₁ - b' a₂) = ι R (b' a₂ - b' a₁) := by
      rw [← neg_sub (b' a₂) (b' a₁), map_neg, hneg]
    rw [hswap, repr_split_labelBasis b b' h2 F hF hne.symm hga.symm hgh h1'
      (fun z z' e => (hg z z' e).imp id fun r => ⟨r.1.symm, r.2.symm⟩) l l']
    have hcomm : comulCoeff (l (g a₂)) (l' a₂) (l' a₁) =
        comulCoeff (l (g a₁)) (l' a₁) (l' a₂) := by
      rw [hga]
      cases l (g a₂) <;> cases l' a₁ <;> cases l' a₂ <;> rfl
    rw [hcomm]
    exact if_congr ⟨fun H z h1 h2 => H z h2 h1, fun H z h1 h2 => H z h2 h1⟩ rfl rfl

end KhovanovOdd
