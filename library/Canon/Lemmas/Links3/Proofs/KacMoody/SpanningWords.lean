import Canon.KacMoody.Bubble
import Canon.Lemmas.KacMoody.Spanning.Datum
import Canon.Lemmas.KacMoody.Spanning.Defs

/-!
# The words and the bubbles in the normal forms of 2-morphisms

The proof that the diagrams of Khovanov and Lauda span the 2-morphisms of their 2-category names
the words `E_x` and `F_b` of a sequence of colours and the bubbles at the empty word.  The words are
those of the official 1-morphisms of the sequences with the letters `E_i` and with the letters
`F_i`.  The bubbles are operators on families of 2-morphisms: they compose the 2-morphisms that
start at the identity 1-morphism with the official dotted bubbles, scaled back by the bubble
parameters, and send all others to zero.

## Main results

* `Published3.Links.SpanningWords.word_eq_Eword`, `Published3.Links.SpanningWords.word_eq_Fword`:
  the words `E_x` and `F_b`.
* `Published3.Links.SpanningWords.mem_farBub_iff`: the bubbles at the empty word.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

noncomputable section

namespace Published3.Links.SpanningWords

open KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] (k : Type w) [CommRing k] (α : I → X)
  (h : I → X →+ ℤ) (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ)
  [Fact (IsBubbleCompatible α h Q c)]

/-- The plain word of a sequence of letters with exponent one. -/
theorem plainWord_map (ε : ℤˣ) (x : List I) :
    plainWord (x.map fun i => (ε, i, 1)) = x.map fun i => (ε, i) := by
  induction x with
  | nil => rfl
  | cons i x ih => simpa [plainWord] using ih

/-- The word `E_x` is that of the official 1-morphism of the sequence of the letters `E_i`, for the
colours `i` of `x`. -/
theorem word_eq_Eword (x : List I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α (x.map fun i => (1, i, 1)) = mu) :
    ∃ hx, U.word k α h Q c (x.map fun i => (1, i, 1)) lam mu hw = homMk (Spanning.Eword x) hx :=
  ⟨(congrArg (fun w => wordAct (act α) w lam) (plainWord_map 1 x)).symm.trans
    ((wordAct_plainWord α _ lam).trans hw), Subtype.ext (plainWord_map 1 x)⟩

/-- The word `F_b` is that of the official 1-morphism of the sequence of the letters `F_i`, for the
colours `i` of `b`. -/
theorem word_eq_Fword (b : List I) (lam mu : X)
    (hw : lam + QuantumGroup.Udot.wtDiv α (b.map fun i => (-1, i, 1)) = mu) :
    ∃ hb, U.word k α h Q c (b.map fun i => (-1, i, 1)) lam mu hw = homMk (Spanning.Fword b) hb :=
  ⟨(congrArg (fun w => wordAct (act α) w lam) (plainWord_map (-1) b)).symm.trans
    ((wordAct_plainWord α _ lam).trans hw), Subtype.ext (plainWord_map (-1) b)⟩

/-- The official clockwise bubble, scaled back by the bubble parameter, is the class of the diagram
of a clockwise circle. -/
theorem smul_dottedBubbles_fst (a : X) (i : I) (m : ℕ) :
    (c a i : k) • (U.dottedBubbles k α h Q c i a).1.1 m =
      Hom₂.mk (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
        (bubbleCW k α a i m) (bubbleCW_mem_cells a i m) :=
  (smul_smul (c a i : k) (((c a i)⁻¹ : kˣ) : k) (Hom₂.mk
    (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (bubbleCW k α a i m)
      (bubbleCW_mem_cells a i m))).trans (by rw [Units.mul_inv, one_smul])

/-- The official counterclockwise bubble, scaled back by the bubble parameter, is the class of the
diagram of a counterclockwise circle. -/
theorem smul_dottedBubbles_snd (a : X) (i : I) (m : ℕ) :
    (((c a i)⁻¹ : kˣ) : k) • (U.dottedBubbles k α h Q c i a).1.2 m =
      Hom₂.mk (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
        (bubbleCCW k α a i m) (bubbleCCW_mem_cells a i m) :=
  (smul_smul (((c a i)⁻¹ : kˣ) : k) (c a i : k) (Hom₂.mk
    (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) (bubbleCCW k α a i m)
      (bubbleCCW_mem_cells a i m))).trans (by rw [Units.inv_mul, one_smul])

/-- The operator of the clockwise bubble at the empty word composes the 2-morphisms that start at
the identity 1-morphism with the official clockwise bubble, scaled back by the bubble parameter. -/
theorem ZbubCW_nil (a : X) (i : I) (m : ℕ)
    (f : UFam k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)
    (z : List (Letter I)) :
    ZbubCW a [] i m [] f [] z =
      Hom₂.comp ((c a i : k) • (U.dottedBubbles k α h Q c i a).1.1 m) (f [] z) := by
  refine Eq.trans ?_ (congrArg (fun b => Hom₂.comp b (f [] z))
    (smul_dottedBubbles_fst k α h Q c a i m).symm)
  rw [← rep_apply_of_mem_cells (bubbleCW_mem_cells a i m) f z, ← whisk_nil (bubbleCW k α a i m),
    rep_whisk_bubbleCW k α a a [] [] i m rfl, List.reverse_nil]

/-- The operator of the counterclockwise bubble at the empty word composes the 2-morphisms that
start at the identity 1-morphism with the official counterclockwise bubble, scaled back by the
bubble parameter. -/
theorem ZbubCCW_nil (a : X) (i : I) (m : ℕ)
    (f : UFam k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)
    (z : List (Letter I)) :
    ZbubCCW a [] i m [] f [] z =
      Hom₂.comp ((((c a i)⁻¹ : kˣ) : k) • (U.dottedBubbles k α h Q c i a).1.2 m) (f [] z) := by
  refine Eq.trans ?_ (congrArg (fun b => Hom₂.comp b (f [] z))
    (smul_dottedBubbles_snd k α h Q c a i m).symm)
  rw [← rep_apply_of_mem_cells (bubbleCCW_mem_cells a i m) f z, ← whisk_nil (bubbleCCW k α a i m),
    rep_whisk_bubbleCCW k α a a [] [] i m rfl, List.reverse_nil]

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The operator of the clockwise bubble at the empty word is zero on the 2-morphisms that start at
another word. -/
theorem ZbubCW_of_ne_nil (a : X) (i : I) (m : ℕ)
    (f : UFam k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)
    {w : List (Letter I)} (hw : w ≠ []) : ZbubCW a [] i m [] f w = 0 := by
  rw [ZbubCW_apply, ← P_Zlunit a [] [] i [] [] rfl, P]
  funext z
  rw [wordProj_apply, if_neg (by simpa using hw)]
  rfl

omit [Fact (IsBubbleCompatible α h Q c)] in
/-- The operator of the counterclockwise bubble at the empty word is zero on the 2-morphisms that
start at another word. -/
theorem ZbubCCW_of_ne_nil (a : X) (i : I) (m : ℕ)
    (f : UFam k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)
    {w : List (Letter I)} (hw : w ≠ []) : ZbubCCW a [] i m [] f w = 0 := by
  rw [ZbubCCW_apply, ← P_Zunit a [] [] i [] [] rfl, P]
  funext z
  rw [wordProj_apply, if_neg (by simpa using hw)]
  rfl

/-- The operators of the bubbles at the empty word are those that compose the 2-morphisms that
start at the identity 1-morphism with an official dotted bubble, clockwise or counterclockwise,
scaled back by the bubble parameter, and that send all other 2-morphisms to zero. -/
theorem mem_farBub_iff (a : X) (B : Module.End k
    (UFam k α (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a)) :
    B ∈ Spanning.farBub k α
        (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) a ↔
      (∀ f w, w ≠ [] → B f w = 0) ∧ ∃ i m,
        (∀ f z, B f [] z =
          Hom₂.comp ((c a i : k) • (U.dottedBubbles k α h Q c i a).1.1 m) (f [] z)) ∨
        ∀ f z, B f [] z =
          Hom₂.comp ((((c a i)⁻¹ : kˣ) : k) • (U.dottedBubbles k α h Q c i a).1.2 m) (f [] z) := by
  constructor
  · rintro ⟨i, m, rfl | rfl⟩
    · exact ⟨fun f w hw => ZbubCW_of_ne_nil k α h Q c a i m f hw, i, m,
        Or.inl fun f z => ZbubCW_nil k α h Q c a i m f z⟩
    · exact ⟨fun f w hw => ZbubCCW_of_ne_nil k α h Q c a i m f hw, i, m,
        Or.inr fun f z => ZbubCCW_nil k α h Q c a i m f z⟩
  · rintro ⟨h0, i, m, hB | hB⟩
    · refine ⟨i, m, Or.inl (LinearMap.ext fun f => funext fun w => ?_)⟩
      by_cases hw : w = []
      · subst hw
        exact funext fun z => (hB f z).trans (ZbubCW_nil k α h Q c a i m f z).symm
      · rw [h0 f w hw, ZbubCW_of_ne_nil k α h Q c a i m f hw]
    · refine ⟨i, m, Or.inr (LinearMap.ext fun f => funext fun w => ?_)⟩
      by_cases hw : w = []
      · subst hw
        exact funext fun z => (hB f z).trans (ZbubCCW_nil k α h Q c a i m f z).symm
      · rw [h0 f w hw, ZbubCCW_of_ne_nil k α h Q c a i m f hw]

end Published3.Links.SpanningWords
