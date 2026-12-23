/-
The labels at the ends of cups and caps in both orientations.
-/
import Canon.FoamCategories.Webster.Functors
import Canon.Lemmas.FloerLinks.Webster.Moves.ArcLabels
import Canon.Lemmas.FoamCategories.Webster.FundamentalCupValue
import Canon.Lemmas.QuantumGroup.CartanExamples

/-!
# The labels of cups and caps

A cup or cap of a diagram joins two ends with one colour `c` and opposite directions. Its two
labels are `c`, `c*` if the left end runs upward and `c*`, `c` if it runs downward; in both cases
the right one is the dual of the left one, and the black strands that leave the cap and the two
numbers of the shift are those of the colour. The labels follow the strands through crossings and
past cups and caps. For one letter and the colour `1` both orientations give the coevaluation of
the ground field in homological degree `1` and internal degree `-D d_i`.

## Main results

* `KhovanovStudies.WebsterLabels.capPair_labels`: the pair of labels in the two orientations.
* `KhovanovStudies.WebsterLabels.capContent_labels`,
  `KhovanovStudies.WebsterLabels.shifts_labels`: strands and shifts do not depend on the orientation.
* `KhovanovStudies.WebsterLabels.cohomology_cup_labels_fundamental`: the functor of a cup at
  the ground field, in both orientations.
-/

universe u v

open CategoryTheory Limits

namespace KhovanovStudies.WebsterLabels

open FoamCat.Webster FloerLinks.Webster KLR KLR.CupCap QuantumGroup
open StendhalTriple (onePos)

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {w : List I} {n : ℕ}
  {r : Fin (n + 2) → (I → ℕ) × Bool} {j : Fin (n + 1)}

omit [Fintype I] [DecidableEq I] in
/-- The ends of a cup or cap are labelled `c`, `c*` when the left one runs upward and `c*`, `c`
when it runs downward. -/
theorem capPair_labels (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    capPair (labels C w r) j =
      bif (r j.castSucc).2 then ![(r j.castSucc).1, dualWeight C w (r j.castSucc).1]
        else ![dualWeight C w (r j.castSucc).1, (r j.castSucc).1] := by
  funext a
  fin_cases a <;> cases hb : (r j.castSucc).2 <;> simp [labels, h, hb]

/-- In both orientations the ends are the pair `μ`, `μ*` of a coevaluation. -/
theorem capPair_labels_eq_dual (hw : C.IsLongestWord w)
    (h : r j.succ = ((r j.castSucc).1, !(r j.castSucc).2)) :
    capPair (labels C w r) j =
      ![labels C w r j.castSucc, dualWeight C w (labels C w r j.castSucc)] := by
  rw [← labels_arc hw h]

/-- In both orientations the black strands that leave the maximum are those of the colour. -/
theorem capContent_labels (hw : C.IsLongestWord w) (r : Fin (n + 2) → (I → ℕ) × Bool)
    (j : Fin (n + 1)) :
    capContent C w (labels C w r) j = content C w (r j.castSucc).1 := by
  cases hb : (r j.castSucc).2 <;> simp [capContent, labels, hb, content_dualWeight hw]

/-- In both orientations the two numbers of the shift of a cup are those of the colour. -/
theorem shifts_labels (hw : C.IsLongestWord w) (r : Fin (n + 2) → (I → ℕ) × Bool)
    (j : Fin (n + 1)) :
    KLR.CupCap.twoRho C w (labels C w r j.castSucc) =
        KLR.CupCap.twoRho C w (r j.castSucc).1 ∧
      twoRhoCheck C w (labels C w r j.castSucc) = twoRhoCheck C w (r j.castSucc).1 := by
  have h : content C w (labels C w r j.castSucc) = content C w (r j.castSucc).1 :=
    capContent_labels hw r j
  rw [twoRho_eq_sum_content, twoRho_eq_sum_content, twoRhoCheck_eq_card_content,
    twoRhoCheck_eq_card_content, h]
  exact ⟨rfl, rfl⟩

omit [Fintype I] [DecidableEq I] in
/-- The labels follow the strands: through a crossing, and past a cup or cap. -/
theorem labels_comp (w : List I) {m l : ℕ} (r : Fin m → (I → ℕ) × Bool) (σ : Fin l → Fin m) :
    labels C w (r ∘ σ) = labels C w r ∘ σ :=
  rfl

/-- Reversing every strand exchanges each label with its dual. -/
theorem labels_reverse (hw : C.IsLongestWord w) {m : ℕ} (r : Fin m → (I → ℕ) × Bool) (a : Fin m) :
    labels C w (fun b => ((r b).1, !(r b).2)) a = dualWeight C w (labels C w r a) := by
  cases hb : (r a).2 <;> simp [labels, hb, dualWeight_involutive hw]

/-- Example. A cup of the colour `ω₁` of `𝔰𝔩₃` has the ends `ω₁`, `ω₂` if its left end runs
upward and `ω₂`, `ω₁` if it runs downward; in both the strands `α₁`, `α₂` leave its maximum. -/
theorem capPair_labels_sl3 (b : Bool) :
    let C := CartanDatum.typeA 2
    let r : Fin 2 → (Fin 2 → ℕ) × Bool := ![(![1, 0], b), (![1, 0], !b)]
    capPair (labels C [0, 1, 0] r) (0 : Fin 1) =
        (bif b then ![![1, 0], ![0, 1]] else ![![0, 1], ![1, 0]]) ∧
      capContent C [0, 1, 0] (labels C [0, 1, 0] r) (0 : Fin 1) = ({0, 1} : Multiset (Fin 2)) := by
  cases b <;> decide

section Fundamental

variable (C) {D : ℕ} [NeZero D] {k : Type v} [Field k] {Q : I → I → MvPolynomial (Fin 2) k}
  [Fact (IsParameterPolynomials C Q)] [Subsingleton I]

omit [Fintype I] [DecidableEq I] in
/-- For one letter the colour `1` gives the labels `1`, `1` in both orientations. -/
theorem labels_fundamental (i : I) (b : Bool) :
    labels C [i] ![((fun _ => 1 : I → ℕ), b), (fun _ => 1, !b)] = fundamentalEnds := by
  have hd : dualWeight C [i] (fun _ => 1) = fun _ : I => 1 := funext fun j => by
    simp [dualWeight, CartanDatum.simpleReflection, CartanDatum.simpleRoot,
      Subsingleton.elim j i, C.cartan_diag i]
  funext a
  fin_cases a <;> cases b <;> simp [labels, fundamentalEnds, hd]

omit [Fintype I] [NeZero D] [Subsingleton I] in
/-- The cup with the labels `1`, `1` at both ends sends the ground field to the tensor product
with its bimodule, shifted by `(d_i)[-1]`. -/
theorem nonempty_iso_cup_fundamental {i : I}
    {Φ : Cat C Q D ((fundamentalEnds (I := I)) ∘ gapSkip (0 : Fin 1)) ⥤
      Cat C Q D fundamentalEnds}
    (h : IsCup C D Q [i] fundamentalEnds (0 : Fin 1) Φ) :
    Nonempty ((Φ.obj (unitObj C Q D _))
        ((0 : Multiset I) + capContent C [i] fundamentalEnds (0 : Fin 1)) ≅
      (scaledQuasiIso C Q D _ _).Q.obj (fundamentalComplex C D i Q (D * C.d i : ℤ) (-1))) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h.1 0
  have ha : (D * KLR.CupCap.twoRho C [i]
      ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ) = (D * C.d i : ℤ) := by
    simp [KLR.CupCap.twoRho, extremalSequence, fundamentalEnds]
  have ht : (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ)) =
      -1 := by
    simp [twoRhoCheck, extremalSequence, fundamentalEnds]
  obtain ⟨f⟩ := nonempty_iso_shift_unitObj C D i Q hK
    (D * KLR.CupCap.twoRho C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))))
    (-(twoRhoCheck C [i] ((fundamentalEnds (I := I)) (Fin.castSucc (0 : Fin 1))) : ℤ))
  exact ⟨e.app (unitObj C Q D _) ≪≫ f ≪≫ eqToIso (by rw [ha, ht])⟩

omit [Fintype I] [NeZero D] in
/-- Example. In both orientations the cup of the colour `1` for one letter, as for `𝔰𝔩₂`, sends
the ground field to a complex with cohomology in homological degree `1` only, and there in
internal degree `-D d_i`. -/
theorem cohomology_cup_labels_fundamental {i : I} (b : Bool) :
    let ls : Fin 2 → I → ℕ := labels C [i] ![((fun _ => 1 : I → ℕ), b), (fun _ => 1, !b)]
    ∀ Φ : Cat C Q D (ls ∘ gapSkip (0 : Fin 1)) ⥤ Cat C Q D ls, IsCup C D Q [i] ls 0 Φ →
      ¬ IsZero ((cohomology C Q D ls (onePos ls i 1) 1
          (-(D * C.d i : ℤ))).obj ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) ∧
        ∀ p : ℤ, p ≠ 1 → ∀ (a : ℤ) (s : StendhalTriple ls ({i} : Multiset I)),
          IsZero ((cohomology C Q D ls s p a).obj
            ((Φ.obj (unitObj C Q D _)) ({i} : Multiset I))) := by
  intro ls
  rw [show ls = fundamentalEnds from labels_fundamental C i b]
  intro Φ hΦ
  obtain ⟨g⟩ := nonempty_iso_cup_fundamental C hΦ
  exact ⟨fun hz => not_isZero_cohomology_shift_fundamental C D i Q _ _ 1 (by norm_num)
      (hz.of_iso ((cohomology C Q D fundamentalEnds _ 1 _).mapIso g).symm),
    fun p hp a s => (isZero_cohomology_shift_fundamental C D i Q _ _ p a (by omega) s).of_iso
      ((cohomology C Q D fundamentalEnds _ p a).mapIso g)⟩

end Fundamental

end KhovanovStudies.WebsterLabels
