/-
A cup commutes with a distant cap, from the left end of a row.
-/
import Canon.Lemmas.FloerLinks.Webster.Isotopy.MoveReduction

/-!
# A cup commutes with a distant cap: reduction to the first four ends

A slide moves a cup or a cap one place towards the first end, at the cost of two crossings that
are distant from the other arc. So the exchange of a cup and a distant cap at every place follows
from the exchanges of crossings with each other and with cups and caps, the slides, and one case:
the cup on the first two ends, the cap on the next two.

## Main definitions

* `FloerLinks.Webster.HasFirstCupCap`: a cup on the first two ends and a cap on the next two
  commute.

## Main results

* `FloerLinks.Webster.functorsAgree_cup_cap`: a cup commutes with a distant cap.
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

section Rows

variable {X : Type u} {n : ℕ}

/-- The place to which a crossing moves a place. -/
theorem crossingPerm_inv_val {l : ℕ} (x : Fin (l - 1)) (z : Fin l) :
    (((crossingPerm x)⁻¹ z : Fin l) : ℕ) =
      if (z : ℕ) = x then (x : ℕ) + 1 else if (z : ℕ) = x + 1 then (x : ℕ) else z := by
  simp only [Equiv.swap_inv, Equiv.swap_apply_def, Fin.ext_iff, KLRAlgebra.lo_val,
    KLRAlgebra.hi_val]
  split_ifs <;> rfl

/-- Two crossings that slide a strand over an arc move the gap of the arc one place. -/
theorem swapped_comp_gapSkip_slide (r : Fin (n + 2) → X) (a a' : Fin (n + 1))
    (x y : Fin (n + 2 - 1)) (ha : (a' : ℕ) = a + 1) (hx : (x : ℕ) = a + 1) (hy : (y : ℕ) = a) :
    ((r ∘ ⇑(crossingPerm x)⁻¹) ∘ ⇑(crossingPerm y)⁻¹) ∘ gapSkip a' = r ∘ gapSkip a := by
  funext z
  refine congrArg r (Fin.ext ?_)
  simp only [crossingPerm_inv_val, gapSkip_val]
  split_ifs <;> omega

/-- A crossing distant from a gap commutes with it. -/
theorem swapped_comp_gapSkip_distant (r : Fin (n + 2) → X) (j : Fin (n + 1))
    (x : Fin (n + 2 - 1)) (x' : Fin (n - 1))
    (h : ((x : ℕ) + 2 ≤ j ∧ (x' : ℕ) = x) ∨ ((j : ℕ) + 2 ≤ x ∧ (x' : ℕ) + 2 = x)) :
    (r ∘ ⇑(crossingPerm x)⁻¹) ∘ gapSkip j = (r ∘ gapSkip j) ∘ ⇑(crossingPerm x')⁻¹ := by
  funext z
  refine congrArg r (Fin.ext ?_)
  simp only [crossingPerm_inv_val, gapSkip_val]
  split_ifs <;> omega

/-- Four crossings exchange the first two pairs of places: the gap of one becomes that of the
other. -/
theorem swapped_comp_gapSkip_pairs (r : Fin (n + 2 + 2) → X) (i j : Fin (n + 2 + 1))
    (a b c : Fin (n + 2 + 2 - 1)) (hi : (i : ℕ) = 2) (hj : (j : ℕ) = 0) (ha : (a : ℕ) = 0)
    (hb : (b : ℕ) = 1) (hc : (c : ℕ) = 2) :
    ((((r ∘ ⇑(crossingPerm b)⁻¹) ∘ ⇑(crossingPerm a)⁻¹) ∘ ⇑(crossingPerm c)⁻¹) ∘
      ⇑(crossingPerm b)⁻¹) ∘ gapSkip j = r ∘ gapSkip i := by
  funext z
  refine congrArg r (Fin.ext ?_)
  rcases (show (z : ℕ) = 0 ∨ (z : ℕ) = 1 ∨ 2 ≤ (z : ℕ) by omega) with hz | hz | hz <;>
    simp (disch := omega) only [crossingPerm_inv_val, gapSkip_val, if_pos, if_neg, ha, hb, hc,
      hi, hj, hz, reduceIte, Nat.reduceAdd, Nat.reduceEqDiff]

/-- Two distant gaps commute. -/
theorem comp_gapSkip_comm (r : Fin (n + 4) → X) (i j : Fin (n + 3)) (i₀ j₀ : Fin (n + 1))
    (h : ((i : ℕ) + 2 ≤ j ∧ (i₀ : ℕ) = i ∧ (j₀ : ℕ) + 2 = j) ∨
      ((j : ℕ) + 2 ≤ i ∧ (i₀ : ℕ) + 2 = i ∧ (j₀ : ℕ) = j)) :
    (r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀ := by
  funext z
  refine congrArg r (Fin.ext ?_)
  simp only [gapSkip_val]
  split_ifs <;> omega

/-- The two ends of an arc may be read in another row. -/
theorem arc_congr {P : Type u} {n m : ℕ} {r : Fin n → P × Bool} {r' : Fin m → P × Bool}
    {a b : Fin n} {a' b' : Fin m} (ha : r' a' = r a) (hb : r' b' = r b)
    (h : r b = ((r a).1, !(r a).2)) : r' b' = ((r' a').1, !(r' a').2) := by
  rw [hb, ha, h]

end Rows

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {w : List I} {D : ℕ}
  [NeZero D]

section Relation

variable {n m q : ℕ} {r r' r'' : Fin n → (I → ℕ) × Bool} {s s' s'' : Fin m → (I → ℕ) × Bool}
  {t t' : Fin q → (I → ℕ) × Bool}

/-- A diagram agrees with itself. -/
theorem functorsAgree_refl (T : Diagram r s) : FunctorsAgree C Q w D T T := by
  intro _ _ Φ Φ' h h'
  obtain ⟨i⟩ := nonempty_iso_of_isDiagramFunctor h h'
  exact ⟨Φ.rightUnitor ≪≫ i ≪≫ Φ'.leftUnitor.symm⟩

/-- A diagram agrees with itself after renaming its rows. -/
theorem functorsAgree_castRows (hr : r = r') (hs : s = s') (T : Diagram r s) :
    FunctorsAgree C Q w D (castRows hr hs T) T := by
  subst hr hs
  exact functorsAgree_refl T

/-- Agreement is transitive when the rows are equal. -/
theorem functorsAgree_trans (hfun : HasDiagramFunctors C k Q w D) {T : Diagram r s}
    {T' : Diagram r' s'} {T'' : Diagram r'' s''} (h : FunctorsAgree C Q w D T T')
    (h' : FunctorsAgree C Q w D T' T'') (hr : r = r') (hs : s = s') :
    FunctorsAgree C Q w D T T'' := by
  subst hr hs
  intro hr hs Φ Φ'' hΦ hΦ''
  subst hr hs
  obtain ⟨Ψ, hΨ⟩ := (hfun T').1
  obtain ⟨i⟩ := h rfl rfl Φ Ψ hΦ hΨ
  obtain ⟨i'⟩ := h' rfl rfl Ψ Φ'' hΨ hΦ''
  exact ⟨i ≪≫ Ψ.leftUnitor ≪≫ Ψ.rightUnitor.symm ≪≫ i'⟩

/-- Stacks of agreeing diagrams agree. -/
theorem functorsAgree_append (hfun : HasDiagramFunctors C k Q w D) {T : Diagram r s}
    {T' : Diagram r' s'} {U : Diagram s t} {U' : Diagram s' t'}
    (h : FunctorsAgree C Q w D T T') (h' : FunctorsAgree C Q w D U U') (hs : s = s') :
    FunctorsAgree C Q w D (T.append U) (T'.append U') := by
  subst hs
  intro hr ht Φ Φ' hΦ hΦ'
  subst hr ht
  obtain ⟨A, hA⟩ := (hfun T).1
  obtain ⟨A', hA'⟩ := (hfun T').1
  obtain ⟨B, hB⟩ := (hfun U).1
  obtain ⟨B', hB'⟩ := (hfun U').1
  obtain ⟨a⟩ := nonempty_iso_of_isDiagramFunctor hΦ (isDiagramFunctor_append hA hB)
  obtain ⟨a'⟩ := nonempty_iso_of_isDiagramFunctor hΦ' (isDiagramFunctor_append hA' hB')
  obtain ⟨i⟩ := h rfl rfl A A' hA hA'
  obtain ⟨i'⟩ := h' rfl rfl B B' hB hB'
  exact ⟨Φ.rightUnitor ≪≫ a ≪≫ Functor.isoWhiskerRight
    (A.rightUnitor.symm ≪≫ i ≪≫ A'.leftUnitor) B ≪≫ Functor.isoWhiskerLeft A'
    (B.rightUnitor.symm ≪≫ i' ≪≫ B'.leftUnitor) ≪≫ a'.symm ≪≫ Φ'.leftUnitor.symm⟩

end Relation

/-- Equal cups agree. -/
theorem functorsAgree_cup_congr {n : ℕ} {r r' : Fin (n + 2) → (I → ℕ) × Bool}
    {j j' : Fin (n + 1)} (hr : r = r') (hj : (j : ℕ) = j') (h h') :
    FunctorsAgree C Q w D (.cup r j h (.nil r)) (.cup r' j' h' (.nil r')) := by
  subst hr
  obtain rfl := Fin.ext hj
  exact functorsAgree_refl _

/-- Equal caps agree. -/
theorem functorsAgree_cap_congr {n : ℕ} {r r' : Fin (n + 2) → (I → ℕ) × Bool}
    {j j' : Fin (n + 1)} (hr : r = r') (hj : (j : ℕ) = j') (h h') :
    FunctorsAgree C Q w D (.cap r j h (.nil _)) (.cap r' j' h' (.nil _)) := by
  subst hr
  obtain rfl := Fin.ext hj
  exact functorsAgree_refl _

/-- Equal crossings agree. -/
theorem functorsAgree_positive_congr {n : ℕ} {r r' : Fin n → (I → ℕ) × Bool}
    {i i' : Fin (n - 1)} (hr : r = r') (hi : (i : ℕ) = i') :
    FunctorsAgree C Q w D (.positive r i (.nil _)) (.positive r' i' (.nil _)) := by
  subst hr
  obtain rfl := Fin.ext hi
  exact functorsAgree_refl _

variable (C k Q w D)

/-- A cup on the first two ends and a cap on the next two commute. -/
abbrev HasFirstCupCap : Prop :=
  ∀ {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool) (i j : Fin (n + 3)) (i₀ j₀ : Fin (n + 1))
    (_hi : (i : ℕ) = 0) (_hj : (j : ℕ) = 2) (_hi₀ : (i₀ : ℕ) = 0) (_hj₀ : (j₀ : ℕ) = 0)
    (h₁ h₂ h₃ h₄)
    (e : (r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀),
    FunctorsAgree C Q w D (.cup (n := n + 2) r i h₁ (.cap (n := n + 2) r j h₂ (.nil _)))
      (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₃
        (castRows e rfl (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₄ (.nil _))))

variable {C k Q w D}

section Steps

variable (hfun : HasDiagramFunctors C k Q w D)
  (hxx : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1))
    (_hij : (i : ℕ) + 2 ≤ j),
    FunctorsAgree C Q w D (.positive r j (.positive _ i (.nil _)))
      (.positive r i (.positive _ j (.nil _))))
  (hxcup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1))
    (_hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i))
    (h h') (e : (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j = r ∘ gapSkip j ∘ ⇑(crossingPerm i')⁻¹),
    FunctorsAgree C Q w D (.cup r j h (.positive r i (.nil _)))
      (.positive (r ∘ gapSkip j) i'
        (castRows e rfl (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _)))))
  (hxcap : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j : Fin (n + 1))
    (i : Fin (n + 2 - 1)) (i' : Fin (n - 1))
    (_hij : ((i : ℕ) + 2 ≤ j ∧ (i' : ℕ) = i) ∨ ((j : ℕ) + 2 ≤ i ∧ (i' : ℕ) + 2 = i)) (h h'),
    FunctorsAgree C Q w D (.cap r j h (.positive (r ∘ gapSkip j) i' (.nil _)))
      (.positive r i (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))))
  (hcup : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (_hi₁ : (i₁ : ℕ) = j + 1) (_hi₂ : (i₂ : ℕ) = j)
    (_hj : (j' : ℕ) = j + 1) (h h'),
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)))
  (hcap : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)) (_hi₁ : (i₁ : ℕ) + 1 = j) (_hi₂ : (i₂ : ℕ) = j)
    (_hj : (j' : ℕ) + 1 = j) (h h'),
    FunctorsAgree C Q w D
      (.positive r i₁ (.positive _ i₂
        (.cap ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _))))
      (.cap r j h (.nil _)))
  {n : ℕ} (r : Fin (n + 4) → (I → ℕ) × Bool)

include hfun hxcap hcup in
/-- The cup moves one place away from the first end. -/
private theorem agree_cup_step (i i' j : Fin (n + 3)) (i₀ i₀' j₀ : Fin (n + 1))
    (hi' : (i' : ℕ) + 1 = i) (hi₀' : (i₀' : ℕ) + 1 = i₀)
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i₀ : ℕ) = i ∧ (j₀ : ℕ) + 2 = j) ∨
      ((j : ℕ) + 3 ≤ i ∧ (i₀ : ℕ) + 2 = i ∧ (j₀ : ℕ) = j))
    (ih : ∀ (q : Fin (n + 4) → (I → ℕ) × Bool) (h₁ h₂ h₃ h₄) (e),
      FunctorsAgree C Q w D (.cup (n := n + 2) q i' h₁ (.cap (n := n + 2) q j h₂ (.nil _)))
        (.cap (q ∘ gapSkip (l := n + 2) i') j₀ h₃
          (castRows e rfl (.cup (q ∘ gapSkip (l := n + 2) j) i₀' h₄ (.nil _)))))
    (h₁ h₂ h₃ h₄)
    (e : (r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀) :
    FunctorsAgree C Q w D (.cup (n := n + 2) r i h₁ (.cap (n := n + 2) r j h₂ (.nil _)))
      (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₃
        (castRows e rfl (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₄ (.nil _)))) := by
  have hlt := i.isLt
  have hlt₀ := i₀.isLt
  let x : Fin (n + 2 + 2 - 1) := ⟨i, by omega⟩
  let y : Fin (n + 2 + 2 - 1) := ⟨i', by omega⟩
  let x₀ : Fin (n + 2 - 1) := ⟨i₀, by omega⟩
  let y₀ : Fin (n + 2 - 1) := ⟨i₀', by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, r = (q ∘ ⇑(crossingPerm x)⁻¹) ∘ ⇑(crossingPerm y)⁻¹ :=
    ⟨(r ∘ ⇑(crossingPerm y)⁻¹) ∘ ⇑(crossingPerm x)⁻¹, funext fun z => by simp [Equiv.swap_inv]⟩
  let p := q ∘ ⇑(crossingPerm x)⁻¹
  have hx : ((x : ℕ) + 2 ≤ j ∧ (x₀ : ℕ) = x) ∨ ((j : ℕ) + 2 ≤ x ∧ (x₀ : ℕ) + 2 = x) := by
    simp only [x, x₀]; omega
  have hy : ((y : ℕ) + 2 ≤ j ∧ (y₀ : ℕ) = y) ∨ ((j : ℕ) + 2 ≤ y ∧ (y₀ : ℕ) + 2 = y) := by
    simp only [y, y₀]; omega
  have hg := swapped_comp_gapSkip_slide q i' i x y (by omega) (by simp [x, hi']) rfl
  have ex := swapped_comp_gapSkip_distant q j x x₀ hx
  have ey := swapped_comp_gapSkip_distant p j y y₀ hy
  have ey' : (p ∘ ⇑(crossingPerm y)⁻¹) ∘ gapSkip (l := n + 2) j =
      ((q ∘ gapSkip (l := n + 2) j) ∘ ⇑(crossingPerm x₀)⁻¹) ∘ ⇑(crossingPerm y₀)⁻¹ :=
    ey.trans (congrArg (· ∘ _) ex)
  have q₁ : q i'.succ = ((q i'.castSucc).1, !(q i'.castSucc).2) := by
    refine arc_congr ?_ ?_ h₁ <;> refine (congrArg q (Fin.ext ?_)).symm <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, x, y] <;> split_ifs <;> omega
  have p₂ : p j.succ = ((p j.castSucc).1, !(p j.castSucc).2) := by
    refine arc_congr ?_ ?_ h₂ <;> refine (congrArg p (Fin.ext ?_)).symm <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, y] <;> split_ifs <;> omega
  have q₂ : q j.succ = ((q j.castSucc).1, !(q j.castSucc).2) := by
    refine arc_congr ?_ ?_ p₂ <;> refine (congrArg q (Fin.ext ?_)).symm <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, x] <;> split_ifs <;> omega
  have eq := comp_gapSkip_comm q i' j i₀' j₀ (by omega)
  have q₄ : (q ∘ gapSkip (l := n + 2) j) i₀'.succ =
      (((q ∘ gapSkip (l := n + 2) j) i₀'.castSucc).1,
        !((q ∘ gapSkip (l := n + 2) j) i₀'.castSucc).2) := by
    refine arc_congr (r := q) ?_ ?_ q₁ <;> refine congrArg q (Fin.ext ?_) <;>
      simp only [gapSkip_val, Fin.val_succ, Fin.val_castSucc] <;> split_ifs <;> omega
  have q₃ : (q ∘ gapSkip (l := n + 2) i') j₀.succ =
      (((q ∘ gapSkip (l := n + 2) i') j₀.castSucc).1,
        !((q ∘ gapSkip (l := n + 2) i') j₀.castSucc).2) := by
    rw [← hg]; exact h₃
  -- the two crossings pass the cap
  let q₀ := q ∘ gapSkip (l := n + 2) j
  have eX : p ∘ gapSkip (l := n + 2) j = q₀ ∘ ⇑(crossingPerm x₀)⁻¹ := ex
  have hXY : FunctorsAgree C Q w D
      (.positive q x (.positive p y (.cap (n := n + 2) _ j h₂ (.nil _))))
      (.cap (n := n + 2) q j q₂ (.positive q₀ x₀ (.positive _ y₀ (.nil _)))) :=
    functorsAgree_trans hfun
      (functorsAgree_append hfun (functorsAgree_refl (.positive q x (.nil p)))
        (FunctorsAgree.symm (hxcap p j y y₀ hy p₂ h₂)) rfl)
      (functorsAgree_append hfun
        (T := .positive q x (.cap (n := n + 2) p j p₂ (.nil _)))
        (T' := .cap (n := n + 2) q j q₂ (.positive q₀ x₀ (.nil _)))
        (U := .positive (p ∘ gapSkip (l := n + 2) j) y₀ (.nil _))
        (U' := .positive (q₀ ∘ ⇑(crossingPerm x₀)⁻¹) y₀ (.nil _))
        (FunctorsAgree.symm (hxcap q j x x₀ hx q₂ p₂))
        (functorsAgree_positive_congr eX rfl) eX) rfl ey
  -- the cup is slid, and the exchange one place lower is used
  have hXY' := functorsAgree_append hfun
    (functorsAgree_refl (.cup (n := n + 2) q i' q₁ (.nil q))) hXY rfl
  have hT := functorsAgree_trans hfun
    (functorsAgree_append hfun
      (FunctorsAgree.symm (hcup q i' i x y (by simp [x, hi']) rfl (by omega) q₁ h₁))
      (functorsAgree_refl (.cap (n := n + 2) _ j h₂ (.nil _))) rfl)
    hXY' hg rfl
  have hI := functorsAgree_append hfun (ih q q₁ q₂ q₃ q₄ eq)
    (functorsAgree_refl (.positive q₀ x₀ (.positive _ y₀ (.nil _)))) rfl
  -- the cup is slid back
  let r₄ := (q₀ ∘ ⇑(crossingPerm x₀)⁻¹) ∘ ⇑(crossingPerm y₀)⁻¹
  have h₄' : r₄ i₀.succ = ((r₄ i₀.castSucc).1, !(r₄ i₀.castSucc).2) := by
    simp only [r₄, q₀, ← ey']; exact h₄
  have eB : r₄ ∘ gapSkip i₀ = q₀ ∘ gapSkip i₀' :=
    swapped_comp_gapSkip_slide q₀ i₀' i₀ x₀ y₀ (by omega) (by simp [x₀, hi₀']) rfl
  have hB : FunctorsAgree C Q w D
      ((castRows eq rfl (.cup q₀ i₀' q₄ (.nil q₀))).append
        (.positive q₀ x₀ (.positive _ y₀ (.nil _))))
      (castRows e rfl (.cup _ i₀ h₄ (.nil _))) :=
    functorsAgree_trans hfun
      (functorsAgree_trans hfun
        (functorsAgree_append hfun (functorsAgree_castRows eq rfl (.cup q₀ i₀' q₄ (.nil q₀)))
          (functorsAgree_refl (.positive q₀ x₀ (.positive _ y₀ (.nil _)))) rfl)
        (hcup q₀ i₀' i₀ x₀ y₀ (by simp [x₀, hi₀']) rfl (by omega) q₄ h₄') eq.symm rfl)
      (functorsAgree_trans hfun (functorsAgree_cup_congr ey'.symm rfl h₄' h₄)
        (FunctorsAgree.symm (functorsAgree_castRows e rfl _))
        (congrArg (· ∘ gapSkip i₀) ey'.symm) ey'.symm)
      (eq.symm.trans eB.symm) rfl
  have hC := functorsAgree_append hfun
    (functorsAgree_cap_congr hg.symm (j := j₀) rfl q₃ h₃) hB (congrArg (· ∘ gapSkip j₀) hg.symm)
  exact functorsAgree_trans hfun hT (functorsAgree_trans hfun hI hC rfl rfl) hg ey'

include hfun hxcup hcap in
/-- The cap moves one place away from the first end. -/
private theorem agree_cap_step (i j j' : Fin (n + 3)) (i₀ j₀ j₀' : Fin (n + 1))
    (hj' : (j' : ℕ) + 1 = j) (hj₀' : (j₀' : ℕ) + 1 = j₀)
    (hij : ((i : ℕ) + 3 ≤ j ∧ (i₀ : ℕ) = i ∧ (j₀ : ℕ) + 2 = j) ∨
      ((j : ℕ) + 2 ≤ i ∧ (i₀ : ℕ) + 2 = i ∧ (j₀ : ℕ) = j))
    (ih : ∀ (q : Fin (n + 4) → (I → ℕ) × Bool) (h₁ h₂ h₃ h₄) (e),
      FunctorsAgree C Q w D (.cup (n := n + 2) q i h₁ (.cap (n := n + 2) q j' h₂ (.nil _)))
        (.cap (q ∘ gapSkip (l := n + 2) i) j₀' h₃
          (castRows e rfl (.cup (q ∘ gapSkip (l := n + 2) j') i₀ h₄ (.nil _)))))
    (h₁ h₂ h₃ h₄)
    (e : (r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀) :
    FunctorsAgree C Q w D (.cup (n := n + 2) r i h₁ (.cap (n := n + 2) r j h₂ (.nil _)))
      (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₃
        (castRows e rfl (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₄ (.nil _)))) := by
  have hlt := j.isLt
  have hlt₀ := j₀.isLt
  let x : Fin (n + 2 + 2 - 1) := ⟨j', by omega⟩
  let y : Fin (n + 2 + 2 - 1) := ⟨j, by omega⟩
  let x₀ : Fin (n + 2 - 1) := ⟨j₀', by omega⟩
  let y₀ : Fin (n + 2 - 1) := ⟨j₀, by omega⟩
  let p := r ∘ ⇑(crossingPerm x)⁻¹
  let q := p ∘ ⇑(crossingPerm y)⁻¹
  let r₀ := r ∘ gapSkip (l := n + 2) i
  have hx : ((x : ℕ) + 2 ≤ i ∧ (x₀ : ℕ) = x) ∨ ((i : ℕ) + 2 ≤ x ∧ (x₀ : ℕ) + 2 = x) := by
    simp only [x, x₀]; omega
  have hy : ((y : ℕ) + 2 ≤ i ∧ (y₀ : ℕ) = y) ∨ ((i : ℕ) + 2 ≤ y ∧ (y₀ : ℕ) + 2 = y) := by
    simp only [y, y₀]; omega
  have hg : q ∘ gapSkip (l := n + 2) j' = r ∘ gapSkip (l := n + 2) j := by
    refine (swapped_comp_gapSkip_slide q j' j y x (by omega) (by simp [y, hj']) rfl).symm.trans ?_
    refine congrArg (· ∘ _) (funext fun z => ?_)
    simp [q, p, Equiv.swap_inv]
  have ex := swapped_comp_gapSkip_distant r i x x₀ hx
  have ey := swapped_comp_gapSkip_distant p i y y₀ hy
  have ey' : q ∘ gapSkip (l := n + 2) i =
      (r₀ ∘ ⇑(crossingPerm x₀)⁻¹) ∘ ⇑(crossingPerm y₀)⁻¹ :=
    ey.trans (congrArg (· ∘ _) ex)
  have p₁ : p i.succ = ((p i.castSucc).1, !(p i.castSucc).2) := by
    refine arc_congr ?_ ?_ h₁ <;> refine congrArg r (Fin.ext ?_) <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, x] <;> split_ifs <;> omega
  have q₁ : q i.succ = ((q i.castSucc).1, !(q i.castSucc).2) := by
    refine arc_congr ?_ ?_ p₁ <;> refine congrArg p (Fin.ext ?_) <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, y] <;> split_ifs <;> omega
  have q₂ : q j'.succ = ((q j'.castSucc).1, !(q j'.castSucc).2) := by
    refine arc_congr ?_ ?_ h₂ <;> refine congrArg r (Fin.ext ?_) <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, x, y] <;> split_ifs <;> omega
  have eq := comp_gapSkip_comm q i j' i₀ j₀' (by omega)
  have q₄ : (q ∘ gapSkip (l := n + 2) j') i₀.succ =
      (((q ∘ gapSkip (l := n + 2) j') i₀.castSucc).1,
        !((q ∘ gapSkip (l := n + 2) j') i₀.castSucc).2) := by
    rw [hg]; exact h₄
  have q₃ : (q ∘ gapSkip (l := n + 2) i) j₀'.succ =
      (((q ∘ gapSkip (l := n + 2) i) j₀'.castSucc).1,
        !((q ∘ gapSkip (l := n + 2) i) j₀'.castSucc).2) := by
    refine arc_congr (r := q) ?_ ?_ q₂ <;> refine congrArg q (Fin.ext ?_) <;>
      simp only [gapSkip_val, Fin.val_succ, Fin.val_castSucc] <;> split_ifs <;> omega
  have q₃' : ((r₀ ∘ ⇑(crossingPerm x₀)⁻¹) ∘ ⇑(crossingPerm y₀)⁻¹) j₀'.succ =
      ((((r₀ ∘ ⇑(crossingPerm x₀)⁻¹) ∘ ⇑(crossingPerm y₀)⁻¹) j₀'.castSucc).1,
        !(((r₀ ∘ ⇑(crossingPerm x₀)⁻¹) ∘ ⇑(crossingPerm y₀)⁻¹) j₀'.castSucc).2) := by
    rw [← ey']; exact q₃
  -- the cup passes the two crossings
  let T₁ : Diagram r₀ (r₀ ∘ ⇑(crossingPerm x₀)⁻¹) := .positive r₀ x₀ (.nil _)
  let T₂ := Diagram.positive (r₀ ∘ ⇑(crossingPerm x₀)⁻¹) y₀ (.nil _)
  have eX : p ∘ gapSkip (l := n + 2) i = r₀ ∘ ⇑(crossingPerm x₀)⁻¹ := ex
  have hXY : FunctorsAgree C Q w D
      (.cup (n := n + 2) r i h₁ (.positive r x (.positive p y (.nil q))))
      (T₁.append (castRows eX rfl (.positive (p ∘ gapSkip (l := n + 2) i) y₀
        (castRows ey rfl (.cup (n := n + 2) q i q₁ (.nil q)))))) :=
    functorsAgree_trans hfun
      (functorsAgree_append hfun
        (T := .cup (n := n + 2) r i h₁ (.positive r x (.nil p)))
        (T' := T₁.append (castRows eX rfl (.cup (n := n + 2) p i p₁ (.nil p))))
        (U := .positive p y (.nil q)) (U' := .positive p y (.nil q))
        (hxcup r i x x₀ hx h₁ p₁ eX) (functorsAgree_refl _) rfl)
      (functorsAgree_append hfun (functorsAgree_refl T₁)
        (functorsAgree_trans hfun
          (functorsAgree_trans hfun
            (functorsAgree_append hfun
              (T := castRows eX rfl (.cup (n := n + 2) p i p₁ (.nil p)))
              (functorsAgree_castRows eX rfl _)
              (functorsAgree_refl (.positive p y (.nil q))) rfl)
            (hxcup p i y y₀ hy p₁ q₁ ey) eX.symm rfl)
          (FunctorsAgree.symm (functorsAgree_castRows eX rfl _)) eX.symm rfl) rfl) rfl rfl
  -- the cap is slid, and the exchange one place lower is used
  have hXY' := functorsAgree_append hfun hXY
    (functorsAgree_refl (.cap (n := n + 2) q j' q₂ (.nil _))) rfl
  have hT := functorsAgree_trans hfun
    (functorsAgree_append hfun (functorsAgree_refl (.cup (n := n + 2) r i h₁ (.nil r)))
      (FunctorsAgree.symm (hcap r j j' x y (by simp [x, hj']) rfl (by omega) h₂ q₂)) rfl)
    hXY' rfl hg.symm
  have eY : (p ∘ gapSkip (l := n + 2) i) ∘ ⇑(crossingPerm y₀)⁻¹ =
      (r₀ ∘ ⇑(crossingPerm x₀)⁻¹) ∘ ⇑(crossingPerm y₀)⁻¹ := congrArg (· ∘ _) eX
  have hI : FunctorsAgree C Q w D
      ((T₁.append (castRows eX rfl (.positive (p ∘ gapSkip (l := n + 2) i) y₀
        (castRows ey rfl (.cup (n := n + 2) q i q₁ (.nil q)))))).append
          (.cap (n := n + 2) q j' q₂ (.nil _)))
      (T₁.append (T₂.append (castRows ey' rfl (.cap _ j₀' q₃
        (castRows eq rfl (.cup (q ∘ gapSkip (l := n + 2) j') i₀ q₄ (.nil _))))))) :=
    functorsAgree_append hfun (functorsAgree_refl T₁)
      (functorsAgree_trans hfun
        (functorsAgree_append hfun (functorsAgree_castRows eX rfl _)
          (functorsAgree_refl (.cap (n := n + 2) q j' q₂ (.nil _))) rfl)
        (functorsAgree_append hfun (functorsAgree_positive_congr eX (i := y₀) rfl)
          (functorsAgree_trans hfun
            (functorsAgree_trans hfun
              (functorsAgree_append hfun
                (functorsAgree_castRows ey rfl (.cup (n := n + 2) q i q₁ (.nil q)))
                (functorsAgree_refl (.cap (n := n + 2) q j' q₂ (.nil _))) rfl)
              (ih q q₁ q₂ q₃ q₄ eq) ey.symm rfl)
            (FunctorsAgree.symm (functorsAgree_castRows ey' rfl _)) ey.symm rfl) eY)
        eX.symm rfl) rfl
  -- the cap is slid back
  have eC : (q ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀' = r₀ ∘ gapSkip j₀ :=
    eq.symm.trans ((congrArg (· ∘ gapSkip i₀) hg).trans e)
  let K : Diagram (q ∘ gapSkip (l := n + 2) i) ((q ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀') :=
    .cap _ j₀' q₃ (.nil _)
  let L := castRows eq rfl (Diagram.cup (q ∘ gapSkip (l := n + 2) j') i₀ q₄ (.nil _))
  have hK : FunctorsAgree C Q w D ((T₁.append T₂).append (castRows ey' rfl K))
      (.cap r₀ j₀ h₃ (.nil _)) :=
    functorsAgree_trans hfun
      (functorsAgree_append hfun (functorsAgree_refl (T₁.append T₂))
        (functorsAgree_trans hfun (functorsAgree_castRows ey' rfl K)
          (functorsAgree_cap_congr ey' (j := j₀') rfl q₃ q₃') ey'.symm rfl) rfl)
      (hcap r₀ j₀ j₀' x₀ y₀ (by simp [x₀, hj₀']) rfl (by omega) h₃ q₃') rfl
      (congrArg (· ∘ gapSkip j₀') ey')
  have hL : FunctorsAgree C Q w D L (castRows e rfl (.cup _ i₀ h₄ (.nil _))) :=
    functorsAgree_trans hfun
      (functorsAgree_trans hfun (functorsAgree_castRows eq rfl _)
        (functorsAgree_cup_congr hg rfl q₄ h₄) eq.symm rfl)
      (FunctorsAgree.symm (functorsAgree_castRows e rfl _))
      (eq.symm.trans (congrArg (· ∘ gapSkip i₀) hg)) hg
  have hKL := functorsAgree_append hfun hK hL eC
  have hM := functorsAgree_append hfun (functorsAgree_refl (T₁.append T₂))
    (functorsAgree_trans hfun
      (functorsAgree_castRows ey' rfl (K.append L))
      (FunctorsAgree.symm (functorsAgree_append hfun (functorsAgree_castRows ey' rfl K)
        (functorsAgree_refl L) rfl)) ey'.symm rfl) rfl
  exact functorsAgree_trans hfun hT
    (functorsAgree_trans hfun hI (functorsAgree_trans hfun hM hKL rfl rfl) rfl rfl) rfl hg.symm

include hfun hxx hcup hcap in
/-- The exchange at the first end with the cap on the first two ends follows from that with the
cup there: the cup is slid across the two ends of the cap. -/
private theorem agree_first (hfirst : HasFirstCupCap C k Q w D) (i j : Fin (n + 3))
    (i₀ j₀ : Fin (n + 1)) (hi : (i : ℕ) = 2) (hj : (j : ℕ) = 0) (hi₀ : (i₀ : ℕ) = 0)
    (hj₀ : (j₀ : ℕ) = 0) (h₁ h₂ h₃ h₄)
    (e : (r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀) :
    FunctorsAgree C Q w D (.cup (n := n + 2) r i h₁ (.cap (n := n + 2) r j h₂ (.nil _)))
      (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₃
        (castRows e rfl (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₄ (.nil _)))) := by
  let a : Fin (n + 2 + 2 - 1) := ⟨0, by omega⟩
  let b : Fin (n + 2 + 2 - 1) := ⟨1, by omega⟩
  let c : Fin (n + 2 + 2 - 1) := ⟨2, by omega⟩
  let m : Fin (n + 3) := ⟨1, by omega⟩
  have hcomm : ∀ f : Fin (n + 4) → (I → ℕ) × Bool,
      (f ∘ ⇑(crossingPerm c)⁻¹) ∘ ⇑(crossingPerm a)⁻¹ =
        (f ∘ ⇑(crossingPerm a)⁻¹) ∘ ⇑(crossingPerm c)⁻¹ := fun f => funext fun z => by
    refine congrArg f (Fin.ext ?_)
    simp only [crossingPerm_inv_val, a, c]
    split_ifs <;> first | contradiction | omega
  obtain ⟨q, rfl⟩ : ∃ q, r = (((q ∘ ⇑(crossingPerm b)⁻¹) ∘ ⇑(crossingPerm a)⁻¹) ∘
      ⇑(crossingPerm c)⁻¹) ∘ ⇑(crossingPerm b)⁻¹ :=
    ⟨(((r ∘ ⇑(crossingPerm b)⁻¹) ∘ ⇑(crossingPerm c)⁻¹) ∘ ⇑(crossingPerm a)⁻¹) ∘
      ⇑(crossingPerm b)⁻¹, funext fun z => by simp [Equiv.swap_inv]⟩
  let u := q ∘ ⇑(crossingPerm b)⁻¹
  let p := u ∘ ⇑(crossingPerm a)⁻¹
  let v := u ∘ ⇑(crossingPerm c)⁻¹
  have q₁ : q j.succ = ((q j.castSucc).1, !(q j.castSucc).2) := by
    refine arc_congr ?_ ?_ h₁ <;> refine (congrArg q (Fin.ext ?_)).symm <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, a, b, c, hi, hj] <;>
      rfl
  have q₂ : q i.succ = ((q i.castSucc).1, !(q i.castSucc).2) := by
    refine arc_congr ?_ ?_ h₂ <;> refine (congrArg q (Fin.ext ?_)).symm <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, a, b, c, hi, hj] <;>
      rfl
  have p₁ : p m.succ = ((p m.castSucc).1, !(p m.castSucc).2) := by
    refine arc_congr ?_ ?_ q₁ <;> refine congrArg q (Fin.ext ?_) <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, a, b, m, hj] <;>
      rfl
  have v₂ : v m.succ = ((v m.castSucc).1, !(v m.castSucc).2) := by
    refine arc_congr ?_ ?_ q₂ <;> refine congrArg q (Fin.ext ?_) <;>
      simp only [crossingPerm_inv_val, Fin.val_succ, Fin.val_castSucc, b, c, m, hi] <;>
      rfl
  let r' := (v ∘ ⇑(crossingPerm a)⁻¹) ∘ ⇑(crossingPerm b)⁻¹
  have er : (((q ∘ ⇑(crossingPerm b)⁻¹) ∘ ⇑(crossingPerm a)⁻¹) ∘ ⇑(crossingPerm c)⁻¹) ∘
      ⇑(crossingPerm b)⁻¹ = r' := congrArg (· ∘ _) (hcomm u).symm
  have r₂ : r' j.succ = ((r' j.castSucc).1, !(r' j.castSucc).2) := by
    rw [← er]; exact h₂
  -- the gaps
  have eg : p ∘ gapSkip (l := n + 2) m = q ∘ gapSkip (l := n + 2) j :=
    swapped_comp_gapSkip_slide q j m b a (by simp [m, hj]) (by simp [b, hj]) (by simp [a, hj])
  have eg₁ : ((p ∘ ⇑(crossingPerm c)⁻¹) ∘ ⇑(crossingPerm b)⁻¹) ∘ gapSkip (l := n + 2) i =
      q ∘ gapSkip (l := n + 2) j :=
    (swapped_comp_gapSkip_slide p m i c b (by simp [m, hi]) (by simp [c, m]) rfl).trans eg
  have eg₂ : ((p ∘ ⇑(crossingPerm c)⁻¹) ∘ ⇑(crossingPerm b)⁻¹) ∘ gapSkip (l := n + 2) j =
      q ∘ gapSkip (l := n + 2) i :=
    swapped_comp_gapSkip_pairs q i j a b c hi hj rfl rfl rfl
  have ev : v ∘ gapSkip (l := n + 2) m = q ∘ gapSkip (l := n + 2) i :=
    (swapped_comp_gapSkip_slide v m i c b (by simp [m, hi]) (by simp [c, m]) rfl).symm.trans
      (congrArg (· ∘ _) (funext fun z => by simp [v, u, Equiv.swap_inv]))
  -- the cup comes from the first end
  have hA := functorsAgree_trans hfun
    (FunctorsAgree.symm (hcup p m i c b (by simp [c, m]) rfl (by simp [m, hi]) p₁ h₁))
    (functorsAgree_append hfun
      (FunctorsAgree.symm (hcup q j m b a (by simp [b, hj]) (by simp [a, hj]) (by simp [m, hj])
        q₁ p₁))
      (functorsAgree_refl (.positive p c (.positive _ b (.nil _)))) rfl) (eg₁.trans eg.symm) rfl
  have hA' := functorsAgree_append hfun hA (functorsAgree_refl (.cap (n := n + 2) _ j h₂ (.nil _)))
    rfl
  -- the cap on the second pair is slid to the first
  have hS₁ := hcap v m j a b (by simp [a, m]) rfl (by simp [hj, m]) v₂ r₂
  have hS₂ := hcap q i m b c (by simp [b, hi]) (by simp [c, hi]) (by simp [hi, m]) q₂ v₂
  have hS₃ := functorsAgree_trans hfun
    (functorsAgree_append hfun
      (functorsAgree_refl (.positive q b (.positive u c (.nil v)))) hS₁ rfl)
    hS₂ rfl ((congrArg (· ∘ gapSkip (l := n + 2) j) er.symm).trans (eg₂.trans ev.symm))
  have hX := functorsAgree_append hfun
    (functorsAgree_append hfun (functorsAgree_refl (.positive q b (.nil u)))
      (FunctorsAgree.symm (hxx u a c (by simp [a, c]))) rfl)
    (functorsAgree_append hfun (functorsAgree_positive_congr (hcomm u).symm (i := b) rfl)
      (functorsAgree_cap_congr er (j := j) rfl h₂ r₂) er) (hcomm u).symm
  have hB := functorsAgree_append hfun (functorsAgree_refl (.cup (n := n + 2) q j q₁ (.nil q)))
    (functorsAgree_trans hfun hX hS₃ rfl (congrArg (· ∘ gapSkip (l := n + 2) j) er)) rfl
  -- the exchange at the first end, read in the given row
  have q₃ : (q ∘ gapSkip (l := n + 2) j) j₀.succ = (((q ∘ gapSkip (l := n + 2) j) j₀.castSucc).1,
      !((q ∘ gapSkip (l := n + 2) j) j₀.castSucc).2) := by
    rw [← eg₁]; exact h₃
  have q₄ : (q ∘ gapSkip (l := n + 2) i) i₀.succ = (((q ∘ gapSkip (l := n + 2) i) i₀.castSucc).1,
      !((q ∘ gapSkip (l := n + 2) i) i₀.castSucc).2) := by
    rw [← eg₂]; exact h₄
  have eq := comp_gapSkip_comm q j i i₀ j₀ (by omega)
  have hF := functorsAgree_append hfun (functorsAgree_cap_congr eg₁.symm (j := j₀) rfl q₃ h₃)
    (functorsAgree_trans hfun
      (functorsAgree_trans hfun (functorsAgree_castRows eq rfl _)
        (functorsAgree_cup_congr eg₂.symm rfl q₄ h₄) eq.symm rfl)
      (FunctorsAgree.symm (functorsAgree_castRows e rfl _))
      (eq.symm.trans (congrArg (· ∘ gapSkip i₀) eg₂.symm)) eg₂.symm)
    (congrArg (· ∘ gapSkip j₀) eg₁.symm)
  exact functorsAgree_trans hfun hA'
    (functorsAgree_trans hfun hB
      (functorsAgree_trans hfun (hfirst q j i i₀ j₀ hj hi hi₀ hj₀ q₁ q₂ q₃ q₄ eq) hF rfl rfl)
      rfl eg₂) eg₁ rfl

variable (hfirst : HasFirstCupCap C k Q w D)

include hfun hxx hxcup hxcap hcup hcap hfirst in
/-- **A cup commutes with a distant cap**, once it does so on the first four ends. -/
theorem functorsAgree_cup_cap (i j : Fin (n + 3))
    (i₀ j₀ : Fin (n + 1))
    (hij : ((i : ℕ) + 2 ≤ j ∧ (i₀ : ℕ) = i ∧ (j₀ : ℕ) + 2 = j) ∨
      ((j : ℕ) + 2 ≤ i ∧ (i₀ : ℕ) + 2 = i ∧ (j₀ : ℕ) = j))
    (h₁ h₂ h₃ h₄)
    (e : (r ∘ gapSkip (l := n + 2) j) ∘ gapSkip i₀ = (r ∘ gapSkip (l := n + 2) i) ∘ gapSkip j₀) :
    FunctorsAgree C Q w D (.cup (n := n + 2) r i h₁ (.cap (n := n + 2) r j h₂ (.nil _)))
      (.cap (r ∘ gapSkip (l := n + 2) i) j₀ h₃
        (castRows e rfl (.cup (r ∘ gapSkip (l := n + 2) j) i₀ h₄ (.nil _)))) := by
  induction hN : (i : ℕ) + j using Nat.strong_induction_on generalizing r i j i₀ j₀ with
  | _ N ih =>
    subst hN
    have hi := i.isLt
    have hj := j.isLt
    by_cases hi0 : 0 < (i : ℕ) ∧ (i : ℕ) ≠ j + 2
    · exact agree_cup_step hfun hxcap hcup r i ⟨i - 1, by omega⟩ j i₀
        ⟨i₀ - 1, by omega⟩ j₀ (by show (i : ℕ) - 1 + 1 = i; omega)
        (by show (i₀ : ℕ) - 1 + 1 = i₀; omega) (by omega)
        (fun q a b c d f => ih ((i : ℕ) - 1 + j) (by omega) q ⟨i - 1, _⟩ j ⟨i₀ - 1, _⟩ j₀
          (by simp; omega) a b c d f rfl) h₁ h₂ h₃ h₄ e
    by_cases hj0 : 0 < (j : ℕ) ∧ (j : ℕ) ≠ i + 2
    · exact agree_cap_step hfun hxcup hcap r i j ⟨j - 1, by omega⟩ i₀ j₀
        ⟨j₀ - 1, by omega⟩ (by show (j : ℕ) - 1 + 1 = j; omega)
        (by show (j₀ : ℕ) - 1 + 1 = j₀; omega) (by omega)
        (fun q a b c d f => ih ((i : ℕ) + (j - 1)) (by omega) q i ⟨j - 1, _⟩ i₀ ⟨j₀ - 1, _⟩
          (by simp; omega) a b c d f rfl) h₁ h₂ h₃ h₄ e
    by_cases hfst : (i : ℕ) = 0
    · exact hfirst r i j i₀ j₀ hfst (by omega) (by omega) (by omega) h₁ h₂ h₃ h₄ e
    exact agree_first hfun hxx hcup hcap r hfirst i j i₀ j₀ (by omega) (by omega) (by omega)
      (by omega) h₁ h₂ h₃ h₄ e

end Steps

end FloerLinks.Webster

end
