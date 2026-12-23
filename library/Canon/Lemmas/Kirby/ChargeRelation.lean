/-
Charges on Kirby diagrams with their linking value, an invariant of 2-deformations.
-/
import Canon.Kirby.TangleCategory
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

/-!
# Charges and linking values

A charge on a diagram gives each piece of strand an element of an abelian group `V`, counted
upwards and constant along the component, summing to zero through every dotted unknot.  For a
biadditive `β` on `V` its value is the signed sum of `β` of the charges of the upper and lower
bundles over the crossings.  Which pairs of rows of end charges extend with which value is
unchanged by 2-deformations; with `V = ℝᴺ` and `β` the outer product this controls the signature.
-/

namespace Kirby.KirbyDiagram

variable {V S : Type*} [AddCommGroup V] [AddCommGroup S] (β : V →+ V →+ S)

/-- The charges on the bottom and on the top ends that extend over the diagram with value `s`. -/
def charges : {a b : ℕ} → KirbyDiagram a b → List V → List V → S → Prop
  | _, _, KirbyDiagram.id a => fun X Y s => X = Y ∧ X.length = a ∧ s = 0
  | _, _, comp f g => fun X Y s => ∃ Z s₁ s₂, s = s₁ + s₂ ∧ charges f X Z s₁ ∧ charges g Z Y s₂
  | _, _, tensor f g => fun X Y s => ∃ X₁ X₂ Y₁ Y₂ s₁ s₂, X = X₁ ++ X₂ ∧ Y = Y₁ ++ Y₂ ∧
      s = s₁ + s₂ ∧ charges f X₁ Y₁ s₁ ∧ charges g X₂ Y₂ s₂
  | _, _, crossing a b => fun X Y s => ∃ u v, u.length = a ∧ v.length = b ∧
      X = u ++ v ∧ Y = v ++ u ∧ s = β u.sum v.sum
  | _, _, crossingInv a b => fun X Y s => ∃ u v, u.length = a ∧ v.length = b ∧
      X = v ++ u ∧ Y = u ++ v ∧ s = -β u.sum v.sum
  | _, _, cup => fun X Y s => X = [] ∧ (∃ c, Y = [c, -c]) ∧ s = 0
  | _, _, cap => fun X Y s => Y = [] ∧ (∃ c, X = [c, -c]) ∧ s = 0
  | _, _, ring n => fun X Y s => X.length = n ∧ X.sum = 0 ∧ Y = X ∧ s = 0

/-- Charges are given on all the ends. -/
theorem charges_length {a b : ℕ} {f : KirbyDiagram a b} :
    ∀ {X Y s}, charges β f X Y s → X.length = a ∧ Y.length = b := by
  induction f with
  | id a => rintro X Y s ⟨rfl, h, -⟩; exact ⟨h, h⟩
  | comp f g hf hg => rintro X Y s ⟨Z, _, _, -, h, h'⟩; exact ⟨(hf h).1, (hg h').2⟩
  | tensor f g hf hg =>
    rintro X Y s ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, -, h, h'⟩
    simp [(hf h).1, (hf h).2, (hg h').1, (hg h').2]
  | crossing a b => rintro X Y s ⟨u, v, hu, hv, rfl, rfl, -⟩; simp [hu, hv, Nat.add_comm]
  | crossingInv a b => rintro X Y s ⟨u, v, hu, hv, rfl, rfl, -⟩; simp [hu, hv, Nat.add_comm]
  | cup => rintro X Y s ⟨rfl, ⟨c, rfl⟩, -⟩; simp
  | cap => rintro X Y s ⟨rfl, ⟨c, rfl⟩, -⟩; simp
  | ring n => rintro X Y s ⟨h, -, rfl, -⟩; exact ⟨h, h⟩

/-- The total charge is the same on both rows of ends. -/
theorem charges_sum {a b : ℕ} {f : KirbyDiagram a b} :
    ∀ {X Y s}, charges β f X Y s → X.sum = Y.sum := by
  induction f with
  | id a => rintro X Y s ⟨rfl, -⟩; rfl
  | comp f g hf hg => rintro X Y s ⟨Z, _, _, -, h, h'⟩; exact (hf h).trans (hg h')
  | tensor f g hf hg =>
    rintro X Y s ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, -, h, h'⟩
    simp [hf h, hg h']
  | crossing a b => rintro X Y s ⟨u, v, -, -, rfl, rfl, -⟩; simp [add_comm]
  | crossingInv a b => rintro X Y s ⟨u, v, -, -, rfl, rfl, -⟩; simp [add_comm]
  | cup => rintro X Y s ⟨rfl, ⟨c, rfl⟩, -⟩; simp
  | cap => rintro X Y s ⟨rfl, ⟨c, rfl⟩, -⟩; simp
  | ring n => rintro X Y s ⟨-, -, rfl, -⟩; rfl

theorem charges_strands {a b : ℕ} (h : a = b) (X Y : List V) (s : S) :
    charges β (strands h) X Y s ↔ X = Y ∧ X.length = a ∧ s = 0 := by
  subst h
  exact Iff.rfl

theorem charges_strands_comp {a a' b : ℕ} (h : a = a') (f : KirbyDiagram a' b)
    (X Y : List V) (s : S) : charges β ((strands h).comp f) X Y s ↔ charges β f X Y s := by
  subst h
  exact ⟨fun ⟨_, _, _, e, ⟨rfl, _, rfl⟩, h⟩ => by simpa [e] using h,
    fun h => ⟨X, 0, s, by simp, ⟨rfl, (charges_length β h).1, rfl⟩, h⟩⟩

theorem charges_comp_strands {a b b' : ℕ} (f : KirbyDiagram a b) (h : b = b')
    (X Y : List V) (s : S) : charges β (f.comp (strands h)) X Y s ↔ charges β f X Y s := by
  subst h
  exact ⟨fun ⟨_, _, _, e, h, rfl, _, rfl⟩ => by simpa [e] using h,
    fun h => ⟨Y, s, 0, by simp, h, rfl, (charges_length β h).2, rfl⟩⟩

/-- Nested maxima join mirror charges of opposite signs. -/
theorem charges_nestedCap : ∀ (n : ℕ) (X Y : List V) (s : S), charges β (nestedCap n) X Y s ↔
    Y = [] ∧ s = 0 ∧ ∃ u : List V, u.length = n ∧ X = u ++ u.reverse.map Neg.neg
  | 0, X, Y, s => by
    constructor
    · rintro ⟨rfl, h, rfl⟩
      exact ⟨List.eq_nil_of_length_eq_zero h, rfl, [], rfl, List.eq_nil_of_length_eq_zero h⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl, rfl⟩
  | n + 1, X, Y, s => by
    rw [nestedCap, charges_strands_comp]
    constructor
    · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨P, Q, P', Q', _, _, rfl, rfl,
        rfl, ⟨rfl, hP, rfl⟩, rfl, ⟨c, rfl⟩, rfl⟩, rfl, hX₂, rfl⟩, h⟩
      obtain ⟨rfl, rfl, u, hu, e⟩ := (charges_nestedCap n _ Y _).1 h
      rw [List.append_nil] at e
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hP.trans hu.symm)
      exact ⟨rfl, by simp, P ++ [c], by simp [hP], by simp⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
      · simp at hu
      simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hu
      refine ⟨w ++ w.reverse.map Neg.neg, 0, 0, by simp, ⟨w ++ [c, -c], w.reverse.map Neg.neg, w,
        w.reverse.map Neg.neg, 0, 0, by simp, rfl, by simp,
        ⟨w, [c, -c], w, [], 0, 0, rfl, by simp, by simp, ⟨rfl, hu, rfl⟩, rfl, ⟨c, rfl⟩, rfl⟩,
        rfl, by simp [hu], rfl⟩, (charges_nestedCap n _ _ _).2 ⟨rfl, rfl, w, hu, rfl⟩⟩

/-- Nested minima join mirror charges of opposite signs. -/
theorem charges_nestedCup : ∀ (n : ℕ) (X Y : List V) (s : S), charges β (nestedCup n) X Y s ↔
    X = [] ∧ s = 0 ∧ ∃ u : List V, u.length = n ∧ Y = u ++ u.reverse.map Neg.neg
  | 0, X, Y, s => by
    constructor
    · rintro ⟨rfl, h, rfl⟩
      exact ⟨List.eq_nil_of_length_eq_zero h, rfl, [], rfl, List.eq_nil_of_length_eq_zero h⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl, rfl⟩
  | n + 1, X, Y, s => by
    rw [nestedCup, charges_comp_strands]
    constructor
    · rintro ⟨Z, _, _, rfl, h, ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨P, Q, P', Q', _, _, rfl,
        rfl, rfl, ⟨rfl, hP, rfl⟩, rfl, ⟨c, rfl⟩, rfl⟩, rfl, hX₂, rfl⟩⟩
      obtain ⟨rfl, rfl, u, hu, e⟩ := (charges_nestedCup n X _ _).1 h
      rw [List.append_nil] at e
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hP.trans hu.symm)
      exact ⟨rfl, by simp, P ++ [c], by simp [hP], by simp⟩
    · rintro ⟨rfl, rfl, u, hu, rfl⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
      · simp at hu
      simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hu
      exact ⟨w ++ w.reverse.map Neg.neg, 0, 0, by simp,
        (charges_nestedCup n _ _ _).2 ⟨rfl, rfl, w, hu, rfl⟩,
        w, w.reverse.map Neg.neg, w ++ [c, -c], w.reverse.map Neg.neg, 0, 0, rfl, by simp,
        by simp, ⟨w, [], w, [c, -c], 0, 0, by simp, rfl, by simp, ⟨rfl, hu, rfl⟩, rfl, ⟨c, rfl⟩,
          rfl⟩, rfl, by simp [hu], rfl⟩

/-- A curl of a band links its total charge with itself. -/
theorem charges_bundleKink (p : Bool) (k : ℕ) (X Y : List V) (s : S) :
    charges β (bundleKink p k) X Y s ↔
      X.length = k ∧ Y = X ∧ s = if p then β X.sum X.sum else -β X.sum X.sum := by
  rw [bundleKink]
  constructor
  · rintro ⟨Z, _, _, rfl, h, W, _, _, rfl, h', h''⟩
    rw [charges_comp_strands] at h
    obtain ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨rfl, hX₁, rfl⟩, hcup⟩ := h
    obtain ⟨rfl, rfl, u, hu, rfl⟩ := (charges_nestedCup β k _ _ _).1 hcup
    rw [charges_strands_comp] at h''
    obtain ⟨A₁, A₂, B₁, B₂, _, _, rfl, rfl, rfl, ⟨rfl, hA₁, rfl⟩, hcap⟩ := h''
    obtain ⟨rfl, rfl, w, hw, rfl⟩ := (charges_nestedCap β k _ _ _).1 hcap
    obtain ⟨C₁, C₂, D₁, D₂, _, _, e₁, e₂, rfl, hcr, ⟨rfl, hC₂, rfl⟩⟩ := h'
    simp only [List.append_nil]
    refine ⟨hX₁, ?_⟩
    cases p with
    | true =>
      obtain ⟨q, r, hq, hr, rfl, rfl, rfl⟩ := hcr
      rw [← List.append_assoc] at e₁ e₂
      obtain ⟨e₀, rfl⟩ := List.append_inj' e₁ (by simp [hu, hC₂])
      obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hX₁.trans hq.symm)
      obtain ⟨e₂, e₃⟩ := List.append_inj e₂ (by simp [hA₁, hw, hq, hr])
      obtain rfl : w = u := List.reverse_injective (List.map_injective_iff.2 neg_injective e₃)
      obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (by simp [hA₁, hr])
      simp
    | false =>
      obtain ⟨q, r, hq, hr, rfl, rfl, rfl⟩ := hcr
      rw [← List.append_assoc] at e₁ e₂
      obtain ⟨e₀, rfl⟩ := List.append_inj' e₁ (by simp [hu, hC₂])
      obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hX₁.trans hr.symm)
      obtain ⟨e₂, e₃⟩ := List.append_inj e₂ (by simp [hA₁, hw, hq, hr])
      obtain rfl : w = u := List.reverse_injective (List.map_injective_iff.2 neg_injective e₃)
      obtain ⟨rfl, e⟩ := List.append_inj e₂ (by simp [hA₁, hq])
      subst e
      simp
  · rintro ⟨h, rfl, rfl⟩
    have hcr : charges β (bundleCrossing p k k) (Y ++ Y) (Y ++ Y)
        (if p then β Y.sum Y.sum else -β Y.sum Y.sum) := by
      cases p <;> exact ⟨Y, Y, h, h, rfl, rfl, rfl⟩
    exact ⟨Y ++ Y ++ Y.reverse.map Neg.neg, 0, _, (zero_add _).symm,
      (charges_comp_strands β _ _ _ _ _).2 ⟨Y, [], Y, _, 0, 0, by simp, List.append_assoc _ _ _,
        by simp, ⟨rfl, h, rfl⟩, (charges_nestedCup β k _ _ _).2 ⟨rfl, rfl, Y, h, rfl⟩⟩,
      Y ++ Y ++ Y.reverse.map Neg.neg, _, 0, (add_zero _).symm,
      ⟨_, _, _, _, _, 0, rfl, rfl, (add_zero _).symm, hcr, rfl, by simp [h], rfl⟩,
      (charges_strands_comp β _ _ _ _ _).2 ⟨Y, _, Y, [], 0, 0, List.append_assoc _ _ _, by simp,
        by simp, ⟨rfl, h, rfl⟩, (charges_nestedCap β k _ _ _).2 ⟨rfl, rfl, Y, h, rfl⟩⟩⟩

namespace MarkedStrand

/-- Charges around a distinguished strand of total charge `q`, with their value. -/
def charges : {l r l' r' : ℕ} → MarkedStrand l r l' r' → V →
    List V → List V → List V → List V → S → Prop
  | _, _, _, _, side f g => fun _ x y x' y' s => ∃ s₁ s₂, s = s₁ + s₂ ∧
      KirbyDiagram.charges β f x x' s₁ ∧ KirbyDiagram.charges β g y y' s₂
  | _, _, _, _, comp T U => fun q x y x' y' s => ∃ m n s₁ s₂, s = s₁ + s₂ ∧
      charges T q x y m n s₁ ∧ charges U q m n x' y' s₂
  | _, _, _, _, passRight l r isOver => fun q x y x' y' s => x.length = l ∧
      ∃ c, y'.length = r ∧ y = c :: y' ∧ x' = x ++ [c] ∧ s = if isOver then β q c else -β c q
  | _, _, _, _, passLeft l r isOver => fun q x y x' y' s => x'.length = l ∧
      ∃ c, y.length = r ∧ x = x' ++ [c] ∧ y' = c :: y ∧ s = if isOver then -β q c else β c q
  | _, _, _, _, kink l r positive => fun q x y x' y' s => x.length = l ∧ y.length = r ∧
      x' = x ∧ y' = y ∧ s = if positive then β q q else -β q q
  | _, _, _, _, ring l i j r => fun q x y x' y' s => ∃ u m n w, u.length = l ∧ m.length = i ∧
      n.length = j ∧ w.length = r ∧ x = u ++ m ∧ y = n ++ w ∧ x' = x ∧ y' = y ∧
        m.sum + q + n.sum = 0 ∧ s = 0

/-- Charges around a distinguished strand are given on all the ends. -/
theorem charges_length {l r l' r' : ℕ} {T : MarkedStrand l r l' r'} :
    ∀ {q x y x' y' s}, charges β T q x y x' y' s →
      x.length = l ∧ y.length = r ∧ x'.length = l' ∧ y'.length = r' := by
  induction T with
  | side f g =>
    rintro q x y x' y' s ⟨_, _, -, hf, hg⟩
    exact ⟨(KirbyDiagram.charges_length β hf).1, (KirbyDiagram.charges_length β hg).1,
      (KirbyDiagram.charges_length β hf).2, (KirbyDiagram.charges_length β hg).2⟩
  | comp T U hT hU =>
    rintro q x y x' y' s ⟨m, n, _, _, -, h, h'⟩
    exact ⟨(hT h).1, (hT h).2.1, (hU h').2.2⟩
  | passRight l r o => rintro q x y x' y' s ⟨h, c, h', rfl, rfl, -⟩; simp [h, h']
  | passLeft l r o => rintro q x y x' y' s ⟨h, c, h', rfl, rfl, -⟩; simp [h, h']
  | kink l r p => rintro q x y x' y' s ⟨h, h', rfl, rfl, -⟩; exact ⟨h, h', h, h'⟩
  | ring l i j r =>
    rintro q x y x' y' s ⟨u, m, n, w, hu, hm, hn, hw, rfl, rfl, rfl, rfl, -⟩
    simp [hu, hm, hn, hw]

/-- Parallel copies of the distinguished strand act through their total charge. -/
theorem charges_realize (k : ℕ) {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    ∀ X Y s, KirbyDiagram.charges β (T.realize k) X Y s ↔
      ∃ x v y x' y', v.length = k ∧ X = x ++ v ++ y ∧ Y = x' ++ v ++ y' ∧
        charges β T v.sum x y x' y' s := by
  induction T with
  | side f g =>
    intro X Y s
    constructor
    · rintro ⟨P, y, P', y', _, _, rfl, rfl, rfl, ⟨x, v, x', v', _, _, rfl, rfl, rfl, hf,
        ⟨rfl, hv, rfl⟩⟩, hg⟩
      exact ⟨x, v, y, x', y', hv, rfl, rfl, _, _, by simp, hf, hg⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, s₁, s₂, rfl, hf, hg⟩
      exact ⟨x ++ v, y, x' ++ v, y', s₁ + 0, s₂, rfl, rfl, by simp,
        ⟨x, v, x', v, _, _, rfl, rfl, rfl, hf, rfl, hv, rfl⟩, hg⟩
  | comp T U hT hU =>
    intro X Y s
    constructor
    · rintro ⟨Z, s₁, s₂, rfl, h, h'⟩
      obtain ⟨x, v, y, m, n, hv, rfl, rfl, hs⟩ := (hT _ _ _).1 h
      obtain ⟨m', v', n', x', y', hv', e, rfl, ht⟩ := (hU _ _ _).1 h'
      obtain ⟨e₀, rfl⟩ := List.append_inj' e
        ((charges_length β hs).2.2.2.trans (charges_length β ht).2.1.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj' e₀ (by simp [hv, hv'])
      exact ⟨x, v, y, x', y', hv, rfl, rfl, m, n, s₁, s₂, rfl, hs, ht⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, m, n, s₁, s₂, rfl, h, h'⟩
      exact ⟨m ++ v ++ n, s₁, s₂, rfl, (hT _ _ _).2 ⟨x, v, y, m, n, hv, rfl, rfl, h⟩,
        (hU _ _ _).2 ⟨m, v, n, x', y', hv, rfl, rfl, h'⟩⟩
  | passRight l r o =>
    intro X Y s
    rw [realize, charges_comp_strands, charges_strands_comp]
    constructor
    · rintro ⟨P, y', P', y'', _, _, rfl, rfl, rfl, ⟨x, Q, x'', Q', _, _, rfl, rfl, rfl,
        ⟨rfl, hx, rfl⟩, h⟩, ⟨rfl, hy, rfl⟩⟩
      cases o with
      | true =>
        obtain ⟨v, w, hv, hw, rfl, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x, v, c :: y', _, y', hv, by simp, by simp, hx, c, hy, rfl, rfl, by simp⟩
      | false =>
        obtain ⟨w, v, hw, hv, rfl, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x, v, c :: y', _, y', hv, by simp, by simp, hx, c, hy, rfl, rfl, by simp⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hx, c, hy, rfl, rfl, rfl⟩
      cases o with
      | true =>
        exact ⟨x ++ (v ++ [c]), y', x ++ ([c] ++ v), y', _, 0, by simp, by simp, (add_zero _).symm,
          ⟨x, _, x, _, 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, hx, rfl⟩,
            v, [c], hv, rfl, rfl, rfl, by simp⟩, rfl, hy, rfl⟩
      | false =>
        exact ⟨x ++ (v ++ [c]), y', x ++ ([c] ++ v), y', _, 0, by simp, by simp, (add_zero _).symm,
          ⟨x, _, x, _, 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, hx, rfl⟩,
            [c], v, rfl, hv, rfl, rfl, by simp⟩, rfl, hy, rfl⟩
  | passLeft l r o =>
    intro X Y s
    rw [realize, charges_comp_strands, charges_strands_comp]
    constructor
    · rintro ⟨P, y, P', y'', _, _, rfl, rfl, rfl, ⟨x', Q, x'', Q', _, _, rfl, rfl, rfl,
        ⟨rfl, hx, rfl⟩, h⟩, ⟨rfl, hy, rfl⟩⟩
      cases o with
      | true =>
        obtain ⟨v, w, hv, hw, rfl, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x' ++ [c], v, y, x', _, hv, by simp, by simp, hx, c, hy, rfl, rfl, by simp⟩
      | false =>
        obtain ⟨w, v, hw, hv, rfl, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x' ++ [c], v, y, x', _, hv, by simp, by simp, hx, c, hy, rfl, rfl, by simp⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hx, c, hy, rfl, rfl, rfl⟩
      cases o with
      | true =>
        exact ⟨x' ++ ([c] ++ v), y, x' ++ (v ++ [c]), y, _, 0, by simp, by simp,
          (add_zero _).symm, ⟨x', _, x', _, 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, hx, rfl⟩,
            v, [c], hv, rfl, rfl, rfl, by simp⟩, rfl, hy, rfl⟩
      | false =>
        exact ⟨x' ++ ([c] ++ v), y, x' ++ (v ++ [c]), y, _, 0, by simp, by simp,
          (add_zero _).symm, ⟨x', _, x', _, 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, hx, rfl⟩,
            [c], v, rfl, hv, rfl, rfl, by simp⟩, rfl, hy, rfl⟩
  | kink l r p =>
    intro X Y s
    constructor
    · rintro ⟨P, y, P', y', _, _, rfl, rfl, rfl, ⟨x, v, x', v', _, _, rfl, rfl, rfl,
        ⟨rfl, hx, rfl⟩, h⟩, ⟨rfl, hy, rfl⟩⟩
      obtain ⟨hv, rfl, rfl⟩ := (charges_bundleKink β p k v v' _).1 h
      exact ⟨x, v', y, x, y, hv, rfl, rfl, hx, hy, rfl, rfl, by simp⟩
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, hx, hy, rfl, rfl, rfl⟩
      exact ⟨x' ++ v, y', x' ++ v, y', _, 0, rfl, rfl, (add_zero _).symm,
        ⟨x', v, x', _, 0, _, rfl, rfl, (zero_add _).symm, ⟨rfl, hx, rfl⟩,
          (charges_bundleKink β p k v _ _).2 ⟨hv, rfl, rfl⟩⟩, rfl, hy, rfl⟩
  | ring l i j r =>
    intro X Y s
    rw [realize, charges_comp_strands, charges_strands_comp]
    constructor
    · rintro ⟨P, w, P', w', _, _, rfl, rfl, rfl, ⟨u, Q, u', Q', _, _, rfl, rfl, rfl,
        ⟨rfl, hu, rfl⟩, hQ, h, rfl, rfl⟩, ⟨rfl, hw, rfl⟩⟩
      obtain ⟨m, v, n, rfl, hm, hv, hn⟩ : ∃ m v n, Q' = m ++ v ++ n ∧ m.length = i ∧
          v.length = k ∧ n.length = j :=
        ⟨Q'.take i, (Q'.drop i).take k, (Q'.drop i).drop k, by simp, by simp; omega,
          by simp; omega, by simp; omega⟩
      refine ⟨u ++ m, v, n ++ w, u ++ m, n ++ w, hv, by simp, by simp,
        u, m, n, w, hu, hm, hn, hw, rfl, rfl, rfl, rfl, ?_, by simp⟩
      simpa [add_assoc] using h
    · rintro ⟨x, v, y, x', y', hv, rfl, rfl, u, m, n, w, hu, hm, hn, hw, rfl, rfl, rfl, rfl, h,
        rfl⟩
      exact ⟨u ++ (m ++ v ++ n), w, u ++ (m ++ v ++ n), w, 0, 0, by simp, by simp, by simp,
        ⟨u, _, u, _, 0, 0, rfl, rfl, by simp, ⟨rfl, hu, rfl⟩, by simp [hm, hv, hn]; omega,
          by simpa [add_assoc] using h, rfl, rfl⟩, rfl, hw, rfl⟩

end MarkedStrand

/-- The closure of a distinguished strand: the strand keeps some charge. -/
theorem charges_closure {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (X Y : List V) (s : S) :
    charges β T.closure X Y s ↔ ∃ q, MarkedStrand.charges β T q X [] Y [] s := by
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨rfl, hX, rfl⟩, rfl, ⟨c, rfl⟩,
      rfl⟩, W, _, _, rfl, ⟨A, R, A', R', _, _, eA, rfl, rfl, hT, rfl, hR, rfl⟩,
      ⟨B, B₂, B', B₂', _, _, eB, rfl, rfl, ⟨rfl, hB, rfl⟩, rfl, ⟨c', rfl⟩, rfl⟩⟩
    obtain ⟨e, rfl⟩ := List.append_inj' (s₁ := X₁ ++ [c]) (t₁ := [-c])
      ((List.append_assoc _ _ _).trans eA) (by simp [hR])
    obtain ⟨x, v, y, x', y', hv, rfl, rfl, h⟩ := (T.charges_realize β 1 _ _ _).1 hT
    obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.charges_length β h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.charges_length β h).2.2.2
    simp only [List.append_nil] at e ⊢
    obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    have e₂ : (x' ++ [v₀]) ++ [-c] = (B ++ [c']) ++ [-c'] := by simpa using eB
    obtain ⟨e₃, -⟩ := List.append_inj' e₂ rfl
    obtain ⟨rfl, -⟩ := List.append_inj' e₃ rfl
    exact ⟨v₀, by simpa using h⟩
  · rintro ⟨q, h⟩
    obtain ⟨hX, -, hY, -⟩ := MarkedStrand.charges_length β h
    exact ⟨X ++ [q, -q], 0, s, (zero_add s).symm,
      ⟨X, [], X, _, 0, 0, by simp, rfl, by simp, ⟨rfl, hX, rfl⟩, rfl, ⟨q, rfl⟩, rfl⟩,
      Y ++ [q, -q], s, 0, (add_zero s).symm,
      ⟨X ++ [q], [-q], Y ++ [q], [-q], s, 0, by simp, by simp, by simp,
        (T.charges_realize β 1 _ _ _).2 ⟨X, [q], [], Y, [], rfl, by simp, by simp, by simpa using h⟩,
        rfl, rfl, rfl⟩,
      ⟨Y, _, Y, [], 0, 0, rfl, by simp, by simp, ⟨rfl, hY, rfl⟩, rfl, ⟨q, rfl⟩, rfl⟩⟩

/-- A cancelling pair does not matter. -/
theorem charges_ringedClosure {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (X Y : List V) (s : S) :
    charges β T.ringedClosure X Y s ↔ charges β (T.realize 0) X Y s := by
  rw [T.charges_realize β 0]
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨rfl, hX, rfl⟩, rfl, ⟨c, rfl⟩,
      rfl⟩, W, _, _, rfl, ⟨A, R, A', R', _, _, eA, rfl, rfl, hT, hR, hq, rfl, rfl⟩,
      ⟨B, B₂, B', B₂', _, _, eB, rfl, rfl, ⟨rfl, hB, rfl⟩, rfl, ⟨c', rfl⟩, rfl⟩⟩
    obtain ⟨e, rfl⟩ := List.append_inj' (s₁ := X₁ ++ [c]) (t₁ := [-c])
      ((List.append_assoc _ _ _).trans eA) (by simp [hR])
    obtain ⟨x, v, y, x', y', hv, rfl, rfl, h⟩ := (T.charges_realize β 1 _ _ _).1 hT
    obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.charges_length β h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.charges_length β h).2.2.2
    simp only [List.append_nil] at e ⊢
    obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    obtain rfl : c = v₀ := by simpa using e'
    have e₂ : (x' ++ [c]) ++ [-c] = (B ++ [c']) ++ [-c'] := by simpa using eB
    obtain ⟨e₃, -⟩ := List.append_inj' e₂ rfl
    obtain ⟨rfl, -⟩ := List.append_inj' e₃ rfl
    have hc : c = 0 := by simpa using hq
    exact ⟨X₁, [], [], x', [], rfl, by simp, by simp, by simpa [hc] using h⟩
  · rintro ⟨x, v, y, x', y', hv, rfl, rfl, h⟩
    obtain rfl := List.eq_nil_of_length_eq_zero hv
    obtain ⟨hx, hy, hx', hy'⟩ := MarkedStrand.charges_length β h
    obtain rfl := List.eq_nil_of_length_eq_zero hy
    obtain rfl := List.eq_nil_of_length_eq_zero hy'
    simp only [List.append_nil]
    exact ⟨x ++ [0, 0], 0, s, (zero_add s).symm,
      ⟨x, [], x, _, 0, 0, by simp, rfl, by simp, ⟨rfl, hx, rfl⟩, rfl, ⟨0, by simp⟩, rfl⟩,
      x' ++ [0, 0], s, 0, (add_zero s).symm,
      ⟨x ++ [0], [0], x' ++ [0], [0], s, 0, by simp, by simp, by simp,
        (T.charges_realize β 1 _ _ _).2 ⟨x, [0], [], x', [], rfl, by simp, by simp,
          by simpa using h⟩, rfl, by simp, rfl, rfl⟩,
      ⟨x', _, x', [], 0, 0, rfl, by simp, by simp, ⟨rfl, hx', rfl⟩, rfl, ⟨0, by simp⟩, rfl⟩⟩

/-- A slide over a closed component does not matter. -/
theorem charges_slid {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (X Y : List V) (s : S) :
    charges β T.slid X Y s ↔ charges β (T.closure.tensor (KirbyDiagram.id 1)) X Y s := by
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨P, R, P', R', _, _, rfl, rfl, rfl, ⟨X₀, E, Y₀, U, _, _, rfl, rfl, rfl,
      ⟨rfl, hX, rfl⟩, hcup⟩, rfl, hS, rfl⟩, W, _, _, rfl, h₁, h₂⟩
    obtain ⟨rfl, rfl, u, hu, rfl⟩ := (charges_nestedCup β 2 _ _ _).1 hcup
    obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.1 hu
    obtain ⟨s₀, rfl⟩ := List.length_eq_one_iff.1 hS
    rw [charges_strands_comp] at h₁ h₂
    obtain ⟨A, O, A', O', _, _, eA, rfl, rfl, hT, ⟨M, N, M', N', _, _, rfl, rfl, rfl,
      ⟨rfl, hM, rfl⟩, Z', _, _, rfl, ⟨rfl, ⟨c, rfl⟩, rfl⟩, -, ⟨c', rfl⟩, rfl⟩⟩ := h₁
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 hM
    obtain ⟨B, B₂, B', B₂', _, _, eB, rfl, rfl, ⟨C, D, C', D', _, _, rfl, rfl, rfl,
      ⟨rfl, hC, rfl⟩, hcap⟩, rfl, hB₂, rfl⟩ := h₂
    obtain ⟨rfl, rfl, w, hw, rfl⟩ := (charges_nestedCap β 2 _ _ _).1 hcap
    obtain ⟨b₁, b₂, rfl⟩ := List.length_eq_two.1 hw
    obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.1 hB₂
    obtain ⟨x, v, y, x', y', hv, rfl, rfl, h⟩ := (T.charges_realize β 2 _ _ _).1 hT
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.charges_length β h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.charges_length β h).2.2.2
    obtain ⟨v₁, v₂, rfl⟩ := List.length_eq_two.1 hv
    have e₁ : (X₀ ++ [a₁, a₂]) ++ [-a₂, -a₁, s₀] = (x ++ [v₁, v₂]) ++ [m, c, -c] := by
      simpa using eA
    obtain ⟨e₁, e₁'⟩ := List.append_inj' e₁ rfl
    obtain ⟨rfl, e₁''⟩ := List.append_inj' e₁ rfl
    have e₂ : (x' ++ [v₁, v₂]) ++ [m, c', -c'] = (C ++ [b₁, b₂]) ++ [-b₂, -b₁, t₀] := by
      simpa using eB
    obtain ⟨e₂, e₂'⟩ := List.append_inj' e₂ rfl
    obtain ⟨rfl, e₂''⟩ := List.append_inj' e₂ rfl
    simp only [List.cons.injEq, and_true] at e₁' e₁'' e₂' e₂''
    obtain ⟨rfl, rfl, rfl⟩ := e₁'
    obtain ⟨rfl, rfl⟩ := e₁''
    obtain ⟨rfl, rfl⟩ := e₂''
    obtain ⟨-, rfl, rfl⟩ := e₂'
    exact ⟨X₀, [- -a₁], x', [- -a₁], _, 0, by simp, by simp, by simp,
      (charges_closure β T _ _ _).2 ⟨_, h⟩, rfl, rfl, rfl⟩
  · rintro ⟨X₀, R, Y₀, R', p, _, rfl, rfl, rfl, h, rfl, hS, rfl⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hS
    obtain ⟨q, h⟩ := (charges_closure β T _ _ _).1 h
    obtain ⟨hx, -, hx', -⟩ := MarkedStrand.charges_length β h
    let v : List V := [t, q - t]
    exact ⟨X₀ ++ (v ++ v.reverse.map Neg.neg) ++ [t], 0, p, by simp,
      ⟨X₀, [t], X₀ ++ (v ++ v.reverse.map Neg.neg), [t], 0, 0, rfl, rfl, by simp,
        ⟨X₀, [], X₀, _, 0, 0, by simp, rfl, by simp, ⟨rfl, hx, rfl⟩,
          (charges_nestedCup β 2 _ _ _).2 ⟨rfl, rfl, v, rfl, rfl⟩⟩, rfl, rfl, rfl⟩,
      Y₀ ++ v ++ ([-(q - t)] ++ [-t, t]), p, 0, (add_zero _).symm,
      (charges_strands_comp β _ _ _ _ _).2 ⟨X₀ ++ v, [-(q - t)] ++ [-t, t], Y₀ ++ v, _, p, 0,
        by simp [v], rfl, by simp, (T.charges_realize β 2 _ _ _).2 ⟨X₀, v, [], Y₀, [], rfl,
          by simp, by simp, by simpa [v] using h⟩,
        ⟨[-(q - t)], [-t, t], [-(q - t)], [-t, t], 0, 0, rfl, rfl, by simp, ⟨rfl, rfl, rfl⟩,
          [], 0, 0, by simp, ⟨rfl, ⟨-t, by simp⟩, rfl⟩, rfl, ⟨-t, by simp⟩, rfl⟩⟩,
      (charges_strands_comp β _ _ _ _ _).2 ⟨Y₀ ++ (v ++ v.reverse.map Neg.neg), [t], Y₀, [t], 0, 0,
        by simp [v], rfl, by simp, ⟨Y₀, _, Y₀, [], 0, 0, rfl, by simp, by simp, ⟨rfl, hx', rfl⟩,
          (charges_nestedCap β 2 _ _ _).2 ⟨rfl, rfl, v, rfl, rfl⟩⟩, rfl, rfl, rfl⟩⟩

/-- Every diagram passes a dotted unknot around all its ends. -/
theorem charges_ring_comp {m n : ℕ} (f : KirbyDiagram m n) (X Y : List V) (s : S) :
    charges β ((ring m).comp f) X Y s ↔ charges β (f.comp (ring n)) X Y s := by
  constructor
  · rintro ⟨Z, _, _, rfl, ⟨hX, hq, rfl, rfl⟩, h⟩
    exact ⟨Y, _, 0, by simp, h, (charges_length β h).2, by rw [← charges_sum β h, hq], rfl, rfl⟩
  · rintro ⟨Z, _, _, rfl, h, hZ, hq, rfl, rfl⟩
    exact ⟨X, 0, _, by simp, ⟨(charges_length β h).1, by rw [charges_sum β h, hq], rfl, rfl⟩, h⟩

/-- Charges and values are unchanged by 2-deformations. -/
theorem TwoDeformation.charges_iff {a b : ℕ} {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    ∀ X Y s, charges β f X Y s ↔ charges β g X Y s := by
  induction h with
  | refl f => exact fun _ _ _ => Iff.rfl
  | symm _ ih => exact fun X Y s => (ih X Y s).symm
  | trans _ _ ih ih' => exact fun X Y s => (ih X Y s).trans (ih' X Y s)
  | comp_congr _ _ ih ih' =>
    exact fun X Y s => exists_congr fun Z => exists_congr fun _ => exists_congr fun _ =>
      and_congr Iff.rfl (and_congr (ih X Z _) (ih' Z Y _))
  | tensor_congr _ _ ih ih' =>
    exact fun X Y s => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
        (and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ih _ _ _) (ih' _ _ _))))
  | id_comp f =>
    exact fun X Y s => ⟨fun ⟨_, _, _, e, ⟨rfl, _, rfl⟩, h⟩ => by simpa [e] using h,
      fun h => ⟨X, 0, s, by simp, ⟨rfl, (charges_length β h).1, rfl⟩, h⟩⟩
  | comp_id f =>
    exact fun X Y s => ⟨fun ⟨_, _, _, e, h, rfl, _, rfl⟩ => by simpa [e] using h,
      fun h => ⟨Y, s, 0, by simp, h, rfl, (charges_length β h).2, rfl⟩⟩
  | assoc f g h =>
    exact fun X Y s => ⟨fun ⟨Z, _, _, e, ⟨W, _, _, e', h₁, h₂⟩, h₃⟩ =>
        ⟨W, _, _, by rw [e, e', add_assoc], h₁, Z, _, _, rfl, h₂, h₃⟩,
      fun ⟨W, _, _, e, h₁, Z, _, _, e', h₂, h₃⟩ =>
        ⟨Z, _, _, by rw [e, e', add_assoc], ⟨W, _, _, rfl, h₁, h₂⟩, h₃⟩⟩
  | tensor_id a b =>
    intro X Y s
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨rfl, h₁, rfl⟩, rfl, h₂, rfl⟩
      exact ⟨rfl, by simp [h₁, h₂], by simp⟩
    · rintro ⟨rfl, h, rfl⟩
      exact ⟨X.take a, X.drop a, X.take a, X.drop a, 0, 0, (List.take_append_drop ..).symm,
        (List.take_append_drop ..).symm, by simp, ⟨rfl, by simp [h], rfl⟩, rfl, by simp [h], rfl⟩
  | tensor_comp f g f' g' =>
    intro X Y s
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨Z₁, p, q, rfl, h₁, k₁⟩,
        Z₂, p', q', rfl, h₂, k₂⟩
      exact ⟨Z₁ ++ Z₂, p + p', q + q', by abel, ⟨_, _, _, _, _, _, rfl, rfl, rfl, h₁, h₂⟩,
        _, _, _, _, _, _, rfl, rfl, rfl, k₁, k₂⟩
    · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Z₁, Z₂, p, p', rfl, rfl, rfl, h₁, h₂⟩, W₁, W₂, Y₁, Y₂,
        q, q', e, rfl, rfl, k₁, k₂⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e
        ((charges_length β h₁).2.trans (charges_length β k₁).1.symm)
      exact ⟨X₁, X₂, Y₁, Y₂, p + q, p' + q', rfl, rfl, by abel, ⟨Z₁, p, q, rfl, h₁, k₁⟩,
        Z₂, p', q', rfl, h₂, k₂⟩
  | tensor_assoc f g h =>
    intro X Y s
    rw [charges_comp_strands, charges_strands_comp]
    constructor
    · rintro ⟨P, X₃, Q, Y₃, _, _, rfl, rfl, rfl, ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, h₁, h₂⟩,
        h₃⟩
      exact ⟨X₁, X₂ ++ X₃, Y₁, Y₂ ++ Y₃, _, _, by simp, by simp, add_assoc _ _ _, h₁,
        X₂, X₃, Y₂, Y₃, _, _, rfl, rfl, rfl, h₂, h₃⟩
    · rintro ⟨X₁, P, Y₁, Q, _, _, rfl, rfl, rfl, h₁, X₂, X₃, Y₂, Y₃, _, _, rfl, rfl, rfl, h₂, h₃⟩
      exact ⟨X₁ ++ X₂, X₃, Y₁ ++ Y₂, Y₃, _, _, by simp, by simp, (add_assoc _ _ _).symm,
        ⟨_, _, _, _, _, _, rfl, rfl, rfl, h₁, h₂⟩, h₃⟩
  | zero_tensor f =>
    intro X Y s
    rw [charges_comp_strands, charges_strands_comp]
    constructor
    · rintro ⟨P, X₂, Q, Y₂, _, _, rfl, rfl, rfl, ⟨rfl, hP, rfl⟩, h⟩
      simpa [List.eq_nil_of_length_eq_zero hP] using h
    · exact fun h => ⟨[], X, [], Y, 0, s, rfl, rfl, by simp, ⟨rfl, rfl, rfl⟩, h⟩
  | tensor_zero f =>
    intro X Y s
    constructor
    · rintro ⟨X₁, P, Y₁, Q, _, _, rfl, rfl, rfl, h, rfl, hP, rfl⟩
      simpa [List.eq_nil_of_length_eq_zero hP] using h
    · exact fun h => ⟨X, [], Y, [], s, 0, by simp, by simp, by simp, h, rfl, rfl, rfl⟩
  | crossing_inv a b =>
    intro X Y s
    constructor
    · rintro ⟨Z, _, _, rfl, ⟨u, v, hu, hv, rfl, rfl, rfl⟩, u', v', hu', hv', e, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj' e (hu.trans hu'.symm)
      exact ⟨rfl, by simp [hu, hv], by simp⟩
    · rintro ⟨rfl, h, rfl⟩
      exact ⟨X.drop a ++ X.take a, _, _, (add_neg_cancel _).symm,
        ⟨X.take a, X.drop a, by simp [h], by simp [h], (List.take_append_drop ..).symm, rfl, rfl⟩,
        X.take a, _, by simp [h], by simp [h], rfl, (List.take_append_drop ..).symm, rfl⟩
  | inv_crossing a b =>
    intro X Y s
    constructor
    · rintro ⟨Z, _, _, rfl, ⟨u, v, hu, hv, rfl, rfl, rfl⟩, u', v', hu', hv', e, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hu.trans hu'.symm)
      exact ⟨rfl, by simp [hu, hv, Nat.add_comm], by simp⟩
    · rintro ⟨rfl, h, rfl⟩
      exact ⟨X.drop b ++ X.take b, _, _, (neg_add_cancel _).symm,
        ⟨X.drop b, X.take b, by simp [h], by simp [h], (List.take_append_drop ..).symm, rfl, rfl⟩,
        X.drop b, _, by simp [h], by simp [h], rfl, (List.take_append_drop ..).symm, rfl⟩
  | crossing_natural f g =>
    intro X Y s
    constructor
    · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Y₁, Y₂, p, q, rfl, rfl, rfl, h₁, h₂⟩,
        u, v, hu, hv, e, rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e ((charges_length β h₁).2.trans hu.symm)
      exact ⟨X₂ ++ X₁, β X₁.sum X₂.sum, q + p,
        by rw [← charges_sum β h₁, ← charges_sum β h₂]; abel,
        ⟨X₁, X₂, (charges_length β h₁).1, (charges_length β h₂).1, rfl, rfl, rfl⟩,
        _, _, _, _, _, _, rfl, rfl, rfl, h₂, h₁⟩
    · rintro ⟨Z, _, _, rfl, ⟨u, v, hu, hv, rfl, rfl, rfl⟩, X₂, X₁, Y₂, Y₁, q, p, e, rfl, rfl,
        h₂, h₁⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hv.trans (charges_length β h₂).1.symm)
      exact ⟨Y₁ ++ Y₂, p + q, β Y₁.sum Y₂.sum,
        by rw [← charges_sum β h₁, ← charges_sum β h₂]; abel,
        ⟨u, v, Y₁, Y₂, p, q, rfl, rfl, rfl, h₁, h₂⟩,
        Y₁, Y₂, (charges_length β h₁).2, (charges_length β h₂).2, rfl, rfl, rfl⟩
  | crossing_add_right a b c =>
    intro X Y s
    rw [charges_strands_comp]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl, rfl⟩
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ v₁.length = b ∧ v₂.length = c :=
        ⟨v.take b, v.drop b, by simp, by simp [hv], by simp [hv]⟩
      refine ⟨v₁ ++ u ++ v₂, β u.sum v₁.sum, β u.sum v₂.sum, by simp [map_add],
        ⟨u ++ v₁, v₂, v₁ ++ u, v₂, _, 0, by simp, rfl, (add_zero _).symm,
          ⟨u, v₁, hu, hv₁, rfl, rfl, rfl⟩, rfl, hv₂, rfl⟩,
        (charges_strands_comp β _ _ _ _ _).2 ?_⟩
      rw [charges_comp_strands]
      exact ⟨v₁, u ++ v₂, v₁, v₂ ++ u, 0, _, by simp, by simp, (zero_add _).symm,
        ⟨rfl, hv₁, rfl⟩, u, v₂, hu, hv₂, rfl, rfl, rfl⟩
    · rintro ⟨Z, _, _, rfl, ⟨P, v₂, P', v₂', _, _, rfl, rfl, rfl, ⟨u, v₁, hu, hv₁, rfl, rfl, rfl⟩,
        rfl, hv₂, rfl⟩, h⟩
      rw [charges_strands_comp, charges_comp_strands] at h
      obtain ⟨Q, R, Q', R', _, _, e, rfl, rfl, ⟨rfl, hQ, rfl⟩, u', v', hu', hv', rfl, rfl, rfl⟩ := h
      rw [List.append_assoc] at e
      obtain ⟨rfl, e₁⟩ := List.append_inj e (by simp [hv₁, hQ])
      obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (hu.trans hu'.symm)
      exact ⟨u, v₁ ++ v₂, hu, by simp [hv₁, hv₂], by simp, by simp, by simp [map_add]⟩
  | crossing_add_left a b c =>
    intro X Y s
    rw [charges_strands_comp]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl, rfl⟩
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ : ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁.length = a ∧ u₂.length = b :=
        ⟨u.take a, u.drop a, by simp, by simp [hu], by simp [hu]⟩
      refine ⟨u₁ ++ (v ++ u₂), β u₂.sum v.sum, β u₁.sum v.sum, by simp [map_add, add_comm],
        ⟨u₁, u₂ ++ v, u₁, _, 0, _, by simp, rfl, (zero_add _).symm, ⟨rfl, hu₁, rfl⟩,
          u₂, v, hu₂, hv, rfl, rfl, rfl⟩, (charges_strands_comp β _ _ _ _ _).2 ?_⟩
      rw [charges_comp_strands]
      exact ⟨u₁ ++ v, u₂, v ++ u₁, u₂, _, 0, by simp, by simp, (add_zero _).symm,
        ⟨u₁, v, hu₁, hv, rfl, rfl, rfl⟩, rfl, hu₂, rfl⟩
    · rintro ⟨Z, _, _, rfl, ⟨u₁, P, u₁', P', _, _, rfl, rfl, rfl, ⟨rfl, hu₁, rfl⟩,
        u₂, v, hu₂, hv, rfl, rfl, rfl⟩, h⟩
      rw [charges_strands_comp, charges_comp_strands] at h
      obtain ⟨Q, R, Q', R', _, _, e, rfl, rfl, ⟨p, q, hp, hq, rfl, rfl, rfl⟩, rfl, hR, rfl⟩ := h
      rw [← List.append_assoc] at e
      obtain ⟨e₀, rfl⟩ := List.append_inj' e (hu₂.trans hR.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hu₁.trans hp.symm)
      exact ⟨u₁ ++ u₂, v, by simp [hu₁, hu₂], hv, by simp, by simp, by simp [map_add, add_comm]⟩
  | zigzag_left =>
    intro X Y s
    constructor
    · rintro ⟨Z, _, _, rfl, ⟨A, v, U, v', _, _, rfl, rfl, rfl, ⟨rfl, ⟨c, rfl⟩, rfl⟩, rfl, hv, rfl⟩,
        P, Q, P', Q', _, _, e, rfl, rfl, ⟨rfl, hP, rfl⟩, rfl, ⟨c', rfl⟩, rfl⟩
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, e⟩ := e
      exact ⟨by simp [e], rfl, by simp⟩
    · rintro ⟨rfl, h, rfl⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨[c, -c, c], 0, 0, by simp,
        ⟨[], [c], [c, -c], [c], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩, rfl, rfl, rfl⟩,
        [c], [-c, c], [c], [], 0, 0, rfl, rfl, by simp, ⟨rfl, rfl, rfl⟩, rfl, ⟨-c, by simp⟩, rfl⟩
  | zigzag_right =>
    intro X Y s
    constructor
    · rintro ⟨Z, _, _, rfl, ⟨v, A, v', U, _, _, rfl, rfl, rfl, ⟨rfl, hv, rfl⟩, rfl, ⟨c, rfl⟩, rfl⟩,
        P, Q, P', Q', _, _, e, rfl, rfl, ⟨rfl, ⟨c', rfl⟩, rfl⟩, rfl, hQ, rfl⟩
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hQ
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨by simp, rfl, by simp⟩
    · rintro ⟨rfl, h, rfl⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨[c, -c, c], 0, 0, by simp,
        ⟨[c], [], [c], [-c, c], 0, 0, rfl, rfl, by simp, ⟨rfl, rfl, rfl⟩, rfl, ⟨-c, by simp⟩, rfl⟩,
        [c, -c], [c], [], [c], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨c, rfl⟩, rfl⟩, rfl, rfl, rfl⟩
  | kink_side =>
    intro X Y s
    rw [charges_bundleKink]
    constructor
    · rintro ⟨hX, rfl, rfl⟩
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hX
      refine ⟨[-x, x, x], 0, β x x, by simp,
        ⟨[], [x], [-x, x], [x], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨-x, by simp⟩, rfl⟩,
          rfl, rfl, rfl⟩,
        [-x, x, x], β x x, 0, by simp, ⟨[-x], [x, x], [-x], [x, x], 0, β x x, rfl, rfl, by simp,
          ⟨rfl, rfl, rfl⟩, [x], [x], rfl, rfl, rfl, rfl, by simp⟩,
        [-x, x], [x], [], [x], 0, 0, rfl, rfl, by simp, ⟨rfl, ⟨-x, by simp⟩, rfl⟩, rfl, rfl, rfl⟩
    · rintro ⟨Z, _, _, rfl, ⟨A, v, U, v', _, _, rfl, rfl, rfl, ⟨rfl, ⟨c, rfl⟩, rfl⟩, rfl, hv, rfl⟩,
        W, _, _, rfl, ⟨P, Q, P', Q', _, _, e, rfl, rfl, ⟨rfl, hP, rfl⟩,
          u, w, hu, hw, rfl, rfl, rfl⟩,
        R, T', R', T'', _, _, e', rfl, rfl, ⟨rfl, ⟨c', rfl⟩, rfl⟩, rfl, hS, rfl⟩
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
      obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.1 hu
      obtain ⟨w₀, rfl⟩ := List.length_eq_one_iff.1 hw
      obtain ⟨s₀, rfl⟩ := List.length_eq_one_iff.1 hS
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e e'
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨rfl, e', rfl⟩ := e'
      exact ⟨rfl, by simp [e'], by simp [e']⟩
  | ring_crossing a b => exact charges_ring_comp β _
  | ring_turn n =>
    intro X Y s
    constructor
    · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨h₁, hq, rfl, rfl⟩,
        rfl, h₂, rfl⟩, hc⟩
      obtain ⟨rfl, rfl, u, hu, e⟩ := (charges_nestedCap β n _ _ _).1 hc
      obtain ⟨rfl, rfl⟩ := List.append_inj e (by simp [h₁, hu])
      refine ⟨Y₁ ++ Y₁.reverse.map Neg.neg, 0, 0, by simp, ⟨Y₁, _, Y₁, _, 0, 0, rfl, rfl, by simp,
        ⟨rfl, h₁, rfl⟩, by simp [h₁], ?_, rfl, rfl⟩,
        (charges_nestedCap β n _ _ _).2 ⟨rfl, rfl, Y₁, h₁, rfl⟩⟩
      rw [← List.sum_neg, List.sum_reverse, hq, neg_zero]
    · rintro ⟨Z, _, _, rfl, ⟨X₁, X₂, Y₁, Y₂, _, _, rfl, rfl, rfl, ⟨rfl, h₁, rfl⟩,
        h₂, hq, rfl, rfl⟩, hc⟩
      obtain ⟨rfl, rfl, u, hu, e⟩ := (charges_nestedCap β n _ _ _).1 hc
      obtain ⟨rfl, rfl⟩ := List.append_inj e (h₁.trans hu.symm)
      refine ⟨X₁ ++ X₁.reverse.map Neg.neg, 0, 0, by simp, ⟨X₁, _, X₁, _, 0, 0, rfl, rfl, by simp,
        ⟨h₁, ?_, rfl, rfl⟩, rfl, h₂, rfl⟩, (charges_nestedCap β n _ _ _).2 ⟨rfl, rfl, X₁, h₁, rfl⟩⟩
      rwa [← List.sum_neg, List.sum_reverse, neg_eq_zero] at hq
  | ring_push_cap a b => exact charges_ring_comp β _
  | ring_push_cup a b => exact fun X Y s => (charges_ring_comp β _ X Y s).symm
  | cancel_pair T => exact charges_ringedClosure β T
  | slide T => exact fun X Y s => (charges_slid β T X Y s).symm

end Kirby.KirbyDiagram
