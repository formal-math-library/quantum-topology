/-
Linking colourings of Kirby diagrams in a group, an invariant of 2-deformations.
-/
import Canon.Kirby.TangleCategory
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Conj

/-!
# Linking colourings in a group

Fix a group `G`.  Each piece of strand in a diagram carries a charge and a level in `G`.  A piece
that passes under strands of ordered charge `q` has its charge conjugated and its level multiplied
on the left by `q`, and the two ends of an arc have inverse charges and one level.  A dotted unknot
asks that the ordered product of the charges through its disk be one and raises them by a common
element.  These are the colours of the regular module of the double of `G`, so the relation between
the colours of the two rows of ends is unchanged by 2-deformations.
-/

namespace Kirby.KirbyDiagram

variable {G : Type*} [Group G]

/-- A charge and a level. -/
abbrev Colour (G : Type*) : Type _ :=
  G × G

/-- Pass one colour under a charge `d`. -/
def shift (d : G) (c : Colour G) : Colour G :=
  (d * c.1 * d⁻¹, d * c.2)

/-- The colour at the other end of an arc. -/
def bar (c : Colour G) : Colour G :=
  (c.1⁻¹, c.2)

/-- Pass all colours under a charge `d`. -/
def raise (d : G) (x : List (Colour G)) : List (Colour G) :=
  x.map (shift d)

/-- The colours at the other ends of nested arcs. -/
def mirror (x : List (Colour G)) : List (Colour G) :=
  (x.map bar).reverse

/-- The total charge, multiplied from left to right. -/
def charge (x : List (Colour G)) : G :=
  (x.map Prod.fst).prod

@[simp] theorem shift_one (c : Colour G) : shift 1 c = c := by simp [shift]

@[simp] theorem shift_shift (d e : G) (c : Colour G) : shift d (shift e c) = shift (d * e) c := by
  simp [shift, mul_assoc]

@[simp] theorem bar_bar (c : Colour G) : bar (bar c) = c := by simp [bar]

theorem shift_bar (d : G) (c : Colour G) : shift d (bar c) = bar (shift d c) := by
  simp [shift, bar, mul_assoc]

@[simp] theorem shift_eq_self {d : G} {c : Colour G} : shift d c = c ↔ d = 1 :=
  ⟨fun h => by simpa [shift] using congrArg Prod.snd h, fun h => by simp [h]⟩

theorem bar_injective : Function.Injective (bar : Colour G → Colour G) :=
  Function.LeftInverse.injective bar_bar

@[simp] theorem raise_nil (d : G) : raise d ([] : List (Colour G)) = [] := rfl

@[simp] theorem raise_cons (d : G) (c : Colour G) (x : List (Colour G)) :
    raise d (c :: x) = shift d c :: raise d x := rfl

@[simp] theorem raise_append (d : G) (x y : List (Colour G)) :
    raise d (x ++ y) = raise d x ++ raise d y := List.map_append

@[simp] theorem length_raise (d : G) (x : List (Colour G)) : (raise d x).length = x.length :=
  List.length_map _

@[simp] theorem raise_one (x : List (Colour G)) : raise 1 x = x := by
  induction x <;> simp_all

@[simp] theorem raise_raise (d e : G) (x : List (Colour G)) :
    raise d (raise e x) = raise (d * e) x := by
  induction x <;> simp_all

@[simp] theorem mirror_nil : mirror ([] : List (Colour G)) = [] := rfl

@[simp] theorem mirror_cons (c : Colour G) (x : List (Colour G)) :
    mirror (c :: x) = mirror x ++ [bar c] := by simp [mirror]

@[simp] theorem mirror_append (x y : List (Colour G)) :
    mirror (x ++ y) = mirror y ++ mirror x := by simp [mirror]

@[simp] theorem length_mirror (x : List (Colour G)) : (mirror x).length = x.length := by
  simp [mirror]

@[simp] theorem mirror_mirror (x : List (Colour G)) : mirror (mirror x) = x := by
  induction x <;> simp_all

theorem mirror_injective : Function.Injective (mirror : List (Colour G) → List (Colour G)) :=
  Function.LeftInverse.injective mirror_mirror

theorem raise_mirror (d : G) (x : List (Colour G)) : raise d (mirror x) = mirror (raise d x) := by
  induction x <;> simp_all [shift_bar]

@[simp] theorem charge_nil : charge ([] : List (Colour G)) = 1 := rfl

@[simp] theorem charge_cons (c : Colour G) (x : List (Colour G)) :
    charge (c :: x) = c.1 * charge x := List.prod_cons

@[simp] theorem charge_append (x y : List (Colour G)) :
    charge (x ++ y) = charge x * charge y := by
  simp [charge]

@[simp] theorem charge_raise (d : G) (x : List (Colour G)) :
    charge (raise d x) = d * charge x * d⁻¹ := by
  induction x <;> simp_all [shift, mul_assoc]

@[simp] theorem charge_mirror (x : List (Colour G)) : charge (mirror x) = (charge x)⁻¹ := by
  induction x <;> simp_all [bar]

/-- The colours on the bottom ends and on the top ends that extend over the diagram. -/
def colours : {a b : ℕ} → KirbyDiagram a b → List (Colour G) → List (Colour G) → Prop
  | _, _, KirbyDiagram.id a => fun X Y => X = Y ∧ X.length = a
  | _, _, comp f g => fun X Y => ∃ Z, colours f X Z ∧ colours g Z Y
  | _, _, tensor f g => fun X Y =>
      ∃ X₁ X₂ Y₁ Y₂, X = X₁ ++ X₂ ∧ Y = Y₁ ++ Y₂ ∧ colours f X₁ Y₁ ∧ colours g X₂ Y₂
  | _, _, crossing a b => fun X Y =>
      ∃ u v, u.length = a ∧ v.length = b ∧ X = u ++ v ∧ Y = raise (charge u) v ++ u
  | _, _, crossingInv a b => fun X Y =>
      ∃ u v, u.length = a ∧ v.length = b ∧ X = v ++ u ∧ Y = u ++ raise (charge u)⁻¹ v
  | _, _, cup => fun X Y => X = [] ∧ ∃ c, Y = [c, bar c]
  | _, _, cap => fun X Y => Y = [] ∧ ∃ c, X = [c, bar c]
  | _, _, ring n => fun X Y => X.length = n ∧ charge X = 1 ∧ ∃ d, Y = raise d X

/-- Colours are given on all the ends. -/
theorem colours_length {a b : ℕ} {f : KirbyDiagram a b} :
    ∀ {X Y : List (Colour G)}, colours f X Y → X.length = a ∧ Y.length = b := by
  induction f with
  | id a => rintro X Y ⟨rfl, h⟩; exact ⟨h, h⟩
  | comp f g hf hg => rintro X Y ⟨Z, h, h'⟩; exact ⟨(hf h).1, (hg h').2⟩
  | tensor f g hf hg =>
    rintro X Y ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h, h'⟩
    simp [(hf h).1, (hf h).2, (hg h').1, (hg h').2]
  | crossing a b => rintro X Y ⟨u, v, hu, hv, rfl, rfl⟩; simp [hu, hv, Nat.add_comm]
  | crossingInv a b => rintro X Y ⟨u, v, hu, hv, rfl, rfl⟩; simp [hu, hv, Nat.add_comm]
  | cup => rintro X Y ⟨rfl, c, rfl⟩; simp
  | cap => rintro X Y ⟨rfl, c, rfl⟩; simp
  | ring n => rintro X Y ⟨h, _, d, rfl⟩; simp [h]

/-- The total charge is the same on both rows of ends. -/
theorem colours_charge {a b : ℕ} {f : KirbyDiagram a b} :
    ∀ {X Y : List (Colour G)}, colours f X Y → charge X = charge Y := by
  induction f with
  | id a => rintro X Y ⟨rfl, _⟩; rfl
  | comp f g hf hg => rintro X Y ⟨Z, h, h'⟩; exact (hf h).trans (hg h')
  | tensor f g hf hg =>
    rintro X Y ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h, h'⟩
    simp [hf h, hg h']
  | crossing a b => rintro X Y ⟨u, v, _, _, rfl, rfl⟩; simp [mul_assoc]
  | crossingInv a b => rintro X Y ⟨u, v, _, _, rfl, rfl⟩; simp [mul_assoc]
  | cup => rintro X Y ⟨rfl, c, rfl⟩; simp [bar]
  | cap => rintro X Y ⟨rfl, c, rfl⟩; simp [bar]
  | ring n => rintro X Y ⟨_, h, d, rfl⟩; simp [h]

/-- Passing all ends under one charge keeps colourings. -/
theorem colours_raise (d : G) {a b : ℕ} {f : KirbyDiagram a b} :
    ∀ {X Y : List (Colour G)}, colours f X Y → colours f (raise d X) (raise d Y) := by
  induction f with
  | id a => rintro X Y ⟨rfl, h⟩; exact ⟨rfl, by simpa using h⟩
  | comp f g hf hg => rintro X Y ⟨Z, h, h'⟩; exact ⟨raise d Z, hf h, hg h'⟩
  | tensor f g hf hg =>
    rintro X Y ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h, h'⟩
    exact ⟨_, _, _, _, raise_append .., raise_append .., hf h, hg h'⟩
  | crossing a b =>
    rintro X Y ⟨u, v, hu, hv, rfl, rfl⟩
    exact ⟨raise d u, raise d v, by simpa using hu, by simpa using hv, by simp,
      by simp [mul_assoc]⟩
  | crossingInv a b =>
    rintro X Y ⟨u, v, hu, hv, rfl, rfl⟩
    exact ⟨raise d u, raise d v, by simpa using hu, by simpa using hv, by simp,
      by simp [mul_assoc]⟩
  | cup => rintro X Y ⟨rfl, c, rfl⟩; exact ⟨rfl, shift d c, by simp [shift_bar]⟩
  | cap => rintro X Y ⟨rfl, c, rfl⟩; exact ⟨rfl, shift d c, by simp [shift_bar]⟩
  | ring n =>
    rintro X Y ⟨h, h', e, rfl⟩
    exact ⟨by simpa using h, by simp [h'], d * e * d⁻¹, by simp [mul_assoc]⟩

theorem colours_strands_comp {a a' b : ℕ} (h : a = a') (f : KirbyDiagram a' b)
    (X Y : List (Colour G)) : colours ((strands h).comp f) X Y ↔ colours f X Y := by
  subst h
  exact ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨X, ⟨rfl, (colours_length h).1⟩, h⟩⟩

theorem colours_comp_strands {a b b' : ℕ} (f : KirbyDiagram a b) (h : b = b')
    (X Y : List (Colour G)) : colours (f.comp (strands h)) X Y ↔ colours f X Y := by
  subst h
  exact ⟨fun ⟨_, h, rfl, _⟩ => h, fun h => ⟨Y, h, rfl, (colours_length h).2⟩⟩

/-- Nested maxima join mirror colours. -/
theorem colours_nestedCap : ∀ (n : ℕ) (X Y : List (Colour G)),
    colours (nestedCap n) X Y ↔ Y = [] ∧ ∃ u, u.length = n ∧ X = u ++ mirror u
  | 0, X, Y => by
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨List.eq_nil_of_length_eq_zero h, [], rfl, List.eq_nil_of_length_eq_zero h⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl⟩
  | n + 1, X, Y => by
    rw [nestedCap, colours_strands_comp]
    constructor
    · rintro ⟨Z, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨P, Q, P', Q', rfl, rfl, ⟨rfl, hP⟩, ⟨rfl, c, rfl⟩⟩,
        ⟨rfl, hX₂⟩⟩, h⟩
      obtain ⟨rfl, u, hu, e⟩ := (colours_nestedCap n _ Y).1 h
      rw [List.append_nil] at e
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hP.trans hu.symm)
      exact ⟨rfl, P ++ [c], by simp [hP], by simp⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
      · simp at hu
      simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hu
      refine ⟨w ++ mirror w, ⟨w ++ [c, bar c], mirror w, w, mirror w, by simp, rfl,
        ⟨w, [c, bar c], w, [], rfl, by simp, ⟨rfl, hu⟩, rfl, c, rfl⟩, rfl, by simp [hu]⟩,
        (colours_nestedCap n _ _).2 ⟨rfl, w, hu, rfl⟩⟩

/-- Nested minima join mirror colours. -/
theorem colours_nestedCup : ∀ (n : ℕ) (X Y : List (Colour G)),
    colours (nestedCup n) X Y ↔ X = [] ∧ ∃ u, u.length = n ∧ Y = u ++ mirror u
  | 0, X, Y => by
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨List.eq_nil_of_length_eq_zero h, [], rfl, List.eq_nil_of_length_eq_zero h⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      obtain rfl := List.eq_nil_of_length_eq_zero hu
      exact ⟨rfl, rfl⟩
  | n + 1, X, Y => by
    rw [nestedCup, colours_comp_strands]
    constructor
    · rintro ⟨Z, h, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨P, Q, P', Q', rfl, rfl, ⟨rfl, hP⟩,
        ⟨rfl, c, rfl⟩⟩, ⟨rfl, hX₂⟩⟩⟩
      obtain ⟨rfl, u, hu, e⟩ := (colours_nestedCup n X _).1 h
      rw [List.append_nil] at e
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hP.trans hu.symm)
      exact ⟨rfl, P ++ [c], by simp [hP], by simp⟩
    · rintro ⟨rfl, u, hu, rfl⟩
      rcases u.eq_nil_or_concat with rfl | ⟨w, c, rfl⟩
      · simp at hu
      simp only [List.concat_eq_append, List.length_append, List.length_singleton,
        Nat.add_right_cancel_iff] at hu
      exact ⟨w ++ mirror w, (colours_nestedCup n _ _).2 ⟨rfl, w, hu, rfl⟩,
        w, mirror w, w ++ [c, bar c], mirror w, rfl, by simp,
        ⟨w, [], w, [c, bar c], by simp, rfl, ⟨rfl, hu⟩, rfl, c, rfl⟩, rfl, by simp [hu]⟩

/-- A charge, or its inverse at a negative sign. -/
def signed (s : Bool) (q : G) : G :=
  if s then q else q⁻¹

@[simp] theorem signed_true (q : G) : signed true q = q := rfl

@[simp] theorem signed_false (q : G) : signed false q = q⁻¹ := rfl

/-- A curl of a band passes it under its own charge, or the inverse of that. -/
theorem colours_bundleKink (s : Bool) (k : ℕ) (X Y : List (Colour G)) :
    colours (bundleKink s k) X Y ↔ X.length = k ∧ Y = raise (signed s (charge X)) X := by
  rw [bundleKink]
  constructor
  · rintro ⟨Z, h, W, h', h''⟩
    rw [colours_comp_strands] at h
    obtain ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨rfl, hX₁⟩, hcup⟩ := h
    obtain ⟨rfl, u, hu, rfl⟩ := (colours_nestedCup k _ _).1 hcup
    rw [colours_strands_comp] at h''
    obtain ⟨A₁, A₂, B₁, B₂, rfl, rfl, ⟨rfl, hA₁⟩, hcap⟩ := h''
    obtain ⟨rfl, w, hw, rfl⟩ := (colours_nestedCap k _ _).1 hcap
    obtain ⟨C₁, C₂, D₁, D₂, e₁, e₂, hcr, ⟨rfl, hC₂⟩⟩ := h'
    simp only [List.append_nil]
    refine ⟨hX₁, ?_⟩
    cases s with
    | true =>
      obtain ⟨p, q, hp, hq, rfl, rfl⟩ := hcr
      rw [← List.append_assoc] at e₁ e₂
      obtain ⟨e₀, rfl⟩ := List.append_inj' e₁ (by simp [hu, hC₂])
      obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hX₁.trans hp.symm)
      obtain ⟨e₂, e₃⟩ := List.append_inj e₂ (by simp [hA₁, hw, hp, hq])
      obtain rfl := mirror_injective e₃
      obtain ⟨rfl, rfl⟩ := List.append_inj e₂ (by simp [hA₁, hq])
      rfl
    | false =>
      obtain ⟨p, q, hp, hq, rfl, rfl⟩ := hcr
      rw [← List.append_assoc] at e₁ e₂
      obtain ⟨e₀, rfl⟩ := List.append_inj' e₁ (by simp [hu, hC₂])
      obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hX₁.trans hq.symm)
      obtain ⟨e₂, e₃⟩ := List.append_inj e₂ (by simp [hA₁, hw, hp, hq])
      obtain rfl := mirror_injective e₃
      obtain ⟨rfl, e⟩ := List.append_inj e₂ (by simp [hA₁, hp])
      have hc := congrArg charge e
      rw [charge_raise] at hc
      rw [inv_inv, mul_assoc, eq_comm, inv_mul_eq_iff_eq_mul] at hc
      rw [signed_false, show charge X₁ = charge A₁ from mul_right_cancel hc]
      exact e
  · rintro ⟨h, rfl⟩
    obtain ⟨v, hv, hcr⟩ : ∃ v, v.length = k ∧
        colours (bundleCrossing s k k) (X ++ v) (raise (signed s (charge X)) X ++ v) := by
      cases s with
      | true => exact ⟨X, h, X, X, h, h, rfl, rfl⟩
      | false =>
        exact ⟨raise (charge X)⁻¹ X, by simp [h], raise (charge X)⁻¹ X, X, by simp [h], h, rfl,
          by simp⟩
    exact ⟨X ++ v ++ mirror v, (colours_comp_strands _ _ _ _).2
        ⟨X, [], X, _, by simp, List.append_assoc _ _ _, ⟨rfl, h⟩,
          (colours_nestedCup k _ _).2 ⟨rfl, v, hv, rfl⟩⟩,
      raise (signed s (charge X)) X ++ v ++ mirror v,
      ⟨_, _, _, _, rfl, rfl, hcr, rfl, by simp [hv]⟩, (colours_strands_comp _ _ _ _).2
        ⟨_, _, _, [], List.append_assoc _ _ _, by simp, ⟨rfl, by simp [h]⟩,
          (colours_nestedCap k _ _).2 ⟨rfl, v, hv, rfl⟩⟩⟩

namespace MarkedStrand

/-- Colours around a distinguished strand of charge `q` at the bottom, passed under `d` on the
way up. -/
def colours : {l r l' r' : ℕ} → MarkedStrand l r l' r' → G → G →
    List (Colour G) → List (Colour G) → List (Colour G) → List (Colour G) → Prop
  | _, _, _, _, side f g => fun _ d x y x' y' =>
      d = 1 ∧ KirbyDiagram.colours f x x' ∧ KirbyDiagram.colours g y y'
  | _, _, _, _, comp S T => fun q d x y x' y' =>
      ∃ d₁ d₂ m n, d = d₂ * d₁ ∧ colours S q d₁ x y m n ∧
        colours T (d₁ * q * d₁⁻¹) d₂ m n x' y'
  | _, _, _, _, passRight l r isOver => fun q d x y x' y' =>
      x.length = l ∧ ∃ c, y'.length = r ∧ y = c :: y' ∧
        x' = x ++ [if isOver then shift q c else c] ∧ d = if isOver then 1 else c.1⁻¹
  | _, _, _, _, passLeft l r isOver => fun q d x y x' y' =>
      x'.length = l ∧ ∃ c, y.length = r ∧ x = x' ++ [c] ∧
        y' = (if isOver then shift q⁻¹ c else c) :: y ∧ d = if isOver then 1 else c.1
  | _, _, _, _, kink l r positive => fun q d x y x' y' =>
      x.length = l ∧ y.length = r ∧ x' = x ∧ y' = y ∧ d = signed positive q
  | _, _, _, _, ring l i j r => fun q d x y x' y' =>
      ∃ u m n w, u.length = l ∧ m.length = i ∧ n.length = j ∧ w.length = r ∧
        x = u ++ m ∧ y = n ++ w ∧ x' = u ++ raise d m ∧ y' = raise d n ++ w ∧
        charge m * q * charge n = 1

/-- Colours around a distinguished strand are given on all the ends. -/
theorem colours_length {l r l' r' : ℕ} {T : MarkedStrand l r l' r'} :
    ∀ {q d : G} {x y x' y'}, colours T q d x y x' y' →
      x.length = l ∧ y.length = r ∧ x'.length = l' ∧ y'.length = r' := by
  induction T with
  | side f g =>
    rintro q d x y x' y' ⟨-, hf, hg⟩
    exact ⟨(KirbyDiagram.colours_length hf).1, (KirbyDiagram.colours_length hg).1,
      (KirbyDiagram.colours_length hf).2, (KirbyDiagram.colours_length hg).2⟩
  | comp S T hS hT =>
    rintro q d x y x' y' ⟨d₁, d₂, m, n, -, h, h'⟩
    exact ⟨(hS h).1, (hS h).2.1, (hT h').2.2⟩
  | passRight l r o => rintro q d x y x' y' ⟨h, c, h', rfl, rfl, -⟩; simp [h, h']
  | passLeft l r o => rintro q d x y x' y' ⟨h, c, h', rfl, rfl, -⟩; simp [h, h']
  | kink l r s => rintro q d x y x' y' ⟨h, h', rfl, rfl, -⟩; exact ⟨h, h', h, h'⟩
  | ring l i j r =>
    rintro q d x y x' y' ⟨u, m, n, w, hu, hm, hn, hw, rfl, rfl, rfl, rfl, -⟩
    simp [hu, hm, hn, hw]

/-- Parallel copies of the distinguished strand act through their total charge and rise alike. -/
theorem colours_realize (k : ℕ) {l r l' r' : ℕ} (T : MarkedStrand l r l' r') :
    ∀ X Y : List (Colour G), KirbyDiagram.colours (T.realize k) X Y ↔
      ∃ x v y x' y' d, v.length = k ∧ X = x ++ v ++ y ∧
        Y = x' ++ raise d v ++ y' ∧ colours T (charge v) d x y x' y' := by
  induction T with
  | side f g =>
    intro X Y
    constructor
    · rintro ⟨P, y, P', y', rfl, rfl, ⟨x, v, x', v', rfl, rfl, hf, ⟨rfl, hv⟩⟩, hg⟩
      exact ⟨x, v, y, x', y', 1, hv, rfl, by simp, rfl, hf, hg⟩
    · rintro ⟨x, v, y, x', y', d, hv, rfl, rfl, rfl, hf, hg⟩
      exact ⟨x ++ v, y, x' ++ v, y', rfl, by simp, ⟨x, v, x', v, rfl, rfl, hf, rfl, hv⟩, hg⟩
  | comp S T hS hT =>
    intro X Y
    constructor
    · rintro ⟨Z, h, h'⟩
      obtain ⟨x, v, y, m, n, d₁, hv, rfl, rfl, hs⟩ := (hS _ _).1 h
      obtain ⟨m', v', n', x', y', d₂, hv', e, rfl, ht⟩ := (hT _ _).1 h'
      obtain ⟨e₀, rfl⟩ := List.append_inj' e
        ((colours_length hs).2.2.2.trans (colours_length ht).2.1.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj' e₀ (by simp [hv, hv'])
      rw [charge_raise] at ht
      exact ⟨x, v, y, x', y', d₂ * d₁, hv, rfl, by simp, d₁, d₂, m, n, rfl, hs, ht⟩
    · rintro ⟨x, v, y, x', y', d, hv, rfl, rfl, d₁, d₂, m, n, rfl, h, h'⟩
      exact ⟨m ++ raise d₁ v ++ n, (hS _ _).2 ⟨x, v, y, m, n, d₁, hv, rfl, rfl, h⟩,
        (hT _ _).2 ⟨m, raise d₁ v, n, x', y', d₂, by simp [hv], rfl, by simp,
          by rwa [charge_raise]⟩⟩
  | passRight l r o =>
    intro X Y
    rw [realize, colours_comp_strands, colours_strands_comp]
    constructor
    · rintro ⟨P, y', P', y'', rfl, rfl, ⟨x, Q, x'', Q', rfl, rfl, ⟨rfl, hx⟩, h⟩, ⟨rfl, hy⟩⟩
      cases o with
      | true =>
        obtain ⟨v, w, hv, hw, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x, v, c :: y', _, y', 1, hv, by simp, by simp, hx, c, hy, rfl, rfl, rfl⟩
      | false =>
        obtain ⟨w, v, hw, hv, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x, v, c :: y', _, y', c.1⁻¹, hv, by simp, by simp, hx, c, hy, rfl, rfl, rfl⟩
    · rintro ⟨x, v, y, x', y', d, hv, rfl, rfl, hx, c, hy, rfl, rfl, rfl⟩
      cases o with
      | true =>
        exact ⟨x ++ (v ++ [c]), y', x ++ ([shift (charge v) c] ++ v), y', by simp, by simp,
          ⟨x, _, x, _, rfl, rfl, ⟨rfl, hx⟩, v, [c], hv, rfl, rfl, rfl⟩, rfl, hy⟩
      | false =>
        exact ⟨x ++ (v ++ [c]), y', x ++ ([c] ++ raise c.1⁻¹ v), y', by simp, by simp,
          ⟨x, _, x, _, rfl, rfl, ⟨rfl, hx⟩, [c], v, rfl, hv, rfl, by simp⟩, rfl, hy⟩
  | passLeft l r o =>
    intro X Y
    rw [realize, colours_comp_strands, colours_strands_comp]
    constructor
    · rintro ⟨P, y, P', y'', rfl, rfl, ⟨x', Q, x'', Q', rfl, rfl, ⟨rfl, hx⟩, h⟩, ⟨rfl, hy⟩⟩
      cases o with
      | true =>
        obtain ⟨v, w, hv, hw, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x' ++ [c], v, y, x', _, 1, hv, by simp, by simp, hx, c, hy, rfl, rfl, rfl⟩
      | false =>
        obtain ⟨w, v, hw, hv, rfl, rfl⟩ := h
        obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 hw
        exact ⟨x' ++ [c], v, y, x', _, c.1, hv, by simp, by simp, hx, c, hy, rfl, rfl, rfl⟩
    · rintro ⟨x, v, y, x', y', d, hv, rfl, rfl, hx, c, hy, rfl, rfl, rfl⟩
      cases o with
      | true =>
        exact ⟨x' ++ ([c] ++ v), y, x' ++ (v ++ [shift (charge v)⁻¹ c]), y, by simp, by simp,
          ⟨x', _, x', _, rfl, rfl, ⟨rfl, hx⟩, v, [c], hv, rfl, rfl, rfl⟩, rfl, hy⟩
      | false =>
        exact ⟨x' ++ ([c] ++ v), y, x' ++ (raise c.1 v ++ [c]), y, by simp, by simp,
          ⟨x', _, x', _, rfl, rfl, ⟨rfl, hx⟩, [c], v, rfl, hv, rfl, by simp⟩, rfl, hy⟩
  | kink l r s =>
    intro X Y
    constructor
    · rintro ⟨P, y, P', y', rfl, rfl, ⟨x, v, x', v', rfl, rfl, ⟨rfl, hx⟩, h⟩, ⟨rfl, hy⟩⟩
      obtain ⟨hv, rfl⟩ := (colours_bundleKink s k v v').1 h
      exact ⟨x, v, y, x, y, signed s (charge v), hv, rfl, rfl, hx, hy, rfl, rfl, rfl⟩
    · rintro ⟨x, v, y, x', y', d, hv, rfl, rfl, hx, hy, rfl, rfl, rfl⟩
      exact ⟨x' ++ v, y', x' ++ raise (signed s (charge v)) v, y', rfl, rfl,
        ⟨x', v, x', _, rfl, rfl, ⟨rfl, hx⟩, (colours_bundleKink s k v _).2 ⟨hv, rfl⟩⟩, rfl, hy⟩
  | ring l i j r =>
    intro X Y
    rw [realize, colours_comp_strands, colours_strands_comp]
    constructor
    · rintro ⟨P, w, P', w', rfl, rfl, ⟨u, Q, u', Q', rfl, rfl, ⟨rfl, hu⟩, hQ, h, d, rfl⟩,
        ⟨rfl, hw⟩⟩
      obtain ⟨m, v, n, rfl, hm, hv, hn⟩ : ∃ m v n, Q = m ++ v ++ n ∧ m.length = i ∧
          v.length = k ∧ n.length = j :=
        ⟨Q.take i, (Q.drop i).take k, (Q.drop i).drop k, by simp, by simp; omega,
          by simp; omega, by simp; omega⟩
      refine ⟨u ++ m, v, n ++ w, u ++ raise d m, raise d n ++ w, d, hv, by simp, by simp,
        u, m, n, w, hu, hm, hn, hw, rfl, rfl, rfl, rfl, ?_⟩
      simpa [mul_assoc] using h
    · rintro ⟨x, v, y, x', y', d, hv, rfl, rfl, u, m, n, w, hu, hm, hn, hw, rfl, rfl, rfl, rfl, h⟩
      exact ⟨u ++ (m ++ v ++ n), w, u ++ raise d (m ++ v ++ n), w, by simp, by simp,
        ⟨u, _, u, _, rfl, rfl, ⟨rfl, hu⟩, by simp [hm, hv, hn]; omega,
          by simpa [mul_assoc] using h, d, rfl⟩, rfl, hw⟩

end MarkedStrand

/-- A closure of a distinguished strand, in colours: the strand keeps some charge and passes
under nothing on the whole. -/
theorem colours_closure {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (X Y : List (Colour G)) :
    colours T.closure X Y ↔ ∃ q, MarkedStrand.colours T q 1 X [] Y [] := by
  constructor
  · rintro ⟨Z, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨rfl, hX⟩, rfl, c, rfl⟩,
      W, ⟨A, R, A', R', eA, rfl, hT, rfl, hR⟩,
      ⟨B, B₂, B', B₂', eB, rfl, ⟨rfl, hB⟩, rfl, c', rfl⟩⟩
    obtain ⟨e, rfl⟩ := List.append_inj' (s₁ := X₁ ++ [c]) (t₁ := [bar c])
      ((List.append_assoc _ _ _).trans eA) (by simp [hR])
    obtain ⟨x, v, y, x', y', d, hv, rfl, rfl, h⟩ := (T.colours_realize 1 _ _).1 hT
    obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.colours_length h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.colours_length h).2.2.2
    simp only [List.append_nil] at e ⊢
    obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
    obtain rfl : c = v₀ := by simpa using e'
    have e₂ : (x' ++ raise d [c]) ++ [bar c] = (B ++ [c']) ++ [bar c'] := by simpa using eB
    obtain ⟨e₃, e₄⟩ := List.append_inj' e₂ rfl
    obtain ⟨rfl, e₅⟩ := List.append_inj' e₃ rfl
    obtain rfl : c = c' := bar_injective (by simpa using e₄)
    obtain rfl : d = 1 := by simpa using e₅
    exact ⟨c.1, by simpa using h⟩
  · rintro ⟨q, h⟩
    refine ⟨X ++ [(q, 1), bar (q, 1)], ⟨X, [], X, _, by simp, rfl, ⟨rfl, ?_⟩, rfl, _, rfl⟩,
      Y ++ [(q, 1), bar (q, 1)],
      ⟨X ++ [(q, 1)], [bar (q, 1)], Y ++ [(q, 1)], [bar (q, 1)], by simp, by simp,
        (T.colours_realize 1 _ _).2 ⟨X, [(q, 1)], [], Y, [], 1, rfl, by simp, by simp,
          by simpa using h⟩, rfl, rfl⟩, ⟨Y, _, Y, [], rfl, by simp, ⟨rfl, ?_⟩, rfl, _, rfl⟩⟩
    · exact (MarkedStrand.colours_length h).1
    · exact (MarkedStrand.colours_length h).2.2.1

/-- A cancelling pair does not matter. -/
theorem colours_ringedClosure {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (X Y : List (Colour G)) :
    colours T.ringedClosure X Y ↔ colours (T.realize 0) X Y := by
  rw [T.colours_realize 0]
  constructor
  · rintro ⟨Z, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨rfl, hX⟩, rfl, c, rfl⟩,
      W, ⟨A, R, A', R', eA, rfl, hT, hR, hq, e, rfl⟩,
      ⟨B, B₂, B', B₂', eB, rfl, ⟨rfl, hB⟩, rfl, c', rfl⟩⟩
    obtain ⟨e₀, rfl⟩ := List.append_inj' (s₁ := X₁ ++ [c]) (t₁ := [bar c])
      ((List.append_assoc _ _ _).trans eA) (by simp [hR])
    obtain ⟨x, v, y, x', y', d, hv, rfl, rfl, h⟩ := (T.colours_realize 1 _ _).1 hT
    obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.colours_length h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.colours_length h).2.2.2
    simp only [List.append_nil] at e₀ ⊢
    obtain ⟨rfl, e'⟩ := List.append_inj' e₀ rfl
    obtain rfl : c = v₀ := by simpa using e'
    have e₂ : (x' ++ raise d [c]) ++ raise e [bar c] = (B ++ [c']) ++ [bar c'] := by
      simpa using eB
    obtain ⟨e₃, -⟩ := List.append_inj' e₂ rfl
    obtain ⟨rfl, -⟩ := List.append_inj' e₃ rfl
    have hc : c.1 = 1 := by simpa [bar] using hq
    exact ⟨X₁, [], [], x', [], d, rfl, by simp, by simp, by simpa [hc] using h⟩
  · rintro ⟨x, v, y, x', y', d, hv, rfl, rfl, h⟩
    obtain rfl := List.eq_nil_of_length_eq_zero hv
    obtain ⟨hx, hy, hx', hy'⟩ := MarkedStrand.colours_length h
    obtain rfl := List.eq_nil_of_length_eq_zero hy
    obtain rfl := List.eq_nil_of_length_eq_zero hy'
    simp only [List.append_nil, raise_nil]
    exact ⟨x ++ [(1, 1), bar (1, 1)], ⟨x, [], x, _, by simp, rfl, ⟨rfl, hx⟩, rfl, _, rfl⟩,
      x' ++ [shift d (1, 1), bar (shift d (1, 1))],
      ⟨x ++ [(1, 1)], [bar (1, 1)], x' ++ [shift d (1, 1)], [bar (shift d (1, 1))], by simp,
        by simp, (T.colours_realize 1 _ _).2 ⟨x, [(1, 1)], [], x', [], d, rfl, by simp, by simp,
          by simpa using h⟩, rfl, by simp [bar], d, by simp [shift_bar]⟩,
      ⟨x', _, x', [], rfl, by simp, ⟨rfl, hx'⟩, rfl, _, rfl⟩⟩

/-- A slide over a closed component does not matter. -/
theorem colours_slid {l l' : ℕ} (T : MarkedStrand l 0 l' 0) (X Y : List (Colour G)) :
    colours T.slid X Y ↔ colours (T.closure.tensor (KirbyDiagram.id 1)) X Y := by
  constructor
  · rintro ⟨Z, ⟨P, S, P', S', rfl, rfl, ⟨X₀, E, Y₀, U, rfl, rfl, ⟨rfl, hX⟩, hcup⟩, rfl, hS⟩,
      W, h₁, h₂⟩
    obtain ⟨rfl, u, hu, rfl⟩ := (colours_nestedCup 2 _ _).1 hcup
    obtain ⟨a₁, a₂, rfl⟩ := List.length_eq_two.1 hu
    obtain ⟨s₀, rfl⟩ := List.length_eq_one_iff.1 hS
    rw [colours_strands_comp] at h₁ h₂
    obtain ⟨A, R, A', R', eA, rfl, hT, ⟨M, N, M', N', rfl, rfl, ⟨rfl, hM⟩,
      Z', ⟨rfl, c, rfl⟩, -, c', rfl⟩⟩ := h₁
    obtain ⟨m, rfl⟩ := List.length_eq_one_iff.1 hM
    obtain ⟨B, B₂, B', B₂', eB, rfl, ⟨C, D, C', D', rfl, rfl, ⟨rfl, hC⟩, hcap⟩, rfl, hB₂⟩ := h₂
    obtain ⟨rfl, w, hw, rfl⟩ := (colours_nestedCap 2 _ _).1 hcap
    obtain ⟨b₁, b₂, rfl⟩ := List.length_eq_two.1 hw
    obtain ⟨t₀, rfl⟩ := List.length_eq_one_iff.1 hB₂
    obtain ⟨x, v, y, x', y', d, hv, rfl, rfl, h⟩ := (T.colours_realize 2 _ _).1 hT
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.colours_length h).2.1
    obtain rfl := List.eq_nil_of_length_eq_zero (MarkedStrand.colours_length h).2.2.2
    obtain ⟨v₁, v₂, rfl⟩ := List.length_eq_two.1 hv
    have e₁ : (X₀ ++ [a₁, a₂]) ++ [bar a₂, bar a₁, s₀] = (x ++ [v₁, v₂]) ++ [m, c, bar c] := by
      simpa using eA
    obtain ⟨e₁, e₁'⟩ := List.append_inj' e₁ rfl
    obtain ⟨rfl, e₁''⟩ := List.append_inj' e₁ rfl
    have e₂ : (x' ++ raise d [v₁, v₂]) ++ [m, c', bar c'] =
        (C ++ [b₁, b₂]) ++ [bar b₂, bar b₁, t₀] := by
      simpa using eB
    obtain ⟨e₂, e₂'⟩ := List.append_inj' e₂ rfl
    obtain ⟨rfl, e₂''⟩ := List.append_inj' e₂ rfl
    simp only [List.cons.injEq, and_true] at e₁' e₁'' e₂'
    simp only [raise_cons, raise_nil, List.cons.injEq, and_true] at e₂''
    obtain ⟨rfl, rfl, rfl⟩ := e₁'
    obtain ⟨rfl, rfl⟩ := e₁''
    obtain ⟨e₃, rfl, rfl⟩ := e₂'
    obtain rfl := bar_injective e₃
    obtain rfl : d = 1 := shift_eq_self.1 e₂''.2
    obtain rfl : a₁ = b₁ := by simpa using e₂''.1
    exact ⟨X₀, [bar (bar a₁)], x', [bar (bar a₁)], by simp, by simp,
      (colours_closure T _ _).2 ⟨_, h⟩, rfl, rfl⟩
  · rintro ⟨X₀, S, Y₀, S', rfl, rfl, h, rfl, hS⟩
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.1 hS
    obtain ⟨q, h⟩ := (colours_closure T _ _).1 h
    obtain ⟨hx, -, hx', -⟩ := MarkedStrand.colours_length h
    let v : List (Colour G) := [t, (t.1⁻¹ * q, 1)]
    exact ⟨X₀ ++ (v ++ mirror v) ++ [t],
      ⟨X₀, [t], X₀ ++ (v ++ mirror v), [t], rfl, rfl, ⟨X₀, [], X₀, _, by simp, rfl, ⟨rfl, hx⟩,
        (colours_nestedCup 2 _ _).2 ⟨rfl, v, rfl, rfl⟩⟩, rfl, rfl⟩,
      Y₀ ++ v ++ ([bar (t.1⁻¹ * q, 1)] ++ [bar t, bar (bar t)]),
      (colours_strands_comp _ _ _ _).2 ⟨X₀ ++ v,
        [bar (t.1⁻¹ * q, 1)] ++ [bar t, bar (bar t)], Y₀ ++ v, _, by simp [v],
        rfl, (T.colours_realize 2 _ _).2 ⟨X₀, v, [], Y₀, [], 1, rfl, by simp, by simp,
          by simpa [v] using h⟩, ⟨[bar (t.1⁻¹ * q, 1)], [bar t, bar (bar t)],
            [bar (t.1⁻¹ * q, 1)], [bar t, bar (bar t)], rfl, rfl,
            ⟨rfl, rfl⟩, [], ⟨rfl, bar t, rfl⟩, rfl, bar t, rfl⟩⟩,
      (colours_strands_comp _ _ _ _).2 ⟨Y₀ ++ (v ++ mirror v), [t], Y₀, [t], by simp [v], rfl,
        ⟨Y₀, _, Y₀, [], rfl, by simp, ⟨rfl, hx'⟩, (colours_nestedCap 2 _ _).2 ⟨rfl, v, rfl, rfl⟩⟩,
        rfl, rfl⟩⟩

/-- Every diagram passes a dotted unknot around all its ends. -/
theorem colours_ring_comp {m n : ℕ} (f : KirbyDiagram m n) (X Y : List (Colour G)) :
    colours ((ring m).comp f) X Y ↔ colours (f.comp (ring n)) X Y := by
  constructor
  · rintro ⟨Z, ⟨hX, hq, d, rfl⟩, h⟩
    have h' := colours_raise d⁻¹ h
    rw [raise_raise, inv_mul_cancel, raise_one] at h'
    exact ⟨raise d⁻¹ Y, h', (colours_length h').2, by rw [← colours_charge h', hq], d,
      by simp⟩
  · rintro ⟨Z, h, hZ, hq, d, rfl⟩
    exact ⟨raise d X, ⟨(colours_length h).1, by rw [colours_charge h, hq], d, rfl⟩,
      colours_raise d h⟩

/-- Colourings are unchanged by 2-deformations. -/
theorem TwoDeformation.colours_iff {a b : ℕ} {f g : KirbyDiagram a b} (h : TwoDeformation f g) :
    ∀ X Y : List (Colour G), colours f X Y ↔ colours g X Y := by
  induction h with
  | refl f => exact fun _ _ => Iff.rfl
  | symm _ ih => exact fun X Y => (ih X Y).symm
  | trans _ _ ih ih' => exact fun X Y => (ih X Y).trans (ih' X Y)
  | comp_congr _ _ ih ih' =>
    exact fun X Y => exists_congr fun Z => and_congr (ih X Z) (ih' Z Y)
  | tensor_congr _ _ ih ih' =>
    exact fun X Y => exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
      exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl (and_congr (ih _ _) (ih' _ _)))
  | id_comp f =>
    exact fun X Y =>
      ⟨fun ⟨_, ⟨rfl, _⟩, h⟩ => h, fun h => ⟨X, ⟨rfl, (colours_length h).1⟩, h⟩⟩
  | comp_id f =>
    exact fun X Y =>
      ⟨fun ⟨_, h, rfl, _⟩ => h, fun h => ⟨Y, h, rfl, (colours_length h).2⟩⟩
  | assoc f g h =>
    exact fun X Y => ⟨fun ⟨Z, ⟨W, h₁, h₂⟩, h₃⟩ => ⟨W, h₁, Z, h₂, h₃⟩,
      fun ⟨W, h₁, Z, h₂, h₃⟩ => ⟨Z, ⟨W, h₁, h₂⟩, h₃⟩⟩
  | tensor_id a b =>
    intro X Y
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨rfl, h₁⟩, rfl, h₂⟩
      exact ⟨rfl, by simp [h₁, h₂]⟩
    · rintro ⟨rfl, h⟩
      exact ⟨X.take a, X.drop a, X.take a, X.drop a, (List.take_append_drop ..).symm,
        (List.take_append_drop ..).symm, ⟨rfl, by simp [h]⟩, rfl, by simp [h]⟩
  | tensor_comp f g f' g' =>
    intro X Y
    constructor
    · rintro ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨Z₁, h₁, k₁⟩, Z₂, h₂, k₂⟩
      exact ⟨Z₁ ++ Z₂, ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩, _, _, _, _, rfl, rfl, k₁, k₂⟩
    · rintro ⟨Z, ⟨X₁, X₂, Z₁, Z₂, rfl, rfl, h₁, h₂⟩, W₁, W₂, Y₁, Y₂, e, rfl, k₁, k₂⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e
        ((colours_length h₁).2.trans (colours_length k₁).1.symm)
      exact ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨Z₁, h₁, k₁⟩, Z₂, h₂, k₂⟩
  | tensor_assoc f g h =>
    intro X Y
    rw [colours_comp_strands, colours_strands_comp]
    constructor
    · rintro ⟨P, X₃, Q, Y₃, rfl, rfl, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h₁, h₂⟩, h₃⟩
      exact ⟨X₁, X₂ ++ X₃, Y₁, Y₂ ++ Y₃, by simp, by simp, h₁, X₂, X₃, Y₂, Y₃, rfl, rfl, h₂, h₃⟩
    · rintro ⟨X₁, P, Y₁, Q, rfl, rfl, h₁, X₂, X₃, Y₂, Y₃, rfl, rfl, h₂, h₃⟩
      exact ⟨X₁ ++ X₂, X₃, Y₁ ++ Y₂, Y₃, by simp, by simp, ⟨_, _, _, _, rfl, rfl, h₁, h₂⟩, h₃⟩
  | zero_tensor f =>
    intro X Y
    rw [colours_comp_strands, colours_strands_comp]
    constructor
    · rintro ⟨P, X₂, Q, Y₂, rfl, rfl, ⟨rfl, hP⟩, h⟩
      simpa [List.eq_nil_of_length_eq_zero hP] using h
    · exact fun h => ⟨[], X, [], Y, rfl, rfl, ⟨rfl, rfl⟩, h⟩
  | tensor_zero f =>
    intro X Y
    constructor
    · rintro ⟨X₁, P, Y₁, Q, rfl, rfl, h, rfl, hP⟩
      simpa [List.eq_nil_of_length_eq_zero hP] using h
    · exact fun h => ⟨X, [], Y, [], by simp, by simp, h, rfl, rfl⟩
  | crossing_inv a b =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨u, v, hu, hv, rfl, rfl⟩, u', v', hu', hv', e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj' e (hu.trans hu'.symm)
      exact ⟨by simp, by simp [hu, hv]⟩
    · rintro ⟨rfl, h⟩
      refine ⟨raise (charge (X.take a)) (X.drop a) ++ X.take a,
        ⟨X.take a, X.drop a, by simp [h], by simp [h], (List.take_append_drop ..).symm, rfl⟩,
        X.take a, _, by simp [h], by simp [h], rfl, ?_⟩
      simp
  | inv_crossing a b =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨u, v, hu, hv, rfl, rfl⟩, u', v', hu', hv', e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e (hu.trans hu'.symm)
      exact ⟨by simp, by simp [hu, hv, Nat.add_comm]⟩
    · rintro ⟨rfl, h⟩
      refine ⟨X.drop b ++ raise (charge (X.drop b))⁻¹ (X.take b),
        ⟨X.drop b, X.take b, by simp [h], by simp [h], (List.take_append_drop ..).symm, rfl⟩,
        X.drop b, _, by simp [h], by simp [h], rfl, ?_⟩
      simp
  | crossing_natural f g =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, h₁, h₂⟩, u, v, hu, hv, e, rfl⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e ((colours_length h₁).2.trans hu.symm)
      exact ⟨raise (charge X₁) X₂ ++ X₁,
        ⟨X₁, X₂, (colours_length h₁).1, (colours_length h₂).1, rfl, rfl⟩,
        _, _, _, _, rfl, rfl, by rw [← colours_charge h₁]; exact colours_raise _ h₂, h₁⟩
    · rintro ⟨Z, ⟨u, v, hu, hv, rfl, rfl⟩, X₁, X₂, Y₁, Y₂, e, rfl, h₁, h₂⟩
      obtain ⟨rfl, rfl⟩ := List.append_inj e
        ((length_raise _ _).trans (hv.trans (colours_length h₁).1.symm))
      refine ⟨Y₂ ++ raise (charge u)⁻¹ Y₁, ⟨u, v, Y₂, _, rfl, rfl, h₂, ?_⟩,
        Y₂, raise (charge u)⁻¹ Y₁, (colours_length h₂).2, by simp [(colours_length h₁).2], rfl, ?_⟩
      · simpa using colours_raise (charge u)⁻¹ h₁
      · simp [← colours_charge h₂]
  | crossing_add_right a b c =>
    intro X Y
    rw [colours_strands_comp]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl⟩
      obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ v₁.length = b ∧ v₂.length = c :=
        ⟨v.take b, v.drop b, by simp, by simp [hv], by simp [hv]⟩
      refine ⟨raise (charge u) v₁ ++ u ++ v₂,
        ⟨u ++ v₁, v₂, raise (charge u) v₁ ++ u, v₂, by simp, rfl,
          ⟨u, v₁, hu, hv₁, rfl, rfl⟩, rfl, hv₂⟩, (colours_strands_comp _ _ _ _).2 ?_⟩
      rw [colours_comp_strands]
      exact ⟨raise (charge u) v₁, u ++ v₂, raise (charge u) v₁, raise (charge u) v₂ ++ u, by simp,
        by simp, ⟨rfl, by simp [hv₁]⟩, u, v₂, hu, hv₂, rfl, rfl⟩
    · rintro ⟨Z, ⟨P, v₂, P', v₂', rfl, rfl, ⟨u, v₁, hu, hv₁, rfl, rfl⟩, rfl, hv₂⟩, h⟩
      rw [colours_strands_comp, colours_comp_strands] at h
      obtain ⟨Q, R, Q', R', e, rfl, ⟨rfl, hQ⟩, u', v', hu', hv', rfl, rfl⟩ := h
      rw [List.append_assoc] at e
      obtain ⟨rfl, e₁⟩ := List.append_inj e (by simp [hv₁, hQ])
      obtain ⟨rfl, rfl⟩ := List.append_inj e₁ (hu.trans hu'.symm)
      exact ⟨u, v₁ ++ v₂, hu, by simp [hv₁, hv₂], by simp, by simp⟩
  | crossing_add_left a b c =>
    intro X Y
    rw [colours_strands_comp]
    constructor
    · rintro ⟨u, v, hu, hv, rfl, rfl⟩
      obtain ⟨u₁, u₂, rfl, hu₁, hu₂⟩ : ∃ u₁ u₂, u = u₁ ++ u₂ ∧ u₁.length = a ∧ u₂.length = b :=
        ⟨u.take a, u.drop a, by simp, by simp [hu], by simp [hu]⟩
      refine ⟨u₁ ++ (raise (charge u₂) v ++ u₂),
        ⟨u₁, u₂ ++ v, u₁, _, by simp, rfl, ⟨rfl, hu₁⟩, u₂, v, hu₂, hv, rfl, rfl⟩,
        (colours_strands_comp _ _ _ _).2 ?_⟩
      rw [colours_comp_strands]
      exact ⟨u₁ ++ raise (charge u₂) v, u₂, raise (charge (u₁ ++ u₂)) v ++ u₁, u₂, by simp,
        by simp, ⟨u₁, raise (charge u₂) v, hu₁, by simp [hv], rfl, by simp⟩, rfl, hu₂⟩
    · rintro ⟨Z, ⟨u₁, P, u₁', P', rfl, rfl, ⟨rfl, hu₁⟩, u₂, v, hu₂, hv, rfl, rfl⟩, h⟩
      rw [colours_strands_comp, colours_comp_strands] at h
      obtain ⟨Q, R, Q', R', e, rfl, ⟨p, q, hp, hq, rfl, rfl⟩, rfl, hR⟩ := h
      rw [← List.append_assoc] at e
      obtain ⟨e₀, rfl⟩ := List.append_inj' e (hu₂.trans hR.symm)
      obtain ⟨rfl, rfl⟩ := List.append_inj e₀ (hu₁.trans hp.symm)
      exact ⟨u₁ ++ u₂, v, by simp [hu₁, hu₂], hv, by simp, by simp⟩
  | zigzag_left =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨A, v, U, v', rfl, rfl, ⟨rfl, c, rfl⟩, rfl, hv⟩,
        P, Q, P', Q', e, rfl, ⟨rfl, hP⟩, rfl, c', rfl⟩
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨by simp, rfl⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨[c, bar c, c], ⟨[], [c], [c, bar c], [c], rfl, rfl, ⟨rfl, c, rfl⟩, rfl, rfl⟩,
        [c], [bar c, c], [c], [], rfl, rfl, ⟨rfl, rfl⟩, rfl, bar c, by simp⟩
  | zigzag_right =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨v, A, v', U, rfl, rfl, ⟨rfl, hv⟩, rfl, c, rfl⟩,
        P, Q, P', Q', e, rfl, ⟨rfl, c', rfl⟩, rfl, hQ⟩
      obtain ⟨v₀, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨q, rfl⟩ := List.length_eq_one_iff.1 hQ
      simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      exact ⟨by simp, rfl⟩
    · rintro ⟨rfl, h⟩
      obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 h
      exact ⟨[c, bar c, c], ⟨[c], [], [c], [bar c, c], rfl, rfl, ⟨rfl, rfl⟩, rfl, bar c, by simp⟩,
        [c, bar c], [c], [], [c], rfl, rfl, ⟨rfl, c, rfl⟩, rfl, rfl⟩
  | kink_side =>
    intro X Y
    rw [colours_bundleKink]
    constructor
    · rintro ⟨hX, rfl⟩
      obtain ⟨⟨g, x⟩, rfl⟩ := List.length_eq_one_iff.1 hX
      let c : Colour G := (g⁻¹, x)
      let o : Colour G := (g, g * x)
      exact ⟨[shift g c, bar (shift g c), (g, x)],
        ⟨[], [(g, x)], [shift g c, bar (shift g c)], [(g, x)], rfl, rfl, ⟨rfl, _, rfl⟩, rfl, rfl⟩,
        [shift g c, bar (shift g c), bar (shift g c)],
        ⟨[shift g c], [bar (shift g c), (g, x)], [shift g c], [bar (shift g c), bar (shift g c)],
          rfl, rfl, ⟨rfl, rfl⟩, [bar (shift g c)], [(g, x)], rfl, rfl, rfl,
          by simp [c, shift, bar]⟩,
        [shift g c, bar (shift g c)], [bar (shift g c)], [], [o], rfl,
        by simp [o, shift], ⟨rfl, _, rfl⟩, by simp [o, c, shift, bar], rfl⟩
    · rintro ⟨Z, ⟨A, v, U, v', rfl, rfl, ⟨rfl, c, rfl⟩, rfl, hv⟩,
        W, ⟨P, Q, P', Q', e, rfl, ⟨rfl, hP⟩, u, w, hu, hw, rfl, rfl⟩,
        R, S, R', S', e', rfl, ⟨rfl, c', rfl⟩, rfl, hS⟩
      obtain ⟨⟨g, x⟩, rfl⟩ := List.length_eq_one_iff.1 hv
      obtain ⟨p, rfl⟩ := List.length_eq_one_iff.1 hP
      obtain ⟨u₀, rfl⟩ := List.length_eq_one_iff.1 hu
      obtain ⟨w₀, rfl⟩ := List.length_eq_one_iff.1 hw
      obtain ⟨s₀, rfl⟩ := List.length_eq_one_iff.1 hS
      simp only [List.cons_append, List.nil_append, raise_cons, raise_nil, charge_cons, charge_nil,
        mul_one, List.cons.injEq, and_true] at e e'
      obtain ⟨rfl, rfl, rfl⟩ := e
      obtain ⟨rfl, e', rfl⟩ := e'
      obtain ⟨h, k⟩ := c
      simp only [shift, bar, Prod.mk.injEq] at e'
      obtain ⟨h₁, rfl⟩ := e'
      obtain rfl : g = h⁻¹ := by
        calc g = h * (h⁻¹ * g * h⁻¹⁻¹) * h⁻¹ := by simp [mul_assoc]
          _ = h⁻¹ := by rw [h₁]; simp
      simp [shift, bar]
  | ring_crossing a b => exact colours_ring_comp _
  | ring_turn n =>
    intro X Y
    constructor
    · rintro ⟨Z, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨h₁, hq, d, rfl⟩, rfl, h₂⟩, hc⟩
      obtain ⟨rfl, u, hu, e⟩ := (colours_nestedCap n _ _).1 hc
      obtain ⟨rfl, rfl⟩ := List.append_inj e (by simp [h₁, hu])
      exact ⟨X₁ ++ mirror X₁, ⟨X₁, _, X₁, mirror X₁, rfl, rfl, ⟨rfl, h₁⟩, by simp [h₁],
        by simp [hq], d⁻¹, by simp [raise_mirror]⟩,
        (colours_nestedCap n _ _).2 ⟨rfl, X₁, h₁, rfl⟩⟩
    · rintro ⟨Z, ⟨X₁, X₂, Y₁, Y₂, rfl, rfl, ⟨rfl, h₁⟩, h₂, hq, d, rfl⟩, hc⟩
      obtain ⟨rfl, u, hu, e⟩ := (colours_nestedCap n _ _).1 hc
      obtain ⟨rfl, e⟩ := List.append_inj e (h₁.trans hu.symm)
      refine ⟨raise d⁻¹ X₁ ++ X₂, ⟨X₁, X₂, raise d⁻¹ X₁, X₂, rfl, rfl, ⟨h₁, ?_, d⁻¹, rfl⟩, rfl, h₂⟩,
        (colours_nestedCap n _ _).2 ⟨rfl, raise d⁻¹ X₁, by simp [h₁], ?_⟩⟩
      · simpa [hq] using (congrArg charge e).symm
      · rw [← raise_mirror, ← e]
        simp
  | ring_push_cap a b => exact colours_ring_comp _
  | ring_push_cup a b => exact fun X Y => (colours_ring_comp _ X Y).symm
  | cancel_pair T => exact colours_ringedClosure T
  | slide T => exact fun X Y => (colours_slid T X Y).symm

end Kirby.KirbyDiagram
