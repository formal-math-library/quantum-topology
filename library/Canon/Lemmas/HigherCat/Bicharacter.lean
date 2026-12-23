import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# The twisted group of a bicharacter

A function `g` of pairs of vertices with values in a group is a pair function when
`g p q * g q r = g p r`; it is determined by its values on the pairs that start at one vertex,
and a pair function on `m + n` steps is the same as one on the first `m` and one on the last `n`
steps. For a bicharacter `c` of an abelian group `A` with values in an abelian group `B`, the
group `HigherCat.Bicharacter.Twisted c ι` consists of an additive pair function `x` with values
in `A` and a 2-cocycle `φ` with values in `B`, multiplied by the cup product of the `x` through
`c`. It is natural in the set of vertices, and the functions `k` of pairs map to its centre by
the coboundary.

These are the algebra of a delooping of the braided categorical group of `c`.

## Main definitions and results

* `HigherCat.IsPairFun`, `HigherCat.IsPairFun.exists_glue`, `HigherCat.IsPairFun.ext_of_glue`.
* `HigherCat.Bicharacter.Twisted`: the group.
* `HigherCat.Bicharacter.Twisted.exists_glue`: two elements that agree at the common vertex are
  glued.
* `HigherCat.Bicharacter.Twisted.eq_coboundary_of_comap_eq_one`: an element trivial on both
  sides is the coboundary of a function of pairs trivial on both sides.
-/

universe u v w

namespace HigherCat

/-- The inclusion of the first `m + 1` of `m + n + 1` vertices. -/
def leftVertex (m n : ℕ) (i : Fin (m + 1)) : Fin (m + n + 1) := ⟨i, by omega⟩

/-- The inclusion of the last `n + 1` of `m + n + 1` vertices. -/
def rightVertex (m n : ℕ) (i : Fin (n + 1)) : Fin (m + n + 1) := ⟨m + i, by omega⟩

theorem leftVertex_last (m n : ℕ) :
    leftVertex m n (Fin.last m) = rightVertex m n 0 :=
  Fin.ext (by simp [leftVertex, rightVertex])

theorem exists_leftVertex_or_rightVertex {m n : ℕ} (i : Fin (m + n + 1)) :
    (∃ a, leftVertex m n a = i) ∨ ∃ b, rightVertex m n b = i := by
  rcases le_or_gt (i : ℕ) m with h | h
  · exact .inl ⟨⟨i, by omega⟩, rfl⟩
  · exact .inr ⟨⟨i - m, by omega⟩, Fin.ext (by simp [rightVertex]; omega)⟩

/-- A function on the vertices of `m + n` steps from one on the first `m` and one on the last
`n`, the first having priority at the common vertex. -/
def glueVertex {α : Type v} {m n : ℕ} (f₁ : Fin (m + 1) → α) (f₂ : Fin (n + 1) → α)
    (i : Fin (m + n + 1)) : α :=
  if h : (i : ℕ) ≤ m then f₁ ⟨i, by omega⟩ else f₂ ⟨i - m, by omega⟩

theorem glueVertex_left {α : Type v} {m n : ℕ} (f₁ : Fin (m + 1) → α) (f₂ : Fin (n + 1) → α)
    (i : Fin (m + 1)) : glueVertex f₁ f₂ (leftVertex m n i) = f₁ i := by
  rw [glueVertex, dif_pos (show ((leftVertex m n i : Fin (m + n + 1)) : ℕ) ≤ m from
    Nat.le_of_lt_succ i.isLt)]
  rfl

theorem glueVertex_right {α : Type v} {m n : ℕ} (f₁ : Fin (m + 1) → α) (f₂ : Fin (n + 1) → α)
    (h : f₁ (Fin.last m) = f₂ 0) (i : Fin (n + 1)) :
    glueVertex f₁ f₂ (rightVertex m n i) = f₂ i := by
  by_cases hi : i = 0
  · subst hi
    rw [← leftVertex_last, glueVertex_left, h]
  · have hi' : (i : ℕ) ≠ 0 := fun e => hi (Fin.ext e)
    rw [glueVertex, dif_neg (by simp only [rightVertex]; omega)]
    exact congrArg f₂ (Fin.ext (by simp [rightVertex]))

/-- A function on pairs of vertices from one on the pairs among the first `m + 1` and one on
those among the last `n + 1`, zero on the other pairs. -/
def gluePair {α : Type v} [Zero α] {m n : ℕ} (f₁ : Fin (m + 1) → Fin (m + 1) → α)
    (f₂ : Fin (n + 1) → Fin (n + 1) → α) (i j : Fin (m + n + 1)) : α :=
  if h : (i : ℕ) ≤ m ∧ (j : ℕ) ≤ m then f₁ ⟨i, by omega⟩ ⟨j, by omega⟩
  else if m ≤ (i : ℕ) ∧ m ≤ (j : ℕ) then f₂ ⟨i - m, by omega⟩ ⟨j - m, by omega⟩ else 0

theorem gluePair_left {α : Type v} [Zero α] {m n : ℕ} (f₁ : Fin (m + 1) → Fin (m + 1) → α)
    (f₂ : Fin (n + 1) → Fin (n + 1) → α) (i j : Fin (m + 1)) :
    gluePair f₁ f₂ (leftVertex m n i) (leftVertex m n j) = f₁ i j := by
  rw [gluePair, dif_pos ⟨Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt⟩]
  rfl

theorem gluePair_right {α : Type v} [Zero α] {m n : ℕ} (f₁ : Fin (m + 1) → Fin (m + 1) → α)
    (f₂ : Fin (n + 1) → Fin (n + 1) → α) (h : f₁ (Fin.last m) (Fin.last m) = f₂ 0 0)
    (i j : Fin (n + 1)) :
    gluePair f₁ f₂ (rightVertex m n i) (rightVertex m n j) = f₂ i j := by
  by_cases hij : i = 0 ∧ j = 0
  · obtain ⟨rfl, rfl⟩ := hij
    rw [← leftVertex_last, gluePair_left, h]
  · have hij' : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 0) := fun e => hij ⟨Fin.ext e.1, Fin.ext e.2⟩
    rw [gluePair, dif_neg (by simp only [rightVertex]; omega),
      if_pos (by simp only [rightVertex]; omega)]
    exact congrArg₂ f₂ (Fin.ext (by simp [rightVertex])) (Fin.ext (by simp [rightVertex]))

/-! ### Pair functions -/

/-- An additive pair function: `g p q + g q r = g p r`. -/
def IsAddPairFun {ι : Type u} {G : Type v} [Add G] (g : ι → ι → G) : Prop :=
  ∀ p q r, g p q + g q r = g p r

/-- A pair function: `g p q * g q r = g p r`, a functor from the codiscrete category. -/
def IsPairFun {ι : Type u} {G : Type v} [Mul G] (g : ι → ι → G) : Prop :=
  ∀ p q r, g p q * g q r = g p r

namespace IsPairFun

variable {ι : Type u} {G : Type v} [Group G] {g g' : ι → ι → G}

theorem apply_self (hg : IsPairFun g) (p : ι) : g p p = 1 := by
  have h := hg p p p
  rwa [mul_eq_left] at h

theorem eq_inv_mul (hg : IsPairFun g) (o p q : ι) : g p q = (g o p)⁻¹ * g o q := by
  rw [← hg o p q, inv_mul_cancel_left]

theorem of_potential (h : ι → G) : IsPairFun fun p q => (h p)⁻¹ * h q := fun p q r => by
  group

theorem comp (hg : IsPairFun g) {κ : Type w} (f : κ → ι) :
    IsPairFun fun p q => g (f p) (f q) := fun p q r => hg (f p) (f q) (f r)

theorem ext_of_root (hg : IsPairFun g) (hg' : IsPairFun g') (o : ι)
    (h : ∀ p, g o p = g' o p) : g = g' := by
  funext p q
  rw [hg.eq_inv_mul o, hg'.eq_inv_mul o, h, h]

/-- Two pair functions on `m + n` steps that agree on the first `m` and on the last `n` steps
are equal. -/
theorem ext_of_glue {m n : ℕ} {g g' : Fin (m + n + 1) → Fin (m + n + 1) → G} (hg : IsPairFun g)
    (hg' : IsPairFun g')
    (hl : ∀ p q, g (leftVertex m n p) (leftVertex m n q) =
      g' (leftVertex m n p) (leftVertex m n q))
    (hr : ∀ p q, g (rightVertex m n p) (rightVertex m n q) =
      g' (rightVertex m n p) (rightVertex m n q)) : g = g' := by
  refine hg.ext_of_root hg' (leftVertex m n (Fin.last m)) fun p => ?_
  rcases exists_leftVertex_or_rightVertex p with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact hl _ _
  · rw [leftVertex_last]
    exact hr _ _

/-- A pair function on the first `m` and one on the last `n` steps are glued to one on `m + n`
steps. -/
theorem exists_glue {m n : ℕ} {g₁ : Fin (m + 1) → Fin (m + 1) → G}
    {g₂ : Fin (n + 1) → Fin (n + 1) → G} (h₁ : IsPairFun g₁) (h₂ : IsPairFun g₂) :
    ∃ g : Fin (m + n + 1) → Fin (m + n + 1) → G, IsPairFun g ∧
      (∀ p q, g (leftVertex m n p) (leftVertex m n q) = g₁ p q) ∧
      ∀ p q, g (rightVertex m n p) (rightVertex m n q) = g₂ p q := by
  have e : g₁ (Fin.last m) (Fin.last m) = g₂ 0 0 := by rw [h₁.apply_self, h₂.apply_self]
  refine ⟨_, of_potential (glueVertex (g₁ (Fin.last m)) (g₂ 0)), fun p q => ?_, fun p q => ?_⟩
  · rw [glueVertex_left, glueVertex_left, ← h₁.eq_inv_mul]
  · rw [glueVertex_right _ _ e, glueVertex_right _ _ e, ← h₂.eq_inv_mul]

end IsPairFun

namespace IsAddPairFun

variable {ι : Type u} {G : Type v} [AddGroup G] {g g' : ι → ι → G}

theorem apply_self (hg : IsAddPairFun g) (p : ι) : g p p = 0 :=
  IsPairFun.apply_self (G := Multiplicative G) hg p

theorem eq_neg_add (hg : IsAddPairFun g) (o p q : ι) : g p q = -g o p + g o q :=
  IsPairFun.eq_inv_mul (G := Multiplicative G) hg o p q

theorem of_potential (h : ι → G) : IsAddPairFun fun p q => -h p + h q :=
  IsPairFun.of_potential (G := Multiplicative G) h

theorem comp (hg : IsAddPairFun g) {κ : Type w} (f : κ → ι) :
    IsAddPairFun fun p q => g (f p) (f q) := fun p q r => hg (f p) (f q) (f r)

theorem ext_of_root (hg : IsAddPairFun g) (hg' : IsAddPairFun g') (o : ι)
    (h : ∀ p, g o p = g' o p) : g = g' :=
  IsPairFun.ext_of_root (G := Multiplicative G) hg hg' o h

/-- Two additive pair functions on `m + n` steps that agree on the first `m` and on the last `n`
steps are equal. -/
theorem ext_of_glue {m n : ℕ} {g g' : Fin (m + n + 1) → Fin (m + n + 1) → G}
    (hg : IsAddPairFun g) (hg' : IsAddPairFun g')
    (hl : ∀ p q, g (leftVertex m n p) (leftVertex m n q) =
      g' (leftVertex m n p) (leftVertex m n q))
    (hr : ∀ p q, g (rightVertex m n p) (rightVertex m n q) =
      g' (rightVertex m n p) (rightVertex m n q)) : g = g' :=
  IsPairFun.ext_of_glue (G := Multiplicative G) hg hg' hl hr

/-- An additive pair function on the first `m` and one on the last `n` steps are glued to one on
`m + n` steps. -/
theorem exists_glue {m n : ℕ} {g₁ : Fin (m + 1) → Fin (m + 1) → G}
    {g₂ : Fin (n + 1) → Fin (n + 1) → G} (h₁ : IsAddPairFun g₁) (h₂ : IsAddPairFun g₂) :
    ∃ g : Fin (m + n + 1) → Fin (m + n + 1) → G, IsAddPairFun g ∧
      (∀ p q, g (leftVertex m n p) (leftVertex m n q) = g₁ p q) ∧
      ∀ p q, g (rightVertex m n p) (rightVertex m n q) = g₂ p q :=
  IsPairFun.exists_glue (G := Multiplicative G) h₁ h₂

end IsAddPairFun

namespace Bicharacter

variable {A : Type u} {B : Type v} [AddCommGroup A] [AddCommGroup B]

/-- The twisted group of a bicharacter `c` on a set of vertices `ι`: an additive pair function
with values in `A` together with a 2-cocycle with values in `B`. -/
@[ext]
structure Twisted (c : A →+ A →+ B) (ι : Type w) where
  /-- The additive pair function. -/
  x : ι → ι → A
  /-- The cocycle. -/
  φ : ι → ι → ι → B
  x_add : IsAddPairFun x
  cocycle : ∀ i j k l, φ i j k + φ i k l = φ j k l + φ i j l

namespace Twisted

variable {c : A →+ A →+ B} {ι : Type w}

instance : One (Twisted c ι) where
  one := ⟨0, 0, fun _ _ _ => by simp, fun _ _ _ _ => by simp⟩

instance : Mul (Twisted c ι) where
  mul a b :=
    { x := a.x + b.x
      φ := fun i j k => a.φ i j k + b.φ i j k + c (a.x j k) (b.x i j)
      x_add := fun p q r => by
        simp only [Pi.add_apply]
        rw [← a.x_add p q r, ← b.x_add p q r]
        abel
      cocycle := fun i j k l => by
        have ha := a.cocycle i j k l
        have hb := b.cocycle i j k l
        rw [← b.x_add i j k, ← a.x_add j k l]
        simp only [map_add, AddMonoidHom.add_apply]
        rw [← sub_eq_zero] at ha hb ⊢
        refine Eq.trans ?_ ((congrArg₂ (· + ·) ha hb).trans (add_zero 0))
        abel }

instance : Inv (Twisted c ι) where
  inv a :=
    { x := -a.x
      φ := fun i j k => -a.φ i j k + c (a.x j k) (a.x i j)
      x_add := fun p q r => by
        simp only [Pi.neg_apply]
        rw [← a.x_add p q r]
        abel
      cocycle := fun i j k l => by
        have ha := a.cocycle i j k l
        rw [← a.x_add i j k, ← a.x_add j k l]
        simp only [map_add, AddMonoidHom.add_apply]
        rw [← sub_eq_zero] at ha ⊢
        refine Eq.trans ?_ ((congrArg Neg.neg ha).trans neg_zero)
        abel }

@[simp] theorem one_x : (1 : Twisted c ι).x = 0 := rfl
@[simp] theorem one_φ : (1 : Twisted c ι).φ = 0 := rfl
@[simp] theorem mul_x (a b : Twisted c ι) : (a * b).x = a.x + b.x := rfl
@[simp] theorem mul_φ (a b : Twisted c ι) (i j k : ι) :
    (a * b).φ i j k = a.φ i j k + b.φ i j k + c (a.x j k) (b.x i j) := rfl
@[simp] theorem inv_x (a : Twisted c ι) : a⁻¹.x = -a.x := rfl
@[simp] theorem inv_φ (a : Twisted c ι) (i j k : ι) :
    a⁻¹.φ i j k = -a.φ i j k + c (a.x j k) (a.x i j) := rfl

theorem x_self (a : Twisted c ι) (i : ι) : a.x i i = 0 := a.x_add.apply_self i

instance : Group (Twisted c ι) :=
  Group.ofLeftAxioms
    (fun a b d => Twisted.ext (add_assoc _ _ _) (by
      funext i j k
      simp only [mul_φ, mul_x, Pi.add_apply, map_add, AddMonoidHom.add_apply]
      abel))
    (fun a => Twisted.ext (zero_add _) (by
      funext i j k
      simp))
    fun a => Twisted.ext (neg_add_cancel _) (by
      funext i j k
      simp only [mul_φ, inv_x, inv_φ, Pi.neg_apply, map_neg, AddMonoidHom.neg_apply, one_φ,
        Pi.zero_apply]
      abel)

/-- Restriction along a map of vertices. -/
@[simps!]
def comap {κ : Type w} (f : κ → ι) : Twisted c ι →* Twisted c κ where
  toFun a :=
    { x := fun p q => a.x (f p) (f q)
      φ := fun i j k => a.φ (f i) (f j) (f k)
      x_add := a.x_add.comp f
      cocycle := fun i j k l => a.cocycle (f i) (f j) (f k) (f l) }
  map_one' := Twisted.ext rfl rfl
  map_mul' _ _ := Twisted.ext rfl rfl

/-- The element of a potential, with cocycle zero. -/
@[simps]
def ofPotential (s : ι → A) : Twisted c ι where
  x p q := -s p + s q
  φ := 0
  x_add := IsAddPairFun.of_potential s
  cocycle _ _ _ _ := by simp

/-- The coboundary of a function of pairs, a central element. -/
@[simps]
def coboundary (k : ι → ι → B) : Twisted c ι where
  x := 0
  φ i j l := k i j + k j l - k i l
  x_add _ _ _ := by simp
  cocycle i j l o := by abel

theorem coboundary_zero : coboundary (c := c) (0 : ι → ι → B) = 1 :=
  Twisted.ext rfl (by funext i j l; simp)

theorem coboundary_add (k k' : ι → ι → B) :
    coboundary (c := c) (k + k') = coboundary k * coboundary k' :=
  Twisted.ext (by ext p q; simp) (by
    funext i j l
    simp only [coboundary_φ, Pi.add_apply, mul_φ, coboundary_x, Pi.zero_apply, map_zero]
    abel)

theorem comap_coboundary {κ : Type w} (f : κ → ι) (k : ι → ι → B) :
    comap f (coboundary (c := c) k) = coboundary fun p q => k (f p) (f q) := rfl

theorem eq_mul_coboundary_of_x_eq {a b : Twisted c ι} (h : a.x = b.x) (o : ι) :
    b = a * coboundary fun i j => (a⁻¹ * b).φ i j o := by
  refine eq_mul_of_inv_mul_eq (Twisted.ext (by ext p q; simp [h]) ?_)
  funext i j k
  have e := (a⁻¹ * b).cocycle i j k o
  rw [← sub_eq_zero] at e ⊢
  refine Eq.trans ?_ e
  simp only [coboundary_φ]
  abel

/-- Every cocycle is the coboundary of the function of pairs cut out by one vertex. -/
theorem φ_eq_coboundary (a : Twisted c ι) (o i j k : ι) :
    a.φ i j k = a.φ i j o + a.φ j k o - a.φ i k o := by
  have h := a.cocycle i j k o
  rw [← sub_eq_zero] at h ⊢
  refine Eq.trans ?_ h
  abel

/-- An element with trivial pair function commutes with all others. -/
theorem commute_of_x_eq_zero {z : Twisted c ι} (hz : z.x = 0) (a : Twisted c ι) :
    Commute z a :=
  Twisted.ext (add_comm _ _) (by
    funext i j k
    simp [hz, add_comm])

/-- Two elements on the first `m` and the last `n` steps that agree at the common vertex are
glued to one on `m + n` steps. -/
theorem exists_glue {m n : ℕ} (a₁ : Twisted c (Fin (m + 1))) (a₂ : Twisted c (Fin (n + 1)))
    (h : a₁.φ (Fin.last m) (Fin.last m) (Fin.last m) = a₂.φ 0 0 0) :
    ∃ a : Twisted c (Fin (m + n + 1)),
      comap (leftVertex m n) a = a₁ ∧ comap (rightVertex m n) a = a₂ := by
  obtain ⟨x, hx, hxl, hxr⟩ := IsAddPairFun.exists_glue a₁.x_add a₂.x_add
  let θ := gluePair (fun i j => a₁.φ i j (Fin.last m)) (fun i j => a₂.φ i j 0)
  refine ⟨⟨x, fun i j k => θ i j + θ j k - θ i k, hx, fun i j k l => by abel⟩, ?_, ?_⟩
  · refine Twisted.ext (funext fun p => funext fun q => hxl p q) ?_
    funext i j k
    simp only [comap_apply_φ, θ, gluePair_left]
    exact (a₁.φ_eq_coboundary _ i j k).symm
  · refine Twisted.ext (funext fun p => funext fun q => hxr p q) ?_
    funext i j k
    have er : ∀ p q, θ (rightVertex m n p) (rightVertex m n q) = a₂.φ p q 0 := fun p q =>
      gluePair_right (fun i j => a₁.φ i j (Fin.last m)) (fun i j => a₂.φ i j 0) h p q
    simp only [comap_apply_φ, er]
    exact (a₂.φ_eq_coboundary _ i j k).symm

/-- On a single vertex every element is the coboundary of a function of pairs. -/
theorem eq_coboundary_of_subsingleton [Subsingleton ι] (a : Twisted c ι) :
    a = coboundary fun i _ => a.φ i i i := by
  refine Twisted.ext (funext fun p => funext fun q => ?_) ?_
  · rw [Subsingleton.elim q p, a.x_self, coboundary_x, Pi.zero_apply, Pi.zero_apply]
  · funext i j k
    obtain rfl := Subsingleton.elim i j
    obtain rfl := Subsingleton.elim i k
    simp

/-- An element trivial on the first `m` and on the last `n` steps is the coboundary of the
function of pairs cut out by the common vertex, which is trivial on both sides. -/
theorem eq_coboundary_of_comap_eq_one {m n : ℕ} {a : Twisted c (Fin (m + n + 1))}
    (hl : comap (leftVertex m n) a = 1) (hr : comap (rightVertex m n) a = 1) :
    a = coboundary (fun i j => a.φ i j (leftVertex m n (Fin.last m))) ∧
      (∀ p q, a.φ (leftVertex m n p) (leftVertex m n q) (leftVertex m n (Fin.last m)) = 0) ∧
      ∀ p q, a.φ (rightVertex m n p) (rightVertex m n q) (leftVertex m n (Fin.last m)) = 0 := by
  refine ⟨Twisted.ext (a.x_add.ext_of_glue (fun _ _ _ => by simp) (fun p q => ?_) fun p q => ?_) ?_,
    fun p q => ?_, fun p q => ?_⟩
  · exact congrFun (congrFun (congrArg Twisted.x hl) p) q
  · exact congrFun (congrFun (congrArg Twisted.x hr) p) q
  · funext i j k
    exact a.φ_eq_coboundary _ i j k
  · exact congrFun (congrFun (congrFun (congrArg Twisted.φ hl) p) q) (Fin.last m)
  · rw [leftVertex_last]
    exact congrFun (congrFun (congrFun (congrArg Twisted.φ hr) p) q) 0

end Twisted

/-- A function of pairs with zero coboundary that vanishes on the first `m` and on the last `n`
steps is zero. -/
theorem eq_zero_of_coboundary_eq_one {c : A →+ A →+ B} {m n : ℕ}
    {k : Fin (m + n + 1) → Fin (m + n + 1) → B}
    (hk : Twisted.coboundary (c := c) k = 1)
    (hl : ∀ p q, k (leftVertex m n p) (leftVertex m n q) = 0)
    (hr : ∀ p q, k (rightVertex m n p) (rightVertex m n q) = 0) : k = 0 := by
  have h : IsAddPairFun k := fun p q r => by
    have e := congrFun (congrFun (congrFun (congrArg Twisted.φ hk) p) q) r
    simpa [sub_eq_zero] using e
  exact h.ext_of_glue (fun _ _ _ => by simp) hl hr

end Bicharacter

end HigherCat
