import Canon.HigherCat.HoMonoidal
import Canon.Lemmas.HigherCat.BarGammaMonoidal
import Mathlib.Data.ZMod.Basic

/-!
# Segal's `Γ`-set of the integers modulo 3 up to sign

Identifying every tuple of integers modulo 3 with its negative gives a quotient of Segal's
`Γ`-set of the group of integers modulo 3. Its value at `⟨1⟩` has two elements, the class of
`0` and the class of `1` and `2`, and its value at `⟨2⟩` has five: over the pair of nonzero
classes lie the class of the pairs with equal entries and the class of the pairs with
different entries. So the Segal maps of the quotient are not bijective, and no element of its
value at `⟨3⟩` with three nonzero components determines its images in the value at `⟨2⟩` by
their components. The quotient is a test object for notions that ask for a symmetric monoidal
subobject: it receives a map from a group, and its nonzero class lies in no symmetric
monoidal subobject.

## Main definitions

* `HigherCat.signGammaSet`: the `Γ`-set of the integers modulo 3 up to sign.
* `HigherCat.signGamma n`: the same with discrete levels, constant in the multi-index, as a
  functor from `Γ` to n-uple simplicial spaces, and its object `HigherCat.signGamma.one n`.

## Main statements

* `HigherCat.signGammaSet.false_of_segal`: the Segal maps fail over the nonzero class.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- Two tuples of integers modulo 3 are related when they are equal up to a common sign. -/
def signGammaRel (m : ℕ) (a b : Fin m → ZMod 3) : Prop :=
  b = a ∨ b = -a

/-- Pushing forward along a map of pointed sets respects the common sign. -/
theorem signGammaRel.push {m k : ℕ} (f : Fin (m + 1) → Fin (k + 1)) {a b : Fin m → ZMod 3}
    (h : signGammaRel m a b) : signGammaRel k (gammaPush f a) (gammaPush f b) := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr (funext fun j => ?_)
    change (∑ i : Fin m, if f i.succ = j.succ then (-a) i else 0) =
      -(∑ i : Fin m, if f i.succ = j.succ then a i else 0)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

/-- Segal's `Γ`-set of the integers modulo 3 with every tuple identified with its negative:
its value at `⟨m⟩` is the set of `m`-tuples up to a common sign, and a map of pointed sets
acts by summing over its fibres. -/
def signGammaSet : SegalGamma ⥤ Type where
  obj m := Quot (signGammaRel m)
  map f := ↾Quot.map (gammaPush f.hom.toFun) fun _ _ h => h.push f.hom.toFun
  map_id m := by
    ext q
    induction q using Quot.ind with | _ a
    exact congrArg (Quot.mk _) (gammaPush_id a)
  map_comp f g := by
    ext q
    induction q using Quot.ind with | _ a
    exact congrArg (Quot.mk _) (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point a).symm

/-- The class of a tuple of integers modulo 3 up to sign. -/
def signGammaSet.mk {m : ℕ} (a : Fin m → ZMod 3) : signGammaSet.obj m :=
  Quot.mk _ a

/-- Two nonzero integers modulo 3 are equal up to sign. -/
theorem signGammaSet.mk_eq_mk_of_ne_zero {a b : Fin 1 → ZMod 3} (ha : a 0 ≠ 0) (hb : b 0 ≠ 0) :
    signGammaSet.mk a = signGammaSet.mk b := by
  have key : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → y = x ∨ y = -x := by decide
  refine Quot.sound ?_
  rcases key (a 0) (b 0) ha hb with h | h
  · exact Or.inl (funext fun j => by rw [Subsingleton.elim j 0, h])
  · exact Or.inr (funext fun j => by rw [Subsingleton.elim j 0]; exact h)

/-- A 1-tuple up to sign is zero when its entry is zero. -/
def signGammaSet.IsZero : signGammaSet.obj (1 : ℕ) → Prop :=
  Quot.lift (fun a : Fin 1 → ZMod 3 => a 0 = 0) fun a b h => by
    rcases h with rfl | rfl
    · rfl
    · exact propext (by simp)

/-- A pair up to sign is diagonal when its two entries are equal. -/
def signGammaSet.IsDiagonal : signGammaSet.obj (2 : ℕ) → Prop :=
  Quot.lift (fun a : Fin 2 → ZMod 3 => a 0 = a 1) fun a b h => by
    rcases h with rfl | rfl
    · rfl
    · exact propext (by simp)

/-- No element of the value at `⟨3⟩` of the `Γ`-set of the integers modulo 3 up to sign has
three nonzero components and determines, by their components, its images in the value at
`⟨2⟩`: the Segal maps of this `Γ`-set are not bijective over the nonzero class. -/
theorem signGammaSet.false_of_segal (q : signGammaSet.obj (3 : ℕ))
    (h1 : ∀ β : Fin 3,
      ¬ signGammaSet.IsZero (signGammaSet.map (SegalGamma.segalMorphism 3 β) q))
    (h2 : ∀ f g : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ),
      (∀ β : Fin 2, signGammaSet.map (SegalGamma.segalMorphism 2 β) (signGammaSet.map f q) =
        signGammaSet.map (SegalGamma.segalMorphism 2 β) (signGammaSet.map g q)) →
      signGammaSet.map f q = signGammaSet.map g q) : False := by
  induction q using Quot.ind with | _ a
  have ha : ∀ β : Fin 3, a β ≠ 0 := fun β h =>
    h1 β ((gammaPush_segalMorphism 3 β a 0).trans h)
  have key : ∀ f g : @Quiver.Hom SegalGamma _ (3 : ℕ) (2 : ℕ),
      (∀ β : Fin 2, gammaPush f.hom.toFun a β ≠ 0) →
      (∀ β : Fin 2, gammaPush g.hom.toFun a β ≠ 0) →
      (gammaPush f.hom.toFun a 0 = gammaPush f.hom.toFun a 1 ↔
        gammaPush g.hom.toFun a 0 = gammaPush g.hom.toFun a 1) := by
    intro f g hf hg
    have h := h2 f g fun β => signGammaSet.mk_eq_mk_of_ne_zero
      (fun h => hf β ((gammaPush_segalMorphism 2 β _ 0).symm.trans h))
      (fun h => hg β ((gammaPush_segalMorphism 2 β _ 0).symm.trans h))
    exact iff_of_eq (congrArg signGammaSet.IsDiagonal h)
  have e12 : ∀ j : Fin 2, gammaPush (SegalGamma.ofFun ![1, 2, 0]).hom.toFun a j =
      ![a 0, a 1] j := fun j => by
    change (∑ i : Fin 3, if (![1, 2, 0] : Fin 3 → Fin 3) i = j.succ then a i else 0) = _
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp
  have e13 : ∀ j : Fin 2, gammaPush (SegalGamma.ofFun ![1, 0, 2]).hom.toFun a j =
      ![a 0, a 2] j := fun j => by
    change (∑ i : Fin 3, if (![1, 0, 2] : Fin 3 → Fin 3) i = j.succ then a i else 0) = _
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp
  have e23 : ∀ j : Fin 2, gammaPush (SegalGamma.ofFun ![0, 1, 2]).hom.toFun a j =
      ![a 1, a 2] j := fun j => by
    change (∑ i : Fin 3, if (![0, 1, 2] : Fin 3 → Fin 3) i = j.succ then a i else 0) = _
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp
  have em : ∀ j : Fin 2, gammaPush (SegalGamma.ofFun ![1, 1, 2]).hom.toFun a j =
      ![a 0 + a 1, a 2] j := fun j => by
    change (∑ i : Fin 3, if (![1, 1, 2] : Fin 3 → Fin 3) i = j.succ then a i else 0) = _
    rw [Fin.sum_univ_three]
    fin_cases j <;> simp
  have n12 : ∀ β : Fin 2, gammaPush (SegalGamma.ofFun ![1, 2, 0]).hom.toFun a β ≠ 0 :=
    fun β => by
      rw [e12]
      fin_cases β
      · exact ha 0
      · exact ha 1
  have n13 : ∀ β : Fin 2, gammaPush (SegalGamma.ofFun ![1, 0, 2]).hom.toFun a β ≠ 0 :=
    fun β => by
      rw [e13]
      fin_cases β
      · exact ha 0
      · exact ha 2
  have n23 : ∀ β : Fin 2, gammaPush (SegalGamma.ofFun ![0, 1, 2]).hom.toFun a β ≠ 0 :=
    fun β => by
      rw [e23]
      fin_cases β
      · exact ha 1
      · exact ha 2
  have k1 := key _ _ n12 n13
  have k2 := key _ _ n12 n23
  have k3 : a 0 + a 1 ≠ 0 → (a 0 = a 1 ↔ a 0 + a 1 = a 2) := fun h => by
    have k := key (SegalGamma.ofFun ![1, 2, 0]) (SegalGamma.ofFun ![1, 1, 2]) n12 fun β => by
      rw [em]
      fin_cases β
      · exact h
      · exact ha 2
    rw [e12, e12, em, em] at k
    exact k
  rw [e12, e12, e13, e13] at k1
  rw [e12, e12, e23, e23] at k2
  have fin : ∀ x y z : Fin 3, x ≠ 0 → y ≠ 0 → z ≠ 0 → (x = y ↔ x = z) → (x = y ↔ y = z) →
      (x + y ≠ 0 → (x = y ↔ x + y = z)) → False := by decide
  exact fin (a 0) (a 1) (a 2) (ha 0) (ha 1) (ha 2) k1 k2 k3

/-- The `Γ`-set of the integers modulo 3 up to sign with discrete levels, constant in the
multi-index: a functor from Segal's category to n-uple simplicial spaces. -/
def signGamma (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  signGammaSet ⋙ SimplicialObject.const Type ⋙ Functor.const _

/-- The object of the `Γ`-object up to sign that is the class of the two nonzero integers
modulo 3. -/
def signGamma.one (n : ℕ) : ((signGamma n).obj (1 : ℕ)).Obj :=
  signGammaSet.mk fun _ => 1

end HigherCat
