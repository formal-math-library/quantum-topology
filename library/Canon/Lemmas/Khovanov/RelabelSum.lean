/-
Relabelling circles from `x` to `1` in the cube of resolutions, modulo 2.
-/
import Canon.Lemmas.Khovanov.CubeCommutes
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel

/-!
# The sum of the relabellings from `x` to `1`

In the cube of resolutions with the multiplication and comultiplication of `ℤ[x]/(x²)`, let `ν`
send an enhanced state to the sum of the enhanced states obtained from it by relabelling one
circle from `x` to `1`.  Modulo 2 this map commutes with the differential, as long as every edge
of the cube is a merge or a split: `KhovanovB.CubeCommutes.sum_cubeIncidence_update`.

The proof uses the ambient module of `Canon.Lemmas.Khovanov.CubeCommutes`, the functions on the
labellings of the points, now with values in a ring in which `2 = 0`.  There `ν` is the sum over
the points of the operators that relabel one point from `x` to `1`; a split is the identity and a
merge is multiplication by the sum of two variables, and the operator of a point anticommutes
with its variable up to the identity.
-/

namespace KhovanovB

namespace CubeCommutes

open Finset

section Ambient

variable (R : Type*) [CommRing R] {X : Type*} [DecidableEq X]

/-- Multiplication by the variable of the point `e`, on functions on point labellings with values
in a ring. -/
def mulVarL (e : X) : ((X → Bool) → R) →ₗ[R] ((X → Bool) → R) where
  toFun F := fun L => if L e then F (Function.update L e false) else 0
  map_add' F G := by
    funext L
    by_cases h : L e = true <;> simp [h]
  map_smul' r F := by
    funext L
    by_cases h : L e = true <;> simp [h]

/-- Relabelling the point `e` from `x` to `1`, on functions on point labellings with values in a
ring. -/
def relabelVarL (e : X) : ((X → Bool) → R) →ₗ[R] ((X → Bool) → R) where
  toFun F := fun L => if L e then 0 else F (Function.update L e true)
  map_add' F G := by
    funext L
    by_cases h : L e = true <;> simp [h]
  map_smul' r F := by
    funext L
    by_cases h : L e = true <;> simp [h]

variable {R}

theorem mulVarL_apply (e : X) (F : (X → Bool) → R) (L : X → Bool) :
    mulVarL R e F L = if L e then F (Function.update L e false) else 0 :=
  rfl

theorem relabelVarL_apply (e : X) (F : (X → Bool) → R) (L : X → Bool) :
    relabelVarL R e F L = if L e then 0 else F (Function.update L e true) :=
  rfl

/-- The relabelling at one point commutes with the variable of another point. -/
theorem relabelVarL_mulVarL_of_ne {e e' : X} (h : e ≠ e') (F : (X → Bool) → R) :
    relabelVarL R e (mulVarL R e' F) = mulVarL R e' (relabelVarL R e F) := by
  funext L
  simp only [relabelVarL_apply, mulVarL_apply, Function.update_of_ne h,
    Function.update_of_ne (Ne.symm h)]
  by_cases h1 : L e = true <;> by_cases h2 : L e' = true <;>
    simp [h1, h2, Function.update_comm h]

/-- The relabelling at a point and the variable of the point anticommute up to the identity. -/
theorem relabelVarL_mulVarL_self (e : X) (F : (X → Bool) → R) :
    relabelVarL R e (mulVarL R e F) + mulVarL R e (relabelVarL R e F) = F := by
  funext L
  simp only [Pi.add_apply, relabelVarL_apply, mulVarL_apply, Function.update_self,
    Function.update_idem]
  by_cases h1 : L e = true
  · have : Function.update L e true = L := by rw [← h1, Function.update_eq_self]
    simp [h1, this]
  · have h1' : L e = false := by simpa using h1
    have : Function.update L e false = L := by rw [← h1', Function.update_eq_self]
    simp [h1', this]

variable (R) [Fintype X]

/-- The sum over all points of the relabellings from `x` to `1`. -/
def relabelSumL : ((X → Bool) → R) →ₗ[R] ((X → Bool) → R) :=
  ∑ e : X, relabelVarL R e

/-- The ambient operator of an edge, with values in a ring: the identity for a split,
multiplication by the sum of the two variables for a merge. -/
def edgeOpL {A : Type*} [DecidableEq A] (f : X → A) (p q : X) :
    ((X → Bool) → R) →ₗ[R] ((X → Bool) → R) :=
  if f p = f q then LinearMap.id else mulVarL R p + mulVarL R q

variable {R}

/-- In a ring in which `2 = 0`, the sum of the relabellings commutes with the variable of a point
up to the identity. -/
theorem relabelSumL_mulVarL (h2 : (2 : R) = 0) (p : X) (F : (X → Bool) → R) :
    relabelSumL R (mulVarL R p F) = mulVarL R p (relabelSumL R F) + F := by
  have key : relabelSumL R (mulVarL R p F) - mulVarL R p (relabelSumL R F) =
      ∑ e : X, (relabelVarL R e (mulVarL R p F) - mulVarL R p (relabelVarL R e F)) := by
    simp only [relabelSumL, LinearMap.sum_apply, map_sum, Finset.sum_sub_distrib]
  have key2 : ∑ e : X, (relabelVarL R e (mulVarL R p F) - mulVarL R p (relabelVarL R e F)) =
      relabelVarL R p (mulVarL R p F) - mulVarL R p (relabelVarL R p F) := by
    refine Finset.sum_eq_single p (fun e _ he => ?_) (fun h => absurd (mem_univ p) h)
    rw [relabelVarL_mulVarL_of_ne he, sub_self]
  have key3 : relabelVarL R p (mulVarL R p F) - mulVarL R p (relabelVarL R p F) = F := by
    have h := relabelVarL_mulVarL_self p F
    have h' : (2 : R) • mulVarL R p (relabelVarL R p F) = 0 := by rw [h2, zero_smul]
    rw [two_smul] at h'
    calc relabelVarL R p (mulVarL R p F) - mulVarL R p (relabelVarL R p F)
        = relabelVarL R p (mulVarL R p F) + mulVarL R p (relabelVarL R p F) -
            (mulVarL R p (relabelVarL R p F) + mulVarL R p (relabelVarL R p F)) := by abel
      _ = F := by rw [h, h', sub_zero]
  exact sub_eq_iff_eq_add'.1 (key.trans (key2.trans key3))

/-- In a ring in which `2 = 0`, the sum of the relabellings commutes with the operator of an
edge. -/
theorem relabelSumL_edgeOpL (h2 : (2 : R) = 0) {A : Type*} [DecidableEq A] (f : X → A) (p q : X)
    (F : (X → Bool) → R) :
    relabelSumL R (edgeOpL R f p q F) = edgeOpL R f p q (relabelSumL R F) := by
  unfold edgeOpL
  by_cases h : f p = f q
  · rw [if_pos h]
    rfl
  · rw [if_neg h]
    simp only [LinearMap.add_apply, map_add]
    rw [relabelSumL_mulVarL h2, relabelSumL_mulVarL h2]
    have h' : (2 : R) • F = 0 := by rw [h2, zero_smul]
    rw [two_smul] at h'
    calc mulVarL R p (relabelSumL R F) + F + (mulVarL R q (relabelSumL R F) + F)
        = mulVarL R p (relabelSumL R F) + mulVarL R q (relabelSumL R F) + (F + F) := by abel
      _ = _ := by rw [h', add_zero]

end Ambient

section Image

variable (R : Type*) [CommRing R] {X A B : Type*} [Fintype X] [DecidableEq X] [DecidableEq A]
  [DecidableEq B] [Fintype A] [Fintype B]

/-- The image of an enhanced state in the ambient module, with values in a ring. -/
def imageL (f : X → A) (ℓ : A → Bool) : (X → Bool) → R :=
  fun L => ((image f ℓ L : ℤ) : R)

variable {R}

omit [DecidableEq X] in
theorem imageL_apply (f : X → A) (ℓ : A → Bool) (L : X → Bool) :
    imageL R f ℓ L = if InImage f ℓ L then 1 else 0 := by
  unfold imageL image
  split_ifs <;> simp

/-- The edge map, seen in the ambient module with values in a ring. -/
theorem edgeOpL_imageL {f : X → A} {g : X → B} {p q : X} (h : MergeOrSplit f g p q)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (ℓ : A → Bool) :
    edgeOpL R f p q (imageL R f ℓ) =
      ∑ ℓ' : B → Bool, (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : R) • imageL R g ℓ' := by
  funext L
  have h1 := congrArg (Int.cast : ℤ → R) (sum_edgeCoeff h hf hg ℓ L)
  rw [Int.cast_sum] at h1
  simp only [Int.cast_mul] at h1
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ h1.symm
  unfold edgeOp edgeOpL
  by_cases he : f p = f q
  · rw [if_pos he, if_pos he]
    rfl
  · rw [if_neg he, if_neg he]
    simp only [LinearMap.add_apply, Pi.add_apply, mulVarL_apply, mulVar, imageL]
    by_cases h1 : L p = true <;> by_cases h2 : L q = true <;> simp [h1, h2]

/-- **The relabelling of the image of an enhanced state.**  In a ring in which `2 = 0`, the sum
of the relabellings of the points from `x` to `1` takes the image of an enhanced state to the sum
of the images of the enhanced states obtained by relabelling one circle from `x` to `1`. -/
theorem relabelSumL_imageL (h2 : (2 : R) = 0) (f : X → A) (ℓ : A → Bool) :
    relabelSumL R (imageL R f ℓ) =
      ∑ a : A, if ℓ a then imageL R f (Function.update ℓ a false) else 0 := by
  funext L
  set P : A → Prop := fun a =>
    ∀ b, count1 f L b = (if ℓ b then 0 else 1) + if b = a then 1 else 0 with hP
  have hL : ∀ e, L e = false → (InImage f ℓ (Function.update L e true) ↔ P (f e)) := by
    intro e he
    have hupd : Function.update (Function.update L e true) e false = L := by
      rw [Function.update_idem, ← he, Function.update_eq_self]
    have hc : ∀ b, count1 f L b =
        count1 f (Function.update L e true) b + if b = f e then 1 else 0 := by
      intro b
      have := count1_update f (Function.update L e true) e (Function.update_self ..) b
      rwa [hupd] at this
    unfold InImage
    refine forall_congr' fun b => ?_
    rw [hc b]
    constructor
    · intro h
      rw [h]
    · intro h
      exact Nat.add_right_cancel h
  have hR : ∀ a, ℓ a = true → (InImage f (Function.update ℓ a false) L ↔ P a) := by
    intro a ha
    unfold InImage
    refine forall_congr' fun b => ?_
    by_cases hb : b = a
    · subst hb
      simp [ha]
    · simp [hb]
  have lhs : relabelSumL R (imageL R f ℓ) L =
      ∑ a : A, if P a then ((count1 f L a : ℕ) : R) else 0 := by
    unfold relabelSumL
    rw [LinearMap.sum_apply, Finset.sum_apply]
    simp only [relabelVarL_apply, imageL_apply]
    rw [← Finset.sum_fiberwise (s := univ) (g := f)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ e ∈ univ.filter (fun e => f e = a),
        (if L e = true then (0 : R) else
          if InImage f ℓ (Function.update L e true) then 1 else 0) =
        if L e = false ∧ P a then 1 else 0 := by
      intro e he
      rw [mem_filter] at he
      by_cases h : L e = true
      · simp [h]
      · have h' : L e = false := by simpa using h
        have hiff : InImage f ℓ (Function.update L e true) ↔ P a := by
          rw [hL e h', he.2]
        rw [if_neg h]
        by_cases hPa : P a
        · rw [if_pos (hiff.2 hPa), if_pos ⟨h', hPa⟩]
        · rw [if_neg (fun hh => hPa (hiff.1 hh)), if_neg (fun hh => hPa hh.2)]
    rw [Finset.sum_congr rfl h1]
    by_cases hPa : P a
    · simp only [hPa, and_true, if_true]
      rw [Finset.sum_boole, Finset.filter_filter]
      rfl
    · simp [hPa]
  rw [lhs, Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : ℓ a = true
  · rw [if_pos ha, imageL_apply]
    by_cases hPa : P a
    · rw [if_pos hPa, if_pos ((hR a ha).2 hPa)]
      have := hPa a
      rw [if_pos ha, if_pos rfl] at this
      rw [this]
      simp
    · rw [if_neg hPa, if_neg (fun h => hPa ((hR a ha).1 h))]
  · rw [if_neg ha, Pi.zero_apply]
    by_cases hPa : P a
    · rw [if_pos hPa]
      have := hPa a
      rw [if_neg ha, if_pos rfl] at this
      rw [this]
      have h3 : ((1 + 1 : ℕ) : R) = 2 := by norm_num
      rw [h3, h2]
    · rw [if_neg hPa]

omit [Fintype X] [DecidableEq X] [DecidableEq A] [Fintype A] in
/-- Reindexing a sum over labellings by relabelling one circle. -/
theorem sum_update_false_eq_sum_update_true {M : Type*} [AddCommMonoid M] (b : B)
    (G : (B → Bool) → (B → Bool) → M) :
    ∑ ℓ : B → Bool, (if ℓ b then G ℓ (Function.update ℓ b false) else 0) =
      ∑ ℓ : B → Bool, (if ℓ b then 0 else G (Function.update ℓ b true) ℓ) := by
  have hinv : Function.Involutive (fun ℓ : B → Bool => Function.update ℓ b (!ℓ b)) := by
    intro ℓ
    simp [Function.update_idem]
  refine Fintype.sum_equiv hinv.toPerm _ _ fun ℓ => ?_
  show _ = if (Function.update ℓ b (!ℓ b)) b then 0 else
    G (Function.update (Function.update ℓ b (!ℓ b)) b true) (Function.update ℓ b (!ℓ b))
  rw [Function.update_self, Function.update_idem]
  by_cases h : ℓ b = true
  · have : Function.update ℓ b true = ℓ := by rw [← h, Function.update_eq_self]
    simp [h, this]
  · have h' : ℓ b = false := by simpa using h
    simp [h']

/-- **The relabelling commutes with an edge modulo 2.**  Along a merge or a split, in a ring in
which `2 = 0`: relabelling one circle of the source from `x` to `1` in all ways and then applying
the edge map gives the same coefficient as applying the edge map and then relabelling one circle
of the target from `x` to `1` in all ways. -/
theorem sum_edgeCoeff_update (h2 : (2 : R) = 0) {f : X → A} {g : X → B} {p q : X}
    (h : MergeOrSplit f g p q) (hf : Function.Surjective f) (hg : Function.Surjective g)
    (ℓ : A → Bool) (ℓ' : B → Bool) :
    ∑ a : A, (if ℓ a then
        (edgeCoeff f g p q mulCoeff comulCoeff (Function.update ℓ a false) ℓ' : R) else 0) =
      ∑ b : B, (if ℓ' b then 0 else
        (edgeCoeff f g p q mulCoeff comulCoeff ℓ (Function.update ℓ' b true) : R)) := by
  set E : (A → Bool) → (B → Bool) → R := fun ℓ ℓ' =>
    (edgeCoeff f g p q mulCoeff comulCoeff ℓ ℓ' : R) with hE
  have key : ∑ ℓ'' : B → Bool,
        (∑ a : A, if ℓ a then E (Function.update ℓ a false) ℓ'' else 0) • imageL R g ℓ'' =
      ∑ ℓ'' : B → Bool,
        (∑ b : B, if ℓ'' b then 0 else E ℓ (Function.update ℓ'' b true)) • imageL R g ℓ'' := by
    calc ∑ ℓ'' : B → Bool,
          (∑ a : A, if ℓ a then E (Function.update ℓ a false) ℓ'' else 0) • imageL R g ℓ''
        = ∑ a : A, if ℓ a then edgeOpL R f p q (imageL R f (Function.update ℓ a false))
            else 0 := by
          simp only [Finset.sum_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : ℓ a = true
          · simp only [ha, if_true]
            rw [edgeOpL_imageL h hf hg]
          · simp [ha]
      _ = edgeOpL R f p q (relabelSumL R (imageL R f ℓ)) := by
          rw [relabelSumL_imageL h2, map_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          by_cases ha : ℓ a = true <;> simp [ha]
      _ = relabelSumL R (∑ ℓ₁ : B → Bool, E ℓ ℓ₁ • imageL R g ℓ₁) := by
          rw [← relabelSumL_edgeOpL h2, edgeOpL_imageL h hf hg]
      _ = ∑ ℓ₁ : B → Bool, ∑ b : B,
            if ℓ₁ b then E ℓ ℓ₁ • imageL R g (Function.update ℓ₁ b false) else 0 := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun ℓ₁ _ => ?_
          rw [map_smul, relabelSumL_imageL h2, Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : ℓ₁ b = true <;> simp [hb]
      _ = ∑ b : B, ∑ ℓ'' : B → Bool,
            if ℓ'' b then 0 else E ℓ (Function.update ℓ'' b true) • imageL R g ℓ'' := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          exact sum_update_false_eq_sum_update_true b (fun ℓ₁ ℓ₂ => E ℓ ℓ₁ • imageL R g ℓ₂)
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ℓ'' _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hb : ℓ'' b = true <;> simp [hb]
  obtain ⟨L, hL⟩ := exists_inImage hg ℓ'
  have hI : ∀ ℓ'' : B → Bool, imageL R g ℓ'' L = if ℓ'' = ℓ' then 1 else 0 := by
    intro ℓ''
    unfold imageL
    rw [image_eq_ite g ℓ' ℓ'' hL]
    split_ifs <;> simp
  have := congrFun key L
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hI, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', mem_univ, if_true] at this
  exact this

end Image

section Cube

variable {R : Type*} [CommRing R] {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
  {Circ : (Fin n → Bool) → Type*} [∀ s, DecidableEq (Circ s)] [∀ s, Fintype (Circ s)]

/-- **The relabelling commutes with the differential modulo 2.**  In the cube of resolutions all
of whose edges are merges or splits, with coefficients in a ring in which `2 = 0`: the sum of the
incidence numbers to `z` from the enhanced states obtained from `y` by relabelling one circle
from `x` to `1` is the sum of the incidence numbers from `y` to the enhanced states from which
`z` is obtained by relabelling one circle from `x` to `1`. -/
theorem sum_cubeIncidence_update (h2 : (2 : R) = 0) (circleOf : ∀ s, X → Circ s)
    (p q : Fin n → X) (hsurj : ∀ s, Function.Surjective (circleOf s))
    (hMS : ∀ (s s' : Fin n → Bool) (c : Fin n), s c = false → s' = Function.update s c true →
      MergeOrSplit (circleOf s) (circleOf s') (p c) (q c))
    (y z : Σ s : Fin n → Bool, Circ s → Bool) :
    ∑ a : Circ y.1, (if y.2 a then
        (cubeIncidence circleOf p q mulCoeff comulCoeff ⟨y.1, Function.update y.2 a false⟩ z : R)
        else 0) =
      ∑ b : Circ z.1, (if z.2 b then 0 else
        (cubeIncidence circleOf p q mulCoeff comulCoeff y ⟨z.1, Function.update z.2 b true⟩ :
          R)) := by
  simp only [cubeIncidence_eq, Int.cast_sum, Int.cast_mul]
  have l1 : ∀ a : Circ y.1, (if y.2 a = true then ∑ c : Fin n, (edgeSign y.1 c : R) *
        (edgeEntry circleOf p q mulCoeff comulCoeff c ⟨y.1, Function.update y.2 a false⟩ z : R)
        else 0) =
      ∑ c : Fin n, (edgeSign y.1 c : R) * (if y.2 a = true then
        (edgeEntry circleOf p q mulCoeff comulCoeff c ⟨y.1, Function.update y.2 a false⟩ z : R)
        else 0) := by
    intro a
    by_cases ha : y.2 a = true <;> simp [ha]
  have l2 : ∀ b : Circ z.1, (if z.2 b = true then 0 else ∑ c : Fin n, (edgeSign y.1 c : R) *
        (edgeEntry circleOf p q mulCoeff comulCoeff c y ⟨z.1, Function.update z.2 b true⟩ : R)) =
      ∑ c : Fin n, (edgeSign y.1 c : R) * (if z.2 b = true then 0 else
        (edgeEntry circleOf p q mulCoeff comulCoeff c y ⟨z.1, Function.update z.2 b true⟩ :
          R)) := by
    intro b
    by_cases hb : z.2 b = true <;> simp [hb]
  simp only [l1, l2]
  rw [Finset.sum_comm (s := (univ : Finset (Circ y.1))) (t := (univ : Finset (Fin n))),
    Finset.sum_comm (s := (univ : Finset (Circ z.1))) (t := (univ : Finset (Fin n)))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  unfold edgeEntry
  by_cases hc : y.1 c = false ∧ z.1 = Function.update y.1 c true
  · simp only [hc, and_self, if_true]
    exact sum_edgeCoeff_update h2 (hMS y.1 z.1 c hc.1 hc.2) (hsurj _) (hsurj _) y.2 z.2
  · simp [hc]

end Cube

end CubeCommutes

end KhovanovB
