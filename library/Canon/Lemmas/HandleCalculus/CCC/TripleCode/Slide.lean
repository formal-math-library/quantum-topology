/-
A slide does not change the value of a code of three systems of curves.
-/
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Colour
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Doublet
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.Reversal
import Canon.Lemmas.HandleCalculus.CCC.TripleCode.SlideColour

/-!
# Slides

The curve `r` is slid over the curve `j` of the same colour: it gets a copy of `j` inserted,
and the copy crosses whatever crosses `j`, next to it, with the same signs.  On which side of
`j` the copy runs decides, with the sign of a crossing, whether the other curve meets it
before or after `j`.  This is stated for the first colour; the others follow by
`HandleCalculus.TripleCode.value_rotate`, and copies in the opposite direction by
`HandleCalculus.TripleCode.value_reverse`.

## Main results

* `HandleCalculus.TripleCode.value_slide`.
-/

open Coalgebra HopfAlgebra WithConv Module

noncomputable section

namespace HandleCalculus

/-- Merging neighbouring crossings along a family of curves. -/
theorem curvesValue_flatMap {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A] {g : ℕ}
    {X X' : Type*} {L : Fin g → List X} {L₁ : Fin g → List X'} (pieces : X → List X')
    (hL₁ : ∀ i, L₁ i = (L i).flatMap pieces) (Λ : A) (h₁ : X' → WithConv (A →ₗ[k] k))
    (h : X → WithConv (A →ₗ[k] k)) (hh : ∀ x, ((pieces x).map h₁).prod = h x) :
    curvesValue L₁ Λ h₁ = curvesValue L Λ h := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [hL₁, List.map_flatMap, List.flatMap, List.prod_flatten, List.map_map]
  simp [Function.comp_def, hh]

namespace TripleCode

open Trisection.Code (signMap)

variable {k A B C : Type*} [Field k] [Ring A] [HopfAlgebra k A] [FiniteDimensional k A]
  [Ring B] [HopfAlgebra k B] [FiniteDimensional k B]
  [Ring C] [HopfAlgebra k C] [FiniteDimensional k C]
  {gA gB gC : ℕ} {XAB XAB' XBC XCA XCA' : Type*} [Fintype XAB] [DecidableEq XAB]
  [Fintype XAB'] [DecidableEq XAB'] [Fintype XBC] [DecidableEq XBC] [Fintype XCA]
  [DecidableEq XCA] [Fintype XCA'] [DecidableEq XCA']

omit [FiniteDimensional k A] [FiniteDimensional k B] in
/-- The forms of the two crossings at a copy with the second colour multiply to the form of
the product. -/
theorem prod_copy_fst {P : A →ₗ[k] B →ₗ[k] k} (hP : Hopf.IsDoubletPairing P) (σ : ℤˣ)
    (left : Bool) (x y : A) :
    toConv (P (signMap k σ (bif left then x * y else y * x))) =
      if left = decide (σ = 1) then toConv (P (signMap k σ x)) * toConv (P (signMap k σ y))
      else toConv (P (signMap k σ y)) * toConv (P (signMap k σ x)) := by
  rcases Int.units_eq_one_or σ with rfl | rfl <;> cases left <;>
    simp [signMap, antipode_mul_antidistrib, toConv_apply_mul hP]

omit [FiniteDimensional k A] [FiniteDimensional k C] in
/-- The forms of the two crossings at a copy with the third colour multiply to the form of the
product. -/
theorem prod_copy_trd {R : C →ₗ[k] A →ₗ[k] k} (hR : Hopf.IsDoubletPairing R) (σ : ℤˣ)
    (left : Bool) (x y : A) :
    toConv (R.flip (bif left then x * y else y * x) ∘ₗ signMap k σ) =
      if left = decide (σ = 1) then
        toConv (R.flip y ∘ₗ signMap k σ) * toConv (R.flip x ∘ₗ signMap k σ)
      else toConv (R.flip x ∘ₗ signMap k σ) * toConv (R.flip y ∘ₗ signMap k σ) := by
  have h : ∀ a b : A, toConv (R.flip (a * b) ∘ₗ antipode k) =
      toConv (R.flip a ∘ₗ antipode k) * toConv (R.flip b ∘ₗ antipode k) := fun a b => by
    refine WithConv.ext (LinearMap.ext fun c => ?_)
    have e := prod_apply_antipode [toConv (R.flip b), toConv (R.flip a)] c
    simp only [List.prod_cons, List.prod_nil, mul_one, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append, List.map_cons, List.map_nil, ← toConv_flip_mul hR] at e
    exact e
  rcases Int.units_eq_one_or σ with rfl | rfl <;> cases left <;>
    simp [signMap, h, toConv_flip_mul hR]

/-- Sliding a curve of the first colour over another one of that colour keeps the value. -/
theorem value_slide (P : A →ₗ[k] B →ₗ[k] k) (Q : B →ₗ[k] C →ₗ[k] k) (R : C →ₗ[k] A →ₗ[k] k)
    (ΛA : A) (ΛB : B) (ΛC : C) (hP : Hopf.IsDoubletPairing P) (hR : Hopf.IsDoubletPairing R)
    (hΛ : IsCotrace k ΛA) (L : TripleCode gA gB gC XAB XBC XCA)
    (L₁ : TripleCode gA gB gC XAB' XBC XCA') (hL : L.IsSimple) (hL₁ : L₁.IsSimple)
    {r j : Fin gA} (hrj : r ≠ j) (left : Bool) (oldAB mateAB : XAB → XAB')
    (oldCA mateCA : XCA → XCA')
    (hbij : Function.Bijective (Sum.elim (Sum.map oldAB oldCA)
      fun x : {x // x ∈ L.curveA j} => Sum.map mateAB mateCA x.1))
    {u v : List (XAB ⊕ XCA)} (hr : L.curveA r = u ++ v)
    (hr₁ : L₁.curveA r = u.map (Sum.map oldAB oldCA) ++
      ((L.curveA j).map (Sum.map mateAB mateCA) ++ v.map (Sum.map oldAB oldCA)))
    (hne : ∀ i, i ≠ r → L₁.curveA i = (L.curveA i).map (Sum.map oldAB oldCA))
    (pairB : XAB → List XAB') (hpairB : ∀ x, Sum.inl x ∈ L.curveA j →
      pairB x = if left = decide (L.signAB x = 1) then [oldAB x, mateAB x]
        else [mateAB x, oldAB x])
    (hpairB' : ∀ x, Sum.inl x ∉ L.curveA j → pairB x = [oldAB x])
    (hB : ∀ i, L₁.curveB i = (L.curveB i).flatMap
      (Sum.elim (fun x => (pairB x).map Sum.inl) fun y => [Sum.inr y]))
    (pairC : XCA → List XCA') (hpairC : ∀ x, Sum.inr x ∈ L.curveA j →
      pairC x = if left = decide (L.signCA x = 1) then [mateCA x, oldCA x]
        else [oldCA x, mateCA x])
    (hpairC' : ∀ x, Sum.inr x ∉ L.curveA j → pairC x = [oldCA x])
    (hC : ∀ i, L₁.curveC i = (L.curveC i).flatMap
      (Sum.elim (fun y => [Sum.inl y]) fun z => (pairC z).map Sum.inr))
    (hBC : L₁.signBC = L.signBC) (hAB : ∀ x, L₁.signAB (oldAB x) = L.signAB x)
    (hAB' : ∀ x, Sum.inl x ∈ L.curveA j → L₁.signAB (mateAB x) = L.signAB x)
    (hCA : ∀ x, L₁.signCA (oldCA x) = L.signCA x)
    (hCA' : ∀ x, Sum.inr x ∈ L.curveA j → L₁.signCA (mateCA x) = L.signCA x) :
    L₁.value P Q R ΛA ΛB ΛC = L.value P Q R ΛA ΛB ΛC := by
  classical
  rw [value_eq_sum_otherForm P Q R L₁ hL₁, value_eq_sum_otherForm P Q R L hL]
  refine Eq.trans (Finset.sum_congr rfl fun a _ => congrArg (_ * ·) ?_)
    (sum_curvesValue_slide hL.curveA_once hΛ hrj left (Sum.map oldAB oldCA)
      (Sum.map mateAB mateCA) hbij hr hr₁ hne (otherForm P Q R L hL ΛB ΛC))
  rw [otherForm_apply, otherForm_apply]
  refine Finset.sum_congr rfl fun b _ => congrArg₂ (· * ·)
    (curvesValue_flatMap _ hB ΛB _ _ fun x => ?_) (curvesValue_flatMap _ hC ΛC _ _ fun x => ?_)
  · rcases x with x | x
    · by_cases h : Sum.inl x ∈ L.curveA j
      · simp only [Sum.elim_inl, hpairB x h, if_pos h, Sum.map_inl, prod_copy_fst hP]
        split_ifs <;> simp [hAB, hAB' x h]
      · simp [hpairB' x h, h, hAB]
    · simp
  · rcases x with x | x
    · simp [hBC]
    · by_cases h : Sum.inr x ∈ L.curveA j
      · simp only [Sum.elim_inr, hpairC x h, if_pos h, Sum.map_inr, prod_copy_trd hR]
        split_ifs <;> simp [hCA, hCA' x h]
      · simp [hpairC' x h, h, hCA]

end TripleCode

end HandleCalculus

end
