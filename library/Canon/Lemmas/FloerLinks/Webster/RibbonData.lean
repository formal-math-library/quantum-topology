/-
The data of the ribbon structure of Snyder and Tingley exist for every datum of finite type.
-/
import Canon.FoamCategories.Webster.Decategorification
import Canon.Lemmas.FoamCategories.Webster.LongestWords
import Canon.Lemmas.QuantumInvariant.WeightForm
import Canon.Lemmas.QuantumInvariant.WeightFormRing

/-!
# The data of the ribbon element of Snyder and Tingley

For a normalised Cartan datum of finite type and a reduced word `w` of the longest element, the
data `FoamCat.Webster.STData` exist: `D` is the determinant of the Cartan matrix, the root of `q`
is the variable, and the parity of a weight `x` is the total of the numbers read off `x` along
`w`.  On a dominant weight this total is `2ρ^∨(x)`, as no number is cut off at zero; on a simple
root `α_j` it is `2`, as the numbers add up to `α_j + α_k` for the simple root `α_k = -w₀ α_j`.

## Main results

* `FloerLinks.Webster.extremalTotal_eq_twoRhoCheck`: the total on a dominant weight.
* `FloerLinks.Webster.extremalTotal_simpleRoot`: the total on a simple root is `2`.
* `FloerLinks.Webster.nonempty_stData`: the data exist.
-/

open KLR.CupCap QuantumGroup

open scoped LaurentPolynomial

namespace FloerLinks.Webster

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- The simple reflection of the weight lattice as an additive map. -/
def reflectionHom (i : I) : (I → ℤ) →+ (I → ℤ) :=
  AddMonoidHom.mk' (C.simpleReflection i) fun x y => C.weightWord_add [i] x y

omit [DecidableEq I] in
/-- The additive reflection is the reflection. -/
@[simp]
theorem reflectionHom_apply (i : I) (x : I → ℤ) :
    reflectionHom C i x = C.simpleReflection i x :=
  rfl

/-- The coordinates on the simple roots of `x` minus its image along the word `w`: at each letter
`i` the value of the weight reached so far at `α_i^∨` is added in the place `i`. -/
def extremalCoords : List I → (I → ℤ) →+ (I → ℤ)
  | [] => 0
  | i :: w =>
    (AddMonoidHom.single (fun _ => ℤ) i).comp (Pi.evalAddMonoidHom (fun _ => ℤ) i) +
      (extremalCoords w).comp (reflectionHom C i)

variable [Fintype I]

/-- The sum of all the values read off a weight along a word. -/
def extremalTotal (w : List I) : (I → ℤ) →+ ℤ :=
  (∑ j : I, Pi.evalAddMonoidHom (fun _ => ℤ) j).comp (extremalCoords C w)

/-- The empty word has the total zero. -/
theorem extremalTotal_nil (x : I → ℤ) : extremalTotal C [] x = 0 := by
  simp [extremalTotal, extremalCoords]

/-- The total of a word with one more letter in front. -/
theorem extremalTotal_cons (i : I) (w : List I) (x : I → ℤ) :
    extremalTotal C (i :: w) x = x i + extremalTotal C w (C.simpleReflection i x) := by
  simp [extremalTotal, extremalCoords, Finset.sum_add_distrib,
    AddMonoidHom.finsetSum_apply]

/-- The coordinates of a word take a weight to its image. -/
theorem toWeight_extremalCoords : ∀ (w : List I) (x : I → ℤ),
    C.toWeight (extremalCoords C w x) = x - C.weightWord w.reverse x
  | [], x => by simp [extremalCoords, C.toWeight_zero, CartanDatum.weightWord_nil]
  | i :: w, x => by
    have h : (AddMonoidHom.single (fun _ => ℤ) i) (x i) = x i • (Pi.single i 1 : I → ℤ) := by
      rw [AddMonoidHom.single_apply, ← Pi.single_smul, smul_eq_mul, mul_one]
    simp only [extremalCoords, AddMonoidHom.add_apply, AddMonoidHom.comp_apply,
      Pi.evalAddMonoidHom_apply]
    rw [C.toWeight_add, h, C.toWeight_smul, C.toWeight_single, toWeight_extremalCoords w,
      List.reverse_cons, CartanDatum.weightWord_append, CartanDatum.weightWord_cons,
      CartanDatum.weightWord_nil]
    simp only [reflectionHom_apply, CartanDatum.simpleReflection]
    abel

variable {C}

/-- On a dominant weight the total along a reduced word is the sum of the exponents of its
extremal sequence: none of them is cut off at zero. -/
theorem extremalTotal_weightWord (hC : C.IsFiniteType) (μ : I → ℕ) :
    ∀ u v : List I, C.IsReducedWord (u ++ v) →
      extremalTotal C v (C.weightWord u.reverse fun i => (μ i : ℤ)) =
        (((extremalSequence C v (C.weightWord u.reverse fun i => (μ i : ℤ))).map Prod.snd).sum : ℕ)
  | u, [], _ => by simp [extremalTotal_nil, extremalSequence]
  | u, i :: v, h => by
    have h' : C.IsReducedWord ((u ++ [i]) ++ v) := by simpa using h
    have hr := CartanDatum.IsReducedWord.reverse C (CartanDatum.IsReducedWord.of_append_left C h')
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at hr
    have hpos : 0 ≤ C.weightWord u.reverse (fun i => (μ i : ℤ)) i := by
      have := (IntegrableModule.RootForm.extremalVector_cons C μ hC hr).2.1
      rwa [IntegrableModule.RootForm.extremalWeight_eq_foldr] at this
    have ih := extremalTotal_weightWord hC μ (u ++ [i]) v h'
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      CartanDatum.weightWord_cons] at ih
    rw [extremalTotal_cons, ih, extremalSequence, List.map_cons, List.sum_cons, Nat.cast_add,
      Int.toNat_of_nonneg hpos]

/-- On a dominant weight the total along a reduced word is `2ρ^∨`. -/
theorem extremalTotal_eq_twoRhoCheck (hC : C.IsFiniteType) {w : List I} (hw : C.IsReducedWord w)
    (μ : I → ℕ) : extremalTotal C w (fun i => (μ i : ℤ)) = twoRhoCheck C w μ :=
  extremalTotal_weightWord hC μ [] w hw

/-- The total of a simple root along a reduced word of the longest element is `2`. -/
theorem extremalTotal_simpleRoot (hC : C.IsFiniteType) {w : List I} (hw : C.IsLongestWord w)
    (j : I) : extremalTotal C w (C.simpleRoot j) = 2 := by
  obtain ⟨k, hk⟩ :=
    CartanDatum.IsLongestWord.exists_wordProd_single_eq C (CartanDatum.IsLongestWord.reverse C hw) j
  have h : extremalCoords C w (C.simpleRoot j) = Pi.single j 1 + Pi.single k 1 := by
    refine hC.toWeight_injective ?_
    have hjk := congrArg (fun f : I →₀ ℤ => C.toWeight f) hk
    simp only [CartanDatum.toWeight_wordProd, Finsupp.coe_neg, Finsupp.single_eq_pi_single,
      C.toWeight_neg, C.toWeight_single] at hjk
    rw [toWeight_extremalCoords, hjk, C.toWeight_add, C.toWeight_single, C.toWeight_single,
      sub_neg_eq_add]
  rw [extremalTotal, AddMonoidHom.comp_apply, h, map_add, AddMonoidHom.finsetSum_apply,
    AddMonoidHom.finsetSum_apply]
  simp

variable (C) in
/-- For a normalised Cartan datum of finite type and a reduced word of the longest element of the
Weyl group there are data of the ribbon structure of Snyder and Tingley. -/
theorem nonempty_stData (hC : C.IsFiniteType) (hN : C.IsNormalized) {w : List I}
    (hw : C.IsLongestWord w) : Nonempty (FoamCat.Webster.STData C hC hN w) := by
  let T : ℤ[T;T⁻¹]ˣ :=
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
      by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩
  refine ⟨⟨T ^ C.index,
    { denom := C.index
      denom_ne_zero := C.index_ne_zero hC
      form := AddMonoidHom.mk'
        (fun x => AddMonoidHom.mk' (C.scaledWeightForm x) (C.scaledWeightForm_add_right x))
        fun x x' => AddMonoidHom.ext (C.scaledWeightForm_add_left x x')
      form_symm := fun x y => C.scaledWeightForm_comm x y
      form_root := fun x i => C.scaledWeightForm_simpleRoot_right i x
      qRoot := T
      qRoot_zpow := rfl
      parity := (Int.castAddHom (ZMod 2)).comp (extremalTotal C w)
      parity_root := fun i => ?_ },
    rfl, fun _ _ => rfl, rfl, fun μ => ?_, hw⟩⟩
  · show ((extremalTotal C w (C.simpleRoot i) : ℤ) : ZMod 2) = 0
    rw [extremalTotal_simpleRoot hC hw]
    decide
  · show ((extremalTotal C w _ : ℤ) : ZMod 2) = _
    rw [extremalTotal_eq_twoRhoCheck hC hw.1, Int.cast_natCast]

end FloerLinks.Webster
