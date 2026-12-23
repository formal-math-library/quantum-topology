/-
The Drinfeld double of a finite group over a power series ring as a core subalgebra of itself:
its twist forms and their values on the universal invariants of the simplest bottom tangles.
-/
import Canon.Hadic.UniversalInvariant
import Canon.Lemmas.Diagram.BottomWords
import Canon.Lemmas.Hadic.GroupDouble
import Canon.Lemmas.Hadic.UniversalInvariant
import Canon.Lemmas.Hopf.UniversalInvariant

/-!
# The double of a finite group as a core subalgebra, and its twist forms

The first part of this file computes the maps and the forms of completed tensor powers on the
images of pure tensors, and the universal invariant of a word without beads.

The second part shows that the Drinfeld double `D(G)` of a finite group over the power series
ring `k⟦X⟧`, with its coproduct, its antipode, the universal R-matrix `R = ∑ δ_g ⊗ g` and the
balanced element `1`, is a core subalgebra of itself, and computes its twist forms and the
universal invariant of the arc with a positive curl.

## Main results

* `Hadic.completedPowerMap_toCompletion_tprod`, `Hadic.completedPowerForm_toCompletion_tprod`:
  the values on the image of a pure tensor.
* `Hadic.universalInvariant_nil`, `Hadic.universalInvariant_trivial_one`: the universal
  invariants of the empty bottom tangle and of the trivial bottom tangle with one component
  are `1`.
* `Hadic.GroupDouble.isCoreSubalgebra`: `D(G)` is a core subalgebra of itself.
* `Hadic.GroupDouble.isTwistForm_twistPos`, `Hadic.GroupDouble.isTwistForm_twistNeg`: the twist
  forms of `D(G)` are `T₊(y) = ∑ y(a, a⁻¹)` and `T₋(y) = ∑ y(a, a)`.
* `Hadic.GroupDouble.not_isClaspPresentation_neg`, `Hadic.GroupDouble.isClaspForm_neg_claspForm`:
  the families `c'` and `-c''` do not present the clasp element, although they are dual to each
  other for a form.
* `Hadic.GroupDouble.universalInvariant_kink`: in `D(G)` the universal invariant of the arc with
  a positive curl is the image of `∑ δ_a a`, the inverse of the ribbon element.
-/

open PowerSeries TensorProduct

namespace Hadic

section Power

variable (k : Type*) [CommRing k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
  {A' : Type*} [Ring A'] [Algebra k⟦X⟧ A']

/-- The map of completed tensor powers induced by `f` sends the image of `x₁ ⊗ ⋯ ⊗ xₙ` to the
image of `f x₁ ⊗ ⋯ ⊗ f xₙ`. -/
theorem completedPowerMap_toCompletion_tprod (n : ℕ) (f : A →ₗ[k⟦X⟧] A') (x : Fin n → A) :
    completedPowerMap k n f (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun i => f (x i)) := by
  rw [completedPowerMap, completionLinearMap_toCompletion, PiTensorProduct.map_tprod]

/-- The form `f₁ ⊗̂ ⋯ ⊗̂ fₙ` sends the image of `x₁ ⊗ ⋯ ⊗ xₙ` to the product of the `fᵢ xᵢ`. -/
theorem completedPowerForm_toCompletion_tprod {n : ℕ} (f : Fin n → A →ₗ[k⟦X⟧] k⟦X⟧)
    (x : Fin n → A) :
    completedPowerForm k f (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ x)) =
      ∏ i, f i (x i) := by
  rw [completedPowerForm, completionLinearLift_toCompletion, PiTensorProduct.lift.tprod]
  simp

/-- In order `0` the map of completed tensor powers induced by any linear map sends `1` to
`1`. -/
theorem completedPowerMap_zero_one (f : A →ₗ[k⟦X⟧] A') :
    completedPowerMap k 0 f (1 : completedPower k A 0) = 1 := by
  rw [← map_one (toCompletion k (⨂[k⟦X⟧] _ : Fin 0, A)), PiTensorProduct.one_def,
    completedPowerMap_toCompletion_tprod, ← map_one (toCompletion k (⨂[k⟦X⟧] _ : Fin 0, A')),
    PiTensorProduct.one_def]
  congr 3
  funext i
  exact i.elim0

/-- In order `0` the form of the empty family of forms sends `1` to `1`. -/
theorem completedPowerForm_zero_one (f : Fin 0 → A →ₗ[k⟦X⟧] k⟦X⟧) :
    completedPowerForm k f (1 : completedPower k A 0) = 1 := by
  rw [← map_one (toCompletion k (⨂[k⟦X⟧] _ : Fin 0, A)), PiTensorProduct.one_def,
    completedPowerForm_toCompletion_tprod]
  simp

/-- A linear map with a linear left inverse induces on completed tensor powers a map with a
left inverse. -/
theorem completedPowerMap_leftInverse (n : ℕ) (f : A →ₗ[k⟦X⟧] A') (g : A' →ₗ[k⟦X⟧] A)
    (h : ∀ x, g (f x) = x) :
    Function.LeftInverse (completedPowerMap k n g) (completedPowerMap k n f) := by
  have e : (completedPowerMap k n g).comp (completedPowerMap k n f) =
      completionLinearMap k (LinearMap.id : (⨂[k⟦X⟧] _ : Fin n, A) →ₗ[k⟦X⟧] _) :=
    completionLinearMap_unique k _ _ fun s => by
      rw [LinearMap.comp_apply, completedPowerMap, completedPowerMap,
        completionLinearMap_toCompletion, completionLinearMap_toCompletion, LinearMap.id_apply]
      congr 1
      induction s using PiTensorProduct.induction_on with
      | smul_tprod r x => simp [h]
      | add x y hx hy => simp [hx, hy]
  intro z
  rw [completionLinearMap_id] at e
  exact LinearMap.congr_fun e z

/-- For the whole algebra as a subalgebra the map of completed tensor powers induced by the
inclusion is injective. -/
theorem completedPowerMap_subalgebraTop_injective (n : ℕ) :
    Function.Injective (completedPowerMap k n (⊤ : Subalgebra k⟦X⟧ A).val.toLinearMap) :=
  (completedPowerMap_leftInverse k n _
    (Subalgebra.topEquiv (R := k⟦X⟧) (A := A)).symm.toLinearMap
    fun _ => Subtype.ext rfl).injective

/-- In order `1` the form `f` sends the image of `x` to `f x`. -/
theorem completedPowerForm_one_tprod (f : Fin 1 → A →ₗ[k⟦X⟧] k⟦X⟧) (x : A) :
    completedPowerForm k f (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => x)) =
      f 0 x := by
  rw [completedPowerForm_toCompletion_tprod]
  simp

/-- The product of beads written with an explicit list of slots and an explicit number of
slots. -/
private theorem beadProduct_eq_of_slots_aux (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) {n : ℕ} {code : List (List Diagram.Sliced.Bead)}
    {slots : List (ℕ × Diagram.Sliced.Bead)} {N : ℕ}
    (h : Hopf.beadSlots code = slots) (hN : slots.length = N) :
    beadProduct k S R g n code =
      completionLinearMap k (PiTensorProduct.lift (Hopf.beadMul k⟦X⟧ S n N slots))
        (List.ofFn (slotElement k R (Ring.inverse R) g (Ring.inverse g) N slots)).prod := by
  subst h; subst hN; rfl

/-- The universal invariant of a word without beads is `1`. -/
theorem universalInvariant_of_beadSlots_eq_nil (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A)
    (g : A) {w : List (List Diagram.Elementary)} {n : ℕ}
    (h : Hopf.beadSlots (Diagram.Sliced.bottomBeads w n) = []) :
    beadProduct k S R g n
      (Diagram.Sliced.bottomBeads w n) = 1 := by
  rw [beadProduct_eq_of_slots_aux k S R g h rfl]
  simp only [List.ofFn_zero, List.prod_nil]
  rw [← map_one (toCompletion k _), completionLinearMap_toCompletion, PiTensorProduct.one_def]
  simp [Hopf.beadMul, MultilinearMap.mkPiAlgebraFin_apply]

/-- The universal invariant of the empty bottom tangle is `1`. -/
theorem universalInvariant_nil (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 0
      (Diagram.Sliced.bottomBeads [] 0) = 1 :=
  universalInvariant_of_beadSlots_eq_nil k S R g (by decide)

/-- The universal invariant of the trivial bottom tangle with one component is `1`. -/
theorem universalInvariant_trivial_one (S : A →ₗ[k⟦X⟧] A) (R : completedTensor k A A) (g : A) :
    beadProduct k S R g 1
      (Diagram.Sliced.bottomBeads (Diagram.Sliced.BottomWord.trivial 1) 1) = 1 :=
  universalInvariant_of_beadSlots_eq_nil k S R g (by decide)

/-- The unit of `B^{⊗̂ 0}` is sent to the universal invariant of the empty bottom tangle. -/
theorem completedPowerMap_one_eq_universalInvariant_nil (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) (g : A) (B : Subalgebra k⟦X⟧ A) :
    completedPowerMap k 0 B.val.toLinearMap (1 : completedPower k B 0) =
      beadProduct k S R g 0
      (Diagram.Sliced.bottomBeads [] 0) := by
  rw [completedPowerMap_zero_one, universalInvariant_nil]

/-- The image of `1` in `B^{⊗̂ 1}` is sent to the universal invariant of the trivial bottom
tangle with one component. -/
theorem completedPowerMap_one_eq_universalInvariant_trivial_one (S : A →ₗ[k⟦X⟧] A)
    (R : completedTensor k A A) (g : A) (B : Subalgebra k⟦X⟧ A) :
    completedPowerMap k 1 B.val.toLinearMap
        (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 => (1 : B))) =
      beadProduct k S R g 1
      (Diagram.Sliced.bottomBeads (Diagram.Sliced.BottomWord.trivial 1) 1) := by
  rw [completedPowerMap_toCompletion_tprod, universalInvariant_trivial_one,
    ← map_one (toCompletion k (⨂[k⟦X⟧] _ : Fin 1, A)), PiTensorProduct.one_def]
  rfl

end Power

namespace GroupDouble

open HopfAlgebra

variable (k : Type) [CommRing k] (G : Type) [Group G] [Fintype G] [DecidableEq G]

attribute [local instance] GroupDouble.isAdicComplete

/-- The clasp element of the double `D(G)` is presented by the two families
`c'(a, b) = δ_{b⁻¹} a⁻¹` and `c''(a, b) = δ_a b`. -/
theorem isClaspPresentation :
    IsClaspPresentation k (antipode k⟦X⟧) (rMatrix k G)
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) (claspLeft k G)
      (claspRight k G) where
  hasSum := hasSum_clasp k G
  isTopologicalBasis_left := isTopologicalBasis_claspLeft k G
  isTopologicalBasis_right := isTopologicalBasis_claspRight k G
  isZeroConvergent_left := isZeroConvergent_of_finite k _
  isZeroConvergent_right := isZeroConvergent_of_finite k _

/-- The double `D(G)` of a finite group over `k⟦X⟧` is a core subalgebra of itself, for its
coproduct, its antipode, its universal R-matrix `∑ δ_g ⊗̂ g` and the balanced element `1`. -/
theorem isCoreSubalgebra :
    IsCoreSubalgebra k (comul k G) (antipode k⟦X⟧) (rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) where
  isTopologicallyFree := isTopologicallyFree_top k G
  comul_mem := fun _ _ => completedTensorMap_top_val_surjective k _
  antipode_mem := fun _ _ => Algebra.mem_top
  exists_antipode_eq := fun x _ =>
    ⟨antipode k⟦X⟧ x, Algebra.mem_top, HopfAlgebra.GroupDouble.antipode_antipode x⟩
  adjoint_mem := fun _ _ _ => Algebra.mem_top
  rMatrix_mem := rMatrix_mem_closure k G
  balanced_mem := by
    intro n
    exact ⟨1, (Algebra.mem_top : (1 : HopfAlgebra.GroupDouble k⟦X⟧ G) ∈
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))), 0, by rw [sub_self, smul_zero]⟩
  exists_presentation := ⟨G × G, claspLeft k G, claspRight k G, isClaspPresentation k G⟩

/-- The form `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)` is the clasp form of `D(G)` for the two
families. -/
theorem isClaspForm_claspForm :
    IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) (claspLeft k G)
      (claspRight k G) (claspForm k G) :=
  ⟨fun x a y b hx _ hy => hasSum_claspForm k G x a y b hx hy, exists_hasSum_claspRight k G⟩

/-- The form `y ↦ ∑ y(a, a⁻¹)` is the twist form `T₊` of `D(G)`: the pairing with the ribbon
element `∑ S(R₁) R₂ = ∑ δ_a a⁻¹`. -/
theorem isTwistForm_twistPos
    (hB : IsCoreSubalgebra k (comul k G) (antipode k⟦X⟧) (rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    IsTwistForm k hB (claspLeft k G) (claspRight k G) 1 (twistPos k G) := by
  have e : twistElement k (antipode k⟦X⟧) (rMatrix k G) (1 : HopfAlgebra.GroupDouble k⟦X⟧ G) 1 =
      HopfAlgebra.GroupDouble.ribbonElement k⟦X⟧ G := by
    rw [twistElement, if_pos rfl, ribbonFormula, rMatrix, completionLinearLift_toCompletion,
      lift_antipode_mul_rMatrix]
  refine ⟨isClaspPresentation k G, existsUnique_hasSum_claspRight k G, claspForm k G,
    isClaspForm_claspForm k G, ?_⟩
  rw [← claspForm_ribbonElement k G (e ▸ hB.twistElement_mem_closure k 1)]
  exact congrArg (claspForm k G) (Subtype.ext e.symm)

/-- The form `y ↦ ∑ y(a, a)` is the twist form `T₋` of `D(G)`: the pairing with the inverse
`∑ R₂ R₁ = ∑ δ_a a` of the ribbon element. -/
theorem isTwistForm_twistNeg
    (hB : IsCoreSubalgebra k (comul k G) (antipode k⟦X⟧) (rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
    IsTwistForm k hB (claspLeft k G) (claspRight k G) (-1) (twistNeg k G) := by
  have e : twistElement k (antipode k⟦X⟧) (rMatrix k G) (1 : HopfAlgebra.GroupDouble k⟦X⟧ G)
      (-1) = HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G := by
    rw [twistElement, if_neg (by decide), ribbonInverse, rMatrix,
      completionLinearLift_toCompletion, lift_flip_mul_rMatrix]
  refine ⟨isClaspPresentation k G, existsUnique_hasSum_claspRight k G, claspForm k G,
    isClaspForm_claspForm k G, ?_⟩
  rw [← claspForm_ribbonElementInv k G (e ▸ hB.twistElement_mem_closure k (-1))]
  exact congrArg (claspForm k G) (Subtype.ext e.symm)

/-- The twist form of `D(G)` for a sign: `T₊` for the sign `1` and `T₋` for the sign `-1`. -/
theorem isTwistForm_ite
    (hB : IsCoreSubalgebra k (comul k G) (antipode k⟦X⟧) (rMatrix k G) 1
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) (s : ℤˣ) :
    IsTwistForm k hB (claspLeft k G) (claspRight k G) s
      (if s = 1 then twistPos k G else twistNeg k G) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact isTwistForm_twistPos k G hB
  · exact isTwistForm_twistNeg k G hB

/-- The opposite of the form `⟨x, y⟩ = ∑ x(a, b) y(b⁻¹, a⁻¹)` is the clasp form of `D(G)` for the
families `c'` and `-c''`: these two families are dual to each other for it. -/
theorem isClaspForm_neg_claspForm :
    IsClaspForm k (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) (claspLeft k G)
      (fun p => -claspRight k G p) (-claspForm k G) where
  hasSum_apply := fun x a y b hx _ hy => by
    have hx' : HasSum k (fun i => (-a) i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G))
        (x : HopfAlgebra.GroupDouble k⟦X⟧ G) := by
      have e : (fun i => (-a) i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G)) =
          fun i => a i • ((-claspRight k G i : (⊤ : Subalgebra k⟦X⟧
            (HopfAlgebra.GroupDouble k⟦X⟧ G))) : HopfAlgebra.GroupDouble k⟦X⟧ G) :=
        funext fun i => by
          rw [Pi.neg_apply, neg_smul, NegMemClass.coe_neg, smul_neg]
      rw [e]
      exact hx
    have h := (hasSum_claspForm k G x (-a) y b hx' hy).neg k
    have e2 : (-fun i => (-a) i * b i) = fun i => a i * b i :=
      funext fun i => by rw [Pi.neg_apply, Pi.neg_apply, neg_mul, neg_neg]
    rw [e2] at h
    exact h
  exists_hasSum := fun x => by
    obtain ⟨a, ha⟩ := exists_hasSum_claspRight k G x
    refine ⟨-a, ?_⟩
    have e : (fun i => (-a) i • ((-claspRight k G i : (⊤ : Subalgebra k⟦X⟧
        (HopfAlgebra.GroupDouble k⟦X⟧ G))) : HopfAlgebra.GroupDouble k⟦X⟧ G)) =
        fun i => a i • (claspRight k G i : HopfAlgebra.GroupDouble k⟦X⟧ G) :=
      funext fun i => by
        rw [Pi.neg_apply, neg_smul, NegMemClass.coe_neg, smul_neg, neg_neg]
    rw [e]
    exact ha

omit [Group G] in
/-- The coordinate of `δ_a b` at the element `δ_c d` of the basis is `1` when `(a, b) = (c, d)`
and `0` otherwise. -/
private theorem coord_single_aux (a b : G) (p : G × G) :
    (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord p (HopfAlgebra.GroupDouble.single k⟦X⟧ a b) =
      if (a, b) = p then 1 else 0 := by
  rw [HopfAlgebra.GroupDouble.single, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- The families `c'` and `-c''` do not present the clasp element of `D(G)` over a ring in which
`2` is not zero: the sum of the tensors `c'(a, b) ⊗̂ (-c''(a, b))` is the opposite of the clasp
element, and the tensor square of the coordinate at `δ_1 1` takes the value `1` at the clasp
element. -/
theorem not_isClaspPresentation_neg (h2 : (2 : k) ≠ 0) :
    ¬ IsClaspPresentation k (antipode k⟦X⟧) (rMatrix k G)
      (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)) (claspLeft k G)
      (fun p => -claspRight k G p) := by
  intro h
  have h1 : HasSum k (-fun p : G × G => tmul k
      (claspLeft k G p : HopfAlgebra.GroupDouble k⟦X⟧ G)
      (claspRight k G p : HopfAlgebra.GroupDouble k⟦X⟧ G))
      (claspElement k (antipode k⟦X⟧) (rMatrix k G)) := by
    have e : (-fun p : G × G => tmul k (claspLeft k G p : HopfAlgebra.GroupDouble k⟦X⟧ G)
        (claspRight k G p : HopfAlgebra.GroupDouble k⟦X⟧ G)) =
        fun p => tmul k (claspLeft k G p : HopfAlgebra.GroupDouble k⟦X⟧ G)
          ((-claspRight k G p : (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))) :
            HopfAlgebra.GroupDouble k⟦X⟧ G) :=
      funext fun p => by
        rw [Pi.neg_apply, NegMemClass.coe_neg, tmul, tmul, TensorProduct.tmul_neg, map_neg]
    rw [e]
    exact h.hasSum
  have h3 : claspElement k (antipode k⟦X⟧) (rMatrix k G) =
      -claspElement k (antipode k⟦X⟧) (rMatrix k G) := h1.unique k ((hasSum_clasp k G).neg k)
  have h4 : completedTensorForm k
      ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G)))
      ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G)))
      (claspElement k (antipode k⟦X⟧) (rMatrix k G)) = 1 := by
    refine (((hasSum_clasp k G).map k (completedTensorForm k
      ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G)))
      ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G))))).unique k
        (hasSum_sum k _)).trans ?_
    rw [Finset.sum_eq_single ((1 : G), (1 : G))]
    · rw [completedTensorForm_tmul]
      change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G))
          (HopfAlgebra.GroupDouble.single k⟦X⟧ (1 : G)⁻¹ (1 : G)⁻¹) *
        (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G))
          (HopfAlgebra.GroupDouble.single k⟦X⟧ (1 : G) (1 : G)) = 1
      rw [coord_single_aux, coord_single_aux, inv_one, if_pos rfl, mul_one]
    · intro p _ hp
      rw [completedTensorForm_tmul]
      change (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G))
          (HopfAlgebra.GroupDouble.single k⟦X⟧ p.2⁻¹ p.1⁻¹) *
        (HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G))
          (HopfAlgebra.GroupDouble.single k⟦X⟧ p.1 p.2) = 0
      rw [coord_single_aux k G p.1 p.2, if_neg hp, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  have h6 := congrArg (completedTensorForm k
    ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G)))
    ((HopfAlgebra.GroupDouble.basis k⟦X⟧ G).coord ((1 : G), (1 : G)))) h3
  rw [map_neg, h4] at h6
  have h7 : (2 : k⟦X⟧) = 0 := by linear_combination h6
  have h8 := congrArg (constantCoeff (R := k)) h7
  rw [map_ofNat, map_zero] at h8
  exact h2 h8

/-- The form `T₊` of `D(G)` takes the value `1` at the unit. -/
theorem twistPos_one : twistPos k G 1 = 1 := by
  rw [twistPos_apply]
  simp [HopfAlgebra.GroupDouble.one_apply]

/-- The form `T₋` of `D(G)` takes the value `1` at the unit. -/
theorem twistNeg_one : twistNeg k G 1 = 1 := by
  rw [twistNeg_apply]
  simp [HopfAlgebra.GroupDouble.one_apply]

/-- The form `T₊` of `D(G)` takes at `∑ δ_a a` the number of the elements of `G` that are their
own inverses. -/
theorem twistPos_ribbonElementInv :
    twistPos k G ⟨HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G, Algebra.mem_top⟩ =
      ((Finset.univ.filter fun a : G => a⁻¹ = a).card : k⟦X⟧) := by
  rw [twistPos_apply]
  simp [HopfAlgebra.GroupDouble.ribbonElementInv_apply]

/-- The form `T₋` of `D(G)` takes at `∑ δ_a a` the order of `G`. -/
theorem twistNeg_ribbonElementInv :
    twistNeg k G ⟨HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G, Algebra.mem_top⟩ =
      (Fintype.card G : k⟦X⟧) := by
  rw [twistNeg_apply]
  simp [HopfAlgebra.GroupDouble.ribbonElementInv_apply]

/-- In the double `D(G)`, with the antipode `S` and `R = ∑ δ_g ⊗ g`, the sum `∑ S(R₁) S(R₂)` is
`∑ δ_a a`, the inverse of the ribbon element. -/
theorem kinkMap_rMatrix :
    Hopf.kinkMap k⟦X⟧ (1 : HopfAlgebra.GroupDouble k⟦X⟧ G)
        (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G) =
      HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G := by
  simp only [HopfAlgebra.GroupDouble.rMatrix, map_sum, Hopf.kinkMap_tmul,
    HopfAlgebra.GroupDouble.antipode_single, HopfAlgebra.GroupDouble.antipode_ofGroup, mul_one,
    inv_one, HopfAlgebra.GroupDouble.single_mul_ofGroup, one_mul,
    HopfAlgebra.GroupDouble.ribbonElementInv]
  exact Fintype.sum_equiv (Equiv.inv G) _ _ fun g => by simp

/-- In the double `D(G)` the universal invariant of the arc with a positive curl is the image of
`∑ δ_a a`, the inverse of the ribbon element. -/
theorem universalInvariant_kink :
    beadProduct k (antipode k⟦X⟧) (rMatrix k G) (1 : HopfAlgebra.GroupDouble k⟦X⟧ G) 1
      (Diagram.Sliced.bottomBeads Diagram.Sliced.BottomWord.kink 1) =
      toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
        HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G) := by
  have hslots : Hopf.beadSlots (Diagram.Sliced.bottomBeads Diagram.Sliced.BottomWord.kink 1) =
      [(0, Sum.inl ((1, 1), false, false, true)), (0, Sum.inr true),
        (0, Sum.inl ((1, 1), true, false, true))] := by decide
  rw [rMatrix, beadProduct_toCompletion k HopfAlgebra.GroupDouble.isUnit_rMatrix,
    Hopf.beadProduct_eq_of_slots hslots rfl]
  have h := Hopf.lift_beadMul_kink (HopfAlgebra.GroupDouble.rMatrix k⟦X⟧ G)
    (Ring.inverse (1 : HopfAlgebra.GroupDouble k⟦X⟧ G))
  simp only [Hopf.slotElement, List.ofFn_succ, Hopf.secondLegSlot, List.findIdx_cons]
  simp
  rw [Ring.inverse_one, Pi.mulSingle_one] at h
  rw [h, Hopf.singleAlgHom_fin_one, kinkMap_rMatrix]

/-- The image of `∑ δ_a a` in `⊤^{⊗̂ 1}` is sent to the universal invariant of the arc with a
positive curl. -/
theorem completedPowerMap_ribbonElementInv_eq_universalInvariant_kink :
    completedPowerMap k 1
        (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G)).val.toLinearMap
        (toCompletion k _ (PiTensorProduct.tprod k⟦X⟧ fun _ : Fin 1 =>
          (⟨HopfAlgebra.GroupDouble.ribbonElementInv k⟦X⟧ G, Algebra.mem_top⟩ :
            (⊤ : Subalgebra k⟦X⟧ (HopfAlgebra.GroupDouble k⟦X⟧ G))))) =
      beadProduct k (antipode k⟦X⟧) (rMatrix k G) (1 : HopfAlgebra.GroupDouble k⟦X⟧ G) 1
      (Diagram.Sliced.bottomBeads Diagram.Sliced.BottomWord.kink 1) := by
  rw [completedPowerMap_toCompletion_tprod, universalInvariant_kink]
  rfl

end GroupDouble

end Hadic
