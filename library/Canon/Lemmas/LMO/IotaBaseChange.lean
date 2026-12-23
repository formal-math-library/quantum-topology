import Canon.Jacobi.BaseChange
import Canon.Lemmas.LMO.Iota

/-!
# The map `ι_n` of Le, Murakami and Ohtsuki under a change of coefficients

A homomorphism `φ : R → S` of commutative algebras over the rationals carries the combinations of
graphs with coefficients in `R` to those with coefficients in `S`. It commutes with renaming the
legs, with the disjoint union and with the gluing of the legs, a circle without vertices that
counted `δ` counting `φ δ` afterwards; and it carries the elements `T_m` and `T_m^n` to the same
elements. So it carries the value of the formula for `ι_n` on a chord diagram, with a circle
counting `δ`, to its value with a circle counting `φ δ` (`LMO.baseChange_withLoop_of`).

For the polynomials over `R`, the variable as the value of a circle and the evaluation of the
polynomials at `-2n`, this says that the map `ι_n` is the map in which the circles without
vertices are kept, followed by the relation `O_n` of the source (`LMO.eval_withLoop_X`).
-/

noncomputable section

namespace Jacobi

namespace Space

variable {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
  {L M : Type*} [DecidableEq L] [DecidableEq M]

/-- The extension of the coefficients commutes with renaming the legs. -/
theorem baseChange_relabelLegs (e : L ≃ M) (x : Space R L) :
    baseChange φ M (relabelLegs R e x) = relabelLegs S e (baseChange φ L x) := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | hof n D => rw [relabelLegs_of, baseChange_of, baseChange_of, relabelLegs_of]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hx]

/-- The extension of the coefficients commutes with the disjoint union. -/
theorem baseChange_union (x : Space R L) (y : Space R M) :
    baseChange φ (L ⊕ M) (union R x y) = union S (baseChange φ L x) (baseChange φ M y) := by
  induction x using Space.induction_on with
  | h0 =>
    rw [map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero, LinearMap.zero_apply]
  | hadd x x' hx hx' =>
    rw [map_add, LinearMap.add_apply, map_add, map_add, map_add, LinearMap.add_apply, hx, hx']
  | hsmul r x hx =>
    rw [map_smul, LinearMap.smul_apply, map_smulₛₗ, map_smulₛₗ, map_smul, LinearMap.smul_apply,
      hx]
  | hof n D =>
    induction y using Space.induction_on with
    | h0 => rw [map_zero, map_zero, map_zero, map_zero]
    | hadd y y' hy hy' => rw [map_add, map_add, map_add, map_add, hy, hy']
    | hsmul r y hy => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hy]
    | hof m E => rw [union_of_of, baseChange_cls, baseChange_of, baseChange_of, union_of_of]

/-- The extension of the coefficients along `φ` commutes with the gluing of the legs, when a
circle without vertices that counted `δ` counts `φ δ` afterwards. -/
theorem baseChange_contract [Fintype L] (δ : R) (m : L → L) (hm : ∀ l, m (m l) = l)
    (x : Space R L) :
    baseChange φ {l : L // m l = l} (contract R δ m hm x) =
      contract S (φ δ) m hm (baseChange φ L x) := by
  induction x using Space.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | hof n D =>
    rw [contract_of, map_smulₛₗ, baseChange_cls, baseChange_of, contract_of, map_pow]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hx]

end Space

end Jacobi

namespace LMO

open Jacobi ChordDiagram

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (φ : R →+* S)

/-- The extension of the coefficients carries the element `T_m` to the element `T_m`. -/
theorem baseChange_tree (k : ℕ) : Space.baseChange φ (Fin (k + 2)) (tree R k) = tree S k := by
  unfold tree
  rw [map_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [map_smulₛₗ, Space.baseChange_cls, RingHom.map_rat_algebraMap]

/-- The extension of the coefficients carries the element `T_m` on a linearly ordered set of legs
to the same element. -/
theorem baseChange_treeOn (α : Type*) [Fintype α] [LinearOrder α] [DecidableEq α] :
    Space.baseChange φ α (forest.treeOn R α) = forest.treeOn S α := by
  unfold forest.treeOn
  split_ifs with h
  · rw [Space.baseChange_relabelLegs, baseChange_tree]
  · rw [map_zero]

/-- The extension of the coefficients carries the element `T_m^n` to the element `T_m^n`. -/
theorem baseChange_forest (n : ℕ) (α : Type) [Fintype α] [LinearOrder α] [DecidableEq α] :
    Space.baseChange φ α (forest R n α) = forest S n α := by
  induction n generalizing α with
  | zero =>
    rw [forest, forest]
    split_ifs with h
    · exact Space.baseChange_cls φ _
    · rw [map_zero]
  | succ n ih =>
    rw [forest, forest, map_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Space.baseChange_relabelLegs, Space.baseChange_union, baseChange_treeOn, ih]

/-- The extension of the coefficients carries the elements `T_m^n` for a list of circles, side by
side, to the same elements. -/
theorem baseChange_forestCircles (n : ℕ) (ms : List ℕ) :
    Space.baseChange φ (Fin ms.sum) (iota.forestCircles R n ms) = iota.forestCircles S n ms := by
  induction ms with
  | nil => exact Space.baseChange_cls φ _
  | cons m ms ih =>
    exact (Space.baseChange_relabelLegs φ (finSumFinEquiv (m := m) (n := ms.sum)) _).trans
      (congrArg (Space.relabelLegs S finSumFinEquiv)
        ((Space.baseChange_union φ (forest R n (Fin m)) (iota.forestCircles R n ms)).trans
          (congrArg₂ (fun x y => Space.union S x y) (baseChange_forest φ n (Fin m)) ih)))

/-- The extension of the coefficients along `φ` carries the value of the formula for `ι_n` on a
family of words, a circle without vertices counting `δ`, to its value with a circle counting
`φ δ`. -/
theorem baseChange_code (δ : R) (n : ℕ) {k : ℕ} (w : Fin k → List ℕ) :
    Space.baseChange φ Empty (iota.code R δ n w) = iota.code S (φ δ) n w := by
  unfold iota.code
  split_ifs with h
  · rw [Space.baseChange_relabelLegs, Space.baseChange_contract, baseChange_forestCircles]
  · rw [map_zero]

/-- The extension of the coefficients along `φ` carries the value on a chord diagram of the map
that the formula for `ι_n` induces when a circle without vertices counts `δ` to the value of the
map for which a circle counts `φ δ`. -/
theorem baseChange_withLoop_of (δ : R) (n k : ℕ) (D : OnCircles k) :
    Space.baseChange φ Empty (iota.withLoop R δ n k (ChordDiagram.Space.of R D)) =
      iota.withLoop S (φ δ) n k (ChordDiagram.Space.of S D) := by
  rw [iota_of, iota_of, iota.value, iota.value, map_smulₛₗ, RingHom.map_rat_algebraMap, map_sum]
  exact congrArg _ (Finset.sum_congr rfl fun w _ => baseChange_code φ δ n w)

/-- The map in which the circles without vertices are kept, followed by the relation `O_n`: with
polynomial coefficients and the variable `X` as the value of a circle without vertices, the map
that the formula for `ι_n` induces keeps every circle that arises as a factor `X`, and putting
`-2n` for `X` gives the map `ι_n`. -/
theorem eval_withLoop_X (R : Type*) [CommRing R] [Algebra ℚ R] (n k : ℕ) (D : OnCircles k) :
    Space.baseChange (Polynomial.evalRingHom (-2 * (n : R))) Empty
        (iota.withLoop (Polynomial R) Polynomial.X n k
          (ChordDiagram.Space.of (Polynomial R) D)) =
      iota R n k (ChordDiagram.Space.of R D) := by
  rw [baseChange_withLoop_of, Polynomial.coe_evalRingHom, Polynomial.eval_X]
  rfl

end LMO

end
