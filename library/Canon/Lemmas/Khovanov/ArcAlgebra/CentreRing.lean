import Canon.Lemmas.Khovanov.ArcAlgebra.ToriSphere

/-!
# The centre of the arc algebra is the cohomology ring of the Springer fibre

A ring on the functions of the labellings with the contraction product and the unit of the
corners has as centre the cohomology ring of the `(n, n)` Springer fibre, degree by degree.
-/

open scoped Classical
open AlgebraicTopology

noncomputable section

namespace KhovanovArc

variable {n : ℕ} {H : Type*} [Ring H] [Fintype (CrossinglessMatching n)]
  (φ : H ≃+ (Generator (vertical n) (verticalState n) → ℤ))
  (hmul : ∀ x y, φ (x * y) = leftMul (vertical n) (verticalState n) (φ x) (φ y))

include hmul in
/-- A central element is the diagonal of a compatible family. -/
theorem exists_diagonal_eq_of_center (x : Subring.center H) :
    ∃ u ∈ _root_.ArcAlgebra.compatibleFamilies ℤ (DualNumber ℤ) n,
      _root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u = toArc (φ x) :=
  (leftMul_comm_iff (φ x)).1 fun y => by
    rw [← φ.apply_symm_apply y, ← hmul, ← hmul, Subring.mem_center_iff.1 x.2 (φ.symm y)]

include hmul in
/-- An element with the diagonal of a compatible family as image is central. -/
theorem mem_center_of_diagonal_eq
    (u : _root_.ArcAlgebra.compatibleFamilies ℤ (DualNumber ℤ) n) :
    φ.symm (toArc.symm (_root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u.1)) ∈
      Subring.center H := by
  refine Subring.mem_center_iff.2 fun g => φ.injective ?_
  rw [hmul, hmul]
  refine ((leftMul_comm_iff _).2 ⟨u.1, u.2, ?_⟩ (φ g)).symm
  rw [φ.apply_symm_apply, toArc.apply_symm_apply]

/-- The family of a central element. -/
def centreFamily :
    Subring.center H ≃+* _root_.ArcAlgebra.compatibleFamilies ℤ (DualNumber ℤ) n where
  toFun x := ⟨fun a => _root_.ArcAlgebra.component a a (toArc (φ x)), by
    obtain ⟨u, hu, h⟩ := exists_diagonal_eq_of_center φ hmul x
    simpa only [← h, _root_.ArcAlgebra.component_diagonal] using hu⟩
  invFun u :=
    ⟨φ.symm (toArc.symm (_root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n u.1)),
      mem_center_of_diagonal_eq φ hmul u⟩
  left_inv x := by
    obtain ⟨u, -, h⟩ := exists_diagonal_eq_of_center φ hmul x
    refine Subtype.ext ?_
    show φ.symm (toArc.symm (_root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n
      fun a => _root_.ArcAlgebra.component a a (toArc (φ x)))) = x
    rw [show (fun a => _root_.ArcAlgebra.component a a (toArc (φ x))) = u from funext fun a => by
      rw [← h, _root_.ArcAlgebra.component_diagonal], h, toArc.symm_apply_apply,
      φ.symm_apply_apply]
  right_inv u := Subtype.ext (funext fun a => by
    simp only [AddEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      _root_.ArcAlgebra.component_diagonal])
  map_mul' x y := by
    obtain ⟨u, -, hx⟩ := exists_diagonal_eq_of_center φ hmul x
    obtain ⟨v, -, hy⟩ := exists_diagonal_eq_of_center φ hmul y
    refine Subtype.ext (funext fun a => ?_)
    simp only [Subalgebra.coe_mul, Subring.coe_mul, Pi.mul_apply, hmul,
      toArc_leftMul (Or.inl (eq_zero_of_toArc_eq_diagonal hx)), ← hx, ← hy,
      _root_.ArcAlgebra.mul_diagonal, _root_.ArcAlgebra.component_diagonal]
  map_add' x y := Subtype.ext (funext fun a => by simp)

/-- The diagonal element of the family of a central element is that element. -/
theorem diagonal_centreFamily (x : Subring.center H) :
    _root_.ArcAlgebra.diagonal ℤ (DualNumber ℤ) n (centreFamily φ hmul x).1 = toArc (φ x) := by
  obtain ⟨u, -, h⟩ := exists_diagonal_eq_of_center φ hmul x
  rw [show (centreFamily φ hmul x).1 = u from funext fun a => by
    simp [centreFamily, ← h, _root_.ArcAlgebra.component_diagonal]]
  exact h

omit [Fintype (CrossinglessMatching n)] in
include hmul in
/-- The centre is the cohomology ring of the Springer fibre, degree by degree. -/
theorem exists_centre_ringEquiv :
    ∃ e : Subring.center H ≃+*
        DirectSum ℕ fun i => singularCohomologyB ℤ
          (Khovanov.SpringerFibre (Khovanov.twoBlockNilpotent n)) ℤ i,
      ∀ (k : ℤ) (x : Subring.center H),
        (∀ g, φ x g ≠ 0 → Generator.degree g = k) ↔
          ∀ i : ℕ, (i : ℤ) ≠ k → e x i = 0 := by
  have : Fintype (CrossinglessMatching n) := Fintype.ofEquiv _ Matching.equivCrossingless
  obtain ⟨e, he⟩ := Khovanov.SpringerFibre.exists_algEquiv_springerFibre (n := n)
  exact ⟨(centreFamily φ hmul).trans e.toRingEquiv, fun k x =>
    he _ _ (diagonal_centreFamily φ hmul x) k⟩

end KhovanovArc
