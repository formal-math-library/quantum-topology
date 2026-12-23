/-
Ribbon elements of a quasitriangular Hopf algebra: equivalent forms of the definition, the
balancing element, factorizability.
-/
import Canon.Lemmas.Hopf.Drinfeld
import Canon.Lemmas.Hopf.Contraction
import Canon.Hopf.Ribbon
import Canon.Hopf.QuantumTrace

/-!
# Ribbon elements, the balancing element and factorizability

Let `R` be a universal R-matrix of a Hopf algebra `A`, with Drinfeld element `u`.

* Among the conditions on a ribbon element `v` (invertible, central, `v² = u S(u)`, `S(v) = v`,
  `ε(v) = 1`, `Δ(v) R₂₁ R = v ⊗ v`) some follow from the others:
  `Hopf.IsUniversalRMatrix.isRibbonElement_of_antipode_eq` needs only invertible, central, the
  coproduct and `S(v) = v`;
  `Hopf.isRibbonElement_iff_central` drops invertibility.
* `Hopf.isRibbonElement_one_iff`: `1` is a ribbon element exactly when `R` is triangular.
* `Hopf.IsUniversalRMatrix.isRibbonElement_drinfeldElement`: `u` is a ribbon element when it is
  central and `S(u) = u`.
* `Hopf.IsRibbonElement.isPivotalElem_balancingElement`: the balancing element `g = u v⁻¹` is
  group-like and `S²(x) = g x g⁻¹`.
* `Hopf.isFactorizable_iff_exists_basis`: a universal R-matrix `R` is factorizable exactly
  when `R₂₁ R = ∑ bᵢ ⊗ b'ᵢ` for two bases `b`, `b'` of `A`, when `A` has a finite basis.
* `Hopf.IsRibbonElement.isSphericalElem_balancingElement`: a ribbon Hopf algebra is spherical,
  that is, the balancing element is a spherical element (Barrett–Westbury, Example 6.2 (2)).
  It rests on `S(u) = ∑ α S(β)` (`Hopf.IsUniversalRMatrix.antipode_drinfeldElement`).
-/

open TensorProduct HopfAlgebra

namespace Hopf

variable {k : Type*} {A : Type*} [CommRing k] [Ring A] [HopfAlgebra k A]

/-! ### Generalities -/

/-- The inverse of a central unit is central. -/
theorem ringInverse_central {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v) (x : A) :
    Ring.inverse v * x = x * Ring.inverse v := by
  calc Ring.inverse v * x = Ring.inverse v * x * (v * Ring.inverse v) := by
        rw [Ring.mul_inverse_cancel v hv, mul_one]
    _ = Ring.inverse v * (v * x) * Ring.inverse v := by rw [hc x]; simp only [mul_assoc]
    _ = x * Ring.inverse v := by rw [← mul_assoc, Ring.inverse_mul_cancel v hv, one_mul]

/-- The antipode maps units to units. -/
theorem isUnit_antipode {x : A} (hx : IsUnit x) : IsUnit (antipode k x) := by
  obtain ⟨y, hxy, hyx⟩ := isUnit_iff_exists.mp hx
  refine isUnit_iff_exists.mpr ⟨antipode k y, ?_, ?_⟩
  · rw [← antipode_mul_antidistrib, hyx, antipode_one]
  · rw [← antipode_mul_antidistrib, hxy, antipode_one]

/-- The antipode commutes with the inverse of a unit. -/
theorem antipode_ringInverse {x : A} (hx : IsUnit x) :
    antipode k (Ring.inverse x) = Ring.inverse (antipode k x) := by
  have h1 : antipode k (Ring.inverse x) * antipode k x = 1 := by
    rw [← antipode_mul_antidistrib, Ring.mul_inverse_cancel x hx, antipode_one]
  calc antipode k (Ring.inverse x)
      = antipode k (Ring.inverse x) * (antipode k x * Ring.inverse (antipode k x)) := by
        rw [Ring.mul_inverse_cancel _ (isUnit_antipode hx), mul_one]
    _ = Ring.inverse (antipode k x) := by rw [← mul_assoc, h1, one_mul]

/-- The flip of `A ⊗ A` exchanges `ε ⊗ id` and `id ⊗ ε`. -/
theorem counitLeft_comm (X : A ⊗[k] A) :
    counitLeft k A (TensorProduct.comm k A A X) = counitRight k A X := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

/-- `R₂₁ R` is invertible for a universal R-matrix `R`. -/
theorem IsUniversalRMatrix.isUnit_comm_mul {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsUnit (TensorProduct.comm k A A R * R) :=
  (hR.isUnit.map (Algebra.TensorProduct.comm k A A)).mul hR.isUnit

/-- If `v` is central in `A` then `v ⊗ v` is central in `A ⊗ A`. -/
theorem tmul_self_central {v : A} (hc : ∀ x : A, v * x = x * v) (X : A ⊗[k] A) :
    (v ⊗ₜ[k] v) * X = X * (v ⊗ₜ[k] v) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul, hc]
  | add x y hx hy => simp only [mul_add, add_mul, hx, hy]

/-! ### Redundancies among the axioms of a ribbon element -/

/-- A central element whose square is `u S(u)`, for the Drinfeld element `u` of a universal
R-matrix, is invertible. -/
theorem IsUniversalRMatrix.isUnit_of_sq {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) {v : A}
    (hc : ∀ x : A, v * x = x * v)
    (hsq : v * v = drinfeldElement k R * antipode k (drinfeldElement k R)) : IsUnit v := by
  have hw : IsUnit (v * v) := by
    rw [hsq]; exact hR.isUnit_drinfeldElement.mul (isUnit_antipode hR.isUnit_drinfeldElement)
  obtain ⟨w, h1, h2⟩ := isUnit_iff_exists.mp hw
  refine isUnit_iff_exists.mpr ⟨v * w, by rw [← mul_assoc, h1], ?_⟩
  rw [mul_assoc, ← hc, ← mul_assoc, h1]

/-- If `Δ(v) R₂₁ R = v ⊗ v` for an invertible `v` and a universal R-matrix `R`, then
`ε(v) = 1`. -/
theorem IsUniversalRMatrix.counit_eq_one_of_comul_mul {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    Coalgebra.counit (R := k) v = 1 := by
  have h := congrArg (counitLeft k A) hΔ
  rw [map_mul, map_mul, counitLeft_comul, counitLeft_comm, hR.counitRight_eq_one,
    hR.counitLeft_eq_one, mul_one, mul_one, counitLeft_tmul] at h
  have h1 : (1 : A) = Coalgebra.counit (R := k) v • (1 : A) := by
    calc (1 : A) = v * Ring.inverse v := (Ring.mul_inverse_cancel v hv).symm
      _ = (Coalgebra.counit (R := k) v • v) * Ring.inverse v := by rw [← h]
      _ = Coalgebra.counit (R := k) v • (1 : A) := by
        rw [smul_mul_assoc, Ring.mul_inverse_cancel v hv]
  have h2 := congrArg (Coalgebra.counit (R := k)) h1
  rw [map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one] at h2
  exact h2.symm

/-- For a universal R-matrix `R` with Drinfeld element `u` and an invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`, the element `u v⁻¹` is group-like. -/
theorem IsUniversalRMatrix.isGroupLikeElem_balancingElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    IsGroupLikeElem k (balancingElement k R v) := by
  have h1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hv
  have h2 : Ring.inverse v * v = 1 := Ring.inverse_mul_cancel v hv
  have hε : Coalgebra.counit (R := k) (Ring.inverse v) = 1 := by
    have := congrArg (Coalgebra.counit (R := k)) h1
    rwa [Bialgebra.counit_mul, hR.counit_eq_one_of_comul_mul hv hΔ, one_mul,
      Bialgebra.counit_one] at this
  have hQ : TensorProduct.comm k A A R * R =
      Coalgebra.comul (R := k) (Ring.inverse v) * (v ⊗ₜ[k] v) := by
    rw [← hΔ, ← mul_assoc, ← Bialgebra.comul_mul, h2, Bialgebra.comul_one, one_mul]
  refine ⟨by rw [balancingElement, Bialgebra.counit_mul, hR.counit_drinfeldElement, hε,
    one_mul], ?_⟩
  have h3 : Coalgebra.comul (R := k) (balancingElement k R v) * (v ⊗ₜ[k] v) =
      drinfeldElement k R ⊗ₜ[k] drinfeldElement k R := by
    rw [balancingElement, Bialgebra.comul_mul, mul_assoc, ← hQ, hR.comul_drinfeldElement_mul]
  have h4 := congrArg (· * (Ring.inverse v ⊗ₜ[k] Ring.inverse v)) h3
  simp only [mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, h1] at h4
  rw [← Algebra.TensorProduct.one_def, mul_one] at h4
  exact h4

/-- For a universal R-matrix `R` with Drinfeld element `u` and a central invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`, conjugation by `g = u v⁻¹` is the square of the antipode. -/
theorem IsUniversalRMatrix.isPivotalElem_balancingElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    IsPivotalElem k (balancingElement k R v) := by
  have hg := hR.isGroupLikeElem_balancingElement hv hΔ
  refine ⟨hg, fun x => ?_⟩
  have h5 : antipode k (antipode k x) * balancingElement k R v = balancingElement k R v * x := by
    rw [balancingElement, ← mul_assoc, hR.antipode_antipode_mul_drinfeldElement, mul_assoc,
      mul_assoc, ringInverse_central hv hc x]
  calc antipode k (antipode k x)
      = antipode k (antipode k x) * (balancingElement k R v *
          antipode k (balancingElement k R v)) := by rw [hg.mul_antipode_cancel, mul_one]
    _ = balancingElement k R v * x * antipode k (balancingElement k R v) := by
        rw [← mul_assoc, h5]

/-- The antipode of a central element is central, when the antipode is surjective. -/
theorem antipode_central (hS : Function.Surjective (antipode k (A := A))) {v : A}
    (hc : ∀ x : A, v * x = x * v) (x : A) : antipode k v * x = x * antipode k v := by
  obtain ⟨y, rfl⟩ := hS x
  rw [← antipode_mul_antidistrib, ← antipode_mul_antidistrib, hc]

/-- Moving two central elements `p`, `q` inside a product. -/
theorem mul_mul_mul_of_central {p q : A} (hp : ∀ x : A, p * x = x * p)
    (hq : ∀ x : A, q * x = x * q) (v w a b : A) :
    (v * p) * (w * q) * (a * b) = v * w * (a * p * (q * b)) := by
  calc (v * p) * (w * q) * (a * b) = v * (p * w) * (q * a) * b := by simp only [mul_assoc]
    _ = v * (w * p) * (a * q) * b := by rw [hp w, hq a]
    _ = v * w * (p * a) * (q * b) := by simp only [mul_assoc]
    _ = v * w * (a * p) * (q * b) := by rw [hp a]
    _ = v * w * (a * p * (q * b)) := by simp only [mul_assoc]

/-- For a universal R-matrix `R` with Drinfeld element `u` and a central invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`, one has `u S(u) = v S(v)`. -/
theorem IsUniversalRMatrix.drinfeldElement_mul_antipode {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    drinfeldElement k R * antipode k (drinfeldElement k R) = v * antipode k v := by
  have hSv := isUnit_antipode (k := k) hv
  have h1 : v * Ring.inverse v = 1 := Ring.mul_inverse_cancel v hv
  have h2 : antipode k v * Ring.inverse (antipode k v) = 1 := Ring.mul_inverse_cancel _ hSv
  have hp := ringInverse_central hv hc
  have hq := ringInverse_central hSv (antipode_central hR.antipode_bijective.2 hc)
  have hg := (hR.isGroupLikeElem_balancingElement hv hΔ).mul_antipode_cancel
  rw [balancingElement, antipode_mul_antidistrib, antipode_ringInverse hv] at hg
  calc drinfeldElement k R * antipode k (drinfeldElement k R)
      = (v * Ring.inverse v) * (antipode k v * Ring.inverse (antipode k v)) *
          (drinfeldElement k R * antipode k (drinfeldElement k R)) := by
        rw [h1, h2, one_mul, one_mul]
    _ = v * antipode k v * (drinfeldElement k R * Ring.inverse v *
          (Ring.inverse (antipode k v) * antipode k (drinfeldElement k R))) :=
        mul_mul_mul_of_central hp hq _ _ _ _
    _ = v * antipode k v := by rw [hg, mul_one]

/-- For a universal R-matrix `R` with Drinfeld element `u` and a central invertible `v` with
`Δ(v) R₂₁ R = v ⊗ v`: `v² = u S(u)` if and only if `S(v) = v`. -/
theorem IsUniversalRMatrix.sq_iff_antipode_eq {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v) :
    v * v = drinfeldElement k R * antipode k (drinfeldElement k R) ↔ antipode k v = v := by
  rw [hR.drinfeldElement_mul_antipode hv hc hΔ]
  constructor
  · intro h
    exact (hv.mul_left_cancel h).symm
  · intro h
    rw [h]

/-! ### Equivalent forms of the definition -/

/-- The form of the definition with only the coproduct and antipode conditions: an
invertible central `v` with `Δ(v) R₂₁ R = v ⊗ v` and `S(v) = v` is a ribbon element. -/
theorem IsUniversalRMatrix.isRibbonElement_of_antipode_eq {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) {v : A} (hv : IsUnit v) (hc : ∀ x : A, v * x = x * v)
    (hΔ : Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v)
    (hS : antipode k v = v) : IsRibbonElement k R v :=
  { hR with
    isUnit_ribbon := hv
    central := hc
    sq := (hR.sq_iff_antipode_eq hv hc hΔ).mpr hS
    antipode_eq := hS
    counit_eq := hR.counit_eq_one_of_comul_mul hv hΔ
    comul_mul := hΔ }

/-- The form of the definition without invertibility: a central `v` with `v² = u S(u)`,
`S(v) = v`, `ε(v) = 1` and `Δ(v) R₂₁ R = v ⊗ v` is a ribbon element; it is invertible because
the Drinfeld element `u` is. -/
theorem isRibbonElement_iff_central {R : A ⊗[k] A} {v : A} :
    IsRibbonElement k R v ↔ IsUniversalRMatrix k R ∧ (∀ x : A, v * x = x * v) ∧
      v * v = drinfeldElement k R * antipode k (drinfeldElement k R) ∧ antipode k v = v ∧
      Coalgebra.counit (R := k) v = 1 ∧
      Coalgebra.comul (R := k) v * (TensorProduct.comm k A A R * R) = v ⊗ₜ[k] v :=
  ⟨fun h => ⟨h.toIsUniversalRMatrix, h.central, h.sq, h.antipode_eq, h.counit_eq, h.comul_mul⟩,
    fun ⟨hR, hc, hsq, hS, hε, hΔ⟩ =>
      { hR with
        isUnit_ribbon := hR.isUnit_of_sq hc hsq
        central := hc
        sq := hsq
        antipode_eq := hS
        counit_eq := hε
        comul_mul := hΔ }⟩

/-- The coproduct of a ribbon element in the form `Δ(v) = (v ⊗ v) (R₂₁ R)⁻¹`. -/
theorem IsRibbonElement.comul_eq {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    Coalgebra.comul (R := k) v =
      (v ⊗ₜ[k] v) * Ring.inverse (TensorProduct.comm k A A R * R) := by
  rw [← hv.comul_mul, mul_assoc,
    Ring.mul_inverse_cancel _ hv.toIsUniversalRMatrix.isUnit_comm_mul, mul_one]

/-- The coproduct of a ribbon element in the form `Δ(v) = (R₂₁ R)⁻¹ (v ⊗ v)`. -/
theorem IsRibbonElement.comul_eq' {R : A ⊗[k] A} {v : A} (hv : IsRibbonElement k R v) :
    Coalgebra.comul (R := k) v =
      Ring.inverse (TensorProduct.comm k A A R * R) * (v ⊗ₜ[k] v) := by
  rw [hv.comul_eq, tmul_self_central hv.central]

/-! ### Examples of ribbon elements -/

/-- `1` is a ribbon element exactly for the triangular structures. -/
theorem isRibbonElement_one_iff {R : A ⊗[k] A} :
    IsRibbonElement k R (1 : A) ↔ IsTriangular k R := by
  constructor
  · intro h
    refine { h.toIsUniversalRMatrix with flip_mul := ?_ }
    have := h.comul_mul
    rwa [Bialgebra.comul_one, one_mul, ← Algebra.TensorProduct.one_def] at this
  · intro h
    have hR := h.toIsUniversalRMatrix
    have hΔ : Coalgebra.comul (R := k) (1 : A) * (TensorProduct.comm k A A R * R) =
        (1 : A) ⊗ₜ[k] (1 : A) := by
      rw [h.flip_mul, mul_one, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
    exact hR.isRibbonElement_of_antipode_eq isUnit_one (fun x => by rw [one_mul, mul_one]) hΔ
      antipode_one

/-- The Drinfeld element `u` is a ribbon element as soon as it is central and `S(u) = u`. -/
theorem IsUniversalRMatrix.isRibbonElement_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) (hc : ∀ x : A, drinfeldElement k R * x = x * drinfeldElement k R)
    (hS : antipode k (drinfeldElement k R) = drinfeldElement k R) :
    IsRibbonElement k R (drinfeldElement k R) :=
  hR.isRibbonElement_of_antipode_eq hR.isUnit_drinfeldElement hc hR.comul_drinfeldElement_mul hS

/-! ### The balancing element -/

/-- **The balancing element is pivotal**: for a ribbon element `v` of a universal R-matrix `R`
with Drinfeld element `u`, the element `g = u v⁻¹` is group-like and `S²(x) = g x g⁻¹`. -/
theorem IsRibbonElement.isPivotalElem_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) : IsPivotalElem k (balancingElement k R v) :=
  hv.toIsUniversalRMatrix.isPivotalElem_balancingElement hv.isUnit_ribbon hv.central hv.comul_mul

/-- The Drinfeld element factors as `u = g v` through the balancing element `g` of an
invertible `v`. -/
theorem balancingElement_mul {R : A ⊗[k] A} {v : A} (hv : IsUnit v) :
    balancingElement k R v * v = drinfeldElement k R := by
  rw [balancingElement, mul_assoc, Ring.inverse_mul_cancel v hv, mul_one]

/-- The balancing element of a non-invertible `v` is `0`, by the convention for `v⁻¹`. -/
theorem balancingElement_of_not_isUnit {R : A ⊗[k] A} {v : A} (hv : ¬ IsUnit v) :
    balancingElement k R v = 0 := by
  rw [balancingElement, Ring.inverse_non_unit v hv, mul_zero]

/-- The balancing element of `v = 1` is the Drinfeld element. -/
theorem balancingElement_one {R : A ⊗[k] A} :
    balancingElement k R (1 : A) = drinfeldElement k R := by
  rw [balancingElement, Ring.inverse_one, mul_one]

/-- The balancing element of the Drinfeld element of a universal R-matrix is `1`. -/
theorem IsUniversalRMatrix.balancingElement_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : balancingElement k R (drinfeldElement k R) = 1 := by
  rw [balancingElement, Ring.mul_inverse_cancel _ hR.isUnit_drinfeldElement]

/-! ### Factorizability -/

/-- Factorizability in terms of the contraction map: a universal R-matrix `R` is factorizable
exactly when `f ↦ (id ⊗ f)(R₂₁ R)` is bijective. -/
theorem isFactorizable_iff_bijective_contractSnd {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ Function.Bijective (contractSnd k (TensorProduct.comm k A A R * R)) :=
  ⟨fun h => h.bijective, fun h => ⟨hR, h⟩⟩

/-- A universal R-matrix `R` is factorizable exactly when the Drinfeld–Reshetikhin map
`f ↦ (id ⊗ f)(R₂₁ R)` is an isomorphism of `k`-modules from the dual of `A` to `A`. -/
theorem isFactorizable_iff_exists_linearEquiv {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ ∃ e : Module.Dual k A ≃ₗ[k] A, ∀ f : Module.Dual k A,
      e f = TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R)) := by
  constructor
  · intro h
    exact ⟨LinearEquiv.ofBijective (contractSnd k (TensorProduct.comm k A A R * R)) h.bijective,
      fun f => rfl⟩
  · rintro ⟨e, he⟩
    have : (fun f : Module.Dual k A =>
        TensorProduct.rid k A (f.lTensor A (TensorProduct.comm k A A R * R))) = e :=
      funext fun f => (he f).symm
    refine ⟨hR, ?_⟩
    rw [this]
    exact e.bijective

/-- When `A` has a finite basis, a universal R-matrix `R` is factorizable exactly when
`R₂₁ R = ∑ bᵢ ⊗ b'ᵢ` for two bases `b`, `b'` of `A`. -/
theorem isFactorizable_iff_exists_basis {ι : Type*} [Fintype ι] (b₀ : Module.Basis ι k A)
    {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R) :
    IsFactorizable k R ↔ ∃ b b' : Module.Basis ι k A,
      TensorProduct.comm k A A R * R = ∑ i, b i ⊗ₜ[k] b' i := by
  classical
  constructor
  · intro h
    obtain ⟨b, hb⟩ := exists_basis_of_bijective_contractSnd b₀ h.bijective
    exact ⟨b, b₀, hb⟩
  · rintro ⟨b, b', h⟩
    rw [isFactorizable_iff_bijective_contractSnd hR, h]
    exact bijective_contractSnd_sum_basis b b'

/-- If `R₂₁ R = 1` and `R` is factorizable, then `A` is spanned by `1`. -/
theorem IsFactorizable.exists_eq_smul_one {R : A ⊗[k] A} (hF : IsFactorizable k R)
    (hQ : TensorProduct.comm k A A R * R = 1) (a : A) : ∃ c : k, a = c • (1 : A) := by
  obtain ⟨f, hf⟩ := hF.bijective.2 a
  refine ⟨f 1, ?_⟩
  rw [← hf, hQ, Algebra.TensorProduct.one_def]
  simp

/-- A triangular structure is factorizable only if `A` is spanned by `1`. -/
theorem IsTriangular.exists_eq_smul_one {R : A ⊗[k] A} (hR : IsTriangular k R)
    (hF : IsFactorizable k R) (a : A) : ∃ c : k, a = c • (1 : A) :=
  hF.exists_eq_smul_one hR.flip_mul a

/-! ### A ribbon Hopf algebra is spherical -/

variable (k) in
/-- The linear map `α ⊗ β ↦ α S(β)`. -/
noncomputable def mulAntipode : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A ∘ₗ (antipode k).lTensor A

/-- `mulAntipode` on pure tensors. -/
@[simp]
theorem mulAntipode_tmul (a b : A) : mulAntipode k (a ⊗ₜ[k] b) = a * antipode k b := by
  simp [mulAntipode]

/-- `S(∑ S(β) α) = ∑ S(α) S²(β)`: the antipode of the Drinfeld map. -/
theorem antipode_drinfeldMap (X : A ⊗[k] A) :
    antipode k (drinfeldMap k X) =
      mulAntipode k (TensorProduct.map (antipode k) (antipode k) X) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [antipode_mul_antidistrib]
  | add x y hx hy => simp [hx, hy]

/-- The antipode of the Drinfeld element `u = ∑ S(β) α` of a universal R-matrix `R = ∑ α ⊗ β`
is `∑ α S(β)`. -/
theorem IsUniversalRMatrix.antipode_drinfeldElement {R : A ⊗[k] A}
    (hR : IsUniversalRMatrix k R) : antipode k (drinfeldElement k R) = mulAntipode k R := by
  rw [drinfeldElement_eq, antipode_drinfeldMap, hR.map_antipode]

section Trace

variable {V : Type*} [AddCommGroup V] [Module k V] [Module.Free k V] [Module.Finite k V]

/-- For an endomorphism `θ` commuting with a representation `ρ`, the operators `∑ S(β) α` and
`∑ α S(β)` of a two-tensor `∑ α ⊗ β` have the same trace against `θ`. -/
theorem trace_drinfeldMap_comp (ρ : A →ₐ[k] Module.End k V) (θ : Module.End k V)
    (hθ : ∀ a : A, θ ∘ₗ ρ a = ρ a ∘ₗ θ) (X : A ⊗[k] A) :
    LinearMap.trace k V (ρ (drinfeldMap k X) ∘ₗ θ) =
      LinearMap.trace k V (ρ (mulAntipode k X) ∘ₗ θ) := by
  induction X using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [drinfeldMap_tmul, mulAntipode_tmul, map_mul, map_mul, Module.End.mul_eq_comp,
      Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.trace_comp_comm',
      LinearMap.comp_assoc, hθ, ← LinearMap.comp_assoc]
  | add x y hx hy => simp only [map_add, LinearMap.add_comp, hx, hy]

end Trace

/-- **A ribbon Hopf algebra is spherical**: the balanced element `u v⁻¹` of a ribbon element `v`
is a spherical element (Barrett–Westbury, Example 6.2 (2)). -/
theorem IsRibbonElement.isSphericalElem_balancingElement {R : A ⊗[k] A} {v : A}
    (hv : IsRibbonElement k R v) : IsSphericalElem k (balancingElement k R v) := by
  refine { hv.isPivotalElem_balancingElement with quantumTrace_eq := ?_ }
  intro n ρ θ hθ
  have hc := ringInverse_central hv.isUnit_ribbon hv.central
  have hS : antipode k (balancingElement k R v) =
      antipode k (drinfeldElement k R) * Ring.inverse v := by
    rw [balancingElement, antipode_mul_antidistrib, antipode_ringInverse hv.isUnit_ribbon,
      hv.antipode_eq, hc]
  have hθ' : ∀ a : A, (ρ (Ring.inverse v) ∘ₗ θ) ∘ₗ ρ a = ρ a ∘ₗ (ρ (Ring.inverse v) ∘ₗ θ) := by
    intro a
    have h1 : ρ (Ring.inverse v) ∘ₗ ρ a = ρ a ∘ₗ ρ (Ring.inverse v) := by
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, hc a]
    rw [LinearMap.comp_assoc, hθ a, ← LinearMap.comp_assoc, h1, LinearMap.comp_assoc]
  rw [hS, quantumTraceB, quantumTraceB, balancingElement, map_mul, map_mul,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
    drinfeldElement_eq, trace_drinfeldMap_comp ρ _ hθ', ← drinfeldElement_eq,
    hv.toIsUniversalRMatrix.antipode_drinfeldElement]

end Hopf
