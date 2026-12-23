/-
The homomorphism from `SL₂` to a split reductive group that belongs to a root.
-/
import Canon.Lemmas.AlgebraicGroup.SL2.CoordinateRing
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Relations
import Canon.Lemmas.FurtherNotions.Coroot.SLTwoRelations

/-!
# The homomorphism from `SL₂` that belongs to a root

The root subgroups of a root and of its negative in a split reductive group over a field are the
images of the upper and the lower unitriangular matrices under a homomorphism from `SL₂`.  On the
matrices whose first entry is a unit, and on those whose second entry is one, it has a formula.
These two open sets cover `SL₂`, and the formulas agree over a field.  That the map is
multiplicative follows from the case of a field too, as the product of two copies of `SL₂` is
integral.

## Main definitions

* `FurtherNotions.Coroot.rootMap`: the homomorphism on points.

## Main results

* `FurtherNotions.Coroot.rootMap_of_fst`: its value at a matrix whose first entry is a unit.
* `FurtherNotions.Coroot.pointsMap_rootMap`: it is natural in the algebra.
* `FurtherNotions.Coroot.rootMap_mul`: it is multiplicative.
-/

universe u

open Matrix MatrixGroups HopfAlgebra
open AlgebraicGroup.SL2 (CoordRing evalHom matrixOfHom)

noncomputable section

namespace FurtherNotions.Coroot

section Gluing

variable {k H A : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing A] [IsDomain A]
  [Algebra k A]

/-- The inclusion of a localization at an element into the field of fractions. -/
def awayToFraction {a : A} (ha : a ≠ 0) : Localization.Away a →ₐ[k] FractionRing A :=
  IsLocalization.Away.liftAlgHom a (f := IsScalarTower.toAlgHom k A (FractionRing A))
    (by simpa using ha)

/-- The inclusion of a localization in the field of fractions fixes the functions. -/
theorem awayToFraction_algebraMap {a : A} (ha : a ≠ 0) (r : A) :
    awayToFraction (k := k) ha (algebraMap A _ r) = algebraMap A (FractionRing A) r :=
  IsLocalization.lift_eq _ _

/-- The localization of a domain at an element lies in the field of fractions. -/
theorem awayToFraction_injective {a : A} (ha : a ≠ 0) :
    Function.Injective (awayToFraction (k := k) ha) :=
  (IsLocalization.lift_injective_iff _).2 fun _ _ =>
    ((IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors ha)).eq_iff).trans
      (IsFractionRing.injective A (FractionRing A)).eq_iff.symm

/-- A point over the field of fractions that is defined away from each of two coprime elements
is defined everywhere. -/
theorem exists_pointsMap_eq {a b : A} (ha : a ≠ 0) (hb : b ≠ 0) (hab : IsCoprime a b)
    {p : Points k H (Localization.Away a)} {q : Points k H (Localization.Away b)}
    (hpq : pointsMap k H (awayToFraction ha) p = pointsMap k H (awayToFraction hb) q) :
    ∃ z : Points k H A, pointsMap k H (IsScalarTower.toAlgHom k A _) z = p ∧
      pointsMap k H (IsScalarTower.toAlgHom k A _) z = q := by
  let j : A →ₐ[k] FractionRing A := IsScalarTower.toAlgHom k A _
  have hj : Function.Injective j := IsFractionRing.injective A (FractionRing A)
  let z := (pointsMap k H (awayToFraction ha) p).toAlgHom
  have hz : ∀ f, z f ∈ j.range := fun f => by
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj a (p.toAlgHom f)
    obtain ⟨m, s, hs⟩ := IsLocalization.Away.surj b (q.toAlgHom f)
    obtain ⟨u, v, huv⟩ := hab.pow (m := n) (n := m)
    have h1 := congrArg (awayToFraction (k := k) ha) hr
    have h2 := congrArg (awayToFraction (k := k) hb) hs
    have h3 : z f = awayToFraction (k := k) hb (q.toAlgHom f) :=
      congrArg (fun z => Points.toAlgHom z f) hpq
    have h4 : z f = awayToFraction (k := k) ha (p.toAlgHom f) := rfl
    have h5 := congrArg (algebraMap A (FractionRing A)) huv
    rw [map_mul, map_pow, awayToFraction_algebraMap, awayToFraction_algebraMap, ← h4] at h1
    rw [map_mul, map_pow, awayToFraction_algebraMap, awayToFraction_algebraMap, ← h3] at h2
    simp only [map_add, map_mul, map_pow, map_one] at h5
    refine ⟨u * r + v * s, (map_add (algebraMap A (FractionRing A)) _ _).trans ?_⟩
    rw [map_mul, map_mul, ← h1, ← h2]
    linear_combination z f * h5
  let y : H →ₐ[k] A := (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (z.codRestrict j.range hz)
  have hy : ∀ f, j (y f) = z f := fun f =>
    congrArg Subtype.val ((AlgEquiv.ofInjective j hj).apply_symm_apply (z.codRestrict j.range hz f))
  have key : ∀ {c : A} (hc : c ≠ 0), pointsMap k H (awayToFraction hc)
      (pointsMap k H (IsScalarTower.toAlgHom k A _) (Points.ofAlgHom k H y)) =
        pointsMap k H (awayToFraction ha) p := fun hc =>
    Points.toAlgHom_injective (AlgHom.ext fun f =>
      (awayToFraction_algebraMap hc _).trans (hy f))
  exact ⟨Points.ofAlgHom k H y, pointsMap_injective (awayToFraction_injective ha) (key ha),
    pointsMap_injective (awayToFraction_injective hb) ((key hb).trans hpq)⟩

omit [IsDomain A] in
/-- The image of a point under a map that inverts an element is known from the localization. -/
theorem pointsMap_eq_liftAlgHom {R : Type*} [CommRing R] [Algebra k R] {x : A} {z : Points k H A}
    {p : Points k H (Localization.Away x)}
    (hz : pointsMap k H (IsScalarTower.toAlgHom k A _) z = p) {f : A →ₐ[k] R} (hf : IsUnit (f x)) :
    pointsMap k H f z = pointsMap k H (IsLocalization.Away.liftAlgHom x hf) p := by
  rw [← hz, pointsMap_pointsMap]
  exact congrArg (pointsMap k H · z) (AlgHom.ext fun _ => (IsLocalization.lift_eq _ _).symm)

end Gluing

section Root

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)

/-- The relations between opposite root elements over a field. -/
theorem relations (i : ι) (F : Type*) [Field F] [Algebra k F] :
    Relations F (D.x i) (D.x (D.opp i)) (D.cotor i : Fˣ → Points k H F) where
  upper_add := D.x_add i
  lower_add := D.x_add _
  diag_mul := D.cotor_mul i
  diag_upper a x := mul_inv_eq_iff_eq_mul.1 (D.cotor_x i a x)
  diag_lower a x := mul_inv_eq_iff_eq_mul.1 (by
    rw [CellDatum.cotor, D.tor_x]
    simp [cocharacterPoint, CellDatum.opp])
  rank_one a := D.x_mul_x_mul_x i a

/-- Coroots are natural. -/
theorem map_cotor {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (i : ι) (a : Rˣ) :
    pointsMap k H φ (D.cotor i a) = D.cotor i (Units.map (φ : R →* S) a) := by
  rw [CellDatum.cotor, CellDatum.cotor, D.map_tor]
  congr 1
  ext y
  exact (Units.coe_map (φ : R →* S) _).symm.trans (congrArg Units.val (map_zpow _ _ _))

/-- The point that a matrix whose first entry is a unit goes to. -/
def cellFst (i : ι) {R : Type*} [CommRing R] [Algebra k R] (M : SL(2, R)) (a : Rˣ) :
    Points k H R :=
  D.x (D.opp i) (M 1 0 * ↑a⁻¹) * D.cotor i a * D.x i (M 0 1 * ↑a⁻¹)

/-- The point that a matrix whose second entry is a unit goes to. -/
def cellSnd (i : ι) {R : Type*} [CommRing R] [Algebra k R] (M : SL(2, R)) (b : Rˣ) :
    Points k H R :=
  D.x (D.opp i) (M 1 1 * ↑b⁻¹) * D.cotor i b * D.x i (-(M 0 0 * ↑b⁻¹)) * D.w i

variable {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- The point of a matrix whose first entry is a unit is natural. -/
theorem map_cellFst (φ : R →ₐ[k] S) (i : ι) (M : SL(2, R)) (a : Rˣ) :
    pointsMap k H φ (cellFst D i M a) =
      cellFst D i (Matrix.SpecialLinearGroup.map (φ : R →+* S) M) (Units.map (φ : R →* S) a) := by
  simp only [cellFst, map_mul, D.map_x, map_cotor, Units.coe_map_inv]
  rfl

/-- The point of a matrix whose second entry is a unit is natural. -/
theorem map_cellSnd (φ : R →ₐ[k] S) (i : ι) (M : SL(2, R)) (b : Rˣ) :
    pointsMap k H φ (cellSnd D i M b) =
      cellSnd D i (Matrix.SpecialLinearGroup.map (φ : R →+* S) M) (Units.map (φ : R →* S) b) := by
  simp only [cellSnd, map_mul, map_neg, D.map_x, D.map_w, map_cotor, Units.coe_map_inv]
  rfl

/-- Over a field the point is the value by the relations between opposite root elements. -/
theorem cellFst_eq_value {F : Type*} [Field F] [Algebra k F] (i : ι) {M : SL(2, F)} {a : Fˣ}
    (ha : M 0 0 = a) :
    cellFst D i M a = Relations.value (D.x i) (D.x (D.opp i)) (D.cotor i) M := by
  rw [Relations.value_of_fst ha, cellFst]
  simp only [div_eq_mul_inv, Units.val_inv_eq_inv_val]

/-- Over a field the point is the value by the relations between opposite root elements. -/
theorem cellSnd_eq_value {F : Type*} [Field F] [Algebra k F] (i : ι) {M : SL(2, F)} {b : Fˣ}
    (hb : M 0 1 = b) :
    cellSnd D i M b = Relations.value (D.x i) (D.x (D.opp i)) (D.cotor i) M := by
  rw [(relations D i F).value_of_snd hb, cellSnd]
  simp only [div_eq_mul_inv, Units.val_inv_eq_inv_val, neg_mul]
  rfl

/-- The generic matrix of determinant one. -/
def generic (k : Type u) [Field k] : SL(2, CoordRing k) := matrixOfHom k (AlgHom.id k _)

variable (k) in
/-- The evaluation at a matrix sends the entries of the generic matrix to its entries. -/
theorem evalHom_generic {R : Type u} [CommRing R] [Algebra k R] (M : SL(2, R)) (i j : Fin 2) :
    evalHom k M (generic k i j) = M i j :=
  AlgebraicGroup.SL2.evalHom_mk_X k M i j

/-- The formulas for the two open sets come from a point over the functions on `SL₂`. -/
theorem exists_universal (i : ι) : ∃ z : Points k H (CoordRing k),
    ∀ {R : Type u} [CommRing R] [Algebra k R] (M : SL(2, R)),
      (∀ a : Rˣ, M 0 0 = a → pointsMap k H (evalHom k M) z = cellFst D i M a) ∧
      ∀ b : Rˣ, M 0 1 = b → pointsMap k H (evalHom k M) z = cellSnd D i M b := by
  let A := CoordRing k
  let g : SL(2, A) := generic k
  have ha : g 0 0 ≠ 0 := fun h => by
    have h1 := evalHom_generic k (1 : SL(2, k)) 0 0
    simp [show generic k 0 0 = 0 from h] at h1
  have hb : g 0 1 ≠ 0 := fun h => by
    have h1 := evalHom_generic k
      (SpecialLinearGroup.transvection (zero_ne_one (α := Fin 2)) (1 : k)) 0 1
    simp [show generic k 0 1 = 0 from h, SpecialLinearGroup.transvection_coe] at h1
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← Matrix.det_fin_two, g.det_coe]
  have hab : IsCoprime (g 0 0) (g 0 1) := ⟨g 1 1, -g 1 0, by linear_combination hdet⟩
  obtain ⟨a, ha'⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g 0 0)) (g 0 0)
  obtain ⟨b, hb'⟩ := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g 0 1)) (g 0 1)
  obtain ⟨z, hza, hzb⟩ := exists_pointsMap_eq (k := k) ha hb hab
    (p := cellFst D i (SpecialLinearGroup.map (algebraMap A _) g) a)
    (q := cellSnd D i (SpecialLinearGroup.map (algebraMap A _) g) b) (by
      rw [map_cellFst, map_cellSnd, cellFst_eq_value _ _ (congrArg (awayToFraction ha) ha'.symm),
        cellSnd_eq_value _ _ (congrArg (awayToFraction hb) hb'.symm)]
      congr 1
      exact Matrix.SpecialLinearGroup.ext _ _ fun _ _ =>
        (awayToFraction_algebraMap ha _).trans (awayToFraction_algebraMap hb _).symm)
  refine ⟨z, fun {R} _ _ M => ⟨fun c hc => ?_, fun c hc => ?_⟩⟩
  · have h1 : IsUnit (evalHom k M (g 0 0)) := by
      rw [evalHom_generic, hc]
      exact c.isUnit
    have h2 (x : A) : (IsLocalization.Away.liftAlgHom _ h1 : Localization.Away (g 0 0) →ₐ[k] R)
        (algebraMap A _ x) = evalHom k M x := IsLocalization.lift_eq _ _
    rw [pointsMap_eq_liftAlgHom hza h1, map_cellFst]
    congr 1
    · exact Matrix.SpecialLinearGroup.ext _ _ fun i j => (h2 _).trans (evalHom_generic k M i j)
    · exact Units.ext ((congrArg _ ha').trans ((h2 _).trans ((evalHom_generic k M 0 0).trans hc)))
  · have h1 : IsUnit (evalHom k M (g 0 1)) := by
      rw [evalHom_generic, hc]
      exact c.isUnit
    have h2 (x : A) : (IsLocalization.Away.liftAlgHom _ h1 : Localization.Away (g 0 1) →ₐ[k] R)
        (algebraMap A _ x) = evalHom k M x := IsLocalization.lift_eq _ _
    rw [pointsMap_eq_liftAlgHom hzb h1, map_cellSnd]
    congr 1
    · exact Matrix.SpecialLinearGroup.ext _ _ fun i j => (h2 _).trans (evalHom_generic k M i j)
    · exact Units.ext ((congrArg _ hb').trans ((h2 _).trans ((evalHom_generic k M 0 1).trans hc)))

/-- The evaluation at the image of a matrix. -/
theorem comp_evalHom {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) (M : SL(2, R)) : φ.comp (evalHom k M) =
      evalHom k (Matrix.SpecialLinearGroup.map (φ : R →+* S) M) :=
  (AlgebraicGroup.SL2.points k S).injective (Matrix.SpecialLinearGroup.ext _ _ fun i j =>
    (congrArg φ (AlgebraicGroup.SL2.evalHom_mk_X k M i j)).trans
      (AlgebraicGroup.SL2.evalHom_mk_X k (Matrix.SpecialLinearGroup.map (φ : R →+* S) M) i j).symm)

open TensorProduct AlgebraicGroup.SL2 in
/-- The product of `SL₂` with an integral affine scheme is integral. -/
theorem isDomain_tensor (B : Type u) [CommRing B] [IsDomain B] [Algebra k B] :
    IsDomain (B ⊗[k] CoordRing k) := by
  let φ : B ⊗[k] EntryPoly k →ₐ[B] B ⊗[k] AwayRing k :=
    Algebra.TensorProduct.map (AlgHom.id _ _) (IsScalarTower.toAlgHom k (EntryPoly k) (AwayRing k))
  let _ : Algebra (B ⊗[k] EntryPoly k) (B ⊗[k] AwayRing k) := φ.toRingHom.toAlgebra
  have : IsScalarTower B (B ⊗[k] EntryPoly k) (B ⊗[k] AwayRing k) :=
    IsScalarTower.of_algebraMap_eq fun x => (φ.commutes x).symm
  have := IsLocalization.tensorProduct_tensorProduct_right k B
    (Submonoid.powers (detPoly k)) (AwayRing k)
    (RingHom.ext fun x => Algebra.TensorProduct.map_tmul _ _ _ _)
  have : IsDomain (B ⊗[k] EntryPoly k) :=
    (MvPolynomial.algebraTensorAlgEquiv k B).injective.isDomain
      (MvPolynomial.algebraTensorAlgEquiv k B).toRingEquiv.toRingHom
  have : IsDomain (B ⊗[k] AwayRing k) := by
    refine IsLocalization.isDomain_of_le_nonZeroDivisors (R := B ⊗[k] EntryPoly k) _
      (M := (Submonoid.powers (detPoly k)).map (Algebra.TensorProduct.includeRight (R := k)
      (A := B))) ?_
    rw [Submonoid.map_powers]
    refine powers_le_nonZeroDivisors_of_noZeroDivisors ?_
    refine (map_ne_zero_iff _ (Algebra.TensorProduct.includeRight_injective ?_)).2
      (detPoly_ne_zero k)
    exact FaithfulSMul.algebraMap_injective k B
  exact (Module.Flat.lTensor_preserves_injective_linearMap (M := B) (toAway k).toLinearMap
    (injective_toAway k)).isDomain (Algebra.TensorProduct.map (AlgHom.id k B) (toAway k)).toRingHom

/-- The image of the generic matrix in the group. -/
def universal (i : ι) : Points k H (CoordRing k) := (exists_universal D i).choose

/-- The image of a matrix of determinant one in the group. -/
def rootMap (i : ι) {R : Type u} [CommRing R] [Algebra k R] (M : SL(2, R)) : Points k H R :=
  pointsMap k H (evalHom k M) (universal D i)

/-- The image of a matrix whose first entry is a unit. -/
theorem rootMap_of_fst (i : ι) {R : Type u} [CommRing R] [Algebra k R] {M : SL(2, R)} {a : Rˣ}
    (ha : M 0 0 = a) : rootMap D i M = cellFst D i M a :=
  ((exists_universal D i).choose_spec M).1 a ha

/-- The image of a matrix whose second entry is a unit. -/
theorem rootMap_of_snd (i : ι) {R : Type u} [CommRing R] [Algebra k R] {M : SL(2, R)} {b : Rˣ}
    (hb : M 0 1 = b) : rootMap D i M = cellSnd D i M b :=
  ((exists_universal D i).choose_spec M).2 b hb

/-- The image of a matrix is natural in the algebra. -/
theorem pointsMap_rootMap (i : ι) {R S : Type u} [CommRing R] [Algebra k R] [CommRing S]
    [Algebra k S] (φ : R →ₐ[k] S) (M : SL(2, R)) :
    pointsMap k H φ (rootMap D i M) =
      rootMap D i (Matrix.SpecialLinearGroup.map (φ : R →+* S) M) := by
  rw [rootMap, rootMap, pointsMap_pointsMap, comp_evalHom]

/-- Over a field the image is the value by the relations between opposite root elements. -/
theorem rootMap_eq_value (i : ι) {F : Type u} [Field F] [Algebra k F] (M : SL(2, F)) :
    rootMap D i M = Relations.value (D.x i) (D.x (D.opp i)) (D.cotor i) M := by
  rcases eq_or_ne (M 0 0) 0 with h0 | h0
  · obtain ⟨b, hb⟩ : IsUnit (M 0 1) := isUnit_iff_ne_zero.2 fun h1 => by
      simpa [h0, h1] using Relations.entries_det M
    rw [rootMap_of_snd D i hb.symm, cellSnd_eq_value D i hb.symm]
  · obtain ⟨a, ha⟩ := h0.isUnit
    rw [rootMap_of_fst D i ha.symm, cellFst_eq_value D i ha.symm]

open TensorProduct in
/-- There is a generic pair of matrices of determinant one. -/
theorem exists_generic_pair (k : Type u) [Field k] :
    ∃ g g' : SL(2, CoordRing k ⊗[k] CoordRing k),
      ∀ {R : Type u} [CommRing R] [Algebra k R] (M N : SL(2, R)),
        ∃ e : CoordRing k ⊗[k] CoordRing k →ₐ[k] R,
          Matrix.SpecialLinearGroup.map (e : _ →+* R) g = M ∧
            Matrix.SpecialLinearGroup.map (e : _ →+* R) g' = N := by
  refine ⟨Matrix.SpecialLinearGroup.map (Algebra.TensorProduct.includeLeft :
      CoordRing k →ₐ[k] CoordRing k ⊗[k] CoordRing k).toRingHom (generic k),
    Matrix.SpecialLinearGroup.map (Algebra.TensorProduct.includeRight :
      CoordRing k →ₐ[k] CoordRing k ⊗[k] CoordRing k).toRingHom (generic k), fun {R} _ _ M N =>
    ⟨Algebra.TensorProduct.productMap (evalHom k M) (evalHom k N), ?_, ?_⟩⟩
  · exact Matrix.SpecialLinearGroup.ext _ _ fun i j =>
      (AlgHom.congr_fun (Algebra.TensorProduct.productMap_left _ _) _).trans
        (evalHom_generic k M i j)
  · exact Matrix.SpecialLinearGroup.ext _ _ fun i j =>
      (AlgHom.congr_fun (Algebra.TensorProduct.productMap_right _ _) _).trans
        (evalHom_generic k N i j)

open TensorProduct in
/-- **The image of a matrix is multiplicative.** -/
theorem rootMap_mul (i : ι) {R : Type u} [CommRing R] [Algebra k R] (M N : SL(2, R)) :
    rootMap D i (M * N) = rootMap D i M * rootMap D i N := by
  let B := CoordRing k ⊗[k] CoordRing k
  have : IsDomain B := isDomain_tensor (k := k) (CoordRing k)
  obtain ⟨g, g', hg⟩ := exists_generic_pair k
  have h1 : rootMap D i (g * g') = rootMap D i g * rootMap D i g' := by
    let j : B →ₐ[k] FractionRing B := IsScalarTower.toAlgHom k B _
    have hj : Function.Injective j := IsFractionRing.injective B (FractionRing B)
    refine pointsMap_injective hj ?_
    rw [map_mul, pointsMap_rootMap, pointsMap_rootMap, pointsMap_rootMap, map_mul,
      rootMap_eq_value, rootMap_eq_value, rootMap_eq_value, (relations D i _).value_mul]
    refine ⟨j (g 0 1), (map_ne_zero_iff j hj).2 fun h => ?_, fun h => ?_⟩
    · obtain ⟨e, he, -⟩ := hg
        (SpecialLinearGroup.transvection (zero_ne_one (α := Fin 2)) (1 : k)) 1
      have := congrArg (fun M : SL(2, k) => M 0 1) he
      simp [h, SpecialLinearGroup.transvection_coe] at this
    · obtain ⟨e, he, -⟩ := hg (1 : SL(2, k)) 1
      have h1 : g 0 1 = 1 := hj (h.trans (map_one (algebraMap B (FractionRing B))).symm)
      have := congrArg (fun M : SL(2, k) => M 0 1) he
      exact one_ne_zero (e.toRingHom.map_one.symm.trans ((congrArg e h1.symm).trans this))
  obtain ⟨e, h2, h3⟩ := hg M N
  have h4 := congrArg (pointsMap k H e) h1
  rwa [map_mul, pointsMap_rootMap, pointsMap_rootMap, pointsMap_rootMap, map_mul, h2, h3] at h4

end Root

end FurtherNotions.Coroot
