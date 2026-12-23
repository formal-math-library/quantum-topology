/-
The spin group of Euclidean space as a double covering of the special orthogonal group.
-/
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Canon.Lemmas.CliffordAlgebra.Supercentre
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.HigherFusion.FusionTwo.SpinRotation
import Canon.Lemmas.Manifold.PositiveFramesOrthonormal
import Canon.Lemmas.Matrix.DetPosFundamentalGroup
import Canon.Lemmas.FurtherNotions.SpinReduction.Reflections
import Canon.Lemmas.SymmetryType.OrthogonalGroup
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Homotopy.Lifting

/-!
# The double covering `Spin(n) → SO(n)`

An element `g` of the spin group of `ℝⁿ` acts on `ℝⁿ` by the rotation `v ↦ g v g⁻¹`.  This is a
quotient covering map onto the special orthogonal group for the action of the group `{1, -1}` by
multiplication, for every `n`.  The path `cos (π t) + sin (π t) eᵢ eⱼ` from `1` to `-1` lies over
a full turn of the plane of `eᵢ` and `eⱼ`.  As these turns generate the fundamental group of the
matrices of positive determinant, the double covering is determined by its value on them.

## Main definitions

* `FurtherNotions.SpinReduction.rotation n`: the homomorphism from `Spin(n)` to `SO(n)`.
* `FurtherNotions.SpinReduction.spinSign n`: the elements `1` and `-1` of `Spin(n)`.
* `FurtherNotions.SpinReduction.signAction n`: the action of the signs on `Spin(n)`.
* `FurtherNotions.SpinReduction.orthogonalize n`: the retraction of the matrices of positive
  determinant to `SO(n)` by the Gram–Schmidt process.

## Main statements

* `FurtherNotions.SpinReduction.rotation_eq_one_iff`: the kernel of the homomorphism is `{1, -1}`.
* `FurtherNotions.SpinReduction.isQuotientCoveringMap_rotation`: it is a double covering.
* `FurtherNotions.SpinReduction.compactSpace_spin`, `locallyPathConnectedSpace_spin` and
  `exists_joined_spinSign`: the spin group is compact and locally path-connected, and each of its
  elements is joined to `1` or to `-1`.
* `FurtherNotions.SpinReduction.exists_path_planeRotation`: the path over a full turn of a plane.
* `FurtherNotions.SpinReduction.monoidHom_eq_of_path`: a homomorphism from the fundamental group of the
  matrices of positive determinant to `{1, -1}` with value `-1` on the full turns of the planes
  sends a loop that lifts to a path in `Spin(n)` from `1` to `ε` to the sign `ε`.
-/

open InnerProductSpace CliffordAlgebra Module

noncomputable section

namespace FurtherNotions.SpinReduction

variable {n : ℕ}

/-- An element of the spin group of `ℝⁿ` that fixes every vector is `1` or `-1`: it commutes with
all vectors and is even, so it is a scalar, and the scalars in the spin group are `±1`. -/
theorem eq_one_or_eq_spinNegOne_of_spinAd_eq_id (x : spin (EuclideanSpace ℝ (Fin n)))
    (hx : spinAd x = LinearMap.id) : x = 1 ∨ x = spinNegOne (EuclideanSpace ℝ (Fin n)) := by
  let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  let V := EuclideanSpace ℝ (Fin n)
  have hcomm : ∀ v : V, Commute (↑x.1 : CliffordAlgebra (negNormSq V)) (ι _ v) := fun v => by
    have h := HigherFusion.ι_spinAd_eq_conj x v
    rw [hx, LinearMap.id_apply] at h
    have h' := congrArg (· * (↑x.1 : CliffordAlgebra (negNormSq V))) h
    simp only [mul_assoc, Units.inv_mul, mul_one] at h'
    exact h'.symm
  have heven : involute (↑x.1 : CliffordAlgebra (negNormSq V)) = ↑x.1 := involute_coe_spin x
  let e : (Fin n → ℝ) ≃ₗ[ℝ] V := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  let Q : QuadraticForm ℝ (Fin n → ℝ) := (negNormSq V).comp e.toLinearMap
  let φ : CliffordAlgebra Q ≃ₐ[ℝ] CliffordAlgebra (negNormSq V) :=
    equivOfIsometry ⟨e, fun _ => rfl⟩
  have hcontract : ∀ j : Fin n, contractLeft (LinearMap.proj j : Module.Dual ℝ (Fin n → ℝ))
      (φ.symm ↑x.1) = 0 := fun j => by
    have hz : contractLeft (QuadraticMap.polarBilin Q (Pi.single j 1)) (φ.symm ↑x.1) = 0 := by
      rw [← ι_mul_sub_involute_mul_ι]
      apply φ.injective
      have hinv : φ (involute (φ.symm ↑x.1)) = ↑x.1 := by
        have h : (φ.toAlgHom.comp involute) = involute.comp φ.toAlgHom :=
          CliffordAlgebra.hom_ext (LinearMap.ext fun m => by simp [φ])
        have h' := AlgHom.congr_fun h (φ.symm ↑x.1)
        simpa [heven] using h'
      simp only [map_sub, map_mul, map_zero, AlgEquiv.apply_symm_apply, hinv]
      rw [show φ (ι Q (Pi.single j 1)) = ι (negNormSq V) (e (Pi.single j 1)) by simp [φ]; rfl,
        (hcomm _).eq, sub_self]
    have hpol : QuadraticMap.polarBilin Q (Pi.single j 1) =
        (-2 : ℝ) • (LinearMap.proj j : Module.Dual ℝ (Fin n → ℝ)) := by
      ext i
      have hp : ∀ a b : Fin n → ℝ, QuadraticMap.polar Q a b = -2 * inner ℝ (e a) (e b) := by
        intro a b
        simp only [QuadraticMap.polar, Q, QuadraticMap.comp_apply, negNormSq,
          neg_apply, LinearMap.BilinMap.toQuadraticMap_apply, innerₗ_apply_apply,
          LinearEquiv.coe_coe, map_add, LinearMap.add_apply]
        rw [real_inner_comm (e a) (e b)]
        ring
      have hin : ∀ k : Fin n, inner ℝ (e (Pi.single j 1)) (e (Pi.single k 1)) =
          if j = k then (1 : ℝ) else 0 := fun k => by
        rw [show e (Pi.single j 1) = EuclideanSpace.basisFun (Fin n) ℝ j by
            rw [EuclideanSpace.basisFun_apply]; rfl,
          show e (Pi.single k 1) = EuclideanSpace.basisFun (Fin n) ℝ k by
            rw [EuclideanSpace.basisFun_apply]; rfl]
        exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal j k
      simp [hp, hin, Pi.single_apply]
      by_cases h : j = i <;> simp [h]
    rw [hpol, map_smul, LinearMap.smul_apply] at hz
    exact (smul_eq_zero.1 hz).resolve_left (by norm_num)
  obtain ⟨c, hc⟩ := mem_range_algebraMap_of_contractLeft_eq_zero Q _ hcontract
  have hc' : (↑x.1 : CliffordAlgebra (negNormSq V)) = algebraMap ℝ _ c := by
    have h := congrArg φ hc
    rw [AlgEquiv.commutes, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hsq : c * c = 1 := by
    have h := reverse_mul_coe_spin x
    rw [hc', reverse.commutes, ← map_mul] at h
    exact algebraMap_injective_of_invertible_two (negNormSq V) (h.trans (map_one _).symm)
  rcases mul_self_eq_one_iff.1 hsq with rfl | rfl
  · exact Or.inl (Subtype.ext (Units.ext (by rw [hc', map_one]; rfl)))
  · exact Or.inr (Subtype.ext (Units.ext (by rw [hc']; simp [spinNegOne])))

/-- The kernel of the double covering of the special orthogonal group is `{1, -1}`. -/
theorem spinAd_eq_id_iff (x : spin (EuclideanSpace ℝ (Fin n))) :
    spinAd x = LinearMap.id ↔ x = 1 ∨ x = spinNegOne (EuclideanSpace ℝ (Fin n)) := by
  refine ⟨eq_one_or_eq_spinNegOne_of_spinAd_eq_id x, ?_⟩
  rintro (rfl | rfl)
  · exact spinAd_one_eq_id
  · exact spinAd_spinNegOne_eq_id

/-! ### The double covering as a homomorphism to the special orthogonal group -/

/-- The double covering `Spin(n) → SO(n)`: the element `g` goes to the matrix of the rotation
`v ↦ g v g⁻¹`, with the `i`-th coordinate of `g eⱼ g⁻¹` in row `i` and column `j`. -/
def rotation (n : ℕ) :
    spin (EuclideanSpace ℝ (Fin n)) →* Matrix.specialOrthogonalGroup (Fin n) ℝ where
  toFun g := ⟨Matrix.of fun i j => spinAd g (EuclideanSpace.single j 1) i, by
    refine Matrix.mem_specialOrthogonalGroup_iff.2
      ⟨HigherFusion.spinMatrix_mem_orthogonalGroup g, ?_⟩
    have h : (Matrix.of fun i j => spinAd g (EuclideanSpace.single j (1 : ℝ)) i :
        Matrix (Fin n) (Fin n) ℝ) = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (spinAd g) := by
      ext i j
      simp [LinearMap.toMatrix_apply]
    rw [h, LinearMap.det_toMatrix, det_spinAd_eq_one]⟩
  map_one' := Subtype.ext HigherFusion.spinMatrix_one
  map_mul' g h := Subtype.ext (HigherFusion.spinMatrix_mul g h)

/-- The entries of the matrix of an element of the spin group. -/
@[simp]
theorem rotation_apply (g : spin (EuclideanSpace ℝ (Fin n))) (i j : Fin n) :
    (rotation n g : Matrix (Fin n) (Fin n) ℝ) i j = spinAd g (EuclideanSpace.single j 1) i := rfl

/-- The double covering is continuous. -/
theorem continuous_rotation (n : ℕ) : Continuous (rotation n) :=
  HigherFusion.continuous_spinMatrix.subtype_mk _

/-- The double covering is onto the special orthogonal group. -/
theorem rotation_surjective (n : ℕ) : Function.Surjective (rotation n) := fun A => by
  obtain ⟨hO, hdet⟩ := Matrix.mem_specialOrthogonalGroup_iff.1 A.2
  have hstar : A.1.conjTranspose * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hO
  have hinner : ∀ v w : EuclideanSpace ℝ (Fin n),
      inner ℝ (Matrix.toEuclideanLin A.1 v) (Matrix.toEuclideanLin A.1 w) = inner ℝ v w := by
    intro v w
    rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hstar]
    simp
  obtain ⟨g, hg⟩ := exists_spinAd_eq_isometry
    (((Matrix.toEuclideanLin A.1).isometryOfInner hinner).toLinearIsometryEquiv rfl) (by
      change LinearMap.det (Matrix.toLpLin 2 2 A.1) = 1
      rw [Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, hdet])
  refine ⟨g, Subtype.ext (Matrix.ext fun i j => ?_)⟩
  rw [rotation_apply, hg]
  change (Matrix.toLpLin 2 2 A.1 (EuclideanSpace.single j 1)) i = A.1 i j
  simp [Matrix.toLpLin_apply]

/-- The kernel of the double covering is `{1, -1}`. -/
theorem rotation_eq_one_iff (g : spin (EuclideanSpace ℝ (Fin n))) :
    rotation n g = 1 ↔ g = 1 ∨ g = spinNegOne (EuclideanSpace ℝ (Fin n)) := by
  rw [← spinAd_eq_id_iff]
  constructor
  · intro h
    refine (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun j => ?_
    ext i
    have h1 := congrFun (congrFun (congrArg Subtype.val h) i) j
    simpa [Matrix.one_apply] using h1
  · intro h
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    rw [rotation_apply, h]
    simp [Matrix.one_apply]

/-! ### The signs in the spin group -/

/-- The elements `1` and `-1` of the spin group, as a homomorphism from the group of signs. -/
def spinSign (n : ℕ) : ℤˣ →* spin (EuclideanSpace ℝ (Fin n)) :=
  (Units.map (Int.castRingHom (CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin n)))) :
    ℤ →* CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin n))))).codRestrict _ fun ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rw [map_one]
        exact one_mem _
      · exact Subgroup.subset_closure (Or.inl (by simp))

/-- The sign `-1` goes to the element `-1` of the spin group. -/
theorem spinSign_neg_one (n : ℕ) : spinSign n (-1) = spinNegOne (EuclideanSpace ℝ (Fin n)) :=
  Subtype.ext (Units.ext (by simp [spinSign, spinNegOne]))

/-- The elements `1` and `-1` of the spin group differ. -/
theorem spinSign_injective (n : ℕ) : Function.Injective (spinSign n) := by
  refine (injective_iff_map_eq_one _).2 fun ε hε => ?_
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rfl
  · rw [spinSign_neg_one] at hε
    exact absurd hε (spinNegOne_ne_one _)

/-- The kernel of the double covering consists of the signs. -/
theorem rotation_eq_one_iff_exists_spinSign (g : spin (EuclideanSpace ℝ (Fin n))) :
    rotation n g = 1 ↔ ∃ ε, spinSign n ε = g := by
  rw [rotation_eq_one_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, map_one _⟩
    · exact ⟨-1, spinSign_neg_one n⟩
  · rintro ⟨ε, rfl⟩
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact Or.inl (map_one _)
    · exact Or.inr (spinSign_neg_one n)

/-- The signs lie over the identity matrix. -/
@[simp]
theorem rotation_spinSign (n : ℕ) (ε : ℤˣ) : rotation n (spinSign n ε) = 1 :=
  (rotation_eq_one_iff_exists_spinSign _).2 ⟨ε, rfl⟩

/-- The signs are central in the spin group. -/
theorem commute_spinSign (ε : ℤˣ) (g : spin (EuclideanSpace ℝ (Fin n))) :
    Commute (spinSign n ε) g := by
  refine Subtype.ext (Units.ext ?_)
  change ((ε : ℤ) : CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin n)))) * _ = _ *
    ((ε : ℤ) : CliffordAlgebra (negNormSq (EuclideanSpace ℝ (Fin n))))
  exact (Int.cast_commute _ _).eq

/-- The action of the signs on the spin group by multiplication. -/
@[reducible]
def signAction (n : ℕ) : MulAction ℤˣ (spin (EuclideanSpace ℝ (Fin n))) :=
  MulAction.compHom _ (spinSign n)

/-! ### The topology of the spin group -/

/-- The square of a unit vector is `-1`. -/
theorem unitProduct_self (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    unitProduct (u, u) = spinSign n (-1) := by
  rw [spinSign_neg_one]
  refine Subtype.ext (Units.ext ?_)
  change ι _ u.1 * ι _ u.1 = _
  rw [ι_mul_self_of_mem_sphere]
  simp [spinNegOne]

/-- The product of two unit vectors depends continuously on them. -/
theorem continuous_unitProduct (n : ℕ) :
    Continuous (unitProduct (V := EuclideanSpace ℝ (Fin n))) := by
  let V := EuclideanSpace ℝ (Fin n)
  have hι : Continuous (ι (negNormSq V)) := LinearMap.continuous_of_finiteDimensional _
  have h1 : Continuous fun p : Metric.sphere (0 : V) 1 × Metric.sphere (0 : V) 1 =>
      ι (negNormSq V) p.1.1 := hι.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun p : Metric.sphere (0 : V) 1 × Metric.sphere (0 : V) 1 =>
      ι (negNormSq V) p.2.1 := hι.comp (continuous_subtype_val.comp continuous_snd)
  exact (Units.continuous_iff.2 ⟨h1.mul h2, h2.mul h1⟩).subtype_mk _

attribute [local instance] isTopologicalGroup_spin Matrix.isTopologicalGroup_specialOrthogonalGroup
  Matrix.compactSpace_specialOrthogonalGroup

open scoped Pointwise in
/-- The spin group is a countable union of compact sets, the products of a given number of
elements `±1` and `u v`. -/
theorem sigmaCompactSpace_spin (n : ℕ) :
    SigmaCompactSpace (spin (EuclideanSpace ℝ (Fin n))) := by
  let K : Set (spin (EuclideanSpace ℝ (Fin n))) := {1, spinNegOne _} ∪ Set.range unitProduct
  have hK : IsCompact K := ((Set.toFinite _).isCompact).union
    (isCompact_range (continuous_unitProduct n))
  have hpow : ∀ k : ℕ, IsCompact (K ^ k) := fun k => by
    induction k with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ k ih => rw [pow_succ]; exact ih.mul hK
  refine ⟨⟨fun k => K ^ k, hpow, Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ?_⟩⟩
  induction g using induction_spin with
  | neg_one => exact ⟨1, by rw [pow_one]; exact Or.inl (Or.inr rfl)⟩
  | pair p => exact ⟨1, by rw [pow_one]; exact Or.inr ⟨p, rfl⟩⟩
  | one => exact ⟨0, by rw [pow_zero]; exact rfl⟩
  | mul g h hg hh =>
    obtain ⟨k, hk⟩ := hg
    obtain ⟨l, hl⟩ := hh
    exact ⟨k + l, by rw [pow_add]; exact Set.mul_mem_mul hk hl⟩

/-- The double covering is an open map. -/
theorem isOpenMap_rotation (n : ℕ) : IsOpenMap (rotation n) :=
  have := sigmaCompactSpace_spin n
  (rotation n).isOpenMap_of_sigmaCompact (rotation_surjective n) (continuous_rotation n)

/-- Negation has no fixed point near any element `g` of the spin group: on the open set where the
scalar part of `g⁻¹ x` is positive, the scalar part of `-g⁻¹ x` is negative. -/
theorem exists_nhds_disjoint_neg (g : spin (EuclideanSpace ℝ (Fin n))) :
    ∃ U ∈ nhds g, ∀ x ∈ U, spinNegOne _ * x ∉ U := by
  let V := EuclideanSpace ℝ (Fin n)
  let f : spin V → ℝ := fun x =>
    scalarPart V ((g⁻¹ * x : spin V) : (CliffordAlgebra (negNormSq V))ˣ)
  have hf : Continuous f := by
    have h : Continuous (scalarPart V) := IsModuleTopology.continuous_of_linearMap _
    exact h.comp (Units.continuous_val.comp
      (continuous_subtype_val.comp (continuous_const.mul continuous_id)))
  have hneg : ∀ x, f (spinNegOne V * x) = -f x := fun x => by
    have h : g⁻¹ * (spinNegOne V * x) = spinNegOne V * (g⁻¹ * x) := by
      rw [← spinSign_neg_one, ← mul_assoc, ← (commute_spinSign (-1) g⁻¹).eq, mul_assoc]
    change scalarPart V ((g⁻¹ * (spinNegOne V * x) : spin V) : (CliffordAlgebra (negNormSq V))ˣ) = _
    rw [h]
    simp [spinNegOne, f]
  refine ⟨{x | 0 < f x}, (isOpen_lt continuous_const hf).mem_nhds ?_, fun x hx hx' => ?_⟩
  · change 0 < f g
    have h := scalarPart_algebraMap V 1
    rw [map_one] at h
    simp only [f, inv_mul_cancel, OneMemClass.coe_one, Units.val_one, h]
    exact one_pos
  · have h1 : 0 < f x := hx
    have h2 : 0 < f (spinNegOne V * x) := hx'
    rw [hneg] at h2
    linarith

/-- The double covering `Spin(n) → SO(n)` is a quotient covering map for the action of the group
of signs by multiplication. -/
theorem isQuotientCoveringMap_rotation (n : ℕ) :
    letI := signAction n
    IsQuotientCoveringMap (rotation n) ℤˣ :=
  letI := signAction n
  { (isOpenMap_rotation n).isQuotientMap (continuous_rotation n) (rotation_surjective n) with
    continuous_const_smul := fun ε => continuous_const.mul continuous_id
    apply_eq_iff_mem_orbit := by
      intro g h
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, rotation_eq_one_iff_exists_spinSign]
      exact exists_congr fun ε => eq_mul_inv_iff_mul_eq
    disjoint := fun g => by
      obtain ⟨U, hU, h⟩ := exists_nhds_disjoint_neg g
      refine ⟨U, hU, fun ε hε => ?_⟩
      rcases Int.units_eq_one_or ε with rfl | rfl
      · rfl
      · obtain ⟨-, ⟨x, hx, rfl⟩, hx'⟩ := hε
        refine absurd ?_ (h x hx)
        rw [← spinSign_neg_one]
        exact hx' }

/-- The double covering is a covering map. -/
theorem isCoveringMap_rotation (n : ℕ) : IsCoveringMap (rotation n) :=
  letI := signAction n
  (isQuotientCoveringMap_rotation n).isCoveringMap

/-- The spin group of `ℝⁿ` is compact: its double covering of the compact special orthogonal group
is a closed map with finite fibres. -/
theorem compactSpace_spin (n : ℕ) : CompactSpace (spin (EuclideanSpace ℝ (Fin n))) := by
  have hclosed : IsClosedMap (rotation n) := fun C hC => by
    have h : rotation n ⁻¹' (rotation n '' C) = C ∪ (spinNegOne _ * ·) ⁻¹' C := by
      ext g
      constructor
      · rintro ⟨c, hc, hcg⟩
        have h1 : rotation n (c * g⁻¹) = 1 := by rw [map_mul, map_inv, hcg, mul_inv_cancel]
        rcases (rotation_eq_one_iff _).1 h1 with h2 | h2
        · exact Or.inl (mul_inv_eq_one.1 h2 ▸ hc)
        · refine Or.inr ?_
          change spinNegOne _ * g ∈ C
          rwa [← h2, inv_mul_cancel_right]
      · rintro (hg | hg)
        · exact ⟨g, hg, rfl⟩
        · exact ⟨_, hg, by rw [map_mul, ← spinSign_neg_one, rotation_spinSign, one_mul]⟩
    have hq := (isOpenMap_rotation n).isQuotientMap (continuous_rotation n) (rotation_surjective n)
    rw [← hq.isClosed_preimage, h]
    exact hC.union (hC.preimage (continuous_const.mul continuous_id))
  have hproper : IsProperMap (rotation n) := by
    refine isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨continuous_rotation n, hclosed,
      fun A => ?_⟩
    obtain ⟨g, rfl⟩ := rotation_surjective n A
    refine Set.Finite.isCompact
      ((Set.toFinite (Set.range fun ε : ℤˣ => spinSign n ε * g)).subset ?_)
    intro h hh
    have h1 : rotation n (h * g⁻¹) = 1 := by
      rw [map_mul, map_inv, show rotation n h = rotation n g from hh, mul_inv_cancel]
    obtain ⟨ε, hε⟩ := (rotation_eq_one_iff_exists_spinSign _).1 h1
    exact ⟨ε, mul_inv_eq_iff_eq_mul.1 hε.symm ▸ rfl⟩
  exact ⟨by simpa using hproper.isCompact_preimage isCompact_univ⟩

/-- Every element of the spin group is joined by a path to `1` or to `-1`. -/
theorem exists_joined_spinSign (g : spin (EuclideanSpace ℝ (Fin n))) :
    ∃ ε, Joined (spinSign n ε) g := by
  induction g using induction_spin with
  | neg_one => exact ⟨-1, by rw [spinSign_neg_one]⟩
  | one => exact ⟨1, by rw [map_one]⟩
  | mul g h hg hh =>
    obtain ⟨ε, hε⟩ := hg
    obtain ⟨η, hη⟩ := hh
    exact ⟨ε * η, by rw [map_mul]; exact hε.mul hη⟩
  | pair p =>
    rcases Nat.lt_or_ge 1 n with hn | hn
    · have h1 : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
        isPathConnected_sphere (by
          have h2 : 1 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
            rwa [finrank_euclideanSpace_fin]
          exact_mod_cast Module.lt_rank_of_lt_finrank h2) 0 zero_le_one
      obtain ⟨γ⟩ := (isPathConnected_iff_pathConnectedSpace.1 h1).joined p.1 p.2
      exact ⟨-1, ⟨(γ.map ((continuous_unitProduct n).comp (Continuous.prodMk_right p.1))).cast
        (unitProduct_self p.1).symm rfl⟩⟩
    · have h1 : rotation n (unitProduct p) = 1 := by
        refine Subtype.ext ?_
        have hdet := (Matrix.mem_specialOrthogonalGroup_iff.1 (rotation n (unitProduct p)).2).2
        interval_cases n
        · exact Subsingleton.elim _ _
        · ext i j
          rw [Matrix.det_fin_one] at hdet
          rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
          exact hdet
      obtain ⟨ε, hε⟩ := (rotation_eq_one_iff_exists_spinSign _).1 h1
      exact ⟨ε, hε ▸ Joined.refl _⟩

/-! ### The retraction of the matrices of positive determinant to the rotations -/

/-- The columns of a matrix of positive determinant, as a positive frame of `ℝⁿ`. -/
def columns (n : ℕ) : C(↥(Matrix.DetPos (Fin n)), Manifold.ClosedBall.PositiveFrames n) where
  toFun A := ⟨fun j => WithLp.toLp 2 fun i => A.1 i j, by
    have h : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix
        (fun j => WithLp.toLp 2 fun i => A.1 i j) = A.1 := by
      ext i j
      simp [Basis.toMatrix_apply]
    change 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det _
    rw [Basis.det_apply, h]
    exact A.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    exact (continuous_apply_apply i j).comp continuous_subtype_val

/-- A special orthogonal matrix has positive determinant. -/
def toDetPos (n : ℕ) : C(Matrix.specialOrthogonalGroup (Fin n) ℝ, ↥(Matrix.DetPos (Fin n))) where
  toFun A := ⟨A.1, by
    change 0 < A.1.det
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 A.2).2]
    exact one_pos⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The Gram–Schmidt process, applied to the columns of a matrix of positive determinant, gives a
special orthogonal matrix. -/
def orthogonalize (n : ℕ) :
    C(↥(Matrix.DetPos (Fin n)), Matrix.specialOrthogonalGroup (Fin n) ℝ) where
  toFun A := ⟨Matrix.of fun i j =>
      (Manifold.ClosedBall.PositiveFrames.orthonormalize n (columns n A)).1 j i, by
    set w := Manifold.ClosedBall.PositiveFrames.orthonormalize n (columns n A)
    have hw := Manifold.ClosedBall.PositiveFrames.orthonormal_orthonormalize (columns n A)
    have hO : (Matrix.of fun i j => w.1 j i : Matrix (Fin n) (Fin n) ℝ) ∈
        Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      have h := orthonormal_iff_ite.1 hw i j
      simpa [Matrix.mul_apply, PiLp.inner_apply, Matrix.one_apply, mul_comm] using h
    refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨hO, ?_⟩
    have hpos : 0 < (Matrix.of fun i j => w.1 j i : Matrix (Fin n) (Fin n) ℝ).det := by
      have h : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.toMatrix w.1 =
          Matrix.of fun i j => w.1 j i := by
        ext i j
        simp [Basis.toMatrix_apply]
      rw [← h, ← Basis.det_apply]
      exact w.2
    have h2 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hO)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
    nlinarith⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    have h : Continuous fun A : ↥(Matrix.DetPos (Fin n)) =>
        (Manifold.ClosedBall.PositiveFrames.orthonormalize n (columns n A)).1 j :=
      (continuous_apply j).comp (continuous_subtype_val.comp ((map_continuous _).comp
        (map_continuous (columns n))))
    exact (PiLp.continuous_apply 2 (fun _ : Fin n => ℝ) i).comp h

/-- The Gram–Schmidt process keeps special orthogonal matrices. -/
theorem orthogonalize_toDetPos (A : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    orthogonalize n (toDetPos n A) = A := by
  have hO := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 A.2).1
  have hw : Orthonormal ℝ (columns n (toDetPos n A)).1 := by
    rw [orthonormal_iff_ite]
    intro i j
    have h := congrFun (congrFun hO i) j
    simpa [columns, toDetPos, Matrix.mul_apply, PiLp.inner_apply, Matrix.one_apply,
      mul_comm] using h
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  change (Manifold.ClosedBall.PositiveFrames.orthonormalize n (columns n (toDetPos n A))).1 j i = _
  rw [Manifold.ClosedBall.PositiveFrames.orthonormalize_eq_self hw]
  rfl

/-- The special orthogonal group is locally path-connected. -/
theorem locallyPathConnectedSpace_specialOrthogonalGroup (n : ℕ) :
    LocallyPathConnectedSpace (Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  have hopen : IsOpen (Matrix.DetPos (Fin n)) :=
    isOpen_lt continuous_const continuous_id.matrix_det
  have : LocallyPathConnectedSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyPathConnectedSpace (Fin n → Fin n → ℝ))
  have := hopen.locallyPathConnectedSpace
  exact (Topology.IsQuotientMap.of_inverse (map_continuous (toDetPos n))
    (map_continuous (orthogonalize n)) orthogonalize_toDetPos).locallyPathConnectedSpace

/-- The spin group of `ℝⁿ` is locally path-connected. -/
theorem locallyPathConnectedSpace_spin (n : ℕ) :
    LocallyPathConnectedSpace (spin (EuclideanSpace ℝ (Fin n))) :=
  have := locallyPathConnectedSpace_specialOrthogonalGroup n
  (isCoveringMap_rotation n).isLocalHomeomorph.locallyPathConnectedSpace

/-! ### Half turns and the value of a character on a loop of rotations -/

/-- The unit vector `cos φ eᵢ + sin φ eⱼ`. -/
def planeVector (i j : Fin n) (h : i ≠ j) (φ : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  ⟨Real.cos φ • EuclideanSpace.single i 1 + Real.sin φ • EuclideanSpace.single j 1, by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, norm_add_sq_real]
    simp [norm_smul, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left, h]⟩

/-- The product of a unit vector with its negative is `1`. -/
theorem unitProduct_neg_self (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (h : (v : EuclideanSpace ℝ (Fin n)) = -u) : unitProduct (v, u) = 1 := by
  refine Subtype.ext (Units.ext ?_)
  change ι _ v.1 * ι _ u.1 = _
  rw [h, map_neg, neg_mul, ι_mul_self_of_mem_sphere]
  simp

/-- The path `cos (π t) + sin (π t) eᵢ eⱼ` in the spin group from `1` to `-1` lies over the loop of
rotations of the plane of `eᵢ` and `eⱼ`. -/
theorem exists_path_planeRotation (i j : Fin n) (h : i ≠ j) :
    ∃ δ : Path (1 : spin (EuclideanSpace ℝ (Fin n))) (spinSign n (-1)), ∀ t : unitInterval,
      (rotation n (δ t) : Matrix (Fin n) (Fin n) ℝ) =
        Matrix.planeRotation i j (Circle.exp (2 * Real.pi * t) : ℂ) := by
  have hu : Continuous (planeVector i j h) := Continuous.subtype_mk (by fun_prop) _
  refine ⟨{ toFun := fun t => spinSign n (-1) *
              unitProduct (planeVector i j h (Real.pi * t), planeVector i j h 0)
            continuous_toFun := continuous_const.mul ((continuous_unitProduct n).comp
              ((hu.comp (continuous_const.mul continuous_subtype_val)).prodMk continuous_const))
            source' := ?_
            target' := ?_ }, fun t => ?_⟩
  · rw [Set.Icc.coe_zero, mul_zero, unitProduct_self, ← map_mul, neg_mul_neg, one_mul, map_one]
  · rw [unitProduct_neg_self _ _ (by simp [planeVector]), mul_one]
  · ext a b
    change (rotation n (spinSign n (-1) * _) : Matrix (Fin n) (Fin n) ℝ) a b = _
    rw [map_mul, rotation_spinSign, one_mul, rotation_apply, spinAd_unitProduct,
      reflection_of_mem_sphere, reflection_of_mem_sphere,
      Matrix.planeRotation_apply]
    have hre : ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).re =
        2 * Real.cos (Real.pi * t) ^ 2 - 1 := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, mul_assoc, Real.cos_two_mul]
    have him : ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ).im =
        2 * Real.sin (Real.pi * t) * Real.cos (Real.pi * t) := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, mul_assoc, Real.sin_two_mul]
    rw [hre, him]
    have hcs := Real.sin_sq_add_cos_sq (Real.pi * t)
    set c := Real.cos (Real.pi * t) with hc
    set s := Real.sin (Real.pi * t) with hs
    simp only [planeVector, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, ← hc, ← hs]
    simp only [inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply,
      PiLp.single_apply, smul_eq_mul, map_one, one_mul, RCLike.conj_to_real]
    have h' := h.symm
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = a
      · subst hb
        simp [h, h']
        ring
      · by_cases hb' : b = j
        · subst hb'
          simp [h, h']
        · simp [Ne.symm hb, Ne.symm hb']
    · by_cases ha' : a = j
      · subst ha'
        by_cases hb : b = i
        · subst hb
          simp [h']
          ring
        · by_cases hb' : b = a
          · subst hb'
            simp [h, h']
            linear_combination (-2 : ℝ) * hcs
          · simp [h', Ne.symm hb, Ne.symm hb']
      · simp [ha, ha', eq_comm]
/-- The base point `1` of the spin group over the identity matrix. -/
def basePoint (n : ℕ) : rotation n ⁻¹' {1} := ⟨1, map_one _⟩

/-- The character of the fundamental group of the special orthogonal group that the double covering
defines: a loop of rotations from the identity lifts to a path in the spin group from `1` to the
value of the character. -/
def coverCharacter (n : ℕ) :
    FundamentalGroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) 1 →* ℤˣ :=
  letI := signAction n
  (MulOpposite.opMulEquiv (M := ℤˣ)).symm.toMonoidHom.comp
    ((isQuotientCoveringMap_rotation n).fundamentalGroupToMulOpposite (basePoint n))

/-- The value of the character on a loop is the end of the lifted path. -/
theorem coverCharacter_eq (ε : ℤˣ)
    (δ : Path (1 : spin (EuclideanSpace ℝ (Fin n))) (spinSign n ε))
    (m : Path (1 : Matrix.specialOrthogonalGroup (Fin n) ℝ) 1) (hm : ∀ t, m t = rotation n (δ t)) :
    coverCharacter n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = ε := by
  let _ := signAction n
  have hp := isQuotientCoveringMap_rotation n
  have h1 := hp.isCoveringMap.monodromy_eq_of_map_eq (γ := Path.Homotopic.Quotient.mk m)
    (ex := basePoint n) (ey := ⟨spinSign n ε, rotation_spinSign n ε⟩)
    (Path.Homotopic.Quotient.mk δ)
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => (hm t).symm)))
  have h : hp.fundamentalGroupToMulOpposite (basePoint n)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)) = MulOpposite.op ε := by
    rw [hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
    refine Eq.trans ?_ (congrArg Subtype.val h1).symm
    exact mul_one (spinSign n ε)
  exact congrArg MulOpposite.unop h

/-- A homomorphism from the fundamental group of the matrices of positive determinant to the group
of signs that is `-1` on the rotation loops is the character of the double covering. -/
theorem monoidHom_eq_of_path (χ : FundamentalGroup ↥(Matrix.DetPos (Fin n)) 1 →* ℤˣ)
    (hχ : ∀ (i j : Fin n) (h : i ≠ j), χ (Matrix.rotationClass i j h) = -1) (ε : ℤˣ)
    (δ : Path (1 : spin (EuclideanSpace ℝ (Fin n))) (spinSign n ε))
    (ℓ : Path (1 : ↥(Matrix.DetPos (Fin n))) 1)
    (hℓ : ∀ t, (ℓ t : Matrix (Fin n) (Fin n) ℝ) = rotation n (δ t)) :
    χ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = ε := by
  have h1 : orthogonalize n 1 = 1 := orthogonalize_toDetPos 1
  let ψ := (coverCharacter n).comp (FundamentalGroup.mapOfEq (orthogonalize n) h1)
  have hψ : ∀ (ε : ℤˣ) (δ : Path (1 : spin (EuclideanSpace ℝ (Fin n))) (spinSign n ε))
      (ℓ : Path (1 : ↥(Matrix.DetPos (Fin n))) 1),
      (∀ t, (ℓ t : Matrix (Fin n) (Fin n) ℝ) = rotation n (δ t)) →
        ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = ε := by
    intro ε δ ℓ hℓ
    have h2 : ψ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) =
        coverCharacter n (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((ℓ.map (map_continuous (orthogonalize n))).cast h1.symm h1.symm))) := by
      change coverCharacter n (FundamentalGroup.mapOfEq _ _ _) = _
      rw [FundamentalGroup.mapOfEq_apply]
      rfl
    rw [h2]
    refine coverCharacter_eq ε δ _ fun t => ?_
    have h3 : ℓ t = toDetPos n (rotation n (δ t)) := Subtype.ext (hℓ t)
    change orthogonalize n (ℓ t) = _
    rw [h3, orthogonalize_toDetPos]
  have h4 : χ = ψ := by
    refine MonoidHom.eq_of_eqOn_dense (Matrix.DetPos.closure_rotationClass n) ?_
    rintro _ ⟨⟨⟨i, j⟩, h⟩, rfl⟩
    obtain ⟨δ', hδ'⟩ := exists_path_planeRotation i j h
    rw [hχ]
    exact (hψ (-1) δ' _ fun t => (hδ' t).symm).symm
  rw [h4]
  exact hψ ε δ ℓ hℓ

end FurtherNotions.SpinReduction
