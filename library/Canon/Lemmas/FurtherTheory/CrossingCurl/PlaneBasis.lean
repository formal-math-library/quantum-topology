/-
The basis of the skein of the plane by the crossing and curl relations.
-/
import Canon.Lemmas.Homfly.CrossingCurlSpan
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Group.UniqueProds.Basic

/-!
# The skein of the plane by the crossing and curl relations

For invertible `z` the module of the two relations over the plane is free on the empty link and
the flat circle, over every commutative ring.  Where `v⁻¹ - v` is no zero divisor the coordinates
are read off from the coefficient of the empty link and the value of a link.  Over other rings the
coordinates are the images of those over the Laurent polynomials `ℤ[x^±1, v^±1, z^±1]`.

## Main results

* `FurtherTheory.CrossingCurl.exists_planeBasis`: the basis.
-/

noncomputable section

namespace FurtherTheory.CrossingCurl

open Set Homfly Homfly.AxisStrands

variable {R : Type*} [CommRing R] (x v : Rˣ) {z : R}

/-- The flat circle as a link of the plane. -/
abbrev flatCircle : ClosedLink (univ : Set ℂ) :=
  ⟨PlaneCircle.circle, PlaneCircle.isSurfaceTangle_circle⟩

/-- The flat circle has a point. -/
theorem points_flatCircle_ne : flatCircle.1.points ≠ ∅ := fun h =>
  one_ne_zero ((points_eq_empty_iff _).1 h).2

/-- A link of the plane without points has the class of the empty link. -/
theorem mk_eq_mk_empty (z : R) {L : ClosedLink (univ : Set ℂ)} (h : L.1.points = ∅) :
    CrossingCurlSkein.mk x v z L = CrossingCurlSkein.mk x v z (ClosedLink.empty univ) :=
  CrossingCurlSkein.mk_congr
    (AnnulusLoop.mk_eq_of_points_eq (h.trans ((points_eq_empty_iff _).2 ⟨rfl, rfl⟩).symm))

/-- Coordinates where `v⁻¹ - v` is no zero divisor. -/
theorem exists_coordinates_of_isRegular (hz : IsUnit z) (hv : IsRegular ((↑v⁻¹ : R) - v)) :
    ∃ e : CrossingCurlSkein (univ : Set ℂ) x v z ≃ₗ[R] R × R,
      e (CrossingCurlSkein.mk x v z (ClosedLink.empty univ)) = (1, 0) ∧
      e (CrossingCurlSkein.mk x v z flatCircle) = (0, 1) := by
  let E := CrossingCurlSkein.mk x v z (ClosedLink.empty (univ : Set ℂ))
  let C := CrossingCurlSkein.mk x v z flatCircle
  let U := CrossingCurlSkein.proj univ x v z (Finsupp.single
    (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1)) 1)
  let g : R × R →ₗ[R] CrossingCurlSkein (univ : Set ℂ) x v z :=
    (LinearMap.toSpanSingleton R _ E).coprod (LinearMap.toSpanSingleton R _ C)
  let ε := CrossingCurlSkein.emptyCoefficient (univ : Set ℂ) x v z
  let X := (planeValue (F := univ) x v hz).comp (CrossingCurlSkein.toClosedSkein univ x v z)
  have he : (ClosedLink.empty (univ : Set ℂ)).1.points = ∅ :=
    (points_eq_empty_iff _).2 ⟨rfl, rfl⟩
  have hεE : ε E = 1 :=
    (CrossingCurlSkein.emptyCoefficient_mk _ x v z _).trans (if_pos he)
  have hεC : ε C = 0 :=
    (CrossingCurlSkein.emptyCoefficient_mk _ x v z _).trans (if_neg points_flatCircle_ne)
  have hU : z * X U = (↑v⁻¹ : R) - v := by
    simpa [X, U, planeValue_empty] using
      congrArg (planeValue x v hz) (CrossingCurlSkein.smul_toClosedSkein_strand x v z)
  have hC : z * X C = (↑v⁻¹ : R) - v := by
    simpa [X, C, CrossingCurlSkein.toClosedSkein_mk, planeValue_empty] using
      congrArg (planeValue x v hz) (CrossingCurlSkein.smul_closedSkein_circle x v z)
  have hinj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun ⟨a, b⟩ h => by
    have ha : a = 0 := by simpa [g, hεE, hεC] using congrArg ε h
    have hb : z * (b * X C) = 0 := by simpa [g, ha] using congrArg (fun w => z * X w) h
    rw [mul_left_comm, hC, ← zero_mul ((↑v⁻¹ : R) - v)] at hb
    rw [ha, hv.right hb]
    rfl
  have hmk : ∀ D : ClosedLink (univ : Set ℂ), ∃ p, g p = CrossingCurlSkein.mk x v z D := by
    intro D
    by_cases hD : D.1.points = ∅
    · exact ⟨(1, 0), by simp [g, E, mk_eq_mk_empty x v z hD]⟩
    · obtain ⟨a, ha⟩ := CrossingCurlSkein.exists_mk_eq_smul_strand x v z hz D hD
      obtain ⟨c, hc⟩ :=
        CrossingCurlSkein.exists_mk_eq_smul_strand x v z hz flatCircle points_flatCircle_ne
      have hc' := hC
      simp only [C, hc, map_smul, smul_eq_mul] at hc'
      rw [mul_left_comm, hU] at hc'
      have hc1 : c = 1 := hv.right (hc'.trans (one_mul _).symm)
      exact ⟨(0, a), by simp [g, C, hc, hc1, ha]⟩
  have hsurj : Function.Surjective g := fun w => by
    induction w using CrossingCurlSkein.induction_mk with
    | zero => exact ⟨0, map_zero g⟩
    | add a b ha hb =>
      obtain ⟨p, rfl⟩ := ha
      obtain ⟨q, rfl⟩ := hb
      exact ⟨p + q, map_add g p q⟩
    | smul r D =>
      obtain ⟨p, hp⟩ := hmk D
      exact ⟨r • p, by rw [map_smul, hp]⟩
  refine ⟨(LinearEquiv.ofBijective g ⟨hinj, hsurj⟩).symm, (LinearEquiv.symm_apply_eq _).2 ?_,
    (LinearEquiv.symm_apply_eq _).2 ?_⟩
  · show E = g (1, 0)
    simp [g]
  · show C = g (0, 1)
    simp [g]

/-- The ring `ℤ[x^±1, v^±1, z^±1]`. -/
abbrev LaurentThree : Type :=
  AddMonoidAlgebra ℤ (ℤ × ℤ × ℤ)

/-- The unit of `ℤ[x^±1, v^±1, z^±1]` with the exponents `n`. -/
def monomialUnit (n : ℤ × ℤ × ℤ) : LaurentThreeˣ :=
  ((AddMonoidAlgebra.of ℤ (ℤ × ℤ × ℤ)).comp
    (MonoidHom.id (Multiplicative (ℤ × ℤ × ℤ)))).toHomUnits (Multiplicative.ofAdd n)

/-- The value of a monomial unit. -/
theorem monomialUnit_val (n : ℤ × ℤ × ℤ) :
    (monomialUnit n : LaurentThree) = AddMonoidAlgebra.single n 1 :=
  rfl

/-- Three units are the images of the three variables. -/
theorem exists_specialise (x v u : Rˣ) :
    ∃ φ : LaurentThree →+* R, Units.map φ.toMonoidHom (monomialUnit (1, 0, 0)) = x ∧
      Units.map φ.toMonoidHom (monomialUnit (0, 1, 0)) = v ∧
      φ (monomialUnit (0, 0, 1)) = u := by
  let h : Multiplicative (ℤ × ℤ × ℤ) →* R :=
    (Units.coeHom R).comp
      { toFun := fun n => x ^ n.toAdd.1 * v ^ n.toAdd.2.1 * u ^ n.toAdd.2.2
        map_one' := by simp
        map_mul' := fun a b => by
          simp [zpow_add]
          ac_rfl }
  have hφ : ∀ n, AddMonoidAlgebra.lift ℤ R (ℤ × ℤ × ℤ) h (monomialUnit n : LaurentThree) =
      h (Multiplicative.ofAdd n) := fun n => by
    rw [monomialUnit_val, AddMonoidAlgebra.lift_single, one_smul]
  refine ⟨(AddMonoidAlgebra.lift ℤ R (ℤ × ℤ × ℤ) h).toRingHom, Units.ext ?_, Units.ext ?_, ?_⟩
  · exact (hφ _).trans (by simp [h])
  · exact (hφ _).trans (by simp [h])
  · exact (hφ _).trans (by simp [h])

/-- In `ℤ[x^±1, v^±1, z^±1]` the element `v⁻¹ - v` is no zero divisor. -/
theorem isRegular_loop :
    IsRegular ((↑(monomialUnit (0, 1, 0))⁻¹ : LaurentThree) - monomialUnit (0, 1, 0)) := by
  refine IsRegular.of_ne_zero fun h => ?_
  obtain ⟨φ, -, hv, -⟩ := exists_specialise (R := ℚ) 1 (Units.mk0 2 two_ne_zero) 1
  have h' := congrArg φ h
  rw [map_sub, map_zero] at h'
  have hvi : φ ↑(monomialUnit (0, 1, 0))⁻¹ = ((Units.mk0 (2 : ℚ) two_ne_zero)⁻¹ : ℚˣ) := by
    rw [← hv, ← map_inv]; rfl
  rw [hvi, show φ (monomialUnit (0, 1, 0)) = (Units.mk0 (2 : ℚ) two_ne_zero : ℚ) from
    congrArg Units.val hv] at h'
  norm_num at h'

/-- For invertible `z` the skein of the plane by the two relations is free on the empty link and
the flat circle. -/
theorem exists_planeBasis (hz : IsUnit z) :
    ∃ e : CrossingCurlSkein (univ : Set ℂ) x v z ≃ₗ[R] R × R,
      e (CrossingCurlSkein.mk x v z (ClosedLink.empty univ)) = (1, 0) ∧
      e (CrossingCurlSkein.mk x v z flatCircle) = (0, 1) := by
  set X₀ := monomialUnit (1, 0, 0)
  set V₀ := monomialUnit (0, 1, 0)
  set Z₀ : LaurentThree := ↑(monomialUnit (0, 0, 1)) with hZ₀
  obtain ⟨φ, hx, hv, hu⟩ := exists_specialise x v hz.unit
  rw [IsUnit.unit_spec, ← hZ₀] at hu
  have hx' : φ X₀ = x := congrArg Units.val hx
  have hxi : φ ↑X₀⁻¹ = ↑x⁻¹ := by rw [← hx, ← map_inv]; rfl
  have hv' : φ V₀ = v := congrArg Units.val hv
  have hvi : φ ↑V₀⁻¹ = ↑v⁻¹ := by rw [← hv, ← map_inv]; rfl
  obtain ⟨e₀, hE₀, hC₀⟩ :=
    exists_coordinates_of_isRegular X₀ V₀ (z := Z₀) (Units.isUnit _) isRegular_loop
  let c₀ : Quot (FramedCurves.Isotopic (IsSurfaceTangle (univ : Set ℂ) ∅ ∅)) → R × R := fun q =>
    Prod.map φ φ (e₀ (CrossingCurlSkein.proj univ X₀ V₀ Z₀ (Finsupp.single q 1)))
  have key : ∀ w, w ∈ skeinRelators (thickening univ) (IsSurfaceTangle univ ∅ ∅) x v z →
      Finsupp.linearCombination R c₀ w = 0 := by
    rintro w (⟨ψ, Tp, Tm, Tz, h₁, h₂, h₃, h₄, h₅, h₆, rfl⟩ | ⟨ψ, T, T', h₁, h₂, h₃, h₄, rfl⟩)
    · have h := congrArg e₀ (CrossingCurlSkein.proj_eq_zero_iff (x := X₀) (v := V₀) (z := Z₀).2
        (Submodule.subset_span (Or.inl ⟨ψ, Tp, Tm, Tz, h₁, h₂, h₃, h₄, h₅, h₆, rfl⟩)))
      rw [map_zero, map_sub, map_sub, map_sub, map_sub] at h
      simp only [CrossingCurlSkein.proj_single, map_smul] at h
      have h' := congrArg (Prod.map φ φ) h
      simp only [map_sub, Finsupp.linearCombination_single, c₀, CrossingCurlSkein.proj_single,
        one_smul]
      simpa [Prod.ext_iff, hx', hxi, hu] using h'
    · have h := congrArg e₀ (CrossingCurlSkein.proj_eq_zero_iff (x := X₀) (v := V₀) (z := Z₀).2
        (Submodule.subset_span (Or.inr ⟨ψ, T, T', h₁, h₂, h₃, h₄, rfl⟩)))
      rw [map_zero, map_sub, map_sub] at h
      simp only [CrossingCurlSkein.proj_single, map_smul] at h
      have h' := congrArg (Prod.map φ φ) h
      simp only [map_sub, Finsupp.linearCombination_single, c₀, CrossingCurlSkein.proj_single,
        one_smul]
      simpa [Prod.ext_iff, hx', hvi] using h'
  let G : CrossingCurlSkein (univ : Set ℂ) x v z →ₗ[R] R × R :=
    Submodule.liftQ _ (Finsupp.linearCombination R c₀)
      (Submodule.span_le.2 fun w hw => LinearMap.mem_ker.2 (key w hw))
  have hG : ∀ L : ClosedLink (univ : Set ℂ), G (CrossingCurlSkein.mk x v z L) =
      Prod.map φ φ (e₀ (CrossingCurlSkein.mk X₀ V₀ Z₀ L)) := fun L => by
    refine (Finsupp.linearCombination_single R 1 _).trans ?_
    rw [one_smul]
    rfl
  have hGE : G (CrossingCurlSkein.mk x v z (ClosedLink.empty univ)) = (1, 0) := by
    rw [hG, hE₀]; simp
  have hGC : G (CrossingCurlSkein.mk x v z flatCircle) = (0, 1) := by
    rw [hG, hC₀]; simp
  let g : R × R →ₗ[R] CrossingCurlSkein (univ : Set ℂ) x v z :=
    (LinearMap.toSpanSingleton R _ (CrossingCurlSkein.mk x v z (ClosedLink.empty univ))).coprod
      (LinearMap.toSpanSingleton R _ (CrossingCurlSkein.mk x v z flatCircle))
  have hgG : ∀ w, g (G w) = w := by
    intro w
    induction w using CrossingCurlSkein.induction_mk with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | smul r D =>
      rw [map_smul, map_smul]
      congr 1
      by_cases hD : D.1.points = ∅
      · rw [mk_eq_mk_empty x v z hD, hGE]
        simp [g]
      · obtain ⟨a, ha⟩ := CrossingCurlSkein.exists_mk_eq_smul_strand x v z hz D hD
        obtain ⟨c, hc⟩ :=
          CrossingCurlSkein.exists_mk_eq_smul_strand x v z hz flatCircle points_flatCircle_ne
        set U := CrossingCurlSkein.proj univ x v z (Finsupp.single
          (AnnulusLoop.braidClass mem_interior_univ (1 : Braid.BraidGroup 1)) 1)
        have h : c • G U = (0, 1) := by rw [← map_smul, ← hc, hGC]
        have h1 : c * (G U).1 = 0 := congrArg Prod.fst h
        have h2 : c * (G U).2 = 1 := congrArg Prod.snd h
        have h0 : (G U).1 = 0 := by linear_combination (G U).2 * h1 - (G U).1 * h2
        rw [ha, map_smul, map_smul]
        congr 1
        rw [← Prod.mk.eta (p := G U), h0]
        simp only [g, LinearMap.coprod_apply, LinearMap.toSpanSingleton_apply, zero_smul, zero_add,
          hc, smul_smul]
        rw [mul_comm, h2, one_smul]
  have hGg : ∀ p, G (g p) = p := fun p => by
    simp [g, hGE, hGC]
  exact ⟨LinearEquiv.ofLinearMap G g (LinearMap.ext hGg) (LinearMap.ext hgG), hGE, hGC⟩

end FurtherTheory.CrossingCurl

end
