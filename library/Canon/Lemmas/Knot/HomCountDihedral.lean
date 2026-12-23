/-
Homomorphisms from a knot group to the symmetric group on three letters and to the dihedral group
of order ten: colourings, the Jones and Kauffman polynomials, Vassiliev invariants.
-/
import Canon.Lemmas.Knot.HomCountColourings
import Canon.Lemmas.Knot.ColouringValues
import Canon.Lemmas.Knot.HomCountLimitJones
import Canon.Lemmas.Knot.HomCountLimitKauffman
import Canon.Lemmas.Knot.SingularLinkMap
import Canon.Lemmas.Vassiliev.FoxColouringNotVassiliev
import Canon.Lemmas.Diagram.ExistsCode
import Canon.Lemmas.LinkPoly.KauffmanExistence
import Canon.Lemmas.LinkPoly.JonesSkein
import Canon.Lemmas.Knot.ExteriorRetraction

/-!
# Homomorphisms from a knot group to `S₃` and `D₅`

For a knot `K` of the 3-sphere and `p = 3, 5` the number of homomorphisms from the group of `K`
to the dihedral group of order `2 p` is `p` plus the number of Fox colourings modulo `p` of a
diagram of `K`, and this number of colourings is `3 |V|²` at `t = e ^ (iπ / 3)` for the Jones
polynomial `V`, and `5 |F|²` at `a = 1`, `z = 2 cos (2π / 5)` for the Kauffman polynomial `F`.
This file draws the consequences for knots with the same polynomials and for Vassiliev
invariants.

## Main results

* `Knot.homCount_eq_numFoxColourings_add`: every knot has a diagram, and the numbers of
  homomorphisms to `S₃` and `D₅` are the numbers of colourings modulo `3` and `5` plus `3` and `5`.
* `Knot.exists_isKauffmanF_unit_T_C_T`: the Kauffman polynomial exists over the Laurent polynomials
  in `a` and `z`, and is determined on the diagrams of knots.
* `Knot.homCount_eq_of_jones_eq_of_kauffmanF_eq`: knots with the same Jones polynomial have the
  same number of homomorphisms to `S₃`, and knots with the same Kauffman polynomial the same
  number of homomorphisms to `D₅`.
* `Knot.homCount_eq_of_forall_isVassilievOfOrderLE`: knots that no Vassiliev invariant tells
  apart have the same numbers of homomorphisms to `S₃` and `D₅`.
* `Knot.exists_ne_homCount_perm_three`, `Knot.exists_ne_homCount_dihedralGroup_five`: these
  numbers are not Vassiliev invariants.
-/

open scoped Manifold
open Metric LaurentPolynomial

namespace Knot

open Diagram LinkPoly

/-- The homomorphism of rings from the Laurent polynomials that sends the variable to a unit `x`
sends the unit `T` to `x`. -/
theorem units_map_eval₂_isUnit_T {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (x : Sˣ) :
    Units.map ((LaurentPolynomial.eval₂ f x : R[T;T⁻¹] →+* S) : R[T;T⁻¹] →* S)
      (isUnit_T 1).unit = x := by
  apply Units.ext
  change LaurentPolynomial.eval₂ f x (T 1) = x
  rw [eval₂_T, zpow_one]

/-- Every knot of the 3-sphere has a diagram, and on every diagram the number of homomorphisms
from the group of the knot to `S₃` is the number of Fox colourings modulo `3` plus `3`, and the
number of homomorphisms to `D₅` is the number of Fox colourings modulo `5` plus `5`. -/
theorem homCount_eq_numFoxColourings_add
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)) :
    (∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K) ∧
      ∀ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOfSphere o K →
        K.homCount x (Equiv.Perm (Fin 3)) = P.numFoxColourings 3 + 3 ∧
          K.homCount x (DihedralGroup 5) = P.numFoxColourings 5 + 5 :=
  ⟨PD.exists_isDiagramOfSphere_link K, fun _ _ hP =>
    ⟨Link.homCount_perm_three K x hP, Link.homCount_dihedralGroup 5 K x hP⟩⟩

/-- The Kauffman polynomial exists over the Laurent polynomials in `a` whose coefficients are
Laurent polynomials in `z`, and its values on the diagrams of knots of the 3-sphere are
determined: there `a + a⁻¹` is `z` times `z⁻¹ (a + a⁻¹)`, and `z` is a unit, so that two
functions with the defining properties agree on every diagram of a knot. -/
theorem exists_isKauffmanF_unit_T_C_T :
    ∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F ∧
      ∀ F' : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
        LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F' →
        ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (P : Diagram.PD)
          (o : P.Orientation), P.IsDiagramOfSphere o K → F' ⟨P, o⟩ = F ⟨P, o⟩ := by
  suffices h : ∃ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
      LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F from
    h.imp fun F hF => ⟨hF, fun F' hF' K P o hP =>
      hF'.eq_of_isDiagramOfSphere ((isUnit_T 1).map C).isRegular.left hF le_rfl hP⟩
  refine exists_isKauffmanF _ _ (C (T (-1)) * (T 1 + T (-1)) - 1) ?_
  have h1 : (((isUnit_T 1).unit : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = T 1 := rfl
  have h2 : ((((isUnit_T 1).unit)⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) = T (-1) := by
    rw [Units.inv_eq_of_mul_eq_one_right]
    rw [h1, ← T_add]
    simp
  rw [h1, h2, sub_add_cancel, ← mul_assoc, ← map_mul, ← T_add]
  simp

/-- Two knots of the 3-sphere with diagrams that have the same Jones polynomial have the same
number of homomorphisms to `S₃`, and two knots with diagrams on which a Kauffman polynomial takes
the same value have the same number of homomorphisms to `D₅`: the number of colourings modulo `3`
is `3 |V|²` at `t = e ^ (iπ / 3)`, and the number of colourings modulo `5` is `5 |F|²` at `a = 1`,
`z = 2 cos (2π / 5)`. -/
theorem homCount_eq_of_jones_eq_of_kauffmanF_eq
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (x' : ↥(K'.carrierᶜ)) (P P' : Diagram.PD) (o : P.Orientation)
    (o' : P'.Orientation) (hP : P.IsDiagramOfSphere o K) (hP' : P'.IsDiagramOfSphere o' K') :
    (LinkPoly.jones P o = LinkPoly.jones P' o' →
        K.homCount x (Equiv.Perm (Fin 3)) = K'.homCount x' (Equiv.Perm (Fin 3))) ∧
      ∀ F : (Σ D : Diagram.PD, D.Orientation) → ℤ[T;T⁻¹][T;T⁻¹],
        LinkPoly.IsKauffmanF (isUnit_T 1).unit (C (T 1)) F → F ⟨P, o⟩ = F ⟨P', o'⟩ →
          K.homCount x (DihedralGroup 5) = K'.homCount x' (DihedralGroup 5) := by
  constructor
  · intro h
    set x₀ : ℂˣ := Units.mk0 (Complex.exp ((Real.pi / 6 : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
      with hx₀
    have key : ∀ (D : PD) (oD : D.Orientation),
        jonesAt x₀ D oD = LaurentPolynomial.eval₂ (Int.castRingHom ℂ) x₀ (jones D oD) := by
      intro D oD
      rw [jones, map_jonesAt, units_map_eval₂_isUnit_T]
    have h1 := three_mul_normSq_jonesAt hP x₀ rfl
    have h2 := three_mul_normSq_jonesAt hP' x₀ rfl
    rw [key, h] at h1
    rw [key] at h2
    have h3 : P.numFoxColourings 3 = P'.numFoxColourings 3 :=
      Nat.cast_injective (R := ℝ) (h1.symm.trans h2)
    rw [Link.homCount_perm_three K x hP, Link.homCount_perm_three K' x' hP', h3]
  · intro F hF h
    have hz : ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) ≠ 0 := by
      have hpos : 0 < Real.cos (2 * Real.pi / 5) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      exact_mod_cast (mul_pos two_pos hpos).ne'
    set z₀ : ℂˣ := Units.mk0 _ hz with hz₀
    set f : ℤ[T;T⁻¹][T;T⁻¹] →+* ℂ :=
      LaurentPolynomial.eval₂ (LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z₀) (1 : ℂˣ) with hf
    have hF' := hF.map f
    have ha : Units.map (f : ℤ[T;T⁻¹][T;T⁻¹] →* ℂ) (isUnit_T 1).unit = 1 :=
      units_map_eval₂_isUnit_T _ _
    have hzz : f (C (T 1)) = ((2 * Real.cos (2 * Real.pi / 5) : ℝ) : ℂ) := by
      rw [hf, eval₂_C, eval₂_T, zpow_one]
      rfl
    rw [ha, hzz] at hF'
    have h1 := five_mul_normSq_kauffmanF hP hF'
    have h2 := five_mul_normSq_kauffmanF hP' hF'
    simp only [h] at h1
    have h3 : P.numFoxColourings 5 = P'.numFoxColourings 5 :=
      Nat.cast_injective (R := ℝ) (h1.symm.trans h2)
    rw [Link.homCount_dihedralGroup 5 K x hP, Link.homCount_dihedralGroup 5 K' x' hP', h3]

/-- Two knots of the 3-sphere on which every Vassiliev invariant takes the same value have the
same numbers of homomorphisms to `S₃` and to `D₅`: these numbers are limits of Vassiliev
invariants. -/
theorem homCount_eq_of_forall_isVassilievOfOrderLE
    (K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (x : ↥(K.carrierᶜ)) (x' : ↥(K'.carrierᶜ))
    (h : ∀ (A : Type) [AddCommGroup A] (d : ℕ)
      (v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → A),
      Link.IsVassilievOfOrderLE d v → v K = v K') :
    K.homCount x (Equiv.Perm (Fin 3)) = K'.homCount x' (Equiv.Perm (Fin 3)) ∧
      K.homCount x (DihedralGroup 5) = K'.homCount x' (DihedralGroup 5) := by
  constructor
  · obtain ⟨v, hv, -, hlim⟩ := exists_tendsto_homCount_perm_three
    have heq : (fun n => v n K) = fun n => v n K' := by
      funext n
      obtain ⟨d, hd⟩ := hv n
      exact h ℝ d (v n) hd
    have h1 := hlim K x
    rw [heq] at h1
    exact Nat.cast_injective (R := ℝ) (tendsto_nhds_unique h1 (hlim K' x'))
  · obtain ⟨-, -, -, -, -, -, -, v, hv, -, hlim⟩ := exists_tendsto_homCount_dihedralGroup_five
    have heq : (fun n => v n K) = fun n => v n K' := by
      funext n
      obtain ⟨d, hd⟩ := hv n
      exact h ℝ d (v n) hd
    have h1 := hlim K x
    rw [heq] at h1
    exact Nat.cast_injective (R := ℝ) (tendsto_nhds_unique h1 (hlim K' x'))

/-- The number of homomorphisms from the group of a knot to `S₃` is not a Vassiliev invariant:
an integer Vassiliev invariant of knots of the 3-sphere, of any order, differs from it on some
knot. -/
theorem exists_ne_homCount_perm_three {d : ℕ}
    {v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ}
    (hv : Link.IsVassilievOfOrderLE d v) :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
      v K ≠ K.homCount x (Equiv.Perm (Fin 3)) := by
  by_contra hcon
  have hval : ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (x : ↥(K.carrierᶜ)), v K = K.homCount x (Equiv.Perm (Fin 3)) :=
    fun K x => not_not.1 fun h => hcon ⟨K, x, h⟩
  refine Vassiliev.not_isVassilievOfOrderLE_numFoxColourings (p := 3) (by decide) (by norm_num)
    hv.comp_toSphere fun L P o hP => ?_
  have := Link.pathConnectedSpace_complement_knot L.toSphere
  obtain ⟨y⟩ : Nonempty ↥L.toSphere.complement := inferInstance
  have hP' : P.IsDiagramOfSphere o L.toSphere := ⟨L, Link.IsotopicB.refl _, hP⟩
  rw [hval L.toSphere y, Link.homCount_perm_three L.toSphere y hP']
  push_cast
  rfl

/-- The number of homomorphisms from the group of a knot to `D₅` is not a Vassiliev invariant:
an integer Vassiliev invariant of knots of the 3-sphere, of any order, differs from it on some
knot. -/
theorem exists_ne_homCount_dihedralGroup_five {d : ℕ}
    {v : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1 → ℤ}
    (hv : Link.IsVassilievOfOrderLE d v) :
    ∃ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥(K.carrierᶜ)),
      v K ≠ K.homCount x (DihedralGroup 5) := by
  by_contra hcon
  have hval : ∀ (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
      (x : ↥(K.carrierᶜ)), v K = K.homCount x (DihedralGroup 5) :=
    fun K x => not_not.1 fun h => hcon ⟨K, x, h⟩
  refine Vassiliev.not_isVassilievOfOrderLE_numFoxColourings (p := 5) (by decide) (by norm_num)
    hv.comp_toSphere fun L P o hP => ?_
  have := Link.pathConnectedSpace_complement_knot L.toSphere
  obtain ⟨y⟩ : Nonempty ↥L.toSphere.complement := inferInstance
  have hP' : P.IsDiagramOfSphere o L.toSphere := ⟨L, Link.IsotopicB.refl _, hP⟩
  rw [hval L.toSphere y, Link.homCount_dihedralGroup 5 L.toSphere y hP']
  push_cast
  rfl

end Knot
