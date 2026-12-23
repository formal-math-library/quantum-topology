/-
A sheaf on the line that is a subquotient in two ways.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.CoordMap
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SubquotientHom
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.WeightOneLine

/-!
# A sheaf on the line that is a subquotient in two ways

On the affine line the multiples of the coordinate modulo those of its square, and all functions
modulo the multiples of the coordinate, are the same sheaf, the fibre at the origin moved to the
weight one.  The values at the origin of the sections span zero in the first case and everything in
the second one.  So for a subquotient that is no direct summand the spans of the pulled back
sections do not depend on the sheaf alone.

## Main definitions and results

* `FurtherNotions.SplitSubquotient.coordinateMultiples`, `FurtherNotions.SplitSubquotient.originFibre`
* `FurtherNotions.SplitSubquotient.nonempty_originFibre_iso`
-/

open CategoryTheory Polynomial LaurentCoaction

noncomputable section

namespace FurtherNotions.SplitSubquotient

open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

/-- The vectors of length one whose entry is a multiple of a function. -/
def multiples (f : ℂ[X]) : Submodule ℂ[X] (Unit → ℂ[X]) :=
  Submodule.span ℂ[X] {fun _ => f}

theorem mem_multiples {f : ℂ[X]} {v : Unit → ℂ[X]} : v ∈ multiples f ↔ f ∣ v () := by
  rw [multiples, Submodule.mem_span_singleton]
  exact ⟨fun ⟨a, ha⟩ => ⟨a, by rw [← ha, Pi.smul_apply, smul_eq_mul, mul_comm]⟩,
    fun ⟨a, ha⟩ => ⟨a, funext fun _ => by rw [Pi.smul_apply, smul_eq_mul, mul_comm, ha]⟩⟩

/-- The multiples of the coordinate modulo those of its square. -/
def coordinateMultiples : weightOneLine.Subquotient Unit :=
  (fun _ => 0, ⟨(fun _ => multiples X, fun _ => multiples (X ^ 2)), fun _ _ => ⟨id, id⟩⟩)

/-- All functions modulo the multiples of the coordinate, moved to the weight one. -/
def originFibre : weightOneLine.Subquotient Unit :=
  (fun _ => 1, ⟨(fun _ => ⊤, fun _ => multiples X), fun _ _ => ⟨id, id⟩⟩)

/-- Multiplication by the coordinate. -/
def timesCoordinate : originFibre.LinearHom coordinateMultiples 0 where
  lin _ := LinearMap.lsmul ℂ[X] (Unit → ℂ[X]) X
  mem_num _ v _ := mem_multiples.2 (Dvd.intro _ rfl)
  mem_den _ v _ hv := mem_multiples.2 (by
    rw [pow_two]
    exact mul_dvd_mul_left X (mem_multiples.1 hv))
  piece U v k _ hv j := by
    have h := mul_mem_piece (X := weightOneLine) (U := U) X_mem_piece_weightOneLine (hv j)
    rwa [show 1 + (k - originFibre.exp j) = k + 0 - coordinateMultiples.exp j by
      show 1 + (k - 1) = k + 0 - 0
      ring] at h
  natural _ v _ := (sub_self ((X : ℂ[X]) • v)).symm ▸ zero_mem _

/-- **The two subquotients have the same sheaf.** -/
theorem nonempty_originFibre_iso :
    Nonempty (originFibre.toModule ≅ coordinateMultiples.toModule) := by
  have h (A : weightOneLine.Site) : IsIso (timesCoordinate.toHom.hom.app A) := by
    refine (ConcreteCategory.isIso_iff_bijective _).2
      ⟨(injective_iff_map_eq_zero _).2 fun y hy => ?_, fun y => ?_⟩
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      have hv : X ^ 2 ∣ X * v.1 () :=
        mem_multiples.1 ((timesCoordinate.toHom_eq_zero_iff v).1 hy)
      rw [pow_two] at hv
      exact (Submodule.Quotient.mk_eq_zero _).2
        (mem_multiples.2 ((mul_dvd_mul_iff_left X_ne_zero).1 hv))
    · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ y
      obtain ⟨q, hq⟩ := mem_multiples.1 v.2.1
      let w : originFibre.weightPart A := ⟨fun _ => (weightOneCoaction q).coeff (A.wt - 1),
        Submodule.mem_top, fun _ => coeff_mem_piece isCoaction_weightOneCoaction _ _⟩
      refine ⟨Submodule.Quotient.mk w, (timesCoordinate.toHom_app_mk w).trans
        (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ => ?_)))⟩
      have hv : v.1 () ∈ weightOneLine.piece A.pos (A.wt - 0) := v.2.2 ()
      show X * (weightOneCoaction q).coeff (A.wt - 1) = v.1 ()
      refine (coeff_coaction_mul (X := weightOneLine) (U := A.pos) X_mem_piece_weightOneLine q
        A.wt).symm.trans ?_
      rw [← hq, (mem_piece _).1 hv, coeff_C_mul_T, sub_zero, if_pos rfl]
  have : IsIso ((Linear.IsLinearCopresheaf ℂ weightOneLine.Site).ι.map timesCoordinate.toHom) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ h
  have := isIso_of_reflects_iso timesCoordinate.toHom
    (Linear.IsLinearCopresheaf ℂ weightOneLine.Site).ι
  exact ⟨asIso timesCoordinate.toHom⟩

/-- The multiples of the coordinate are no direct summand. -/
theorem not_isComplemented_multiples_X : ¬IsComplemented (multiples X) := by
  rintro ⟨Q, hQ⟩
  have h0 : Q = ⊥ := (Submodule.eq_bot_iff _).2 fun w hw => by
    have h : (X : ℂ[X]) • w ∈ multiples X ⊓ Q :=
      ⟨mem_multiples.2 (Dvd.intro _ rfl), Submodule.smul_mem _ _ hw⟩
    rw [hQ.inf_eq_bot, Submodule.mem_bot] at h
    exact (smul_eq_zero.1 h).resolve_left X_ne_zero
  have h1 : (fun _ => 1 : Unit → ℂ[X]) ∈ multiples X ⊔ Q := hQ.sup_eq_top ▸ Submodule.mem_top
  rw [h0, sup_bot_eq] at h1
  exact not_isUnit_X (isUnit_of_dvd_one (mem_multiples.1 h1))

/-- The values at the origin of the sections of the first kind span zero. -/
theorem coordMap_multiples_X : (multiples X).coordMap (aeval (0 : ℂ)).toRingHom = ⊥ := by
  rw [eq_bot_iff, Submodule.coordMap, Submodule.span_le]
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨q, hq⟩ := mem_multiples.1 hv
  exact funext fun _ => (congrArg (aeval (0 : ℂ)) hq).trans (by simp)

/-- Those of the second kind span everything. -/
theorem coordMap_top :
    (⊤ : Submodule ℂ[X] (Unit → ℂ[X])).coordMap (aeval (0 : ℂ)).toRingHom = ⊤ :=
  eq_top_iff.2 fun w _ => by
    have h := Submodule.smul_mem _ (w ()) (Submodule.comp_mem_coordMap
      (f := (aeval (0 : ℂ)).toRingHom) (v := (1 : Unit → ℂ[X])) (L := ⊤) Submodule.mem_top)
    convert h using 1
    funext _
    simp

end FurtherNotions.SplitSubquotient

end
