/-
The crystal of d + ξ dt/t on the punctured line, as a functor of groupoids.
-/
import Canon.Lemmas.ClassicalLanglands.FormalExponential
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# The universal connection on the punctured line

Let `Spec H` be an affine monoid scheme over `k` and `B` a `k`-algebra with a `ℚ`-structure. The
points of the quotient of the Lie algebra by conjugation are the objects `TangentVector k H B`,
with intertwining invertible points as arrows. A point of the de Rham prestack of `Spec k[t,t⁻¹]`
is a unit `x` of `B` modulo nilpotents, and `LiftedVector k H x` adds a lift of it to the vector.
Forgetting the lift is an equivalence when `x` is a unit, and the functor
`crystalFunctor` sends an arrow `g : (t, ξ) ⟶ (s, η)` to `g * exp (log (s/t) ξ)`. This is the
map of the quotient of the Lie algebra times the de Rham prestack of the punctured line to the
classifying stack. It commutes with maps of algebras and is the projection at `ξ = 0`.

## Main definitions

* `LanglandsStatement.ProjectiveLine.crystalFunctor`

## Main results

* `LanglandsStatement.ProjectiveLine.isEquivalence_forgetLift`
* `LanglandsStatement.ProjectiveLine.crystalFunctor_map_of_eq_zero`,
  `LanglandsStatement.ProjectiveLine.map_crystalFunctor`
-/

noncomputable section

open CategoryTheory Coalgebra WithConv IsNilpotent Bialgebra

namespace LanglandsStatement.ProjectiveLine

universe u v w

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [Bialgebra k H]
  (B : Type w) [CommRing B] [Algebra k B]

/-- A tangent vector at the unit with values in `B`. -/
structure TangentVector where
  /-- The linear form. -/
  form : WithConv (H →ₗ[k] B)
  /-- The Leibniz rule at the unit. -/
  leibniz : ∀ a b : H, form.ofConv (a * b) =
    algebraMap k B (counit a) * form.ofConv b + form.ofConv a * algebraMap k B (counit b)

variable {k H B}

/-- The linear form of an invertible point, as a monoid map. -/
def pointForm : WithConv (H →ₐ[k] B) →* WithConv (H →ₗ[k] B) where
  toFun g := toConv g.ofConv.toLinearMap
  map_one' := AlgHom.toLinearMap_convOne
  map_mul' := AlgHom.toLinearMap_convMul

/-- Arrows are the invertible points that intertwine the vectors. -/
instance : Category (TangentVector k H B) where
  Hom ξ η := {g : (WithConv (H →ₐ[k] B))ˣ //
    pointForm (g : WithConv (H →ₐ[k] B)) * ξ.form = η.form * pointForm (g : WithConv (H →ₐ[k] B))}
  id _ := ⟨1, by simp⟩
  comp g h := ⟨h.1 * g.1, by
    rw [Units.val_mul, map_mul, mul_assoc, g.2, ← mul_assoc, h.2, mul_assoc]⟩
  id_comp g := Subtype.ext (mul_one _)
  comp_id g := Subtype.ext (one_mul _)
  assoc g h i := Subtype.ext (mul_assoc _ _ _).symm

variable (k H)

/-- A tangent vector together with a lift of the point `x` of the de Rham punctured line. -/
structure LiftedVector (x : B ⧸ nilradical B) where
  /-- The lift. -/
  lift : Bˣ
  /-- It lifts `x`. -/
  mk_lift : Ideal.Quotient.mk (nilradical B) (lift : B) = x
  /-- The tangent vector. -/
  vector : TangentVector k H B

variable {k H} {x : B ⧸ nilradical B}

/-- The arrows are those of the vectors. -/
instance : Category (LiftedVector k H x) where
  Hom P Q := P.vector ⟶ Q.vector
  id P := 𝟙 P.vector
  comp g h := g ≫ h

variable (k H x) in
/-- Forgetting the lift. -/
def forgetLift : LiftedVector k H x ⥤ TangentVector k H B where
  obj P := P.vector
  map g := g

/-- Forgetting the lift is an equivalence. -/
theorem isEquivalence_forgetLift (hx : IsUnit x) : (forgetLift k H x).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun g => ⟨g, rfl⟩⟩
  essSurj := ⟨fun ξ => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.1 hx
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul, ← map_one (Ideal.Quotient.mk (nilradical B)), Ideal.Quotient.mk_eq_mk_iff_sub_mem]
      at hy
    have hb : IsUnit b := isUnit_of_mul_isUnit_left (y := c)
      (by simpa using (mem_nilradical.1 hy).isUnit_add_one)
    exact ⟨⟨hb.unit, rfl, ξ⟩, ⟨Iso.refl ξ⟩⟩⟩

/-- The ratio of two lifts is unipotent. -/
theorem isNilpotent_ratio_sub_one (P Q : LiftedVector k H x) :
    IsNilpotent (((Q.lift * P.lift⁻¹ : Bˣ) : B) - 1) := by
  have h := mem_nilradical.1 (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.1
    (Q.mk_lift.trans P.mk_lift.symm))
  have e : ((Q.lift * P.lift⁻¹ : Bˣ) : B) - 1 =
      ((Q.lift : B) - (P.lift : B)) * ((P.lift⁻¹ : Bˣ) : B) := by
    rw [Units.val_mul, sub_mul, Units.mul_inv]
  rw [e]
  exact (Commute.all _ _).isNilpotent_mul_right h

variable [Algebra ℚ B]

/-- The exponential of a vector as an invertible point. -/
def expUnit (ξ : TangentVector k H B) {e : B} (he : IsNilpotent e) :
    (WithConv (H →ₐ[k] B))ˣ where
  val := formalExp ξ.form ξ.leibniz e he
  inv := formalExp ξ.form ξ.leibniz (-e) he.neg
  val_inv := by
    rw [← formalExp_add ξ.leibniz he he.neg (by simp)]
    simp only [add_neg_cancel, formalExp_zero]
  inv_val := by
    rw [← formalExp_add ξ.leibniz he.neg he (by simp)]
    simp only [neg_add_cancel, formalExp_zero]

/-- Intertwining points intertwine exponentials. -/
theorem mul_expUnit {ξ η : TangentVector k H B} (g : ξ ⟶ η) {e : B} (he : IsNilpotent e) :
    g.1 * expUnit ξ he = expUnit η he * g.1 := by
  have hη : η.form = pointForm (g.1 : WithConv (H →ₐ[k] B)) * ξ.form *
      pointForm ((g.1⁻¹ : (WithConv (H →ₐ[k] B))ˣ) : WithConv (H →ₐ[k] B)) := by
    rw [g.2, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
  have h := conj_formalExp ξ.leibniz g.1.mul_inv g.1.inv_mul he η.leibniz hη
  refine Units.ext ?_
  show (g.1 : WithConv (H →ₐ[k] B)) * formalExp ξ.form ξ.leibniz e he =
    formalExp η.form η.leibniz e he * (g.1 : WithConv (H →ₐ[k] B))
  rw [← h, mul_assoc _ _ (g.1 : WithConv (H →ₐ[k] B)), Units.inv_mul, mul_one]

/-- The transition point between two lifts. -/
def transition (P Q : LiftedVector k H x) : (WithConv (H →ₐ[k] B))ˣ :=
  expUnit P.vector (isNilpotent_logUnipotent ((Q.lift * P.lift⁻¹ : Bˣ) : B))

/-- The form of the transition point. -/
theorem val_transition (P Q : LiftedVector k H x) :
    (transition P Q : WithConv (H →ₐ[k] B)) = formalExp P.vector.form P.vector.leibniz
      (logUnipotent ((Q.lift * P.lift⁻¹ : Bˣ) : B)) (isNilpotent_logUnipotent _) :=
  rfl

variable (k H x) in
/-- The crystal of `d + ξ dt/t`: the arrow `g : (t, ξ) ⟶ (s, η)` goes to
`g * exp (log (s/t) ξ)`. -/
def crystalFunctor : LiftedVector k H x ⥤ SingleObj (WithConv (H →ₐ[k] B))ˣ where
  obj _ := SingleObj.star _
  map {P Q} g := g.1 * transition P Q
  map_id P := by
    refine (one_mul _).trans (Units.ext ?_)
    show formalExp P.vector.form P.vector.leibniz (logUnipotent ((P.lift * P.lift⁻¹ : Bˣ) : B))
      (isNilpotent_logUnipotent _) = 1
    simp only [mul_inv_cancel, Units.val_one, logUnipotent_one, formalExp_zero]
  map_comp {P Q R} g h := by
    show h.1 * g.1 * transition P R = (h.1 * transition Q R) * (g.1 * transition P Q)
    have e : transition P R = expUnit P.vector
        (isNilpotent_logUnipotent ((R.lift * Q.lift⁻¹ : Bˣ) : B)) * transition P Q := by
      refine Units.ext ?_
      rw [Units.val_mul, val_transition, val_transition,
        show ∀ (e : B) (he : IsNilpotent e), ((expUnit P.vector he : (WithConv (H →ₐ[k] B))ˣ) :
          WithConv (H →ₐ[k] B)) = formalExp P.vector.form P.vector.leibniz e he from fun _ _ => rfl]
      rw [← formalExp_logUnipotent_mul P.vector.leibniz (isNilpotent_ratio_sub_one Q R)
        (isNilpotent_ratio_sub_one P Q)]
      congr 2
      rw [← Units.val_mul]
      congr 1
      rw [mul_assoc, inv_mul_cancel_left]
    rw [e, ← mul_assoc (h.1 * g.1), mul_assoc h.1 g.1]
    rw [show g.1 * expUnit P.vector
        (isNilpotent_logUnipotent ((R.lift * Q.lift⁻¹ : Bˣ) : B)) = _ from
      mul_expUnit (ξ := P.vector) (η := Q.vector) g _]
    simp only [transition, mul_assoc]

/-- The crystal on an arrow. -/
theorem crystalFunctor_map {P Q : LiftedVector k H x} (g : P ⟶ Q) :
    (crystalFunctor k H x).map g = g.1 * transition P Q :=
  rfl

/-- At the zero vector the crystal is the projection. -/
theorem crystalFunctor_map_of_eq_zero {P Q : LiftedVector k H x} (g : P ⟶ Q)
    (hP : P.vector.form = 0) : (crystalFunctor k H x).map g = g.1 := by
  show g.1 * transition P Q = g.1
  refine mul_eq_left.2 (Units.ext (WithConv.ofConv_injective
    (AlgHom.toLinearMap_injective (toConv_injective ?_))))
  show toConv (formalExp P.vector.form P.vector.leibniz
    (logUnipotent ((Q.lift * P.lift⁻¹ : Bˣ) : B))
    (isNilpotent_logUnipotent _)).ofConv.toLinearMap = _
  rw [toLinearMap_formalExp, hP, smul_zero, exp_zero]
  exact AlgHom.toLinearMap_convOne.symm

/-- The crystal commutes with maps of algebras. -/
theorem map_crystalFunctor {B' : Type*} [CommRing B'] [Algebra k B'] [Algebra ℚ B']
    (f : B →ₐ[k] B') {x' : B' ⧸ nilradical B'} {P Q : LiftedVector k H x}
    {P' Q' : LiftedVector k H x'} (g : P ⟶ Q) (g' : P' ⟶ Q')
    (hP : (P'.lift : B') = f P.lift) (hQ : (Q'.lift : B') = f Q.lift)
    (hξ : ∀ a : H, P'.vector.form.ofConv a = f (P.vector.form.ofConv a))
    (hg : (g'.1 : WithConv (H →ₐ[k] B')).ofConv =
      f.comp (g.1 : WithConv (H →ₐ[k] B)).ofConv) :
    ((g'.1 * transition P' Q' : (WithConv (H →ₐ[k] B'))ˣ) : WithConv (H →ₐ[k] B')).ofConv =
      f.comp ((g.1 * transition P Q : (WithConv (H →ₐ[k] B))ˣ) : WithConv (H →ₐ[k] B)).ofConv := by
  have he : ((Q'.lift * P'.lift⁻¹ : B'ˣ) : B') = f ((Q.lift * P.lift⁻¹ : Bˣ) : B) := by
    rw [Units.val_mul, Units.val_mul, map_mul, hQ]
    congr 1
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hP, ← map_mul, Units.mul_inv, map_one]
  rw [Units.val_mul, Units.val_mul, val_transition, val_transition]
  rw [AlgHom.comp_convMul_distrib,
    comp_formalExp P.vector.leibniz f (isNilpotent_logUnipotent _) hξ P'.vector.leibniz, ← hg]
  congr 3
  rw [he, map_logUnipotent f (isNilpotent_ratio_sub_one P Q)]

end LanglandsStatement.ProjectiveLine
