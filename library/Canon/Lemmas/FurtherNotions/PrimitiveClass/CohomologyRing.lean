import Canon.Lemmas.FurtherNotions.PrimitiveClass.CupProduct
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Unit
import Mathlib.Algebra.DirectSum.Algebra

/-!
# The cohomology ring of the affine Grassmannian

With the cup product and the unit the cohomology of the affine Grassmannian is a graded algebra.

## Main definitions

* `FurtherNotions.PrimitiveClass.gring`, `FurtherNotions.PrimitiveClass.galgebra`: the graded algebra
  `H*(Gr)`.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
open ClassicalLanglands LanglandsStatement DerivedCategory SatakeTheory

noncomputable section

namespace FurtherNotions.PrimitiveClass

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt HasDerivedCategory.standard

section Generic

variable {C : Type*} [Category C] [HasShift C ℤ] {K : C} {a b c : ℤ}

/-- A product in a degree written in two ways. -/
theorem comp_heq {c' : ℤ} (x : ShiftedHom K K a) (y : ShiftedHom K K b) (h : b + a = c)
    (h' : b + a = c') : HEq (x.comp y h) (x.comp y h') := by
  obtain rfl := h.symm.trans h'
  rfl

/-- Products are associative, in a degree written in two ways. -/
theorem comp_assoc_heq (x : ShiftedHom K K a) (y : ShiftedHom K K b) (z : ShiftedHom K K c)
    {d e f g : ℤ} (hd : b + a = d) (he : c + d = e) (hf : c + b = f) (hg : f + a = g) :
    HEq ((x.comp y hd).comp z he) (x.comp (y.comp z hf) hg) := by
  obtain rfl : e = g := by omega
  exact heq_of_eq (ShiftedHom.comp_assoc x y z hd hf (by omega))

/-- The unit on the left, in a degree written in two ways. -/
theorem mk₀_id_comp_heq {m : ℤ} (hm : m = 0) (x : ShiftedHom K K a) (h : a + m = b) :
    HEq ((ShiftedHom.mk₀ m hm (𝟙 K)).comp x h) x := by
  obtain rfl : a = b := by omega
  exact heq_of_eq (ShiftedHom.mk₀_id_comp m hm x)

/-- The unit on the right, in a degree written in two ways. -/
theorem comp_mk₀_id_heq {m : ℤ} (hm : m = 0) (x : ShiftedHom K K a) (h : m + a = b) :
    HEq (x.comp (ShiftedHom.mk₀ m hm (𝟙 K)) h) x := by
  obtain rfl : a = b := by omega
  exact heq_of_eq (ShiftedHom.comp_mk₀_id x m hm)

variable {k : Type*} [Ring k] [Preadditive C] [Linear k C]

/-- A multiple of the unit on the left, in a degree written in two ways. -/
theorem smul_mk₀_id_comp_heq {m : ℤ} (hm : m = 0) (r : k) (x : ShiftedHom K K a) (h : a + m = b) :
    HEq ((r • ShiftedHom.mk₀ m hm (𝟙 K)).comp x h) (r • x) := by
  obtain rfl : a = b := by omega
  exact heq_of_eq ((ShiftedHom.smul_comp r _ x h).trans
    (congrArg (r • ·) (ShiftedHom.mk₀_id_comp m hm x)))

/-- A multiple of the unit on the right, in a degree written in two ways. -/
theorem comp_smul_mk₀_id_heq [∀ i : ℤ, (shiftFunctor C i).Additive]
    [∀ i : ℤ, Functor.Linear k (shiftFunctor C i)] {m : ℤ} (hm : m = 0) (r : k)
    (x : ShiftedHom K K a) (h : m + a = b) :
    HEq (x.comp (r • ShiftedHom.mk₀ m hm (𝟙 K)) h) (r • x) := by
  obtain rfl : a = b := by omega
  exact heq_of_eq ((ShiftedHom.comp_smul r x _ h).trans
    (congrArg (r • ·) (ShiftedHom.comp_mk₀_id x m hm)))

end Generic

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {a b c : ℕ}

/-- Classes in a degree written in two ways. -/
theorem mk_eq_mk (h : a = b) {x : grassmannianCohomology ρ γ a} {y : grassmannianCohomology ρ γ b}
    (hxy : ∀ n, HEq (x.1 n) (y.1 n)) :
    (⟨a, x⟩ : GradedMonoid fun a => grassmannianCohomology ρ γ a) = ⟨b, y⟩ := by
  subst h
  exact congrArg _ (Subtype.ext (funext fun n => eq_of_heq (hxy n)))

variable (ρ γ) in
/-- The unit of `H*(Gr)`. -/
def unit : grassmannianCohomology ρ γ 0 :=
  ⟨unitFamily ρ, unitFamily_mem γ⟩

/-- The graded monoid `H*(Gr)` under the cup product. -/
instance gmonoid : GradedMonoid.GMonoid fun a => grassmannianCohomology ρ γ a :=
  let _ : GradedMonoid.GMul fun a => grassmannianCohomology ρ γ a := ⟨cup⟩
  let _ : GradedMonoid.GOne fun a => grassmannianCohomology ρ γ a := ⟨unit ρ γ⟩
  { one_mul x := mk_eq_mk (zero_add _) fun n =>
      mk₀_id_comp_heq (C := DerivedCategory _) Nat.cast_zero (x.2.1 n) _
    mul_one x := mk_eq_mk (add_zero _) fun n =>
      comp_mk₀_id_heq (C := DerivedCategory _) Nat.cast_zero (x.2.1 n) _
    mul_assoc x y z := mk_eq_mk (add_assoc _ _ _) fun n =>
      comp_assoc_heq (C := DerivedCategory _) (x.2.1 n) (y.2.1 n) (z.2.1 n) _ _ _ _ }

/-- The graded ring `H*(Gr)`. -/
instance gring : DirectSum.GRing fun a => grassmannianCohomology ρ γ a where
  __ := gmonoid
  mul_zero _ := Subtype.ext (funext fun _ => ShiftedHom.comp_zero (C := DerivedCategory _) _ _ _)
  zero_mul _ := Subtype.ext (funext fun _ => ShiftedHom.zero_comp (C := DerivedCategory _) _ _ _ _)
  mul_add _ _ _ := Subtype.ext (funext fun _ =>
    ShiftedHom.comp_add (C := DerivedCategory _) _ _ _ _)
  add_mul _ _ _ := Subtype.ext (funext fun _ =>
    ShiftedHom.add_comp (C := DerivedCategory _) _ _ _ _)
  natCast n := n • unit ρ γ
  natCast_zero := zero_smul _ _
  natCast_succ n := succ_nsmul _ n
  intCast n := n • unit ρ γ
  intCast_ofNat n := natCast_zsmul _ n
  intCast_negSucc_ofNat n := negSucc_zsmul _ n

/-- Multiples of the unit multiply classes from the left. -/
theorem mk_smul_unit_mul (r : k) (x : GradedMonoid fun a => grassmannianCohomology ρ γ a) :
    .mk 0 (r • unit ρ γ) * x = r • x :=
  mk_eq_mk (zero_add _) fun n =>
    smul_mk₀_id_comp_heq (C := DerivedCategory _) Nat.cast_zero r (x.2.1 n) _

/-- Multiples of the unit multiply classes from the right. -/
theorem mul_mk_smul_unit (r : k) (x : GradedMonoid fun a => grassmannianCohomology ρ γ a) :
    x * .mk 0 (r • unit ρ γ) = r • x :=
  mk_eq_mk (add_zero _) fun n =>
    comp_smul_mk₀_id_heq (C := DerivedCategory _) Nat.cast_zero r (x.2.1 n) _

/-- The graded algebra `H*(Gr)`. -/
instance galgebra : DirectSum.GAlgebra k fun a => grassmannianCohomology ρ γ a where
  toFun := (LinearMap.toSpanSingleton k (grassmannianCohomology ρ γ 0) (unit ρ γ)).toAddMonoidHom
  map_one := one_smul k (unit ρ γ)
  map_mul r s := (congrArg (GradedMonoid.mk 0) (mul_smul r s (unit ρ γ))).trans
    (mk_smul_unit_mul r (.mk 0 (s • unit ρ γ))).symm
  commutes r x := (mk_smul_unit_mul r x).trans (mul_mk_smul_unit r x).symm
  smul_def r x := (mk_smul_unit_mul r x).symm

end FurtherNotions.PrimitiveClass

end
