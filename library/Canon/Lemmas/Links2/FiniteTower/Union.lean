import Canon.Lemmas.Algebra.StarTower
import Canon.Published2.FiniteTower

/-!
# The union of a tower of finite-dimensional C*-algebras

The algebras of a tower are subalgebras of their union, the direct limit along the inclusions.
-/

namespace Published2.FiniteTower

universe u

variable (T : FiniteTower.{u})

/-- The union `⋃ n, A n` of the algebras of a tower: their direct limit along the inclusions, a
complex `*`-algebra. -/
def Union : Type u := StarTower.Limit T.Level T.incl

noncomputable instance : Ring T.Union := inferInstanceAs (Ring (StarTower.Limit T.Level T.incl))

noncomputable instance : StarRing T.Union :=
  inferInstanceAs (StarRing (StarTower.Limit T.Level T.incl))

noncomputable instance : Algebra ℂ T.Union :=
  inferInstanceAs (Algebra ℂ (StarTower.Limit T.Level T.incl))

instance : StarModule ℂ T.Union := inferInstanceAs (StarModule ℂ (StarTower.Limit T.Level T.incl))

/-- The inclusion of an algebra of the tower in the union. -/
noncomputable def toUnion (n : ℕ) : T.Level n →⋆ₐ[ℂ] T.Union := StarTower.of T.Level T.incl n

variable {T}

@[simp]
theorem toUnion_incl (n : ℕ) (a : T.Level n) : T.toUnion (n + 1) (T.incl n a) = T.toUnion n a :=
  StarTower.of_f T.Level T.incl n a

theorem exists_toUnion (x : T.Union) : ∃ n a, T.toUnion n a = x :=
  StarTower.exists_of T.Level T.incl x

theorem exists_toUnion₂ (x y : T.Union) : ∃ n a b, T.toUnion n a = x ∧ T.toUnion n b = y :=
  StarTower.exists_of₂ T.Level T.incl x y

/-- Compatible linear maps extend to the union. -/
noncomputable def liftLinear {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : ∀ n, T.Level n →ₗ[ℂ] V)
    (hf : ∀ n a, f (n + 1) (T.incl n a) = f n a) : T.Union →ₗ[ℂ] V :=
  StarTower.liftLinear f hf

@[simp]
theorem liftLinear_toUnion {V : Type*} [AddCommMonoid V] [Module ℂ V] (f : ∀ n, T.Level n →ₗ[ℂ] V)
    (hf : ∀ n a, f (n + 1) (T.incl n a) = f n a) (n : ℕ) (a : T.Level n) :
    liftLinear f hf (T.toUnion n a) = f n a := rfl

end Published2.FiniteTower
