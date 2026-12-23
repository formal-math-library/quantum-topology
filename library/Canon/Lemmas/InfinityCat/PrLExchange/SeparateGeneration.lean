import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.Generation.ClosureImage

/-!
# Values of multilinear functors at generators

Let a functor of several variables preserve small colimits in each of them.  Its values lie in the
closure of a set of objects under small colimits as soon as those at generators of all variables but
one do.

## Main results

* `InfinityCat.PreservesColimitsSeparately.mem_smallColimitClosure`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

variable {ι : Type} [DecidableEq ι] {X : ι → SSet.{u}} {T : SSet.{u}} {r : piSSet X ⟶ T}

/-- The value at a changed variable. -/
theorem piSSetInsert_app (i : ι) (x : (piSSet X) _⦋0⦌) (y : (X i) _⦋0⦌) :
    (piSSetInsert i fun i' _ => x i').app (op ⦋0⦌) y = Function.update x i y := by
  funext i'
  by_cases h : i' = i
  · subst h
    change (piSSetInsert i' (fun i' _ => x i') ≫ piSSetProj i').app (op ⦋0⦌) y = _
    rw [piSSetInsert_proj_self]
    exact (Function.update_self (β := fun i => (X i) _⦋0⦌) i' y x).symm
  · change (piSSetInsert i (fun i' _ => x i') ≫ piSSetProj i').app (op ⦋0⦌) y = _
    rw [piSSetInsert_proj_of_ne i _ h]
    exact (SSet.const_app_vertex _ _).trans
      (Function.update_of_ne (β := fun i => (X i) _⦋0⦌) h y x).symm

/-- **Values at generators** of all variables but one generate the other values. -/
theorem PreservesColimitsSeparately.mem_smallColimitClosure [Finite ι]
    (hr : PreservesColimitsSeparately.{w} r) {U : Set (T _⦋0⦌)} (i₀ : ι)
    {R : ∀ i, Set ((X i) _⦋0⦌)}
    (hR : ∀ i, i ≠ i₀ → ∀ x, x ∈ Generation.smallColimitClosure.{w} (X i) (R i))
    (h : ∀ x : (piSSet X) _⦋0⦌, (∀ i, i ≠ i₀ → x i ∈ R i) →
      r.app _ x ∈ Generation.smallColimitClosure.{w} T U)
    (x : (piSSet X) _⦋0⦌) : r.app _ x ∈ Generation.smallColimitClosure.{w} T U := by
  have := Fintype.ofFinite ι
  suffices key : ∀ (s : Finset ι) (x : (piSSet X) _⦋0⦌), (∀ i, i ≠ i₀ → i ∉ s → x i ∈ R i) →
      r.app _ x ∈ Generation.smallColimitClosure.{w} T U from
    key Finset.univ x fun i _ hi => (hi (Finset.mem_univ i)).elim
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun x hx => h x fun i hi => hx i hi (Finset.notMem_empty i)
  | insert k s hk ih =>
    intro x hx
    by_cases hk₀ : k = i₀
    · exact ih x fun i hi his => hx i hi fun h => (Finset.mem_insert.1 h).elim
        (fun e => hi (e.trans hk₀)) his
    have e (y : (X k) _⦋0⦌) : (piSSetInsert k (fun i' _ => x i') ≫ r).app _ y =
        r.app _ (Function.update x k y : ∀ i, (X i) _⦋0⦌) :=
      congrArg (r.app (op ⦋0⦌)) (piSSetInsert_app k x y)
    have h₁ : (piSSetInsert k (fun i' _ => x i') ≫ r).app _ (x k) ∈
        Generation.smallColimitClosure.{w} T U := by
      refine Generation.app_mem_smallColimitClosure (hr k fun i' _ => x i')
        (fun y hy => (e y).symm ▸ ih _ fun i hi his => ?_) (hR k hk₀ (x k))
      by_cases hik : i = k
      · subst hik
        exact (Function.update_self (β := fun i => (X i) _⦋0⦌) i y x).symm ▸ hy
      · exact (Function.update_of_ne (β := fun i => (X i) _⦋0⦌) hik y x).symm ▸ hx i hi fun h =>
          (Finset.mem_insert.1 h).elim hik his
    rw [e] at h₁
    exact (congrArg (fun z : (piSSet X) _⦋0⦌ => r.app _ z ∈
      Generation.smallColimitClosure.{w} T U) (Function.update_eq_self k x)).mp h₁

end InfinityCat
