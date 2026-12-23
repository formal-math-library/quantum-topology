import Canon.Lemmas.HigherCat.BarGamma
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.ConstantSegal
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# The `Γ`-object of the bar construction is symmetric monoidal

The Segal maps of the `Γ`-object of a diagram of commutative monoids are bijections of discrete
spaces: an `m`-tuple is determined by its entries. The value at `⟨m⟩` of the `Γ`-object of the
k-fold bar construction of a commutative monoid `A` is the k-fold bar construction of the monoid
of `m`-tuples of elements of `A`, hence a k-fold Segal space. So this `Γ`-object is a symmetric
monoidal k-fold Segal space.

## Main definitions and results

* `HigherCat.isWeakEquivalence_pi_lift_gammaMonoid`: the Segal maps of the `Γ`-object of a
  diagram of commutative monoids are weak homotopy equivalences.
* `HigherCat.barGammaObjIso`: the values of the `Γ`-object of the bar construction are bar
  constructions.
* `HigherCat.isSymmetricMonoidal_barGamma`: the `Γ`-object of the bar construction is a
  symmetric monoidal k-fold Segal space.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

/-- Pushing a tuple forward along the Segal morphism `γ_β` picks its entry at `β`. -/
theorem gammaPush_segalMorphism {M : Type u} [AddCommMonoid M] (m : ℕ) (β : Fin m)
    (x : Fin m → M) (j : Fin 1) :
    gammaPush (SegalGamma.segalMorphism m β).hom.toFun x j = x β := by
  change (∑ i : Fin m, if (if i.succ.val = β.succ.val then (1 : Fin 2) else 0) = j.succ then x i
    else 0) = x β
  obtain rfl : j = 0 := Subsingleton.elim _ _
  rw [Finset.sum_eq_single β]
  · simp
  · intro b _ hb
    have : ¬ (b : ℕ) = β := fun h => hb (Fin.ext h)
    simp [this]
  · intro h0
    exact absurd (Finset.mem_univ β) h0

/-- The Segal maps of the `Γ`-object of a diagram of commutative monoids are levelwise weak
homotopy equivalences: in every level, the map from the `m`-tuples to the `m`-fold product of
the 1-tuples is a bijection of discrete spaces. -/
theorem isWeakEquivalence_pi_lift_gammaMonoid {n : ℕ}
    (𝓜 : (Fin n → SimplexCategory)ᵒᵖ ⥤ AddCommMonCat.{u}) (m : ℕ)
    (l : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((gammaMonoid.obj 𝓜).map (SegalGamma.segalMorphism m β)).app l) := by
  refine (isWeakEquivalence_pi_lift_discrete_map_iff
    (fun (β : Fin m) (x : Fin m → 𝓜.obj l) =>
      gammaPush (SegalGamma.segalMorphism m β).hom.toFun x)).2
    ⟨fun x y h => ?_, fun y => ⟨fun β => y β 0, ?_⟩⟩
  · funext β
    have h' := congrFun (congrFun h β) 0
    simpa [gammaPush_segalMorphism] using h'
  · funext β j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    exact gammaPush_segalMorphism m β _ _

variable {k : ℕ} (A : Type u) [AddCommMonoid A]

/-- An `m`-tuple of box functions with values in a commutative monoid `A` is a box function with
values in the monoid of `m`-tuples of elements of `A`. -/
def boxTupleEquiv (m : ℕ) (l : Fin k → SimplexCategory) :
    (Fin m → boxSubmonoid A l) ≃ (barSet k (Fin m → A)).obj (op l) where
  toFun c := ⟨fun p q i => (c i).1 p q, fun p q h => funext fun i => (c i).2.1 p q h,
    fun i p q y hp hq => funext fun t => (c t).2.2 i p q y hp hq⟩
  invFun f i := ⟨fun p q => f.1 p q i, fun p q h => congrFun (f.2.1 p q h) i,
    fun j p q y hp hq => congrFun (f.2.2 j p q y hp hq) i⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The value at `⟨m⟩` of the `Γ`-object of the k-fold bar construction of a commutative monoid
`A` is the k-fold bar construction of the monoid of `m`-tuples of elements of `A`. -/
def barGammaObjIso (m : ℕ) :
    ((barGamma k).obj (AddCommMonCat.of A)).obj m ≅ bar k (Fin m → A) :=
  NatIso.ofComponents (fun l => discrete.mapIso (boxTupleEquiv A m l.unop).toIso)
    (fun _ => rfl)

/-- The `Γ`-object of the k-fold bar construction of a commutative monoid is a symmetric
monoidal k-fold Segal space. -/
theorem isSymmetricMonoidal_barGamma :
    IsSymmetricMonoidal ((barGamma k).obj (AddCommMonCat.of A)) :=
  ⟨fun m => (bar_isNFoldSegal (Fin m → A)).of_iso (barGammaObjIso A m).symm,
    fun m l => isWeakEquivalence_pi_lift_gammaMonoid _ m l⟩

end HigherCat
