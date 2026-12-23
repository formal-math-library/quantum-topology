import Canon.Lemmas.HigherCat.DiscretePullback
import Canon.Lemmas.HigherCat.HomotopyPullback
import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherCat.PathSpaceRetract

/-!
# The simplicial space of partitions

The equivalence relations on the sets `{0, …, n}`, ordered by inclusion, are pulled back along the
maps of the simplex category. Their nerves are the levels of a simplicial space. Every level is
weakly contractible, because a set has a largest equivalence relation; so every commuting square of
levels is a homotopy pullback square. The level `0` is a Kan complex, for a point has a single
equivalence relation, but the level `1` is not: of the two equivalence relations on `{0, 1}` the
one is strictly smaller than the other.

## Main definitions and results

* `HigherCat.partitionSpace`: the simplicial space of partitions.
* `HigherCat.kanComplex_partitionSpace_zero`, `HigherCat.not_kanComplex_partitionSpace_one`.
* `HigherCat.isHomotopyPullback_partitionSpace`: the commuting squares of its levels.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- A commuting square of weakly contractible simplicial sets is a homotopy pullback square. -/
theorem isHomotopyPullback_of_isWeakEquivalence_toUnit {W X Y Z : SSet.{u}} {a : W ⟶ X}
    {b : W ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) (hW : IsWeakEquivalence (toUnit W))
    (hX : IsWeakEquivalence (toUnit X)) (hY : IsWeakEquivalence (toUnit Y))
    (hZ : IsWeakEquivalence (toUnit Z)) : IsHomotopyPullback a b f g := by
  have : SSet.KanComplex (𝟙_ SSet.{u}) := discrete_kanComplex PUnit
  refine (isHomotopyPullback_iff_of_isWeakEquivalence (a' := 𝟙 _) (b' := 𝟙 _) (f' := 𝟙 _)
    (g' := 𝟙 _) hW hX hY hZ (toUnit_unique _ _) (toUnit_unique _ _) (toUnit_unique _ _)
    (toUnit_unique _ _) w rfl).2 ?_
  exact .of_isWeakEquivalence_lift _ (isWeakEquivalence_hoPullback_lift_id (𝟙 _))

/-- The simplicial space of partitions: its level `n` is the nerve of the ordered set of the
equivalence relations on `{0, …, n}`, and a map of the simplex category pulls equivalence
relations back. -/
def partitionSpace : SimplicialObject SSet.{0} where
  obj n := nerve (Setoid (Fin (n.unop.len + 1)))
  map θ := nerveMap (Monotone.functor (f := Setoid.comap θ.unop.toOrderHom)
    fun _ _ h _ _ hxy => h hxy)

/-- Level `0` of the simplicial space of partitions is a Kan complex: it is a point. -/
theorem kanComplex_partitionSpace_zero : SSet.KanComplex (partitionSpace _⦋0⦌) := by
  have h : Subsingleton (Setoid (Fin 1)) :=
    ⟨fun r s => Setoid.ext fun x y => by
      rw [Subsingleton.elim x y]
      exact iff_of_true (r.refl' y) (s.refl' y)⟩
  let : Groupoid (Setoid (Fin 1)) := { inv := fun {r s} _ => eqToHom (h.elim s r) }
  exact kanComplex_nerve_of_groupoid (Setoid (Fin 1))

/-- Level `1` of the simplicial space of partitions is not a Kan complex: its edge from the
partition of `{0, 1}` into two points to the partition with one part cannot be reversed. -/
theorem not_kanComplex_partitionSpace_one : ¬ SSet.KanComplex (partitionSpace _⦋1⦌) := by
  intro h
  let e : (nerve (Setoid (Fin 2))) _⦋1⦌ :=
    ComposableArrows.mk₁ (homOfLE bot_le : (⊥ : Setoid (Fin 2)) ⟶ ⊤)
  obtain ⟨e', h₁, h₀⟩ := @exists_reverse_edge (nerve (Setoid (Fin 2))) h (SSet.yonedaEquiv.symm e)
  obtain ⟨c, rfl⟩ := SSet.yonedaEquiv.symm.surjective e'
  simp only [SSet.stdSimplex.δ_comp_yonedaEquiv_symm] at h₁ h₀
  let v (s : ComposableArrows (Setoid (Fin 2)) 0) : Setoid (Fin 2) := s.obj 0
  have a : c.obj 0 = ⊤ := congrArg v (SSet.yonedaEquiv.symm.injective h₁)
  have b : c.obj 1 = ⊥ := congrArg v (SSet.yonedaEquiv.symm.injective h₀)
  have hc := leOfHom (c.map (homOfLE (Fin.zero_le 1)))
  rw [a, b] at hc
  exact absurd (show (0 : Fin 2) = 1 from hc (x := 0) (y := 1) trivial) (by decide)

/-- Every commuting square of levels of the simplicial space of partitions is a homotopy pullback
square, because the levels are weakly contractible. -/
theorem isHomotopyPullback_partitionSpace {k l m n : SimplexCategoryᵒᵖ} {a : k ⟶ l} {b : k ⟶ m}
    {f : l ⟶ n} {g : m ⟶ n} (w : a ≫ f = b ≫ g) :
    IsHomotopyPullback (partitionSpace.map a) (partitionSpace.map b) (partitionSpace.map f)
      (partitionSpace.map g) := by
  have h (j : SimplexCategoryᵒᵖ) : IsWeakEquivalence (toUnit (partitionSpace.obj j)) := by
    let P := Setoid (Fin (j.unop.len + 1))
    refine isWeakEquivalence_of_homotopyInverse _ (SSet.const (nerveEquiv.symm (⊤ : P))) ?_
      (congrArg HomotopyClass.mk (toUnit_unique _ _))
    exact (homotopyClass_nerveMap_eq
      ({ app := fun _ => homOfLE le_top } : 𝟭 P ⟶ (Functor.const P).obj ⊤)).symm
  exact isHomotopyPullback_of_isWeakEquivalence_toUnit
    (by rw [← Functor.map_comp, w, Functor.map_comp]) (h k) (h l) (h m) (h n)

end HigherCat
