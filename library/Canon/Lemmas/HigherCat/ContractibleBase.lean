import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.Contractible
import Canon.Lemmas.HigherCat.HoPullbackSegal
import Canon.Lemmas.HigherCat.PathArrow

/-!
# Weakly contractible Kan complexes as bases and as spaces of objects

A homotopy pullback square of Kan complexes whose base is weakly contractible is a product up
to weak homotopy equivalence: the map from its corner to the product of its two sides is a weak
homotopy equivalence. The proof replaces the base by the discrete point, which changes the
homotopy fibre product by a weak homotopy equivalence.

A weakly contractible simplicial set has one path component. So in a simplicial space whose
space of objects is a weakly contractible Kan complex, any two objects are joined by an edge
and are therefore isomorphic in the homotopy category.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- In a homotopy pullback square of Kan complexes over a weakly contractible base, the map from
the corner to the product of the two sides is a weak homotopy equivalence. -/
theorem isWeakEquivalence_lift_of_isHomotopyPullback_of_isWeakEquivalence_toUnit
    {W A B Z : SSet.{u}} [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex Z]
    (hZ : IsWeakEquivalence (toUnit Z)) {a : W ⟶ A} {b : W ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (h : IsHomotopyPullback a b f g) : IsWeakEquivalence (lift a b) := by
  let c : Z ⟶ discrete.obj PUnit.{u + 1} := discreteHomEquiv.symm fun _ => PUnit.unit
  have hc : IsWeakEquivalence c := by
    refine IsWeakEquivalence.of_comp_right
      ((isWeakEquivalence_toUnit_discrete_iff PUnit.{u + 1}).2 ⟨inferInstance⟩) ?_
    rw [toUnit_unique (c ≫ toUnit _) (toUnit Z)]
    exact hZ
  have : SSet.KanComplex (discrete.obj PUnit.{u + 1}) := discrete_kanComplex _
  have hm := isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (f := f) (g := g)
    (f' := f ≫ c) (g' := g ≫ c) (isWeakEquivalence_id A) (isWeakEquivalence_id B) hc
    (Category.id_comp _).symm (Category.id_comp _).symm
  have w' : a ≫ f ≫ c = b ≫ g ≫ c := by rw [← Category.assoc, h.w, Category.assoc]
  have hl : hoPullback.lift h.w ≫ hoPullback.map (f := f) (g := g) (f' := f ≫ c) (g' := g ≫ c)
      (𝟙 A) (𝟙 B) c (Category.id_comp _).symm (Category.id_comp _).symm = hoPullback.lift w' := by
    rw [hoPullback.lift_map]
    exact (hoPullback.lift_congr _ (Category.comp_id a) (Category.comp_id b)).trans rfl
  have h' : IsHomotopyPullback a b (f ≫ c) (g ≫ c) :=
    .of_isWeakEquivalence_lift w' (hl ▸ h.isWeakEquivalence_lift.comp hm)
  exact isWeakEquivalence_lift_of_isHomotopyPullback (Iso.refl _) h'

/-- In a weakly contractible simplicial set any two vertices lie in the same path component. -/
theorem π₀_mk_eq_of_isWeakEquivalence_toUnit {K : SSet.{u}} (hK : IsWeakEquivalence (toUnit K))
    (x y : K _⦋0⦌) : SSet.π₀.mk x = SSet.π₀.mk y := by
  apply hK.bijective_mapπ₀.1
  obtain ⟨a, ha⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (toUnit K) (SSet.π₀.mk x))
  obtain ⟨b, hb⟩ := SSet.π₀.mk_surjective (SSet.mapπ₀ (toUnit K) (SSet.π₀.mk y))
  rw [← ha, ← hb]
  exact congrArg SSet.π₀.mk (SSet.yonedaEquiv.symm.injective (toUnit_unique _ _))

/-- In a simplicial space whose space of objects is a weakly contractible Kan complex, any two
objects are isomorphic in the homotopy category. -/
theorem HoArrow.exists_isIso_of_isWeakEquivalence_toUnit {Z : SimplicialObject SSet.{u}}
    [SSet.KanComplex (Z _⦋0⦌)] (hZ : IsWeakEquivalence (toUnit (Z _⦋0⦌)))
    (x y : (Z _⦋0⦌) _⦋0⦌) : ∃ u : HoArrow Z, u.IsIso ∧ u.src = x ∧ u.tgt = y := by
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋0⦌) (π₀_mk_eq_of_isWeakEquivalence_toUnit hZ x y)
  obtain ⟨f, g, t, t', h1, h2, h3, h4, h5, ⟨e'⟩⟩ := exists_inverse_arrows_of_edge Z e
  refine ⟨⟨x, y, SSet.π₀.mk f⟩,
    ⟨⟨⟨y, x, SSet.π₀.mk g⟩, x, y, x, _, _, _, ⟨t, ?_, ?_, ?_⟩, rfl, rfl, rfl⟩,
      ⟨⟨y, x, SSet.π₀.mk g⟩, y, x, y, _, _, _, ⟨t', ?_, ?_, ?_⟩, rfl, rfl, rfl⟩⟩, rfl, rfl⟩
  · exact congrArg SSet.π₀.mk h1
  · exact congrArg SSet.π₀.mk h2
  · exact congrArg SSet.π₀.mk h3
  · exact congrArg SSet.π₀.mk h4
  · exact congrArg SSet.π₀.mk h5
  · exact SSet.π₀.sound e'

end HigherCat
