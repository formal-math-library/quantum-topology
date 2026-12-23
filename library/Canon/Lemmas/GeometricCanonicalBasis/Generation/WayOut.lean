import Mathlib.CategoryTheory.Triangulated.Subcategory
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Approximation in triangulated categories

Let `L ⊣ R` be adjoint functors between triangulated categories with t-structures such that `L` is
exact and conservative. An object `K` is the beginning of a resolution by the objects `R L K`,
`R L K'`, …, where `K'` is the cone of `K ⟶ R L K`. So a class of objects that is closed under
approximation contains `K` if it contains these.

## Main definitions

* `IsClosedUnderApproximation t P`: `P` contains the objects that are approximated by objects in
  `P` up to any degree.

## Main results

* `IsClosedUnderApproximation.prop_of_adjunction`
-/

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {D D' : Type*} [Category* D] [Category* D'] [HasZeroObject D] [HasZeroObject D']
  [Preadditive D] [Preadditive D'] [HasShift D ℤ] [HasShift D' ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor D' n).Additive]
  [Pretriangulated D] [Pretriangulated D'] (t : TStructure D) (t' : TStructure D')

/-- A class of objects is closed under approximation if it contains every object `K` that for every
integer `n` has a morphism to an object of the class with fibre in degrees at least `n`. -/
def IsClosedUnderApproximation (P : ObjectProperty D) : Prop :=
  ∀ K : D, (∀ n : ℤ, ∃ (F G : D) (f : F ⟶ K) (g : K ⟶ G) (h : G ⟶ F⟦(1 : ℤ)⟧),
    Triangle.mk f g h ∈ distTriang D ∧ P G ∧ t.IsGE F n) → P K

variable {t t'}

/-- The inverse image of a class of objects that is closed under approximation is closed under
approximation. -/
theorem IsClosedUnderApproximation.inverseImage {P : ObjectProperty D}
    (hP : IsClosedUnderApproximation t P) (R : D' ⥤ D) [R.CommShift ℤ] [R.IsTriangulated]
    (hR : ∀ K n, t'.IsGE K n → t.IsGE (R.obj K) n) :
    IsClosedUnderApproximation t' (P.inverseImage R) := fun K hK ↦ hP _ fun n ↦ by
  obtain ⟨F, G, f, g, h, hT, hG, hF⟩ := hK n
  exact ⟨_, _, _, _, _, R.map_distinguished _ hT, hG, hR F n hF⟩

/-- If the first morphism of an exact triangle is a split monomorphism, then the third object lies
in the same degrees as the second one. -/
theorem isGE_of_isSplitMono {T : Triangle D} (hT : T ∈ distTriang D) [IsSplitMono T.mor₁] {n : ℤ}
    (h : t.IsGE T.obj₂ n) : t.IsGE T.obj₃ n := by
  rw [t.isGE_iff_orthogonal (n - 1) n (by lia)]
  intro Y f _
  have h₃ : T.mor₃ = 0 := T.mor₃_eq_zero_of_mono₁ hT inferInstance
  obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₃ _ hT f (by rw [h₃, comp_zero])
  rw [t.zero g (n - 1) n (by lia), zero_comp]

variable {L : D ⥤ D'} {R : D' ⥤ D} (adj : L ⊣ R) [L.CommShift ℤ] [L.IsTriangulated]
  (hL : ∀ K n, t'.IsGE (L.obj K) n ↔ t.IsGE K n) (hR : ∀ K n, t'.IsGE K n → t.IsGE (R.obj K) n)

include hL hR in
/-- The third object of an exact triangle on a unit of the adjunction lies in the same degrees as
the first one. -/
theorem isGE_cocone_unit {K C : D} {g : R.obj (L.obj K) ⟶ C} {h : C ⟶ K⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (adj.unit.app K) g h ∈ distTriang D) {n : ℤ} (hK : t.IsGE K n) :
    t.IsGE C n := by
  rw [← hL]
  have : IsSplitMono (L.map (adj.unit.app K)) :=
    ⟨⟨⟨adj.counit.app (L.obj K), adj.left_triangle_components K⟩⟩⟩
  have : IsSplitMono (L.mapTriangle.obj (Triangle.mk (adj.unit.app K) g h)).mor₁ := this
  refine isGE_of_isSplitMono (L.map_distinguished _ hT) ?_
  exact (hL _ _).2 (hR _ _ ((hL _ _).2 hK))

include adj hL hR in
/-- A class of objects that is closed under approximation contains an object `K` if it contains the
values of `R` on a triangulated class that contains `L K` and is stable under `L R`. -/
theorem IsClosedUnderApproximation.prop_of_adjunction [IsTriangulated D] {P : ObjectProperty D}
    (hP : IsClosedUnderApproximation t P) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {Q : ObjectProperty D'} [Q.IsTriangulated] [Q.IsClosedUnderIsomorphisms]
    (hQ : ∀ N, Q N → Q (L.obj (R.obj N))) (hPQ : ∀ N, Q N → P (R.obj N)) {K : D} {n : ℤ}
    (hn : t.IsGE K n) (hK : Q (L.obj K)) : P K := by
  suffices H : ∀ (m : ℕ) (K : D), Q (L.obj K) → t.IsGE K n →
      ∃ (F G : D) (f : F ⟶ K) (g : K ⟶ G) (h : G ⟶ F⟦(1 : ℤ)⟧),
        Triangle.mk f g h ∈ distTriang D ∧ P G ∧ t.IsGE F (n + m) by
    refine hP K fun i ↦ ?_
    obtain ⟨F, G, f, g, h, hT, hG, hF⟩ := H (i - n).toNat K hK hn
    exact ⟨F, G, f, g, h, hT, hG, t.isGE_of_ge F i (n + (i - n).toNat) (by lia)⟩
  intro m
  induction m with
  | zero =>
    intro K _ hK
    exact ⟨K, 0, 𝟙 K, 0, 0, contractible_distinguished K, P.prop_zero, by simpa using hK⟩
  | succ m hm =>
    intro K hK hn
    obtain ⟨C, g, h, hT⟩ := distinguished_cocone_triangle (adj.unit.app K)
    have hC : Q (L.obj C) :=
      Q.ext_of_isTriangulatedClosed₃ _ (L.map_distinguished _ hT) hK (hQ _ hK)
    obtain ⟨F, G, a, b, c, hT', hG, hF⟩ := hm C hC (isGE_cocone_unit adj hL hR hT hn)
    obtain ⟨F', hF', a', c', hT''⟩ :=
      P.distinguished_cocone_triangle₁ (g ≫ b) (hPQ _ hK) hG
    have hO := inv_rot_of_distTriang _ (someOctahedron' rfl hT hT' hT'').mem
    exact ⟨_, _, _, _, _, hO, hF', t.isGE_shift F (n + m) (-1) _ (by push_cast; lia)⟩

end ComparisonTheorems.GeometricCanonicalBasis
