import Canon.Lemmas.GeometricCanonicalBasis.BaseChange
import Canon.Lemmas.GeometricCanonicalBasis.Duality.DirectSum
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# The unit of a morphism with a section

Let `i` be a section of `f : P ⟶ S`, a closed immersion, and `v : U ⟶ P` the open complement. There
is a morphism `i^! K ⟶ f_* K` for complexes `K` on `P`. If a complex `N` on `S` is the direct image
of its inverse image on `U`, then `f_* f^* N` is the direct sum of `N` and `i^! f^* N`.

## Main results

* `isDirectSum_rightAdjointToSection`: the same for adjoint functors of triangulated categories.
* `AdicComplex.isDirectSum_rightAdjointToSection`: the complement of the unit.
-/

universe u

open CategoryTheory Category Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {D E : Type*} [Category* D] [Category* E] {I : E ⥤ D} {I' R : D ⥤ E} (adj : I ⊣ I')
  (e : 𝟭 E ⟶ I ⋙ R)

/-- If `I'` is right adjoint to `I`, a transformation `𝟭 ⟶ I ⋙ R` gives one from `I'` to `R`. -/
@[simps]
def rightAdjointToSection : I' ⟶ R where
  app K := e.app (I'.obj K) ≫ R.map (adj.counit.app K)
  naturality K K' g := by
    have h := e.naturality (I'.map g)
    simp only [Functor.id_map, Functor.comp_map] at h
    rw [reassoc_of% h, ← R.map_comp, adj.counit_naturality, R.map_comp, assoc]

/-- If `I I' L N ⟶ L N ⟶ V` belongs to a distinguished triangle and `N ⟶ R L N ⟶ R V` is an
isomorphism, then `R L N` is the direct sum of `N` and `I' L N`. -/
theorem isDirectSum_rightAdjointToSection [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Preadditive E] [HasZeroObject E]
    [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    [HasBinaryBiproducts E] [R.CommShift ℤ] [R.IsTriangulated] [IsIso e] {L : E ⥤ D} (adj' : L ⊣ R)
    {N : E} {V : D} {r : L.obj N ⟶ V} {δ : V ⟶ (I.obj (I'.obj (L.obj N)))⟦(1 : ℤ)⟧}
    (h : Triangle.mk (adj.counit.app (L.obj N)) r δ ∈ distTriang D)
    [IsIso (adj'.unit.app N ≫ R.map r)] :
    IsDirectSum (adj'.unit.app N) ((rightAdjointToSection adj e).app (L.obj N)) := by
  have h₁ : Triangle.mk (R.map (adj.counit.app (L.obj N))) (R.map r) _ ∈ distTriang E :=
    R.map_distinguished _ h
  have h₂ : IsDirectSum (adj'.unit.app N) (R.map (adj.counit.app (L.obj N))) :=
    isDirectSum_of_distinguished h₁
  have h₃ : biprod.desc (adj'.unit.app N) ((rightAdjointToSection adj e).app (L.obj N)) =
      (biprod.mapIso (Iso.refl N) ((asIso e).app (I'.obj (L.obj N)))).hom ≫
        biprod.desc (adj'.unit.app N) (R.map (adj.counit.app (L.obj N))) := by
    apply biprod.hom_ext' <;> simp
  rw [IsDirectSum, h₃]
  exact IsIso.comp_isIso' inferInstance h₂

end

attribute [local instance] HasDerivedCategory.standard

namespace AdicComplex

variable {ℓ : ℕ} [Fact ℓ.Prime] {S P U : Scheme.{u}} {f : P ⟶ S}

/-- If a complex is the direct image of its inverse image along `v ≫ f`, then the units of `f` and
`v` compose to an isomorphism. -/
theorem isIso_unit_comp_map_unit (v : U ⟶ P) (N : AdicComplex ℓ S)
    [IsIso ((pullbackPushforwardAdjunction ℓ (v ≫ f)).unit.app N)] :
    IsIso ((pullbackPushforwardAdjunction ℓ f).unit.app N ≫
      (pushforward ℓ f).map
        ((pullbackPushforwardAdjunction ℓ v).unit.app ((pullback ℓ f).obj N))) := by
  have h := unit_conjugateEquiv_symm ((pullbackPushforwardAdjunction ℓ f).comp
    (pullbackPushforwardAdjunction ℓ v)) (pullbackPushforwardAdjunction ℓ (v ≫ f))
      (pushforwardComp' rfl).hom N
  rw [← pullbackComp'_hom, Adjunction.comp_unit_app] at h
  exact (isIso_comp_right_iff _ ((pushforwardComp' (ℓ := ℓ) (rfl : v ≫ f = v ≫ f)).hom.app _)).1
    (h ▸ inferInstance)

/-- **The complement of the unit.** If a complex `N` is the direct image of its inverse image on the
complement of a section `i` of `f`, then `f_* f^* N` is the direct sum of `N` and `i^! f^* N`. -/
theorem isDirectSum_rightAdjointToSection {i : S ⟶ P} (hi : i ≫ f = 𝟙 S)
    [IsClosedImmersion i] [(pushforward ℓ i).IsLeftAdjoint] {v : U ⟶ P} [IsOpenImmersion v]
    [QuasiCompact v] (h : IsCompl (Set.range i) (Set.range v)) (N : AdicComplex ℓ S)
    [IsIso ((pullbackPushforwardAdjunction ℓ (v ≫ f)).unit.app N)] :
    IsDirectSum ((pullbackPushforwardAdjunction ℓ f).unit.app N)
      ((rightAdjointToSection (upperShriekAdjunction ℓ i)
        ((pushforwardId ℓ).inv ≫ (pushforwardComp' hi).inv)).app ((pullback ℓ f).obj N)) := by
  obtain ⟨δ, hδ⟩ := exists_triangle_upperShriek h ((pullback ℓ f).obj N)
  have := isIso_unit_comp_map_unit (f := f) v N
  exact GeometricCanonicalBasis.isDirectSum_rightAdjointToSection (upperShriekAdjunction ℓ i) _
    (pullbackPushforwardAdjunction ℓ f) hδ

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
