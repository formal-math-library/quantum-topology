import Canon.Lemmas.DerivedGeometry.FunctorPrestack
import Canon.Lemmas.DerivedGeometry.UnderlyingScheme.Diagonal

/-!
# Maps of underlying schemes

A map of prestacks with underlying schemes has exactly one underlying map of schemes, and it is
proper exactly when that map is, whatever underlying schemes are chosen.  Every map of schemes
over `k` underlies the map of the prestacks of their functors of points; so proper maps of
prestacks exist in the same abundance as proper maps of schemes.

## Main results

* `FurtherNotions.DerivedAlgebras.existsUnique_isUnderlyingMap`: existence and uniqueness.
* `FurtherNotions.DerivedAlgebras.isUnderlyingMap_comp`: composition.
* `FurtherNotions.DerivedAlgebras.isProperMap_iff`: properness does not depend on the choices.
* `FurtherNotions.DerivedAlgebras.isProperMap_comp`: proper maps compose.
* `FurtherNotions.DerivedAlgebras.isUnderlyingMap_functorPrestackMap_iff`,
  `FurtherNotions.DerivedAlgebras.isProperMap_functorPrestackMap_iff`: maps of schemes.
-/

universe u

open CategoryTheory Simplicial Opposite AlgebraicGeometry DerivedGeometry

noncomputable section

namespace FurtherNotions.DerivedAlgebras

variable {k : Type u} [CommRing k] {X Y Z : Prestack k}
  {X₀ Y₀ Z₀ : Over (Spec (CommRingCat.of k))}
  {e : (classicalPoints X.obj).left ⟶ schemePointsNerve X₀}
  {e' : (classicalPoints Y.obj).left ⟶ schemePointsNerve Y₀}
  {e'' : (classicalPoints Z.obj).left ⟶ schemePointsNerve Z₀}

/-- The maps on points of maps of schemes compose. -/
theorem nerveMap_schemePoints_comp (f : X₀ ⟶ Y₀) (g : Y₀ ⟶ Z₀) :
    (nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map (f ≫ g))) :
        schemePointsNerve X₀ ⟶ schemePointsNerve Z₀) =
      nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)) ≫
        nerveMap (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map g)) := by
  rw [CategoryTheory.Functor.map_comp]
  rfl

/-- Maps of underlying schemes compose. -/
theorem isUnderlyingMap_comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} {f : X₀ ⟶ Y₀} {g : Y₀ ⟶ Z₀}
    (hf : IsUnderlyingMap φ.hom e e' f) (hg : IsUnderlyingMap ψ.hom e' e'' g) :
    IsUnderlyingMap (φ ≫ ψ).hom e e'' (f ≫ g) := by
  unfold IsUnderlyingMap at *
  rw [Prestack.classicalPointsMap_comp_hom, nerveMap_schemePoints_comp, Category.assoc, hg,
    reassoc_of% hf]

/-- **A map of prestacks has exactly one map of underlying schemes.** -/
theorem existsUnique_isUnderlyingMap (φ : X ⟶ Y) (he : IsUnderlyingScheme X.obj X₀ e)
    (he' : IsUnderlyingScheme Y.obj Y₀ e') : ∃! f : X₀ ⟶ Y₀, IsUnderlyingMap φ.hom e e' f := by
  obtain ⟨f, hf⟩ := he.exists_hom_of_over (e' := classicalPointsMap φ.hom ≫ e') (by
    rw [Category.assoc, he'.1, classicalPointsMap_algebra])
  exact ⟨f, hf.symm, fun g hg => he.hom_ext (hg.symm.trans hf.symm)⟩

/-- **Properness does not depend on the underlying schemes.** -/
theorem isProperMap_iff {φ : X ⟶ Y} (he : IsUnderlyingScheme X.obj X₀ e)
    (he' : IsUnderlyingScheme Y.obj Y₀ e') {f : X₀ ⟶ Y₀} (hf : IsUnderlyingMap φ.hom e e' f) :
    IsProperMap φ.hom ↔ IsProper f.left := by
  refine ⟨?_, fun h => ⟨X₀, Y₀, e, e', f, he, he', hf, h⟩⟩
  rintro ⟨X₁, Y₁, e₁, e₁', f₁, he₁, he₁', hf₁, h⟩
  obtain ⟨i, hi⟩ := he.exists_iso he₁
  obtain ⟨j, hj⟩ := he₁'.exists_iso he'
  have hf' : IsUnderlyingMap φ.hom e e' (i.hom ≫ f₁ ≫ j.hom) := by
    unfold IsUnderlyingMap at *
    rw [nerveMap_schemePoints_comp, nerveMap_schemePoints_comp, reassoc_of% hi, ← hj,
      reassoc_of% hf₁]
  obtain rfl := (existsUnique_isUnderlyingMap φ he he').unique hf hf'
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  have : IsIso j.hom.left := inferInstanceAs (IsIso ((Over.forget _).map j.hom))
  rw [Over.comp_left, Over.comp_left]
  infer_instance

/-- **Proper maps compose.** -/
theorem isProperMap_comp {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : IsProperMap φ.hom)
    (hψ : IsProperMap ψ.hom) : IsProperMap (φ ≫ ψ).hom := by
  obtain ⟨X₀, Y₀, e, e', f, he, he', hf, h⟩ := hφ
  obtain ⟨Y₁, Z₀, e₁, e'', g₁, he₁, he'', -, -⟩ := id hψ
  obtain ⟨g, hg, -⟩ := existsUnique_isUnderlyingMap ψ he' he''
  have := (isProperMap_iff he' he'' hg).1 hψ
  exact ⟨X₀, Z₀, e, e'', f ≫ g, he, he'', isUnderlyingMap_comp hf hg,
    by rw [Over.comp_left]; infer_instance⟩

/-- The map of the prestacks of the functors of points of two schemes has as underlying map the
map of schemes that it is made of, and no other. -/
theorem isUnderlyingMap_functorPrestackMap_iff (f g : X₀ ⟶ Y₀) :
    IsUnderlyingMap (functorPrestackMap ((Scheme.schemePoints (CommRingCat.of k)).map f)).hom
      (classicalElements _) (classicalElements _) g ↔ g = f :=
  ⟨fun h => (existsUnique_isUnderlyingMap _ isUnderlyingScheme_functorPrestack
    isUnderlyingScheme_functorPrestack).unique h (isUnderlyingMap_functorPrestackMap f),
    fun h => h ▸ isUnderlyingMap_functorPrestackMap f⟩

/-- **The map of the prestacks of the functors of points of two schemes is proper exactly when the
map of schemes is.** -/
theorem isProperMap_functorPrestackMap_iff (f : X₀ ⟶ Y₀) :
    IsProperMap (functorPrestackMap ((Scheme.schemePoints (CommRingCat.of k)).map f)).hom ↔
      IsProper f.left :=
  isProperMap_iff isUnderlyingScheme_functorPrestack isUnderlyingScheme_functorPrestack
    (isUnderlyingMap_functorPrestackMap f)

end FurtherNotions.DerivedAlgebras

end
