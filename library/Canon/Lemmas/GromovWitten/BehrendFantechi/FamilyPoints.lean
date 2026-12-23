/-
The complex points of a family of curves.
-/
import Canon.Lemmas.FurtherTheory.AffinePoints
import Canon.Lemmas.StatementNotions.CompactSupport.ProperPoints

/-!
# The complex points of a family

Let `π` be a family over the spectrum of a `ℂ`-algebra `A`.  A complex point of its total space has
a parameter, a homomorphism from `A` to `ℂ`.  The points with parameter `p` are the points of the
fibre over `p`, with the same topology.  If `π` is proper, then so is the map to the parameters: the
fibres near a fibre lie near it.

## Main definitions

* `GromovWitten.familyParameter π`: the parameter of a point.

## Main results

* `GromovWitten.isProperMap_familyParameter`: properness.
* `GromovWitten.eventually_preimage_familyParameter_subset`: the fibres near a fibre.
* `GromovWitten.isClosedEmbedding_fibre`, `GromovWitten.range_fibre`: the points of a fibre.
-/

open CategoryTheory AlgebraicGeometry Topology FurtherTheory.AnalyticPoints
open StatementNotions.SchemePoints (toHom toHom_comp pointsIn evalHom evalHom_res)

noncomputable section

namespace GromovWitten

attribute [local instance] Algebra.pointTopology

variable {A : Type} [CommRing A] [Algebra ℂ A] {C : Scheme.{0}} (π : C ⟶ Spec (CommRingCat.of A))

/-- The total space of a family over the spectrum of `A`, as a scheme over `ℂ`. -/
abbrev totalSpace : Over (Spec (CommRingCat.of ℂ)) :=
  Over.mk (π ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))

/-- The projection of the total space to the spectrum of `A`. -/
abbrev familyProjection :
    totalSpace π ⟶ Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ A))) :=
  Over.homMk π rfl

/-- The **parameter** of a complex point of the total space of a family. -/
def familyParameter (x : analyticPoints (totalSpace π)) : A →ₐ[ℂ] ℂ :=
  specHomeomorph A (map (familyProjection π) x)

/-- The point of the spectrum of `A` under a point of the total space is given by its parameter. -/
theorem toHom_comp_eq (x : analyticPoints (totalSpace π)) :
    toHom x ≫ π = Spec.map (CommRingCat.ofHom (familyParameter π x : A →+* ℂ)) :=
  congrArg toHom ((specHomeomorph A).symm_apply_apply (map (familyProjection π) x)).symm

/-- The functions of the parameters have the same values at the points of an open set of the total
space. -/
theorem evalHom_appLE {x : analyticPoints (totalSpace π)} {U : C.Opens}
    (h : x ∈ pointsIn (X := totalSpace π) U) (a : A) :
    evalHom x h (π.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      familyParameter π x a := by
  have e := evalHom_spec A (map (familyProjection π) x)
    ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)
  rw [evalHom_map] at e
  refine (evalHom_res (X := totalSpace π) le_top x h _).trans (e.trans ?_)
  exact congrArg (familyParameter π x) (congrArg (fun ψ => ψ.hom a)
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id)

/-- **The parameter is a proper map** if the family is proper. -/
theorem isProperMap_familyParameter [UniversallyClosed π] : IsProperMap (familyParameter π) :=
  have : UniversallyClosed (familyProjection π).left := ‹_›
  (specHomeomorph A).isProperMap.comp
    (StatementNotions.SchemePoints.isProperMap_map (familyProjection π))

/-- The fibres near a fibre lie in a given neighbourhood of it. -/
theorem eventually_preimage_familyParameter_subset [UniversallyClosed π] {p₀ : A →ₐ[ℂ] ℂ}
    {O : Set (analyticPoints (totalSpace π))} (hO : IsOpen O) (h : familyParameter π ⁻¹' {p₀} ⊆ O) :
    ∀ᶠ p in 𝓝 p₀, familyParameter π ⁻¹' {p} ⊆ O :=
  (isProperMap_familyParameter π).isClosedMap.eventually_nhds_fiber p₀ fun _ hx =>
    hO.mem_nhds (h hx)

variable {π} {F : Scheme.{0}} {i : F ⟶ C} {r : F ⟶ Spec (CommRingCat.of ℂ)} {p : A →ₐ[ℂ] ℂ}
  (h : IsPullback i r π (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))))

/-- The inclusion of a fibre into the total space. -/
def fibreInclusion : Over.mk r ⟶ totalSpace π :=
  Over.homMk i (by
    show i ≫ π ≫ _ = r
    rw [h.w_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, p.comp_algebraMap]
    exact (congrArg (r ≫ ·) (Spec.map_id _)).trans (Category.comp_id r))

/-- The points of a fibre have the topology of the points of the total space. -/
theorem isClosedEmbedding_fibre : IsClosedEmbedding (map (fibreInclusion h)) := by
  have hp : IsClosedImmersion (Spec.map (CommRingCat.ofHom (p : A →+* ℂ))) :=
    IsClosedImmersion.spec_of_surjective _ fun c => ⟨algebraMap ℂ A c, p.commutes c⟩
  have : IsClosedImmersion (fibreInclusion h).left := MorphismProperty.of_isPullback h.flip hp
  exact isClosedEmbedding_map (fibreInclusion h)

/-- The points of a fibre are the points with the parameter of the fibre. -/
theorem range_fibre : Set.range (map (fibreInclusion h)) = familyParameter π ⁻¹' {p} := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    have e : Spec.map (CommRingCat.ofHom (familyParameter π (map (fibreInclusion h) y) : A →+* ℂ)) =
        Spec.map (CommRingCat.ofHom (p : A →+* ℂ)) := by
      rw [← toHom_comp_eq]
      show (toHom y ≫ i) ≫ π = _
      rw [Category.assoc, h.w, ← Category.assoc]
      exact (congrArg (· ≫ _) (toHom_comp y)).trans (Category.id_comp _)
    exact AlgHom.coe_ringHom_injective (congrArg CommRingCat.Hom.hom (Spec.map_injective e))
  · rintro rfl
    exact mem_range_map (fibreInclusion h) (h.lift (toHom x) (𝟙 _) (by
      rw [toHom_comp_eq, Category.id_comp])) (h.lift_fst _ _ _)

end GromovWitten
