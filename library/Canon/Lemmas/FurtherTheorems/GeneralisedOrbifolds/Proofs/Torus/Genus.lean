/-
The genus of a model surface that is a sphere or a torus.
-/
import Canon.Bordism.TwoDim
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Homfly.GraphBasis.Proofs.Existence.Model
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Surface.TypeGenus

/-!
# The genus of a model surface that is a sphere or a torus

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.genus_eq_zero`,
  `FurtherTheorems.GeneralisedOrbifolds.genus_eq_one`: the model surfaces homeomorphic to the sphere
  and to the torus have genus zero and one.
-/

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The model surface homeomorphic to the sphere has genus zero. -/
theorem genus_eq_zero {g : ℕ} (e : (SkeinStructure.GraphBasis.Model.surface g).carrier ≃ₜ
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : g = 0 :=
  have h : Surface.IsOfType (SkeinStructure.GraphBasis.Model.surface g).carrier g 0 0 :=
    StableMappingClass.isOfType_closedModel g
  (h.of_homeomorph e).genus_unique (Surface.isOfType_of_homeomorph_standard
    (Homeomorph.setCongr Surface.standard_zero_eq_sphere.symm))

/-- The model surface homeomorphic to the torus has genus one. -/
theorem genus_eq_one {g : ℕ} (e : (SkeinStructure.GraphBasis.Model.surface g).carrier ≃ₜ
    BordismB.circle.carrier × Circle) : g = 1 :=
  have h : Surface.IsOfType (SkeinStructure.GraphBasis.Model.surface g).carrier g 0 0 :=
    StableMappingClass.isOfType_closedModel g
  (h.of_homeomorph e).genus_unique Surface.isOfType_torus

end FurtherTheorems.GeneralisedOrbifolds
