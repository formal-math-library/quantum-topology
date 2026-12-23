/-
The maps of mapping cylinders in a lasagna algebra.
-/
import Canon.Lasagna.Theory
import Canon.Lemmas.Lasagna.KoszulSign
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Mapping cylinders in a lasagna algebra

The mapping cylinder of a diffeomorphism `g` of the 3-sphere that carries the link `K` to `K'` is
the radial surface over `K'`, with the inner ball parametrised through `g`. In every lasagna algebra
its map is the isomorphism of `g`.

## Main results

* `Lasagna.Theory.evaluate_eq_transport`
-/

noncomputable section

open Metric
open scoped Manifold ContDiff DirectSum

namespace Lasagna.Theory

/-- The sphere in `ℝ⁴` is three-dimensional. -/
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- **Mapping cylinders act as the diffeomorphisms do.** If `D` is the radial diagram `D'` over the
link `K'`, with its inner ball parametrised through the diffeomorphism `g` that carries `K` to `K'`,
then the map of `D` is the isomorphism of `g`. -/
theorem evaluate_eq_transport {R : Type*} [CommRing R] {N : ℕ} (A : Theory R N)
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) g)
    {K K' : SphereLink} (hK : K.IsMappedTo g K') (D : Diagram (fun _ : Unit => K) K')
    (D' : Diagram (fun _ : Unit => K') K') (h' : D'.IsRadial) (hS : D'.surface = D.surface)
    (hb : (D.ball ()).image = (D'.ball ()).image)
    (hs : ∀ p, (D.ball ()).sphereMap p = (D'.ball ()).sphereMap (g p)) (p : ℤ × ℤ)
    (x : A.space K p) :
    DirectSum.of (fun q => A.space K' q) (D.surface.degree N fun _ => p)
        (A.evaluate D (fun _ => p) fun _ => x) =
      DirectSum.of (fun q => A.space K' q) p (A.transport g hg K K' hK p x) := by
  have hid (K : SphereLink) : K.IsMappedTo
      (Diffeomorph.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞) K :=
    ⟨by simp [tangentMap_id], by simp [tangentMap_id]⟩
  have key := A.evaluate_natural' D D' (.refl (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞) (.refl Unit)
    (fun _ => g) (.refl (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∞)
    ⟨by simp [hS], by simp [hS, tangentMap_id], by simp [hS, tangentMap_id],
      fun i => by simp [hb], fun i q => by simp [hs q], fun _ => hg, fun _ => hK⟩
    (Manifold.Orientation.Preserves.id _) (by simp) (fun _ => rfl)
    (Manifold.Orientation.Preserves.id _) (hid K') (fun _ => p) (fun _ => p) (fun _ => x)
    (fun _ => A.transport g hg K K' hK p x) fun _ => rfl
  rw [A.evaluate_radial' D' h' p _] at key
  erw [A.transport_refl', koszulSign_of_subsingleton, Units.val_one, one_smul] at key
  exact key.symm

end Lasagna.Theory
