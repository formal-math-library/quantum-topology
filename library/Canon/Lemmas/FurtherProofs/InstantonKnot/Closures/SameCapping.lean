/-
The class of a capped Seifert surface in a closure of a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.ExteriorClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SameFibre
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCapping

/-!
# The class of a capped Seifert surface

A capped Seifert surface of a knot, in a closure of the exterior of the knot, determines the
function dual to it up to homotopy.

## Main results

* `InstantonKnot.sameClassOn_of_isSeifertCapping`
-/

open Set Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.InstantonKnot

open Sutured Sutured.SuturedManifold

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z] {oZ : Manifold.Orientation (𝓡 3) Z} {K : Knot.Link (𝓡 3) Z 1}
  {M : Type*} [TopologicalSpace M] {j : M → Z}

/-- A map to the circle on the exterior of a knot that turns once, positively, round the meridians
is not in the class of the reflection of another such map. -/
theorem not_sameClassOn_conj_of_turnsPositively [T2Space Z] {T T' : Knot.Tube K} {g g' : M → ℂ}
    (hj : IsEmbedding j) (hT : T.PreservesOrientation oZ) (hT' : T'.PreservesOrientation oZ)
    (hr : range j = T.exterior) (hr' : range j = T'.exterior) (hg : Continuous g)
    (hn : ∀ x, ‖g x‖ = 1) (hg' : Continuous g') (hn' : ∀ x, ‖g' x‖ = 1) (h : TurnsPositively T j g)
    (h' : TurnsPositively T' j g') : ¬SameClassOn univ (fun x => conj (g x)) g' := fun hc => by
  obtain ⟨f, hf⟩ := exists_extension_complement hj hr hg hn
  obtain ⟨f', hf'⟩ := exists_extension_complement hj hr hg' hn'
  let mer (T : Knot.Tube K) : C(Circle, K.complement) :=
    ⟨fun z => ⟨T 0 (0, z), T.mem_complement 0 _ z.coe_ne_zero⟩,
      ((T.continuous 0).comp (by fun_prop)).subtype_mk _⟩
  have h1 : Circle.degree (f'.comp (mer T)) = 1 :=
    (degree_meridian_eq hT hT' (fun _ => rfl) (fun _ => rfl) f').trans
      (degree_eq_one_of_turnsPositively hr' hf' h' (c := mer T') fun _ => rfl)
  have h2 := degree_eq_one_of_turnsPositively hr hf h (c := mer T) fun _ => rfl
  have hm (z : Circle) : ∃ x, j x = T 0 (0, z) := hr.ge (T.apply_mem_exterior_iff.2 z.norm_coe.ge)
  choose m hm using hm
  have hmc : Continuous m := hj.continuous_iff.2 <| by
    rw [show j ∘ m = fun z : Circle => T 0 (0, z) from funext hm]
    exact (T.continuous 0).comp (by fun_prop)
  have h3 : SameClassOn univ (fun z => ((f.comp (mer T))⁻¹ z : ℂ)) fun z => f'.comp (mer T) z := by
    refine (hc.comp hmc.continuousOn (mapsTo_univ _ _)).congr (fun z _ => ?_)
      fun z _ => (hf' _ _ (hm z).symm).symm
    rw [ContinuousMap.inv_apply, Circle.coe_inv_eq_conj]
    exact congrArg conj (hf _ _ (hm z).symm).symm
  have h4 := Circle.degree_zpow_mul_zpow (f.comp (mer T)) (f.comp (mer T)) (-1) 0
  have h5 : Circle.degree (f.comp (mer T))⁻¹ = -1 := by
    refine Eq.trans (congrArg _ (ContinuousMap.ext fun z => ?_)) (h4.trans (by rw [h2]; norm_num))
    simp
  rw [sameClassOn_circle_iff.1 h3, h1] at h5
  exact absurd h5 (by norm_num)

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]
  [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o} {Y : Type}
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {C : γ.Closure oY} {F : Set Z} {θ : Y → ℂ}

/-- **The class of a capped Seifert surface.**  Two functions dual to one capped Seifert surface of
a knot are homotopic. -/
theorem sameClassOn_of_isSeifertCapping [T2Space Y] [T2Space Z] {η : Y → ℂ}
    (h : C.IsSeifertCapping K j F θ oZ) (h' : C.IsSeifertCapping K j F η oZ)
    (he : ∀ y, θ y = 1 ↔ η y = 1) : SameClassOn univ θ η := by
  obtain ⟨T, a, i, k, z, w, ha, hT, hg, -, h0, -⟩ := exists_isCappedFibre_of_isSeifertCapping h
  obtain ⟨T', a', -, -, -, -, ha', hT', hg', -, -, -⟩ := exists_isCappedFibre_of_isSeifertCapping h'
  refine (sameClassOn_or_conj ha.isCircleMap.1 ha.isCircleMap.2 ha.regular ha'.isCircleMap.1
    ha'.isCircleMap.2 ha'.regular he (ha.isConnected h0).isPreconnected).resolve_right fun hc => ?_
  exact not_sameClassOn_conj_of_turnsPositively (isKnotExterior_of_isSeifertCapping h).choose_spec.1
    hT hT' ha.range_incl ha'.range_incl
    (ha.isCircleMap.1.continuous.comp C.inclM.continuous) (fun _ => ha.isCircleMap.2 _)
    (ha'.isCircleMap.1.continuous.comp C.inclM.continuous) (fun _ => ha'.isCircleMap.2 _) hg hg'
    (hc.comp C.inclM.continuous.continuousOn (mapsTo_univ _ _))

end FurtherProofs.InstantonKnot
