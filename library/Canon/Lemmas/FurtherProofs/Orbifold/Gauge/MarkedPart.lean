/-
Markings of bundles over open parts of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CarriedLifts
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.FramedTwisted
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Marked

/-!
# Markings of open parts

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsMarked.comp_of_agreesAlong`: a marking is restricted
  along an open embedding which keeps the bundles.
-/

open Set
open scoped Quaternion

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}

/-- **Markings of open parts**: a marking is restricted along an open embedding which keeps the
bundles. -/
theorem QuaternionBundle.IsMarked.comp_of_agreesAlong {F : QuaternionBundle T} {w : Set X}
    {κ : Type*} {O : κ → Set X} {p : κ → X → ℍ[ℝ]} (hF : F.IsMarked w O p)
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X} (hj : j.source = univ)
    (h : F'.AgreesAlong F.toMetricBundle j) :
    F'.IsMarked (j ⁻¹' w) (fun k => j ⁻¹' O k) fun k x => p k (j x) := by
  have hs (x : X') : x ∈ j.source := hj.ge (mem_univ x)
  have h1 (A : Set X) : j.symm '' (A ∩ j.symm.source) = j ⁻¹' A :=
    (j.symm_image_eq_source_inter_preimage inter_subset_right).trans
      (ext fun x => ⟨fun h => h.2.1, fun h => ⟨hs x, h, j.map_source (hs x)⟩⟩)
  have h2 (x : X') : j x ∈ singularSet I X ↔ x ∈ singularSet I' X' := by
    obtain ⟨e, W, he⟩ := h.isCovered x (hs x)
    exact he.toIsLift.mem_singularSet_iff
  have h3 : (j ⁻¹' (singularSet I X ∪ w)ᶜ : Set X') = (singularSet I' X' ∪ j ⁻¹' w)ᶜ :=
    ext fun x => not_congr (or_congr (h2 x) .rfl)
  refine ⟨?_, fun hx => h.isCovered.isTwistedAt (hs _) (hF.isTwistedAt ((h2 _).2 hx)),
    fun {x} hx hxs => ?_⟩
  · simpa only [h1, h3, j.symm_symm] using hF.isUnitLift.image h.symm
  · simpa only [h1, j.symm_symm, j.left_inv (hs x)] using
      (hF.isOddAt hx (mt (h2 x).1 hxs)).image h.symm (j.map_source (hs x))

end FurtherProofs.Orbifold
