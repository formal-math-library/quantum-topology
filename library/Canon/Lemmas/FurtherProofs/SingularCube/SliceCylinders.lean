/-
The cylinders over the slices of a cube.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.CylinderSlices
import Canon.Lemmas.FurtherProofs.Orbifold.Remodel
import Canon.Lemmas.FurtherProofs.SingularCube.Realization
import Canon.Lemmas.FurtherProofs.SkeinTriangle.NeckCopy

/-!
# Cylinders over the slices of a cube

The orbifold of all changes of a cube is the cylinder over a slice, wherever the link of this slice
is shown.  So slices which show the same picture in one ball are the same off the other balls.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.isCopy`
* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_agreesAlong_cylinder`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube.SaddleCube.Realization

open Orbifold OrbifoldSpace SkeinTriangle

variable {N n : ℕ} {X : SaddleCube N} (R : X.Realization n)

/-- **Slices which show the same picture in one ball** are the same off the other balls. -/
theorem isCopy (hn : 2 ≤ n) {p p' : Fin N → ZMod 3} {k : Fin N} (hp : p k = p' k)
    {O : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hO : IsOpen O)
    (hd : ∀ l ≠ k, Disjoint O (X.ball l '' closedBall 0 1)) {K : Set (R.slice p).Space}
    (hK : ∀ z ∈ K, R.homeo p z ∈ O) : IsCopy (R.slice p) (R.slice p')
      (((R.homeo p).trans (R.homeo p').symm).toOpenPartialHomeomorph.restrOpen _
        (hO.preimage (R.homeo p).continuous)) (fun _ => .refl ℝ ℍ[ℝ]) K := by
  have h1 (q : Fin N → ZMod 3) : ∃ v : Fin N → Fin (n + 1), pictures v = q ∧ ∀ i, v i = (q i).val :=
    ⟨fun i => ⟨(q i).val, (ZMod.val_lt (q i)).trans_le (by omega)⟩,
      funext fun i => ZMod.natCast_zmod_val (q i), fun _ => rfl⟩
  obtain ⟨v, rfl, hv⟩ := h1 p
  obtain ⟨v', rfl, hv'⟩ := h1 p'
  have h2 : v k = v' k := Fin.ext (by rw [hv, hv', hp])
  have h3 : innerLevel v k ∈ restTimes k (v k) := mem_restTimes (by norm_num)
  have h4 {y} (hy : y ∈ O) {u : Fin N → Fin (n + 1)} (hu : u k = v k) :
      (innerLevel v k, y) ∈ stillRegion X.ball u := fun l hl => by
    obtain rfl : l = k := by_contra fun h => disjoint_left.1 (hd l h) hy hl
    exact hu ▸ h3
  have h5 (v : Fin N → Fin (n + 1)) : (R.slice (pictures v)).bundle.cylinder.AgreesAlong
      R.bundle.toMetricBundle _ :=
    ⟨(R.isStill v).toIsIdentification.isPositive, (R.isStill v).isCovered⟩
  have h6 : (R.slice (pictures v)).bundle.AgreesAlong (R.slice (pictures v')).bundle.toMetricBundle
      (((R.homeo (pictures v)).trans (R.homeo (pictures v')).symm).toOpenPartialHomeomorph.restrOpen
        _ (hO.preimage (R.homeo (pictures v)).continuous)) := .of_forall fun x hx => by
    refine .of_cylinder (t := innerLevel v k)
      ⟨_, ?_, .of_forall fun _ => rfl, (h5 v).trans (h5 v').symm⟩
    exact ⟨⟨trivial, h4 hx.2 rfl⟩, h4 hx.2 h2.symm, trivial⟩
  exact ⟨h6.isPositive, fun _ _ _ => rfl, h6.isCovered, fun z hz => ⟨trivial, hK z hz⟩⟩

variable (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))

/-- **The cylinder over a slice** is the orbifold of all changes, wherever the link of this slice is
shown.  The time is moved by `t₀`. -/
theorem exists_agreesAlong_cylinder (p : Fin N → ZMod 3) (t₀ : ℝ) :
    ∃ φ : OpenPartialHomeomorph (ℝ × (R.slice p).Space)
        (Remodel c₀ (ConeManifold (R.equations.surface X.isSaddleCube n))),
      (∀ x, φ x = (x.1 + t₀, R.homeo p x.2)) ∧
      (∀ v : Fin N → Fin (n + 1), pictures v = p → ∀ x,
        (x.1 + t₀, R.homeo p x.2) ∈ stillRegion X.ball v → x ∈ φ.source) ∧
      (R.slice p).bundle.cylinder.AgreesAlong (R.bundle.remodel c₀).toMetricBundle φ := by
  have h1 : IsOpen (⋃ v ∈ {v : Fin N → Fin (n + 1) | pictures v = p}, stillRegion X.ball v) :=
    isOpen_biUnion fun v _ => isOpen_stillRegion X.isSaddleCube v
  have h2 : (R.slice p).bundle.cylinder.toMetricBundle.IsIdentification R.bundle.toMetricBundle
      ((R.equations.surface X.isSaddleCube n).part
        ((Homeomorph.refl ℝ).prodCongr (R.homeo p)) h1) := .of_forall_exists fun x hx => by
    obtain ⟨v, rfl, hv⟩ := mem_iUnion₂.1 hx.2
    exact ⟨_, R.isStill v, ⟨trivial, hv⟩, .rfl⟩
  have h3 := ((R.slice p).bundle.toMetricBundle.isIdentification_translate t₀).trans
    (h2.trans (R.bundle.isIdentification_remodel c₀))
  refine ⟨_, fun _ => rfl, fun v hv x hx => ?_, h3.toIsIdentification.isPositive, h3.isCovered⟩
  exact ⟨trivial, ⟨trivial, mem_iUnion₂.2 ⟨v, hv, hx⟩⟩, trivial⟩

end FurtherProofs.SingularCube.SaddleCube.Realization
