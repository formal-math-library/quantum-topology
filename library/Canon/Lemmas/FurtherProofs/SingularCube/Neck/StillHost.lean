/-
Cylinders over hosts, in which nothing changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeComap
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.OverManifold
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.AgreeAt
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.GroundBundles
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Host

/-!
# Cylinders over hosts

The cylinder over a host is a manifold with a surface which stands still.

## Main result

* `FurtherProofs.SingularCube.IsHost.exists_isHostChange`
-/

open scoped Manifold ContDiff Quaternion Topology
open Function Manifold Metric Set

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [SigmaCompactSpace Y] {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace (𝓡 3) X] {T : MetricFrame (𝓡 3) X 3} {F : QuaternionBundle T}
  {S : InstantonKnot.MetricFrame (𝓡 3) Y 3} {C : ConeStructure (𝓡 3) Y} {q : X ≃ₜ Y} {ε m : ℝ}
  {Ψ : Circle × ℂ → Y}

/-- **The cylinder over a host** is a manifold with a surface in which nothing changes. -/
theorem IsHost.exists_isHostChange (h : IsHost F S C q ε m Ψ)
    (hs : ∀ p : ℝ × Y, Surjective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) Prod.snd p)) :
    ∃ (R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (ConeManifold (C.comap contMDiff_snd hs)) 4) (G : QuaternionBundle R)
      (j : OpenPartialHomeomorph (ℝ × X) (ConeManifold (C.comap contMDiff_snd hs))),
      j.source = univ ∧ (∀ p, j p = (p.1, q p.2)) ∧
        F.cylinder.toMetricBundle.IsIdentification G.toMetricBundle j ∧
          ∀ a b, IsHostChange F G S q ε m Ψ a b := by
  set D := C.comap contMDiff_snd hs
  have hq (p : ℝ × X) : OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D)
      (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
      ((Homeomorph.refl ℝ).prodCongr q) p := by
    have h1 := (h.isLocalDiffeomorphAt p.2).prodMap (φ := id) (t := p.1)
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph p.1)
    refine h1.comp (h := ConeManifold.cylinderChange C D)
      (ConeManifold.isLocalDiffeomorphAt_cylinderChange ?_)
    rw [ConeStructure.stillSet_eq hs, ConeStructure.agreeSet_self]
    trivial
  obtain ⟨R₀, hR₀⟩ := ConeManifold.exists_isPositiveOver D S.cylinder
  obtain ⟨R₁, hR₁, -, h1⟩ := hR₀.exists_agreesAt (κ := Unit) (X' := fun _ => ℝ × X)
    (T' := fun _ => T.cylinder) (q := fun _ => (Homeomorph.refl ℝ).prodCongr q)
    (fun _ y hy => by
      have h1 := InstantonKnot.MetricFrame.derivMatrix_prodMap T.cover S (p := y) (r := q ∘ proj)
        ((ConeStructure.contMDiff_comp_proj h.isLocalDiffeomorphAt).mdifferentiable (by simp) y.2)
      refine lt_of_lt_of_eq ?_ (congrArg Matrix.det h1).symm
      rw [InstantonKnot.det_cylinderTurn]
      exact h.det_pos hy.2)
    (A := fun _ => univ) (fun _ => isOpen_univ) Subsingleton.pairwise (fun _ p _ => hq p)
    (C := fun _ => univ) (fun _ => isClosed_univ) (fun _ => subset_rfl) isOpen_empty
    fun _ _ _ h => h.elim
  let j : OpenPartialHomeomorph (ℝ × X) (ConeManifold D) :=
    ((Homeomorph.refl ℝ).prodCongr q).toOpenPartialHomeomorph
  obtain ⟨R, G, h2, -, h3⟩ := QuaternionBundle.exists_isIdentification_glued
    (F := R₁.selfDualAlgebra) (F' := F.cylinder) isOpen_empty (j := j)
    (.of_forall fun x _ => h1 () x trivial) (union_univ _) fun x hx => hx.2.elim
  refine ⟨R, G, j, rfl, fun _ => rfl, h3, fun a b => ⟨hR₁.of_isPositive h2.isPositive, ?_, ?_⟩⟩
  · exact ⟨j, fun _ _ => rfl, fun _ _ _ _ _ => trivial, h3.toIsIdentification,
      h3.toIsIdentification.isPositive, h3.isCovered⟩
  · obtain ⟨O, hO, hO', h4⟩ := h.exists_agreesAlong
    have h5 : IsOpen {p : ConeManifold D | q.symm p.2 ∈ O} :=
      hO.preimage (q.symm.continuous.comp continuous_snd)
    have h6 := T.isIdentification_selfDualAlgebra_cylinder.trans
      h3.toIsIdentification.selfDualAlgebra_isIdentification
    have h7 := (⟨h6.toIsIdentification.isPositive, h6.isCovered⟩ :
      T.formAlgebra.cylinder.AgreesAlong R.selfDualAlgebra.toMetricBundle _).symm
    have h8 := h4.prod (τ := .refl ℝ) contDiffOn_id contDiffOn_id fun t _ => by
      show 0 < deriv id t
      rw [deriv_id]
      exact one_pos
    have h9 := (h7.trans h8).trans ⟨h3.toIsIdentification.isPositive, h3.isCovered⟩
    exact ⟨_, h5, fun t _ p hp => hO' p hp, h9.of_eqOn
      (fun x hx => ⟨⟨⟨trivial, trivial⟩, trivial, hx⟩, trivial⟩)
        fun x _ => (j.right_inv (x := x) trivial).symm⟩

end FurtherProofs.SingularCube
