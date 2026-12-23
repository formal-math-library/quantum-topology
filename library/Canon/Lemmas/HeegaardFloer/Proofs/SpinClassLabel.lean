/-
A label of the generators that separates the Spin^c structures of a rational homology sphere.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.CompatibleFieldExists
import Canon.Lemmas.FloerAnalysis.SpinClass.Proofs.GeneratorClasses
import Canon.Lemmas.HeegaardFloer.Proofs.SpinClassCount

/-!
# Labels for the `Spin^c` structures

On a diagram of a rational homology sphere, let a label of the generators take as many values as
`H₁` has elements, every one of them, and be kept by classes of Whitney disks.  As two generators
of one structure are joined, the structures correspond to the labels.
So an invariant that is easy to compute names the structures: no comparison with their torsor is
needed.

Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
Section 2.6.

## Main results

* `FloerAnalysis.SpinClass.exists_bijective_of_label`: the structure of each label.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer

noncomputable section

namespace FloerAnalysis.SpinClass

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- **The structures are named by a label** that is kept by classes of disks, takes every value
and has as many values as `H₁` has elements. -/
theorem exists_bijective_of_label (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus)
    {κ : Type*} [Finite κ] (hκ : Nat.card κ = Manifold3.firstHomologyOrder Y)
    {lab : D.Generator → κ} (hlab : Surjective lab)
    (hkeep : ∀ x y : D.Generator,
      Nonempty (WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) (y : D.SymProduct)) → lab x = lab y) :
    ∃ t : κ → Manifold.VectorFieldClass (𝓡 3) Y, Bijective t ∧
      ∀ x i, x ∈ D.spinGenerators (t i) ↔ lab x = i := by
  obtain ⟨w, hw⟩ := exists_isCompatibleField D
  obtain ⟨hfin, hle⟩ := card_vectorFieldClass_le hY D hg hw
  choose cl hcl using fun x => (existsUnique_mem_spinGenerators D x).exists
  choose rep hrep using hlab
  have key : ∀ x i, x ∈ D.spinGenerators (cl (rep i)) → lab x = i := fun x i hx =>
    (hkeep x (rep i) (joined_of_mem_spinGenerators D hx (hcl _))).trans (hrep i)
  have hinj : Injective fun i => cl (rep i) := fun i j h => by
    have := hcl (rep i)
    rw [show cl (rep i) = cl (rep j) from h] at this
    exact (hrep i).symm.trans (key _ _ this)
  have hbij : Bijective fun i => cl (rep i) :=
    hinj.bijective_of_nat_card_le (hle.trans hκ.ge)
  refine ⟨_, hbij, fun x i => ⟨key x i, fun hx => ?_⟩⟩
  obtain ⟨j, hj⟩ := hbij.2 (cl x)
  have hxj : x ∈ D.spinGenerators (cl (rep j)) := (show cl (rep j) = cl x from hj) ▸ hcl x
  obtain rfl : j = i := (key x j hxj).symm.trans hx
  exact hxj

end FloerAnalysis.SpinClass

end
