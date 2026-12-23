/-
The specialised foam homology as the homology of a cube of parts of state spaces at zero.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ChainsAtZero
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonCube
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStepsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorSpecial
import Canon.LinkPoly.FoamEvaluation.Homology

/-!
# The cube of a diagram at zero

At `x₁ = … = x_N = 0` the chains of a diagram are the families of the state spaces at zero of
the resolutions, so the homology in a bidegree is that of a cube of their parts.

* `GlFoam.DrawnDiagram.reducedTransition`: the maps of the cube.
* `GlFoam.DrawnDiagram.nonempty_specialHomology_equiv_cubeHomology`: the homology.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

open TensorProduct

namespace GlFoam

variable (N : ℕ)

namespace DrawnDiagram

variable (D : DrawnDiagram) {N}

variable (N) in
/-- The space of the cube at a resolution in the degree `j`. -/
abbrev CubeVertex (j : ℤ) (r : D.State) : Type :=
  ↥(StateSpace.partAtZero N ℚ (D.resolution r) (j - D.stateShift N r))

noncomputable instance (j : ℤ) (r : D.State) : AddCommGroup (D.CubeVertex N j r) :=
  Submodule.addCommGroup _

noncomputable instance (j : ℤ) (r : D.State) : Module ℚ (D.CubeVertex N j r) :=
  Submodule.module _

variable (N) in
/-- The map of the cube from the resolution `u` to `v` in the degree `j`. -/
noncomputable def reducedTransition (j : ℤ) (u v : D.State) :
    D.CubeVertex N j u →ₗ[ℚ] D.CubeVertex N j v :=
  (StateSpace.mapAtZero N (D.transition N ℚ u v)).restrict (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, D.transition_mem_part ℚ N u v hx, rfl⟩)

/-- The map of the cube on an element. -/
theorem coe_reducedTransition (j : ℤ) {u v : D.State}
    (x : StateSpace.partAtZero N ℚ (D.resolution u) (j - D.stateShift N u)) :
    (D.reducedTransition N j u v x : StateSpace.AtZero N ℚ (D.resolution v)) =
      StateSpace.mapAtZero N (D.transition N ℚ u v) x :=
  rfl

set_option maxHeartbeats 1000000 in
variable (N) in
/-- **The homology of the cube.**  The bigraded homology at zero is that of the cube of reduced
parts of the state spaces of the resolutions. -/
theorem nonempty_specialHomology_equiv_cubeHomology (i j : ℤ) :
    Nonempty (CubeHomology (k := ℚ) (W := D.CubeVertex N j)
      D.stateDegree (D.reducedTransition N j) i ≃ₗ[ℚ]
      D.specialHomology N ℚ ℚ i j) := by
  let inc : ∀ a, (∀ r : {r : D.State // D.stateDegree r = a}, D.CubeVertex N j r.1) →ₗ[ℚ]
      D.SpecialChain N ℚ ℚ a := fun a =>
    (D.familyAtZero N ℚ a).symm.toLinearMap ∘ₗ
      LinearMap.pi fun r => (Submodule.subtype _).comp (LinearMap.proj r)
  have hinc : ∀ a y r,
      D.familyAtZero N ℚ a (inc a y) r = (y r : StateSpace.AtZero N ℚ _) := fun a y r =>
    by simp [inc]
  have hinj : ∀ a, Function.Injective (inc a) := fun a x y hxy => funext fun r =>
    Subtype.ext (by rw [← hinc, ← hinc, hxy])
  have hmem : ∀ a z, z ∈ D.specialPart N ℚ ℚ a j ↔ ∃ y, inc a y = z := fun a z => by
    rw [mem_specialPart_iff]
    refine ⟨fun hz => ⟨fun r => ⟨_, hz r⟩,
      (D.familyAtZero N ℚ a).injective (funext fun r => ?_)⟩, ?_⟩
    · rw [hinc]
    · rintro ⟨y, rfl⟩ r
      rw [hinc]
      exact (y r).2
  have hcomm : ∀ a b, a + 1 = b → ∀ y, D.specialDifferential N ℚ ℚ a b (inc a y) =
      inc b (cubeDiff D.stateDegree (D.reducedTransition N j) a b y) := by
    intro a b _ y
    refine (D.familyAtZero N ℚ b).injective (funext fun v => ?_)
    rw [hinc, familyAtZero_specialDifferential, cubeDiff_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hinc, coe_reducedTransition]
  obtain ⟨e⟩ := Submodule.nonempty_quotient_equiv_of_map
    (LinearMap.ker (cubeDiff D.stateDegree (D.reducedTransition N j) i (i + 1)))
    (LinearMap.range (cubeDiff D.stateDegree (D.reducedTransition N j) (i - 1) i))
    (D.specialPart N ℚ ℚ i j ⊓ LinearMap.ker (D.specialDifferential N ℚ ℚ i (i + 1)))
    ((D.specialPart N ℚ ℚ (i - 1) j).map (D.specialDifferential N ℚ ℚ (i - 1) i)) (inc i)
    (fun y hy => ⟨(hmem i _).2 ⟨y, rfl⟩, by
      rw [LinearMap.mem_ker] at hy
      rw [SetLike.mem_coe, LinearMap.mem_ker, hcomm i (i + 1) rfl, hy, map_zero]⟩)
    (fun y _ hy => by
      obtain ⟨x, rfl⟩ := hy
      exact ⟨inc _ x, (hmem _ _).2 ⟨x, rfl⟩, hcomm _ _ (sub_add_cancel i 1) x⟩)
    (fun y _ hy => by
      obtain ⟨z, hz, hzy⟩ := hy
      obtain ⟨x, rfl⟩ := (hmem _ _).1 hz
      rw [hcomm _ _ (sub_add_cancel i 1)] at hzy
      exact ⟨x, hinj i hzy⟩)
    (fun z hz => by
      obtain ⟨hz, hker⟩ := hz
      obtain ⟨y, rfl⟩ := (hmem i _).1 hz
      refine ⟨y, ?_, by simp⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hcomm i (i + 1) rfl] at hker
      exact LinearMap.mem_ker.2 (hinj _ (hker.trans (map_zero _).symm)))
  exact ⟨e⟩

end DrawnDiagram

end GlFoam
