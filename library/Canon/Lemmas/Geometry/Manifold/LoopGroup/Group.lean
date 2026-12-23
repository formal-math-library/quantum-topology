/-
The Banach Lie group of Sobolev loops in a compact Lie group.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.Slices

/-!
# The group of Sobolev loops

The Sobolev loops in a compact Lie group form a Banach Lie group, evaluation at a point is a smooth
homomorphism to the group and the constant loops are a smooth homomorphism from it.

## Main results

* the instances `Group` and `LieGroup` of `LieGroup.AmbientCoordinates.sobolevLoops`.
* `LieGroup.AmbientCoordinates.contMDiff_evalHom`: evaluation is smooth.
* `LieGroup.AmbientCoordinates.contMDiff_constLoop`: constant loops depend smoothly on their value.
-/

open Set Function SobolevCircle
open scoped Manifold ContDiff

noncomputable section

namespace LieGroup.AmbientCoordinates

open SobolevCircle.Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  (c : AmbientCoordinates I G) (T : ℝ) [hT : Fact (0 < T)] {s : ℝ} (hs : 1 / 2 < s)

omit [FiniteDimensional ℝ E] in
/-- A constant tuple with values in the group is a loop. -/
theorem const_mem_sobolevLoops (g : G) :
    (fun i => constCLM T s (c.e g i)) ∈ c.sobolevLoops T hs := fun x =>
  ⟨g, funext fun _ => (toFun_constCLM hs _ x).symm⟩

/-- The constant loop. -/
def constLoop (g : G) : c.sobolevLoops T hs :=
  ⟨_, c.const_mem_sobolevLoops T hs g⟩

omit [FiniteDimensional ℝ E] in
/-- The values of a constant loop. -/
@[simp] theorem toLoop_constLoop (g : G) (x : AddCircle T) :
    c.toLoop T hs (c.constLoop T hs g) x = g :=
  c.isClosedEmbedding_e.injective <| by
    rw [c.e_toLoop]
    exact funext fun i => toFun_constCLM hs (c.e g i) x

omit [FiniteDimensional ℝ E] in
/-- Loops with the same values are equal. -/
theorem ext_toLoop {u v : c.sobolevLoops T hs}
    (h : ∀ x, c.toLoop T hs u x = c.toLoop T hs v x) : u = v :=
  c.toLoop_injective T hs (ContinuousMap.ext h)

/-- Sobolev loops form a group under pointwise multiplication. -/
instance : Group (c.sobolevLoops T hs) where
  mul := c.mulLoop T hs
  one := c.constLoop T hs 1
  inv := c.invLoop T hs
  mul_assoc u v w := c.ext_toLoop T hs fun x => by
    show c.toLoop T hs (c.mulLoop T hs (c.mulLoop T hs u v) w) x =
      c.toLoop T hs (c.mulLoop T hs u (c.mulLoop T hs v w)) x
    simp only [toLoop_mulLoop, mul_assoc]
  one_mul u := c.ext_toLoop T hs fun x => by
    show c.toLoop T hs (c.mulLoop T hs (c.constLoop T hs 1) u) x = _
    rw [toLoop_mulLoop, toLoop_constLoop, one_mul]
  mul_one u := c.ext_toLoop T hs fun x => by
    show c.toLoop T hs (c.mulLoop T hs u (c.constLoop T hs 1)) x = _
    rw [toLoop_mulLoop, toLoop_constLoop, mul_one]
  inv_mul_cancel u := c.ext_toLoop T hs fun x => by
    show c.toLoop T hs (c.mulLoop T hs (c.invLoop T hs u) u) x =
      c.toLoop T hs (c.constLoop T hs 1) x
    rw [toLoop_mulLoop, toLoop_invLoop, toLoop_constLoop, inv_mul_cancel]

/-- Sobolev loops form a Banach Lie group. -/
instance : LieGroup 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) ∞ (c.sobolevLoops T hs) where
  contMDiff_mul := c.contMDiff_mulLoop T hs
  contMDiff_inv := c.contMDiff_invLoop T hs

/-- Evaluation at a point, as a homomorphism. -/
def evalHom (x : AddCircle T) : c.sobolevLoops T hs →* G where
  toFun u := c.toLoop T hs u x
  map_one' := c.toLoop_constLoop T hs 1 x
  map_mul' u v := c.toLoop_mulLoop T hs u v x

omit [FiniteDimensional ℝ E] in
/-- The evaluation homomorphism evaluates. -/
@[simp] theorem evalHom_apply (x : AddCircle T) (u : c.sobolevLoops T hs) :
    c.evalHom T hs x u = c.toLoop T hs u x :=
  rfl

variable [I.Boundaryless] [IsManifold I ∞ G] [T2Space G]

/-- Evaluation at a point is smooth. -/
theorem contMDiff_evalHom (x : AddCircle T) :
    ContMDiff 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) I ∞ (c.evalHom T hs x) := by
  refine Manifold.contMDiff_of_comp_embedding c.contMDiff_e c.isClosedEmbedding_e.isEmbedding
    c.injective_mfderiv_e ?_
  let L : (Fin c.n → Space s) →ₗ[ℝ] Fin c.n → ℝ :=
    { toFun := fun a => tupleFun hs a x
      map_add' := fun a b => by funext i; simp [tupleFun]
      map_smul' := fun r a => by funext i; simp [tupleFun] }
  have hL : Continuous L :=
    (continuous_eval_const x).comp (continuous_tupleFun (T := T) hs)
  exact ((ContinuousLinearMap.mk L hL).contMDiff.comp
    (Manifold.contMDiff_slice_val (c.sliceData T hs))).congr fun u => c.e_toLoop T hs u x

omit [IsManifold I ∞ G] [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E] in
/-- Constant loops depend smoothly on their values. -/
theorem contMDiff_constLoop :
    ContMDiff I 𝓘(ℝ, Fin (Module.finrank ℝ E) → Space s) ∞ (c.constLoop T hs) :=
  Manifold.contMDiff_slice_of_comp_val (c.sliceData T hs) (f := c.constLoop T hs)
    ((contMDiff_pi_space.2 fun i => (constCLM T s).contMDiff.comp
      (contMDiff_pi_space.1 c.contMDiff_e i)).congr fun _ => rfl)

end LieGroup.AmbientCoordinates
