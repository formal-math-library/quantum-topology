/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ReflectedTube
import Canon.Lemmas.KTheory.FHT.TubeCharacters

/-!
# Characters of push-forwards at fixed points

For a twisting by `ℂ` the character of a class at a fixed frame is that of its value at the point, a
class of the representation ring.

## Main results

* `KTheory.CompactOperatorBundle.characterAt_eq_character`: the two characters.
* `KTheory.CompactOperatorBundle.character_restrictPoint_tubularPushforward`: the value of a
  push-forward at a fixed point of the zero section.
* `KTheory.ConjugationTwisting.apply_zero_of_exp`: the zero section of a tube of the exponential.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section point

variable {G X P : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X ℂ P}

/-- An operator of `ℂ` is the scalar that is its value. -/
theorem evalAt_eq_algebraMap (p : P) (r : Unitization ℂ τ.sectionAlgebra) :
    evalAt τ p r = algebraMap ℂ (ℂ →L[ℂ] ℂ) (τ.valueAt p r) :=
  DFunLike.congr_fun (f := evalAt τ p) (g := (Algebra.ofId ℂ (ℂ →L[ℂ] ℂ)).comp (τ.valueAt p))
    (Unitization.algHom_ext'' fun s => ContinuousLinearMap.ext_ring (by
      simp [evalAt, valueAt, Unitization.lift_apply, Algebra.ofId_apply,
        Algebra.algebraMap_eq_smul_one, scalarValue_apply])) r

/-- The character of a class at a fixed frame is that of its value at the point. -/
theorem characterAt_eq_character {g : G} {p : P} (hp : g • p = p)
    (h : ∀ g : G, g • τ.proj p = τ.proj p) (x : equivariantK0 τ.action) :
    characterAt hp x = equivariantK0.character g (τ.restrictPoint p h x) := by
  refine DFunLike.congr_fun (f := characterAt hp)
    (g := (equivariantK0.character g).comp (τ.restrictPoint p h))
    (equivariantK0.hom_ext fun Q => ?_) x
  have h1 : operatorTrace ℂ (1 : ℂ →L[ℂ] ℂ) = 1 := (LinearMap.trace_one ℂ ℂ).trans (by simp)
  have ht : ∀ z : ℂ, operatorTrace ℂ (algebraMap ℂ (ℂ →L[ℂ] ℂ) z) = z := fun z => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
  have hm : Q.matrix.map (evalAt τ p) =
      (Q.matrix.map (τ.valueAt p)).map (algebraMap ℂ (ℂ →L[ℂ] ℂ)) :=
    Matrix.ext fun i j => evalAt_eq_algebraMap p _
  refine (characterOf_of _ _ _ _ Q).trans ?_
  rw [AddMonoidHom.comp_apply, restrictPoint, equivariantK0.map_of, equivariantK0.character_of, hm,
    ← Matrix.map_mul]
  exact (congrArg (operatorTrace ℂ)
    (AddMonoidHom.map_trace (algebraMap ℂ (ℂ →L[ℂ] ℂ)).toAddMonoidHom _).symm).trans (ht _)

end point

section tube

variable {G X Y Z V P Q : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X ℂ P} {σ : CompactOperatorBundle G Y ℂ Q} {q : V → ℝ}
  {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × V) Z} (hj : IsOpenEmbedding j.1)
  (κ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap j))
    (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
  (S : SpinorModule G V q) (x : σ.twistedK)

/-- **The value of a push-forward at a point of the zero section** has the character of that of the
class times the even minus the odd spinors. -/
theorem character_restrictPoint_tubularPushforward {p : Q}
    (hp : ∀ g : G, g • σ.proj p = σ.proj p) (h0 : ∀ g : G, g • (0 : V) = 0)
    {r : τ.PullbackFrames b} (hr : ∀ g : G, g • r.1.1 = r.1.1) (h : j.1 (σ.proj p, 0) = r.1.1)
    (g : G) :
    equivariantK0.character g ((τ.pullback b).restrictPoint r hr
        (τ.tubularPushforward b j hj κ S x).1) =
      equivariantK0.character g (σ.restrictPoint p hp x.1) *
        ∑ i, if S.even i then S.rep g i i else -S.rep g i i := by
  have hp' : g • p = p := eq_of_proj_eq σ ((σ.proj_smul g p).trans (hp g))
  have hr' : g • r = r := eq_of_proj_eq (τ.pullback b) (((τ.pullback b).proj_smul g r).trans (hr g))
  let s : (trivialProjectiveRep G ℂ).Frames V := (0, Frame.one)
  have hs : g • s = s := eq_of_proj_eq (trivialTwisting G V ℂ)
    (((trivialTwisting G V ℂ).proj_smul g s).trans (h0 g))
  rw [← characterAt_eq_character hr' hr, ← characterAt_eq_character hp' hp,
    characterAt_tubularPushforward hj κ S x hp' hs hr' (eq_of_proj_eq (τ.pullback b)
      ((congrArg j.1 (κ.proj_frame p s)).trans h)), S.characterAt_thomClass rfl hs]

end tube

end KTheory.CompactOperatorBundle

namespace KTheory.ConjugationTwisting

open scoped Matrix.Norms.L2Operator
open CompactOperatorBundle

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)} {d : ℕ}

/-- The group fixes the origin of its Lie algebra times `ℝ^d`. -/
theorem smul_zero_thomSpace [CompactSpace G] (g : G) : g • (0 : ThomSpace G d) = 0 := by
  have h := adjoint_smul_comm 0 g (0 : AdjointSpace G)
  rw [zero_smul, zero_smul] at h
  exact Prod.ext h.symm rfl

/-- A tube given by the exponential takes the origin to the identity element. -/
theorem apply_zero_of_exp
    {j : FixedPoint G × ThomSpace G d → Suspended G (Conjugation G) d}
    (hj : ∃ f : AdjointSpace G → ℝ, ∀ y, (j y).2 = y.2.2 ∧
      toMatrix G (j y).1.out = NormedSpace.exp (f y.2.1 • y.2.1.out.out)) (y : FixedPoint G) :
    j (y, 0) = (Conjugation.mk 1, 0) := by
  refine hj.elim fun f hf => Prod.ext (injective_toMatrix ((hf _).2.trans ?_)) (hf _).1
  show NormedSpace.exp (f 0 • (0 : Matrix n n ℂ)) = 1
  rw [smul_zero, NormedSpace.exp_zero]

end KTheory.ConjugationTwisting
