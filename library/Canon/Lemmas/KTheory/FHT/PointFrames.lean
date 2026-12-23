/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.FieldTransport
import Canon.Lemmas.KTheory.FHT.OriginSplitting
import Canon.Lemmas.KTheory.Sections.LocalSplitting

/-!
# The weights of a class over a point do not depend on the frame

Over a point fixed by a torus that is the whole group every class comes from the line of an
eigenvector of a splitting.  So the character of a class at the lifts of the torus is the same
for all splittings of one class, and a class that has given weights at one frame has them at
every frame.

## Main results

* `KTheory.CompactOperatorBundle.character_lift_eq_of_toClass_eq`: the characters agree for
  splittings of one class.
* `KTheory.CompactOperatorBundle.IsPointMap.hasPointWeights_frame`: the weights at any frame.
-/

open Function InnerProductSpace LieStrata
open scoped ZeroAtInfty Matrix.Norms.Operator
open ZeroAtInftyContinuousMap (mapValues)

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {ι G X P H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace P] [MulAction G P]
  {τ : CompactOperatorBundle G X H P} {a : (ι → ℝ) → G}

/-- **The character of a class at the lifts of the torus depends only on the class of the
splitting.** -/
theorem character_lift_eq_of_toClass_eq [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [Subsingleton X] (hsurj : Surjective a) {S T : τ.TorusSplitting a}
    (hST : S.toClass = T.toClass) {j m : ℕ} (hj : j = 2 * m)
    (x : (τ.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) (y : ι → ℝ) :
    equivariantK0.character (S.lift y) (τ.pointEquiv S.frame hj x :
        equivariantK0 (1 : τ.FrameExtension S.frame →* (ℂ →ₐ[ℂ] ℂ))) =
      equivariantK0.character (T.lift y) (τ.pointEquiv T.frame hj x :
        equivariantK0 (1 : τ.FrameExtension T.frame →* (ℂ →ₐ[ℂ] ℂ))) := by
  subst hj
  obtain ⟨w, rfl⟩ := TorusSplitting.toClass_eq_iff.1 hST
  obtain ⟨ν, v, hv, heig⟩ := S.exists_eigenvector
  obtain ⟨φ, hφ, hφc, hval⟩ := exists_lineHom hsurj (S := fun _ : X => S)
    ⟨continuous_const, fun u => (S.continuous_rep u).comp continuous_snd⟩
    (fun _ => Subsingleton.elim _ _) (v := fun _ => v) continuous_const (fun _ => hv)
    fun _ => heig
  have h₁ : ∀ M, φ M S.frame = M 0 0 • rankOne ℂ v v := fun M => by
    simpa [τ.act_one] using hval M (τ.proj S.frame) 1
  have hrank : Module.finrank ℂ (φ 1 S.frame : H →ₗ[ℂ] H).range = 1 := by
    rw [h₁, Matrix.one_apply_eq, one_smul]
    exact finrank_range_rankOne_self hv
  obtain ⟨z, hz⟩ :=
    (τ.bijective_k0Map_point one_ne_zero hφ hφc S.frame hrank (2 * m)).2 x
  obtain ⟨u, rfl⟩ := ((AlgAction.scalarMatrixAction G).k0EquivEuclideanEven m).surjective z
  rw [← hz, character_lift_pointEquiv hφ hφc hsurj S hv heig h₁ m u y,
    character_lift_pointEquiv hφ hφc hsurj (S.move w) (v := star (w : H →L[ℂ] H) v)
      (by rw [← Unitary.coe_star, Unitary.norm_map, hv]) (fun y => ?_)
      (fun M => hval M (τ.proj S.frame) w) m u y]
  rw [TorusSplitting.move_rep, Submonoid.coe_mul, Submonoid.coe_mul, mul_apply_eq_comp,
    mul_apply_eq_comp, ← Unitary.coe_star]
  show (star (w : H →L[ℂ] H)) ((S.rep y : H →L[ℂ] H)
    ((w : H →L[ℂ] H) ((star (w : H →L[ℂ] H)) v))) = _
  rw [apply_star_apply, heig, map_smul, ← Unitary.coe_star]

variable {Γ X₀ P₀ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [T2Space Γ] [TopologicalSpace X₀] [Subsingleton X₀] [MulAction Γ X₀] [ContinuousSMul Γ X₀]
  [TopologicalSpace P₀] [MulAction Γ P₀] {τ₀ : CompactOperatorBundle Γ X₀ H P₀} {inc : Γ →* G}
  {F : P₀ → P} {c : X} {a₀ : (ι → ℝ) → Γ}

/-- **A class that has given weights at one frame has them at every frame**, for a group that is
a torus. -/
theorem IsPointMap.hasPointWeights_frame (hF : IsPointMap τ₀ τ inc F c) (hsurj : Surjective a₀)
    (ha₀ : ∀ y, inc (a₀ y) = a y) {C : τ.SplittingClass a} {p₀ : P₀} {j m : ℕ} (hj : j = 2 * m)
    {x : (τ₀.sectionsAction.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0} {g : (ι → ℤ) →₀ ℤ}
    (h : HasPointWeights a C inc F p₀ (τ₀.pointEquiv p₀ hj x).1 g) (p₁ : P₀) :
    HasPointWeights a C inc F p₁ (τ₀.pointEquiv p₁ hj x).1 g := by
  intro S hS hf e y he hr
  obtain ⟨w, rfl⟩ := τ₀.exists_act_eq p₁ p₀ (Subsingleton.elim _ _)
  let T : τ₀.TorusSplitting a₀ :=
    { frame := p₁
      rep := S.rep
      continuous_rep := S.continuous_rep
      rep_add := S.rep_add
      rep_int := S.rep_int
      smul_frame := fun z => hF.injective (by
        rw [hF.map_smul, hF.map_act, ha₀, ← hf]
        exact S.smul_frame z) }
  have he' : e = T.lift y :=
    τ₀.frameExtension_ext p₁ (hF.injective_inc (he.trans (ha₀ y).symm)) hr
  rw [he']
  refine (character_lift_eq_of_toClass_eq hsurj
    (TorusSplitting.toClass_eq_iff.2 ⟨w, rfl⟩ : T.toClass = (T.move w).toClass) hj x y).trans ?_
  refine h (S.move w) ((TorusSplitting.toClass_eq_iff.2 ⟨w, rfl⟩).symm.trans hS) ?_
    ((T.move w).lift y) y (ha₀ y) rfl
  rw [TorusSplitting.move_frame, hf, hF.map_act]

end KTheory.CompactOperatorBundle
