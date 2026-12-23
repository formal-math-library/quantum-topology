/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Extension
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.Fields
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.LineClass
import Canon.Lemmas.FurtherProofs.PushForward.TorusPush.ThomUnit

/-!
# Sections from functions with values in the fields over a compact space

Frames over `W × X`, for a representation `W` and a compact space `X`, turn the functions on `W`
with values in the fields of compact operators over `X` into sections.

## Main definitions

* `KTheory.CompactOperatorBundle.fieldPush`: the map to the sections.

## Main results

* `KTheory.CompactOperatorBundle.k0Map_projectionPush_eq_fieldPush`: a field of projections
  over `W × X` counts as its values over `X`.
-/

noncomputable section

open Topology
open scoped ZeroAtInfty

namespace KTheory

section Uncurry

variable {K W X H : Type*} [TopologicalSpace W] [TopologicalSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {π : K → unitary (H →L[ℂ] H)}

/-- The functions with values in the fields as functions on the product. -/
def CommutingFields.uncurry : C₀(W, CommutingFields X π) →ₙₐ[ℂ] C₀(W × X, H →L[ℂ] H) :=
  AlgAction.uncurryZeroAtInfty.comp
    (ZeroAtInftyContinuousMap.mapValues W CommutingFields.incl CommutingFields.continuous_incl)

@[simp]
theorem CommutingFields.uncurry_apply (F : C₀(W, CommutingFields X π)) (q : W × X) :
    uncurry F q = eval q.2 (F q.1) := rfl

end Uncurry

namespace CompactOperatorBundle

variable {K Z H P W X : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace Z] [MulAction K Z]
  [ContinuousSMul K Z] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction K P] {τ : CompactOperatorBundle K Z H P}
  [TopologicalSpace W] [TopologicalSpace X] [T2Space Z] {J : W × X → Z} (hJ : IsOpenEmbedding J)
  {E : W × X → P} (hE : Continuous E) (hp : ∀ q, τ.proj (E q) = J q)
  {π : K → unitary (H →L[ℂ] H)}

/-- **The sections of functions with values in the fields** over `X`. -/
def fieldPush : C₀(W, CommutingFields X π) →ₙₐ[ℂ] τ.Sections :=
  alongFrames hJ hE hp CommutingFields.uncurry fun F q =>
    CommutingFields.isCompactOperator_eval (F q.1) q.2

/-- The values at the frames. -/
@[simp]
theorem fieldPush_frame (F : C₀(W, CommutingFields X π)) (q : W × X) :
    fieldPush hJ hE hp F (E q) = CommutingFields.eval q.2 (F q.1) :=
  alongFrames_frame hJ hE hp _ _ F q

/-- The values elsewhere. -/
theorem fieldPush_eq_zero (F : C₀(W, CommutingFields X π)) {r : P} (h : τ.proj r ∉ Set.range J) :
    fieldPush hJ hE hp F r = 0 :=
  alongFrames_eq_zero hJ hE hp _ _ F h

variable [IsTopologicalGroup K] [CompactSpace K] [MulAction K W] [ContinuousSMul K W]
  [LocallyCompactSpace W] [MulAction K X] (hX : ∀ (k : K) (x : X), k • x = x)
  (hJk : ∀ (k : K) q, J (k • q) = k • J q) (hEk : ∀ (k : K) q, k • E q = τ.act (E (k • q)) (π k))

include hX hJk hEk in
/-- It is equivariant. -/
theorem isEquivariant_fieldPush :
    ((AlgAction.trivialAction K (CommutingFields X π)).zeroAtInftySpace W).IsEquivariant
      τ.sectionsAction (fieldPush hJ hE hp) :=
  isEquivariant_alongFrames hJ hE hp _ _ hJk hEk fun k F q => by
    change CommutingFields.eval (k • q.2) (F (k⁻¹ • k • q.1)) =
      (π k : H →L[ℂ] H) * CommutingFields.eval q.2 (F q.1) * star (π k : H →L[ℂ] H)
    rw [inv_smul_smul, hX, CommutingFields.mul_eval, mul_assoc,
      Unitary.mul_star_self_of_mem (π k).2, mul_one]

variable (W X) in
omit [TopologicalSpace K] [Group K] [MulAction K W] [ContinuousSMul K W] in
/-- The projection off a compact space. -/
def fstCocompact [CompactSpace X] : CocompactMap (W × X) W :=
  ⟨⟨Prod.fst, continuous_fst⟩,
    (Filter.hasBasis_cocompact.tendsto_iff Filter.hasBasis_cocompact).2 fun C hC =>
      ⟨C ×ˢ Set.univ, hC.prod isCompact_univ, fun _ hq h => hq ⟨h, trivial⟩⟩⟩

/-- **A field of projections over `W × X` counts as its values over `X`.** -/
theorem k0Map_projectionPush_eq_fieldPush [CompactSpace X] [AddCommGroup W] [Module ℝ W]
    [ContinuousSMul ℝ W] [T2Space W] (hlin : ∀ (k : K) (c : ℝ) (w : W), k • c • w = c • k • w)
    {L : W × X → H →L[ℂ] H} (hL : Continuous L) (hi : ∀ q, L q * L q = L q) (hb : ∀ q, ‖L q‖ ≤ 1)
    (hc : ∀ q, IsCompactOperator (L q))
    (hLk : ∀ (k : K) q, L (k • q) = (π k : H →L[ℂ] H) * L q * star (π k : H →L[ℂ] H))
    {p : CommutingFields X π} (hpp : p * p = p) (hpL : ∀ x, CommutingFields.eval x p = L (0, x))
    (x : ((AlgAction.trivialAction K ℂ).zeroAtInftySpace W).k0) :
    AlgAction.k0Map _ (isEquivariant_projectionPush hJ hE hp (fstCocompact W X) hJk hEk
        (fun _ _ => rfl) hL hi hb hc hLk) x =
      AlgAction.k0Map _ (isEquivariant_fieldPush hJ hE hp hX hJk hEk)
        ((AlgAction.trivialAction K _).thomHom (AlgAction.map_infty_scalarPointClass x)
          (AlgAction.ofUnital (AlgAction.smulHom p hpp) (AlgAction.apply_trivialAction _)
            (repOne K))) := by
  have hL' : Continuous fun q : ℝ × W × X => L (q.1 • q.2.1, q.2.2) := hL.comp (by fun_prop)
  have h := k0Map_projectionPush_eq hJ hE hp (fstCocompact W X) hJk hEk (fun _ _ => rfl)
    (L := fun t q => L (t • q.1, q.2)) hL' (fun _ _ => hi _) (fun _ _ => hb _) (fun _ _ => hc _)
    (fun t k q => by
      rw [← hLk]
      exact congrArg L (Prod.ext (hlin k t q.1).symm rfl)) 1 0
  have he : ((AlgAction.trivialAction K ℂ).zeroAtInftySpace W).IsEquivariant
      ((AlgAction.trivialAction K (CommutingFields X π)).zeroAtInftySpace W)
      (AlgAction.mulIdempotent W p hpp) := fun _ _ => rfl
  rw [AlgAction.thomHom_ofUnital_smulHom (AlgAction.trivialAction K _) hpp _ he,
    AlgAction.k0Map_k0Map]
  refine (AlgAction.k0Map_congr _ _ (fun f => ?_) x).trans ((DFunLike.congr_fun h x).trans
    (AlgAction.k0Map_congr _ _ (fun f => ?_) x))
  · refine Sections.ext_frames hp (fun q => ?_) fun r hr => ?_
    · simp
    · rw [projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hr, projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hr]
  · refine Sections.ext_frames hp (fun q => ?_) fun r hr => ?_
    · rw [projectionPush_frame]
      refine Eq.trans ?_ (fieldPush_frame hJ hE hp _ q).symm
      change f q.1 • L ((0 : ℝ) • q.1, q.2) = CommutingFields.eval q.2 (f q.1 • p)
      rw [map_smul, hpL, zero_smul]
    · exact (projectionPush_eq_zero _ _ _ _ _ _ _ _ _ hr).trans
        (fieldPush_eq_zero hJ hE hp _ hr).symm

end CompactOperatorBundle

end KTheory

end
