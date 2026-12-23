/-
Systems of disjoint open tubes of period one are the tubular neighbourhoods of links.
-/
import Canon.Bridge.Proofs.Surgery.AlongExchange
import Canon.Lemmas.Knot.TubeSqueeze

/-!
# Systems of tubes

`Canon.IsTubeSystem τ`, used in the proofs about surgery, says that `τ` is a family of disjoint
open tubes in a 3-manifold, each parametrized by `ℝ × ℂ` with period `1` in the first variable.
In a Hausdorff manifold these families are the official tubular neighbourhoods `Knot.Tube L` of
links `L`, parametrized with period `1` instead of `2π`: the link is formed by the cores.

## Main definitions

* `Published2.Links.Tube.coreLink`: the link formed by the cores of a system of tubes.
* `Published2.Links.Tube.ofSystem`: a system of tubes as an official tubular neighbourhood.
* `Published2.Links.Tube.systemEquiv`: systems of tubes are the same as links with an official
  tubular neighbourhood.

## Main results

* `Published2.Links.Tube.isTubeSystem_iff`: a family is a system of tubes if and only if it is an
  official tubular neighbourhood of some link, read in period one.
* `Published2.Links.Tube.tubeCores_periodOne`: the union of the cores is the image of the link.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Published2.Links.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {τ : Fin n → ℝ × ℂ → M}

/-- The change of parameter from period `2π` to period `1`. -/
private def toPeriodOne : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * π)⁻¹ (by positivity))).prodCongr
    (ContinuousLinearEquiv.refl ℝ ℂ)

private theorem toPeriodOne_apply (t : ℝ) (w : ℂ) : toPeriodOne (t, w) = ((2 * π)⁻¹ * t, w) := rfl

private theorem periodic_comp (h : Canon.IsTubeSystem τ) (i : Fin n) (t : ℝ) (w : ℂ) :
    τ i (toPeriodOne (t + 2 * π, w)) = τ i (toPeriodOne (t, w)) := by
  rw [toPeriodOne_apply, toPeriodOne_apply, mul_add, inv_mul_cancel₀ (by positivity)]
  exact h.periodic i _ _

private theorem isLocalDiffeomorph_comp (h : Canon.IsTubeSystem τ) (i : Fin n) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ fun p => τ i (toPeriodOne p) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact fun p => (toPeriodOne.toDiffeomorph.isLocalDiffeomorph p).comp _ _ (h.isLocalDiffeomorph i _)

private theorem injective_comp (h : Canon.IsTubeSystem τ) (i j : Fin n) (s t : ℝ) (w w' : ℂ)
    (e : τ i (toPeriodOne (s, w)) = τ j (toPeriodOne (t, w'))) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * π) := by
  obtain ⟨hij, hw, k, hk⟩ := h.eq_imp i j _ _ e
  refine ⟨hij, hw, -k, ?_⟩
  simp only [toPeriodOne_apply] at hk
  field_simp at hk
  push_cast
  linear_combination -hk

/-- The union of the cores of an official tubular neighbourhood, read in period one, is the image
of its link. -/
theorem tubeCores_periodOne {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) :
    Canon.tubeCores T.periodOne = L.carrier := by
  refine iUnion_congr fun i => ?_
  have h : (fun t => T.periodOne i (t, 0)) = L i ∘ fun t => 2 * π * t :=
    funext fun t => T.core i _
  rw [h, (mul_left_surjective₀ (by positivity : 2 * π ≠ 0)).range_comp]

private theorem sigma_ext {T T' : Σ L : Knot.Link (𝓡 3) M n, Knot.Tube L}
    (h : ∀ i p, T.2 i p = T'.2 i p) : T = T' := by
  obtain ⟨L, T⟩ := T
  obtain ⟨L', T'⟩ := T'
  obtain rfl : L = L' := Knot.Link.ext fun i t => by
    rw [← T.core i t, ← T'.core i t]
    exact h i _
  rw [show T = T' from Knot.Tube.ext h]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- The link formed by the cores of a system of tubes in the sense of the proofs, run through with
period `2π`. -/
def coreLink (h : Canon.IsTubeSystem τ) : Knot.Link (𝓡 3) M n where
  toFun i t := τ i ((2 * π)⁻¹ * t, 0)
  contMDiff' i := Knot.Tube.contMDiff_comp_curve (isLocalDiffeomorph_comp h i).contMDiff
    contDiff_id contDiff_const
  periodic' i t := periodic_comp h i t 0
  mfderiv_ne_zero' i t :=
    Knot.Tube.mfderiv_comp_ne_zero (isLocalDiffeomorph_comp h i).contMDiff
      (hasDerivAt_id t) (hasDerivAt_const t 0) (.inl one_ne_zero)
      ((isLocalDiffeomorph_comp h i _).mfderivToContinuousLinearEquiv (by simp)).injective
  injective' i j s t e := ⟨(injective_comp h i j s t 0 0 e).1, (injective_comp h i j s t 0 0 e).2.2⟩

/-- A system of tubes in the sense of the proofs, as an official tubular neighbourhood of the link
formed by its cores. -/
def ofSystem (h : Canon.IsTubeSystem τ) : Knot.Tube (coreLink h) where
  toFun i p := τ i (toPeriodOne p)
  contMDiff' i := (isLocalDiffeomorph_comp h i).contMDiff
  periodic' := periodic_comp h
  mfderiv_injective' i p :=
    ((isLocalDiffeomorph_comp h i p).mfderivToContinuousLinearEquiv (by simp)).injective
  injective' := injective_comp h
  core' _ _ := rfl

/-- The official tubular neighbourhood made from a system of tubes, read in period one again, is
that system. -/
theorem periodOne_ofSystem (h : Canon.IsTubeSystem τ) : (ofSystem h).periodOne = τ := by
  funext i ⟨t, w⟩
  exact congrArg (fun s => τ i (s, w)) (inv_mul_cancel_left₀ (by positivity) t)

/-- In a Hausdorff 3-manifold, systems of tubes in the sense of the proofs correspond to links with
an official tubular neighbourhood: the link is formed by the cores, and the parametrization of the
tubes is the same up to the length of the period. -/
def systemEquiv : {τ : Fin n → ℝ × ℂ → M // Canon.IsTubeSystem τ} ≃
    Σ L : Knot.Link (𝓡 3) M n, Knot.Tube L where
  toFun τ := ⟨coreLink τ.2, ofSystem τ.2⟩
  invFun T := ⟨T.2.periodOne, T.2.isTubeSystem_periodOne⟩
  left_inv τ := Subtype.ext (periodOne_ofSystem τ.2)
  right_inv T := sigma_ext fun i p =>
    congrArg (fun s => T.2 i (s, p.2)) (mul_inv_cancel_left₀ (by positivity) p.1)

/-- In a Hausdorff 3-manifold, a family of maps is a system of tubes in the sense of the proofs if
and only if it is an official tubular neighbourhood of some link, read in period one. -/
theorem isTubeSystem_iff :
    Canon.IsTubeSystem τ ↔ ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L), T.periodOne = τ :=
  ⟨fun h => ⟨_, ofSystem h, periodOne_ofSystem h⟩,
    fun ⟨_, T, h⟩ => h ▸ T.isTubeSystem_periodOne⟩

end Published2.Links.Tube
