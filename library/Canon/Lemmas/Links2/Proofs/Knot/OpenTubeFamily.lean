import Canon.Bridge.Proofs.Surgery.Tube

/-!
# Open tube families and tubular neighbourhoods

`Canon.Link.IsOpenTubeFamily` says that a family of maps of `ℝ × ℂ`, of period one in the first
variable, consists of tubes around the components of a link of `ℝ³`. The official structure
`Knot.Tube` bundles the same maps in period `2π`. The change of parameter is a bijection between the
two for every link of `ℝ³`.

## Main definitions

* `Published2.Links.OpenTubeFamily.tubeEquiv`: the tubular neighbourhoods of a link of `ℝ³` are its
  open tube families.
-/

noncomputable section

open Real
open scoped Manifold

namespace Published2.Links.OpenTubeFamily

variable {n : ℕ} (M : Canon.Link) (e : Fin n ≃ Fin M.numComponents)

/-- The maps of a tubular neighbourhood of a link, read in period one, form an open tube family. -/
theorem isOpenTubeFamily_tube (T : Knot.Tube (Knot.Link.ofPeriodOne M e)) :
    M.IsOpenTubeFamily fun i p => T (e.symm i) (2 * π * p.1, p.2) where
  smooth i := T.isOpenTubeFamily_toPeriodOne.smooth (e.symm i)
  periodic i := T.isOpenTubeFamily_toPeriodOne.periodic (e.symm i)
  deriv_bijective i := T.isOpenTubeFamily_toPeriodOne.deriv_bijective (e.symm i)
  eq_imp i j p q h := by
    obtain ⟨hij, h'⟩ := T.isOpenTubeFamily_toPeriodOne.eq_imp (e.symm i) (e.symm j) p q h
    exact ⟨e.symm.injective hij, h'⟩
  core i t := by
    refine (T.core (e.symm i) (2 * π * t)).trans ?_
    rw [Knot.Link.ofPeriodOne_apply, e.apply_symm_apply, inv_mul_cancel_left₀ (by positivity)]

/-- The tubular neighbourhoods of a link of `ℝ³`, read in period `2π` with its components numbered
by `e`, are its open tube families: the map `T i` in period `2π` is the map `T i (2πt, w)` in period
one. -/
def tubeEquiv : Knot.Tube (Knot.Link.ofPeriodOne M e) ≃
    {τ : Fin M.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3) // M.IsOpenTubeFamily τ} where
  toFun T := ⟨_, isOpenTubeFamily_tube M e T⟩
  invFun τ := Knot.Tube.ofPeriodOne τ.2 e
  left_inv T := by
    have h : (Knot.Tube.ofPeriodOne (isOpenTubeFamily_tube M e T) e).toFun = T.toFun := by
      funext i p
      change T (e.symm (e i)) (2 * π * ((2 * π)⁻¹ * p.1), p.2) = T i p
      rw [e.symm_apply_apply, mul_inv_cancel_left₀ (by positivity)]
    cases T
    exact (Knot.Tube.mk.injEq ..).mpr h
  right_inv τ := by
    refine Subtype.ext (funext fun i => funext fun p => ?_)
    change τ.1 (e (e.symm i)) ((2 * π)⁻¹ * (2 * π * p.1), p.2) = τ.1 i p
    rw [e.apply_symm_apply, inv_mul_cancel_left₀ (by positivity)]

/-- The open tube family of a tubular neighbourhood. -/
@[simp] theorem tubeEquiv_apply (T : Knot.Tube (Knot.Link.ofPeriodOne M e)) (i : Fin n) (t : ℝ)
    (w : ℂ) : (tubeEquiv M e T).1 (e i) (t, w) = T i (2 * π * t, w) := by
  change T (e.symm (e i)) (2 * π * t, w) = _
  rw [e.symm_apply_apply]

/-- The tubular neighbourhood of an open tube family. -/
@[simp] theorem tubeEquiv_symm_apply {τ : Fin M.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : M.IsOpenTubeFamily τ) (i : Fin n) (t : ℝ) (w : ℂ) :
    (tubeEquiv M e).symm ⟨τ, h⟩ i (t, w) = τ (e i) ((2 * π)⁻¹ * t, w) := rfl

/-- A tubular neighbourhood of a link given in period `2π` is an open tube family of the link in
period one, and there are no others. -/
theorem isOpenTubeFamily_toPeriodOne_iff {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    {τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} :
    L.toPeriodOne.IsOpenTubeFamily τ ↔ ∃ T : Knot.Tube L, τ = T.toPeriodOne := by
  refine ⟨fun h => ⟨(Knot.Tube.ofPeriodOne h (Equiv.refl (Fin n))).copy L fun i t => ?_,
    funext fun i => (Knot.Tube.toPeriodOne_ofPeriodOne h (Equiv.refl (Fin n)) i).symm⟩,
    fun ⟨T, hT⟩ => hT ▸ T.isOpenTubeFamily_toPeriodOne⟩
  exact (congrArg (fun K : Knot.Link _ _ n => K i t) L.ofPeriodOne_toPeriodOne).symm

end Published2.Links.OpenTubeFamily
