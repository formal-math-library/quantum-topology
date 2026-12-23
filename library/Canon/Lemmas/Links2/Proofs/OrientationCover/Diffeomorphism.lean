import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.OrientationCover
import Canon.Published2.OrientationCover

/-!
# The orientation covering

`Published2.OrientationCover I M` and `Canon.OrientationCover I M` both consist of the pairs of a
point of the manifold `M` and an orientation of the tangent space there. Keeping the pairs is a
diffeomorphism of the two manifolds. It commutes with the projections to `M` and with the exchange
of the two sheets, and it carries the canonical orientation of one covering to that of the other.

## Main results

* `Published2.Links.OrientationCover.existsUnique_diffeomorph`: the two coverings agree.
* `Published2.Links.OrientationCover.diffeomorph_deck`: the exchange of the sheets agrees.
* `Published2.Links.OrientationCover.preserves_diffeomorph`: the orientations agree.
-/

open Module Set Filter
open scoped Manifold Topology ContDiff

noncomputable section

namespace Published2.Links.OrientationCover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A point with an orientation of its tangent space, from one covering to the other. -/
def pairEquiv : Published2.OrientationCover I M ≃ Canon.OrientationCover I M where
  toFun ξ := ⟨ξ.proj, ξ.localOrientation⟩
  invFun q := .mk q.base q.orient
  left_inv _ := rfl
  right_inv _ := rfl

/-- Keeping the pairs is continuous. -/
theorem continuous_pairEquiv : Continuous (pairEquiv (I := I) (M := M)) := by
  refine continuous_iff_continuousAt.2 fun ξ => ?_
  have hs : ContinuousAt (fun η : Published2.OrientationCover I M =>
      (pairEquiv ξ).sheet η.proj) ξ :=
    ((pairEquiv ξ).continuousOn_sheet.continuousAt
      ((chartAt H ξ.proj).open_source.mem_nhds (mem_chart_source H ξ.proj))).comp
      Published2.OrientationCover.isLocalHomeomorph_proj.continuous.continuousAt
  refine hs.congr ?_
  filter_upwards [Manifold.TwistedIBundle.Cover.sheet_mem_nhds ξ
    ((chartAt H ξ.proj).open_source.mem_nhds (mem_chart_source H ξ.proj))] with η hη
  obtain ⟨hηx, A, hA, hAo⟩ := hη
  refine ((Canon.OrientationCover.sheet_eq_iff (p := pairEquiv η) (q := pairEquiv ξ)
    (mem_chart_source H η.proj) hηx).2 ?_).symm.trans (pairEquiv η).sheet_self
  exact (Canon.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).2 ⟨A, hA, hAo⟩

/-- Keeping the pairs is a homeomorphism. -/
def pairHomeomorph : Published2.OrientationCover I M ≃ₜ Canon.OrientationCover I M :=
  pairEquiv.toHomeomorphOfContinuousOpen continuous_pairEquiv
    (IsLocalHomeomorph.of_comp (g := Canon.OrientationCover.base) (f := pairEquiv)
      Published2.OrientationCover.isLocalHomeomorph_proj
      Canon.OrientationCover.isLocalHomeomorph_base continuous_pairEquiv).isOpenMap

variable (I M) in
/-- Keeping the pairs is a diffeomorphism, as smooth as the manifold. -/
def diffeomorph (n : ℕ∞ω) [IsManifold I n M] :
    Published2.OrientationCover I M ≃ₘ^n⟮I, I⟯ Canon.OrientationCover I M where
  toEquiv := pairEquiv
  contMDiff_toFun := fun ξ => Canon.OrientationCover.contMDiffAt_of_base
    continuous_pairEquiv.continuousAt
    (Published2.OrientationCover.isLocalDiffeomorph_proj n ξ).contMDiffAt
  contMDiff_invFun := Published2.PullbackCharts.contMDiff_of_comp
    Published2.OrientationCover.isLocalHomeomorph_proj pairHomeomorph.symm.continuous
    (Canon.OrientationCover.isLocalDiffeomorph_base (n := n)).contMDiff

/-- **The orientation coverings agree.** Exactly one diffeomorphism from
`Published2.OrientationCover` to `Canon.OrientationCover` keeps the point of the manifold and the
orientation at this point. -/
theorem existsUnique_diffeomorph (n : ℕ∞ω) [IsManifold I n M] :
    ∃! Φ : Published2.OrientationCover I M ≃ₘ^n⟮I, I⟯ Canon.OrientationCover I M,
      ∀ ξ, (Φ ξ).base = ξ.proj ∧ (Φ ξ).orient = ξ.localOrientation :=
  ⟨diffeomorph I M n, fun _ => ⟨rfl, rfl⟩, fun _ hΦ =>
    Diffeomorph.ext fun ξ => Canon.OrientationCover.ext (hΦ ξ).1 (hΦ ξ).2⟩

/-- **The exchanges of the two sheets agree.** The diffeomorphism between the orientation coverings
commutes with `Published2.OrientationCover.deck` and `Canon.OrientationCover.flip`. -/
theorem diffeomorph_deck (n : ℕ∞ω) [IsManifold I n M] (ξ : Published2.OrientationCover I M) :
    diffeomorph I M n (Published2.OrientationCover.deck n ξ) =
      Canon.OrientationCover.flip (diffeomorph I M n ξ) :=
  rfl

/-- The same for the exchange of the sheets as a diffeomorphism, `Published2.OrientationCover.deck`
and `Canon.OrientationCover.flipDiffeomorph`. -/
theorem deck_trans_diffeomorph (n : ℕ∞ω) [IsManifold I n M] :
    (Published2.OrientationCover.deck n).trans (diffeomorph I M n) =
      (diffeomorph I M n).trans (Canon.OrientationCover.flipDiffeomorph I M n) :=
  rfl

/-- **The canonical orientations agree.** The diffeomorphism between the orientation coverings
carries the canonical orientation of `Published2.OrientationCover` to
`Canon.OrientationCover.orientation`. -/
theorem preserves_diffeomorph :
    (Published2.OrientationCover.orientation (I := I) (M := M)).Preserves
      (Manifold.Orientation.ofOther Canon.OrientationCover.orientation) (diffeomorph I M 1) := by
  intro ξ
  have hproj : Canon.PreservesOrientation
      (Canon.differential I I (Published2.OrientationCover.proj (I := I) (M := M)) ξ).toLinearMap
      ((Published2.OrientationCover.orientation (I := I) (M := M)).toFun ξ)
      ξ.localOrientation := by
    let A := ((Published2.OrientationCover.isLocalDiffeomorph_proj (I := I) (M := M)
      1).mfderivToContinuousLinearEquiv one_ne_zero ξ).toLinearEquiv
    refine (Canon.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).2
      ⟨A, fun v => rfl, ?_⟩
    exact (Orientation.map (Fin (finrank ℝ E)) A).apply_symm_apply ξ.localOrientation
  refine (Manifold.Orientation.preservesAt_iff_other _ _ _ ξ).2 ?_
  refine (Canon.OrientationCover.preservesOrientation_base (diffeomorph I M 1 ξ)).of_comp_left ?_
  rw [← ContinuousLinearMap.toLinearMap_comp, ← Canon.differential_comp
    ((Canon.OrientationCover.isLocalDiffeomorph_base (n := 1)
      (diffeomorph I M 1 ξ)).contMDiffAt.mdifferentiableAt (by simp))
    ((diffeomorph I M 1).contMDiff.mdifferentiableAt (by simp))]
  exact hproj

end Published2.Links.OrientationCover
