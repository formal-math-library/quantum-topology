/-
Connections on the members of an open cover which agree on the overlaps.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Gauge.ChernSimons.GaugeLaw
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf

/-!
# Gluing connections

Connections on the trivial bundle over the members of an open cover, which agree on the overlaps,
are one connection.

## Main results

* `Gauge.exists_connection_of_cover`: the connection and its curvature.
-/

open Set TopologicalSpace
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- The curvature is local. -/
theorem Connection.curvature_of_pullback {U : Opens M} {A : Connection I M G} {B : Connection I U G}
    (h : Manifold.pullback I I (Subtype.val : U → M) A.toFun = B.toFun) (x : U) (u v : E) :
    A.curvature x.1 ![(u : TangentSpace I x.1), v] =
      B.curvature x ![(u : TangentSpace I x), v] := by
  have h1 := congrFun (Manifold.extDeriv_pullback A.smooth'
    (contMDiff_subtype_val (I := I) (n := ∞) (U := U))) x
  rw [Manifold.pullback_subtypeVal_apply, h] at h1
  have h2 (w : E) : A x.1 ![(w : TangentSpace I x.1)] = B x ![(w : TangentSpace I x)] := by
    rw [← h, Manifold.pullback_subtypeVal_apply]
    rfl
  refine (A.curvature_apply_pair _ _ _).trans ((B.curvature_apply_pair _ _ _).trans ?_).symm
  rw [h1]
  exact congrArg₂ (fun a b => _ + (a * b - b * a)) (h2 u).symm (h2 v).symm

/-- **Connections which agree on the overlaps of an open cover glue.** -/
theorem exists_connection_of_cover {κ : Type*} (W : κ → Opens M) (hW : ∀ x, ∃ i, x ∈ W i)
    (θ : ∀ i, Connection I (W i) G) (h : ∀ i k x (hi : x ∈ W i) (hk : x ∈ W k) (v : E),
      θ i ⟨x, hi⟩ ![v] = θ k ⟨x, hk⟩ ![v]) :
    ∃ Ω : Connection I M G, ∀ i,
      Manifold.pullback I I (Subtype.val : W i → M) Ω.toFun = (θ i).toFun := by
  choose c hc using hW
  let Ω (x : M) : TangentSpace I x [⋀^Fin 1]→L[ℝ] 𝔸 := θ (c x) ⟨x, hc x⟩
  have hΩ (i : κ) : Manifold.pullback I I (Subtype.val : W i → M) Ω = (θ i).toFun := by
    funext x
    rw [Manifold.pullback_subtypeVal_apply]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun j => by fin_cases j; rfl]
    exact h (c x) i x (hc x) x.2 (v 0)
  exact ⟨⟨Ω, Manifold.isSmoothForm_iff_forall_restrict.2 fun x => ⟨W (c x), hc x, by
    rw [hΩ]; exact (θ (c x)).smooth'⟩, fun x v => (θ (c x)).mem_lieAlgebra' ⟨x, hc x⟩ v⟩, hΩ⟩

end Gauge

end
