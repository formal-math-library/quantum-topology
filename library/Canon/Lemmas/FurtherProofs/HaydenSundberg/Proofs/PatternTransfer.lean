/-
Patterns of links in the group of a hyperbolic structure of the exterior.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.Ideal.GroupMap
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.LinkPattern

/-!
# The pattern of a link in the group of a hyperbolic structure

A pattern whose meridians and longitudes are closed curves is carried along maps that are bijective
on fundamental groups, and to the group of a hyperbolic structure of the interior.

## Main results

* `FurtherProofs.HaydenSundberg.exists_represents`: closed curves represent elements.
* `FurtherProofs.HaydenSundberg.Pattern.exists_structure`: the pattern of a structure.
-/

noncomputable section

open Set FundamentalGroup Hyperbolic Function
open scoped Manifold ContDiff unitInterval

namespace FurtherProofs.HaydenSundberg

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- Every closed curve represents an element of the group of a structure of the interior. -/
theorem exists_represents (S : CompleteStructure ((𝓡∂ 3).interior M)) (c : C(Circle, M)) :
    ∃ γ, S.Represents Subtype.val c γ := by
  obtain ⟨e, he, -⟩ := Manifold.exists_homotopyEquiv_interior (J := 𝓡∂ 3) (F := M)
  obtain ⟨H⟩ := e.right_inv
  have hq := S.proj_isQuotientCoveringMap
  let b : C(I, (𝓡∂ 3).interior M) :=
    ⟨fun s => e.invFun (c (Circle.exp (2 * Real.pi * s))), by fun_prop⟩
  obtain ⟨p, hp⟩ := hq.surjective (b 0)
  have hl := congrFun (hq.isCoveringMap.liftPath_lifts b p hp.symm)
  set a := hq.isCoveringMap.liftPath b p hp.symm
  obtain ⟨γ, hγ⟩ := hq.apply_eq_iff_mem_orbit.1 (show S.proj (a 1) = S.proj (a 0) from
    (hl 1).trans (Eq.trans (by simp [b]) (hl 0).symm))
  refine ⟨γ, a, ⟨fun p => H (σ p.2, c p.1), by fun_prop⟩, hγ.symm, fun w => ?_, fun s => ?_⟩
  · simp
  · change H (σ 1, _) = _
    rw [unitInterval.symm_one, H.apply_zero]
    exact (he _).trans (congrArg _ (hl s).symm)

namespace Pattern

/-- **The pattern of a hyperbolic structure.**  The exterior of a link and another space map to a
space, and both maps are bijective on fundamental groups.  A pattern of the group of the other space
is a pattern of the group of a structure of the interior of the exterior. -/
theorem exists_structure [ConnectedSpace M] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] {j : C(M, Y)} {f : C(X, Y)} {x : M} {y : X}
    (hj : Bijective (FundamentalGroup.map j x)) (hf : Bijective (FundamentalGroup.map f y))
    (P : Pattern (FundamentalGroup X y)) {m l : Fin 5 → C(Circle, X)}
    (hm : ∀ i, RepresentsLoop (P.m i)⁻¹ (m i)) (hl : ∀ i, RepresentsLoop (P.l i)⁻¹ (l i))
    (S : CompleteStructure ((𝓡∂ 3).interior M)) {m' l' : Fin 5 → C(Circle, M)}
    (hm' : ∀ i u, j (m' i u) = f (m i u)) (hl' : ∀ i u, j (l' i u) = f (l i u)) :
    ∃ P : Pattern S.Γ, (∀ i, S.Represents Subtype.val (m' i) (P.m i)) ∧
      ∀ i, S.Represents Subtype.val (l' i) (P.l i) := by
  obtain ⟨θ, hθ⟩ := S.exists_fundamentalGroup_mulEquiv x
  let p : Path (j x) (f y) := PathConnectedSpace.somePath _ _
  let E : S.Γ ≃* FundamentalGroup X y := (θ.trans (MulEquiv.ofBijective _ hj)).trans
    ((fundamentalGroupMulEquivOfPath p).trans (MulEquiv.ofBijective _ hf).symm)
  have key : ∀ {c : C(Circle, X)} {c' : C(Circle, M)}, (∀ u, j (c' u) = f (c u)) →
      ∀ {g γ}, RepresentsLoop g⁻¹ c → S.Represents Subtype.val c' γ → IsConj (E.symm g) γ := by
    intro c c' hc g γ hg hγ
    have h1 := (representsLoop_mulEquivOfPath_iff p).2 ((hθ c' γ hγ).map j)
    rw [show j.comp c' = f.comp c from ContinuousMap.ext hc] at h1
    obtain ⟨d, hd⟩ := isConj_iff.1 ((hg.map f).isConj h1)
    obtain ⟨d, rfl⟩ := hf.2 d
    rw [← map_inv, ← map_mul, ← map_mul, ← map_inv θ] at hd
    have h2 : E γ⁻¹ = d * g⁻¹ * d⁻¹ :=
      (MulEquiv.symm_apply_eq (MulEquiv.ofBijective (FundamentalGroup.map f y) hf)).2 hd.symm
    refine isConj_iff.2 ⟨E.symm d, ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul, MulEquiv.symm_apply_eq, ← inv_inj, ← map_inv E, h2]
    group
  choose μ hμ using fun i => exists_represents S (m' i)
  choose ν hν using fun i => exists_represents S (l' i)
  exact ⟨(P.transport E.symm).ofIsConj (m := μ) (l := ν) (fun i => key (hm' i) (hm i) (hμ i))
    fun i => key (hl' i) (hl i) (hν i), hμ, hν⟩

end Pattern

end FurtherProofs.HaydenSundberg

end
