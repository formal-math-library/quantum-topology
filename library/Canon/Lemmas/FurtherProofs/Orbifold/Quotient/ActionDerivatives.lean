/-
Actions on bundles which commute with the covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Bundle

/-!
# Actions on bundles and covariant derivatives

## Main result

* `FurtherProofs.Orbifold.IsFiniteQuotient.readMap_form_of_forall`: an action on a bundle keeps
  the connection if it commutes with the covariant derivatives of sections.
-/

open scoped Manifold ContDiff
open Set Manifold
open FurtherProofs.InstantonKnot (frameDeriv_fun_apply frameDeriv_fun_apply_const)

noncomputable section

namespace FurtherProofs.Orbifold.IsFiniteQuotient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type} [Group G]
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [MulAction G N]
  {X : Type*} [TopologicalSpace X] {p : N → X} {h : IsFiniteQuotient I G p} {n : ℕ}
  {T : InstantonKnot.MetricFrame I N n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {hT : ∀ g, T.IsIsometry T (h.move g)} {F : InstantonKnot.MetricBundle T V}
  {g : G} {k l : T.Index} {x : N} {U : N → V ≃ₗᵢ[ℝ] V}

/-- **The potentials correspond** if the derivatives of sections do. -/
theorem readMap_form_of_forall (hU : F.IsCovered F (h.move g) U) {i : Fin n}
    (hd : ∀ φ : N → V, F.IsSmoothAt φ (g • x) → F.deriv i (fun y => (U y).symm (φ (g • y))) x =
      (U x).symm (∑ j, spin hT g (g • x) i j • F.deriv j φ (g • x)))
    (hk : g • x ∈ T.source k) (hl : x ∈ T.source l) (v : V) :
    F.readMap F (h.move g) U k l x (F.form l i x v) =
      frameDeriv T.frame i (fun y => F.readMap F (h.move g) U k l y v) x +
        ∑ j, spin hT g (g • x) i j • F.form k j (g • x) (F.readMap F (h.move g) U k l x v) := by
  set R := F.readMap F (h.move g) U k l with hR
  have hRd : MDifferentiableAt I 𝓘(ℝ, V →L[ℝ] V) R x :=
    (hU k l x (mem_univ x) hk hl).mdifferentiableAt (by simp)
  set q := R x v with hq
  have hRa (y : N) (w : V) : R y w = F.turn k (g • y) (U y ((F.turn l y).symm w)) := rfl
  let φ : N → V := fun y => (F.turn k y).symm q
  have hφ : F.IsSmoothAt φ (g • x) := (InstantonKnot.MetricBundle.isSmoothAt_iff hk).2
    ((contMDiffAt_const (c := q)).congr_of_eventuallyEq
      (.of_forall fun y => (F.turn k y).apply_symm_apply q))
  have hφk : F.read k φ = fun _ => q := funext fun y => (F.turn k y).apply_symm_apply q
  let s : N → V := fun y => (U y).symm (φ (g • y))
  have hs (y : N) : R y (F.read l s y) = q := by
    rw [hRa]
    simp [InstantonKnot.MetricBundle.read, s, φ]
  have hs1 : F.read l s x = v :=
    ((F.turn l x).symm.trans ((U x).trans (F.turn k (g • x)))).injective (hs x)
  have hs2 : MDifferentiableAt I 𝓘(ℝ, V) (F.read l s) x := by
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (R x) :=
      contDiffAt_map_inverse _
    have h2 (y : N) : F.read l s y = (R y).inverse q := by
      rw [← hs y]
      exact (congrArg (fun L : V →L[ℝ] V => L (R y (F.read l s y)))
        (ContinuousLinearMap.inverse_equiv _)).trans
          (((F.turn l y).symm.trans ((U y).trans (F.turn k (g • y)))).symm_apply_apply _) |>.symm
    exact (((h1.comp_contMDiffAt (hU k l x (mem_univ x) hk hl)).mdifferentiableAt
      (by simp)).clm_apply (mdifferentiableAt_const (c := q))).congr_of_eventuallyEq
        (.of_forall h2)
  have h1 := frameDeriv_fun_apply T.frame i hRd hs2
  simp only [hs] at h1
  rw [frameDeriv_fun_const, hs1] at h1
  have h2 : R x (F.turn l x (F.deriv i s x)) =
      ∑ j, spin hT g (g • x) i j • F.form k j (g • x) q := by
    have h3 (j : Fin n) : F.turn k (g • x) (F.deriv j φ (g • x)) = F.form k j (g • x) q := by
      rw [InstantonKnot.MetricBundle.turn_deriv hk hφ.isDiffAt, hφk, frameDeriv_fun_const, zero_add]
    rw [hRa, LinearIsometryEquiv.symm_apply_apply, hd φ hφ, LinearIsometryEquiv.apply_symm_apply,
      map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, h3]
  rw [InstantonKnot.MetricBundle.turn_deriv hl
    ((InstantonKnot.MetricBundle.isDiffAt_iff hl).2 hs2), hs1, map_add] at h2
  rw [frameDeriv_fun_apply_const T.frame i hRd, ← h2, ← add_assoc, ← h1, zero_add]

end FurtherProofs.Orbifold.IsFiniteQuotient
