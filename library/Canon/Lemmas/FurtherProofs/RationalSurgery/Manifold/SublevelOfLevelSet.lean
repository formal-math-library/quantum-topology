/-
Sublevel sets on submersive level sets are manifolds with boundary.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.DomainChart
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Sublevel sets on submersive level sets

Let `Φ : V → F` be a smooth map with surjective differential on its zeros and `H : V → ℝ` a
smooth function such that `(Φ, H)` has surjective differential at their common zeros.  Then the
set `K` of the zeros of `Φ` with `0 ≤ H` is an oriented manifold with boundary, whose boundary is
the submersive level set `S` of `(Φ, H)`; if `K` is compact, every fundamental cycle of `S`, for
a suitable orientation, is the boundary of one of `K`.

## Main results

* `Manifold.exists_domainChart_sublevel`: the charts.
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold
open FurtherProofs.RationalSurgery

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m : ℕ} {K S : Set V} {Φ : V → F} {H : V → ℝ}

omit [FiniteDimensional ℝ F] in
/-- Ambient coordinates whose second component is `Φ` and in which `K` is the half of the zeros
of `Φ` with nonnegative first coordinate restrict to a chart of `K`. -/
theorem exists_domainChart_of_coordinates {f : V → EuclideanSpace ℝ (Fin (m + 1)) × F}
    (hf : ContDiff ℝ ∞ f) {x : V} {A : V ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) × F}
    (hA : HasFDerivAt f (A : V →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) × F) x) {O : Set V}
    (hO : IsOpen O) (hxO : x ∈ O)
    (hK : ∀ y ∈ O, y ∈ K ↔ (f y).2 = 0 ∧ 0 ≤ (f y).1 0) :
    ∃ c : DomainChart (𝓡∂ (m + 1)) K, x ∈ c.source ∧ c.coord x = (f x).1 := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨Γ, hxΓ, hΓO, hΓf, hΓ, hΓs⟩ :=
    exists_openPartialHomeomorph_contDiffOn hO hxO hf.contDiffOn hA
  refine ⟨⟨Γ.source, {z | (z, (0 : F)) ∈ Γ.target}, fun y => (f y).1, fun z => Γ.symm (z, 0),
    Γ.open_source, Γ.open_target.preimage (continuous_id.prodMk continuous_const),
    (contDiff_fst.comp hf).contDiffOn,
    hΓs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz => hz, ?_, ?_, ?_, ?_⟩,
    hxΓ, rfl⟩
  · rintro y ⟨hyK, hy⟩
    have h := (hK y (hΓO hy)).1 hyK
    refine ⟨?_, ?_⟩
    · show ((f y).1, (0 : F)) ∈ Γ.target
      rw [← h.1, Prod.mk.eta, ← hΓf]
      exact Γ.map_source hy
    · rw [range_modelWithCornersEuclideanHalfSpace]
      exact h.2
  · rintro z ⟨hz, hzr⟩
    rw [range_modelWithCornersEuclideanHalfSpace] at hzr
    have h : f (Γ.symm (z, 0)) = (z, 0) := by rw [← hΓf, Γ.right_inv hz]
    exact ⟨(hK _ (hΓO (Γ.map_target hz))).2 (by rw [h]; exact ⟨rfl, hzr⟩), Γ.map_target hz⟩
  · rintro y ⟨hyK, hy⟩
    show Γ.symm ((f y).1, 0) = y
    rw [← ((hK y (hΓO hy)).1 hyK).1, Prod.mk.eta, ← hΓf, Γ.left_inv hy]
  · rintro z ⟨hz, -⟩
    show (f (Γ.symm (z, 0))).1 = z
    rw [← hΓf, Γ.right_inv hz]

variable (hΦ : ContDiff ℝ ∞ Φ) (hs : ∀ x, Φ x = 0 → Surjective (fderiv ℝ Φ x)) (hH : ContDiff ℝ ∞ H)
  (hK : ∀ x, x ∈ K ↔ Φ x = 0 ∧ 0 ≤ H x)
  (hs₀ : ∀ x, Φ x = 0 → H x = 0 → Surjective (fderiv ℝ (fun y => (Φ y, H y)) x))
  (hV : finrank ℝ V = m + 1 + finrank ℝ F)

include hΦ hs hH hK hs₀ hV

/-- **The charts of the sublevel set**: a point has positive first coordinate exactly if `H` is
positive there. -/
theorem exists_domainChart_sublevel (x : K) :
    ∃ c : DomainChart (𝓡∂ (m + 1)) K, (x : V) ∈ c.source ∧
      (0 < c.coord x 0 ↔ 0 < H x) := by
  obtain ⟨hx, hHx⟩ := (hK _).1 x.2
  have hΦd : HasFDerivAt Φ (fderiv ℝ Φ x) (x : V) :=
    ((hΦ.differentiable (by simp)) _).hasFDerivAt
  rcases hHx.lt_or_eq with h | h
  · obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective hV (hs _ hx)
    let b : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1 - π x
    let f : V → EuclideanSpace ℝ (Fin (m + 1)) × F := fun y => (π y + b, Φ y)
    have hb : (π x + b) 0 = 1 := by simp [b]
    have hf : ContDiff ℝ ∞ f := (π.contDiff.add contDiff_const).prodMk hΦ
    have hO : IsOpen ({y | 0 < H y} ∩ {y | 0 < (π y + b) 0}) :=
      (isOpen_lt continuous_const hH.continuous).inter (isOpen_lt continuous_const
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin (m + 1))).continuous.comp
          (π.continuous.add continuous_const)))
    obtain ⟨c, hc, hcx⟩ := exists_domainChart_of_coordinates (K := K) hf
      (hT ▸ (π.hasFDerivAt.add_const b).prodMk hΦd) hO
      ⟨h, show 0 < (π x + b) 0 by rw [hb]; exact one_pos⟩
      fun y hy => (hK y).trans
        ⟨fun hy' => ⟨hy'.1, le_of_lt hy.2⟩, fun hy' => ⟨hy'.1, le_of_lt hy.1⟩⟩
    exact ⟨c, hc, by rw [hcx, show (f x).1 0 = 1 from hb]; exact iff_of_true one_pos h⟩
  · have hG : fderiv ℝ (fun y => (Φ y, H y)) (x : V) = (fderiv ℝ Φ x).prod (fderiv ℝ H x) :=
      (hΦd.prodMk ((hH.differentiable (by simp)) _).hasFDerivAt).fderiv
    obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective
      (E := V) (F := F × ℝ) (n := m) (by rw [hV, finrank_prod, finrank_self]; ring)
      (hs₀ _ hx h.symm)
    rw [hG] at hT
    let C : (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (EuclideanSpace.equiv (Fin m) ℝ)).trans
        ((Fin.consEquivL ℝ fun _ : Fin (m + 1) => ℝ).trans
          (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm)
    have hC : ∀ p, C p 0 = p.1 := fun p => rfl
    let R : (EuclideanSpace ℝ (Fin m) × F × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) × F :=
      ((((ContinuousLinearEquiv.refl ℝ _).prodCongr (ContinuousLinearEquiv.prodComm ℝ F ℝ)).trans
        (ContinuousLinearEquiv.prodAssoc ℝ _ ℝ F).symm).trans
          ((ContinuousLinearEquiv.prodComm ℝ _ ℝ).prodCongr
            (ContinuousLinearEquiv.refl ℝ F))).trans
          (C.prodCongr (ContinuousLinearEquiv.refl ℝ F))
    let f : V → EuclideanSpace ℝ (Fin (m + 1)) × F := fun y => R (π y, Φ y, H y)
    have hA : HasFDerivAt f ((T.trans R : V ≃L[ℝ] _) : V →L[ℝ] _) (x : V) := by
      have h1 := R.hasFDerivAt.comp (x : V) (π.hasFDerivAt.prodMk
        (hΦd.prodMk ((hH.differentiable (by simp)) (x : V)).hasFDerivAt))
      rw [← hT] at h1
      exact h1
    obtain ⟨c, hc, hcx⟩ := exists_domainChart_of_coordinates (K := K)
      (R.contDiff.comp (π.contDiff.prodMk (hΦ.prodMk hH))) hA isOpen_univ (mem_univ _)
      fun y _ => hK y
    refine ⟨c, hc, ?_⟩
    rw [hcx]
    exact Iff.rfl

end FurtherProofs.RationalSurgery.Manifold

end
