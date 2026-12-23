import Canon.Geometry.Manifold.Bordism.HigherEmbedded
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Submersive projections to the last times

A family of bordisms has to project submersively to the times from the `i`-th on over the `i`-th
intervals. The proofs ask for this of the span of the tangent cone of a member, the official notion
of the span of the velocities of smooth curves in it. For smooth submanifolds the two spans agree.

## Main results

* `Published3.Links.HigherBord.tangentPlane_eq_span_tangentConeAt`: the two spans agree.
* `Published3.Links.HigherBord.surjectsOntoTimesFrom_iff`: the condition
  `Canon.Bordism.SurjectsOntoTimesFrom` on the tangent space of a member is the official
  `Bordism.IsSubmersiveAt` for the set of axes from the `i`-th on.
-/

open Set Filter Manifold Canon.Bordism
open scoped ContDiff Topology

namespace Published3.Links.HigherBord

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The velocity of a smooth curve in a set lies in its tangent cone. -/
theorem tangentPlane_le (T : Set E) (x : E) :
    (tangentPlane 𝓘(ℝ, E) T x : Submodule ℝ E) ≤ Submodule.span ℝ (tangentConeAt ℝ T x) := by
  refine Submodule.span_le.2 fun v hv => ?_
  obtain ⟨γ, hγ, rfl, hT, hv⟩ := hv
  obtain rfl : fderiv ℝ γ 0 1 = v := by rw [← hv, mfderiv_eq_fderiv]; rfl
  have hd : HasFDerivWithinAt γ (fderiv ℝ γ 0) univ 0 :=
    ((contMDiff_iff_contDiff.1 hγ).differentiable (by simp) 0).hasFDerivAt.hasFDerivWithinAt
  have h : fderiv ℝ γ 0 1 ∈ tangentConeAt ℝ (γ '' univ) (γ 0) :=
    hd.mapsTo_tangent_cone (by rw [tangentConeAt_univ]; trivial)
  exact (Submodule.subset_span (tangentConeAt_mono (image_subset_iff.2 fun t _ => hT t) h) :
    fderiv ℝ γ 0 1 ∈ (Submodule.span ℝ (tangentConeAt ℝ T (γ 0)) : Submodule ℝ E))

/-- The velocity of a smooth curve in a set lies in the space spanned by such velocities. -/
theorem fderiv_mem_tangentPlane {T : Set E} {γ : ℝ → E} (hγ : ContDiff ℝ ∞ γ) (hT : ∀ t, γ t ∈ T) :
    fderiv ℝ γ 0 1 ∈ (tangentPlane 𝓘(ℝ, E) T (γ 0) : Submodule ℝ E) :=
  Submodule.subset_span ⟨γ, contMDiff_iff_contDiff.2 hγ, rfl, hT, by rw [mfderiv_eq_fderiv]; rfl⟩

variable [FiniteDimensional ℝ E] {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

/-- **Tangent spaces.** At a point of a member of a fibrewise submanifold the velocities of smooth
curves span the same space as the tangent cone. -/
theorem tangentPlane_eq_span_tangentConeAt (hS : IsFibrewiseSubmanifold d S) {p : E × P}
    (hp : p ∈ S) : (tangentPlane 𝓘(ℝ, E) {e | (e, p.2) ∈ S} p.1 : Submodule ℝ E) =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) := by
  refine le_antisymm (tangentPlane_le _ _) ?_
  obtain ⟨Φ, L, hpΦ, -, hsnd, hs, hs', hmem⟩ := hS p hp
  rw [(span_tangentConeAt_eq_map hp hpΦ hsnd hs hs' hmem).1]
  rintro _ ⟨u, hu, rfl⟩
  set B := fibreDeriv (fun q ↦ (Φ.symm q).1) (Φ p) with hB
  have hΦp : ((Φ p).1, p.2) = Φ p := Prod.ext rfl (hsnd p hpΦ).symm
  have htgt : {y | (y, p.2) ∈ Φ.target} ∈ 𝓝 (Φ p).1 :=
    (Φ.open_target.preimage (Continuous.prodMk_left p.2)).mem_nhds
      (show ((Φ p).1, p.2) ∈ Φ.target from hΦp ▸ Φ.map_source hpΦ)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 htgt
  set δ : ℝ := r / (2 * (‖u‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  let g : ℝ → E := fun t => (Φ p).1 + (δ * Real.arctan t) • u
  have hg : ∀ t, (g t, p.2) ∈ Φ.target := fun t => by
    refine hball ?_
    have h1 : |Real.arctan t| < 2 := abs_lt.2
      ⟨by linarith [Real.neg_pi_div_two_lt_arctan t, Real.pi_le_four],
        by linarith [Real.arctan_lt_pi_div_two t, Real.pi_le_four]⟩
    have h2 : δ * 2 * (‖u‖ + 1) = r := by rw [hδ]; field_simp
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hδ0]
    calc δ * |Real.arctan t| * ‖u‖ ≤ δ * 2 * ‖u‖ := by gcongr
      _ < δ * 2 * (‖u‖ + 1) := by gcongr; linarith
      _ = r := h2
  have hsymm : ∀ t, Φ.symm (g t, p.2) = ((Φ.symm (g t, p.2)).1, p.2) := fun t =>
    Prod.ext rfl (by rw [← hsnd _ (Φ.map_target (hg t)), Φ.right_inv (hg t)])
  have hγ : ContDiff ℝ ∞ fun t => (Φ.symm (g t, p.2)).1 := contDiff_iff_contDiffAt.2 fun t =>
    ContDiffAt.comp (g := fun y => (Φ.symm (y, p.2)).1) (f := g) t (hs'.1 (g t, p.2) (hg t))
      (contDiff_const.add ((contDiff_const.mul Real.contDiff_arctan).smul
        contDiff_const)).contDiffAt
  have hγS : ∀ t, (Φ.symm (g t, p.2)).1 ∈ {e | (e, p.2) ∈ S} := fun t => by
    show ((Φ.symm (g t, p.2)).1, p.2) ∈ S
    rw [← hsymm t, hmem _ (Φ.map_target (hg t)), Φ.right_inv (hg t)]
    exact L.add_mem ((hmem p hpΦ).1 hp) (L.smul_mem _ hu)
  have h0 : g 0 = (Φ p).1 := by simp [g]
  have hgd : HasDerivAt g (δ • u) 0 := by
    have h := ((((Real.hasDerivAt_arctan 0).const_mul δ).smul_const u).const_add (Φ p).1)
    rwa [zero_pow two_ne_zero, add_zero, div_one, mul_one] at h
  have hBd : HasFDerivAt (fun y => (Φ.symm (y, p.2)).1) B (g 0) := by
    have h := hs'.hasFDerivAt (hg 0)
    rw [h0, hΦp] at h
    rw [h0, ← hsnd p hpΦ]
    exact h
  have hv : fderiv ℝ (fun t => (Φ.symm (g t, p.2)).1) 0 1 = δ • B u := by
    rw [fderiv_apply_one_eq_deriv, ← map_smul]
    exact (hBd.comp_hasDerivAt 0 hgd).deriv
  have hx : (Φ.symm (g 0, p.2)).1 = p.1 := by rw [h0, hΦp, Φ.left_inv hpΦ]
  have h := fderiv_mem_tangentPlane hγ hγS
  rw [hv, hx] at h
  exact (Submodule.smul_mem_iff _ hδ0.ne').1 h

variable {n l N : ℕ} {M : Set (Point n l)}

/-- **Submersive projections.** Let `M` be a family of bordisms in `ℝ^N × ℝⁿ` over a simplex. At a
point of `M` the tangent space of the member projects onto the times from the `i`-th on exactly if
the projection of the member to these times is submersive in the official sense. -/
theorem surjectsOntoTimesFrom_iff (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    (hM : IsFibrewiseSubmanifold d (inclPoint N ⁻¹' M))
    {q : ((Fin N → ℝ) × (Fin n → ℝ)) × Canon.TopologicalSimplex l} (hq : inclPoint N q ∈ M)
    (i : Fin n) :
    SurjectsOntoTimesFrom (verticalTangent M (inclPoint N q)) i ↔
      Bordism.IsSubmersiveAt {e | inclPoint N (e, q.2) ∈ M} (Ici i) q.1 := by
  rw [verticalTangent_inclPoint hN]
  refine forall_congr' fun v => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨w, (tangentPlane_eq_span_tangentConeAt hM hq).ge hw, h⟩
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨w, (tangentPlane_eq_span_tangentConeAt hM hq).le hw, rfl⟩, h⟩

end Published3.Links.HigherBord
