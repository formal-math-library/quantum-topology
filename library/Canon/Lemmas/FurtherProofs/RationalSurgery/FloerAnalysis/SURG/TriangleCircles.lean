/-
The circles of the surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleFrame

/-!
# The circles of the surgery triangle

In a frame the cores with the meridian, the thin graphs with the squeezed diagonal and the thin
graphs with the longitude are families of disjoint smoothly embedded circles.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Manifold3

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (IsBand)

variable {S : Type*}

/-- The points of a graph circle. -/
theorem range_graphCircle {G : ℝ × ℝ → S} {h : ℝ → ℝ}
    (hper : Periodic (fun s => G (s, h s)) (2 * Real.pi)) :
    range (graphCircle G h) = range fun s => G (s, h s) := by
  refine Subset.antisymm (range_subset_iff.2 fun u => ⟨_, rfl⟩) (range_subset_iff.2 fun s => ?_)
  exact ⟨Circle.exp s, circleDescent_exp hper s⟩

variable [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A graph in a band repeats with the period. -/
theorem _root_.FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.IsBand.periodic_graph
    {G : ℝ × ℝ → S} (hG : IsBand G) {h : ℝ → ℝ}
    (hper : Periodic h (2 * Real.pi)) : Periodic (fun s => G (s, h s)) (2 * Real.pi) :=
  fun s => by simp only [hper s, hG.periodic]

/-- A thin periodic graph in a band is an embedded circle. -/
theorem _root_.FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy.IsBand.isSmoothEmbedding_graph
    [RiemannSurface S] {G : ℝ × ℝ → S} (hG : IsBand G)
    {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hper : Periodic h (2 * Real.pi)) (hsmall : ∀ s, |h s| < 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle G h) :=
  isSmoothEmbedding_graphCircle hh (fun s => hG.isLocalDiffeomorphAt _ (hsmall s))
    (hG.periodic_graph hper) fun s u e => (hG.injective _ _ (hsmall s) (hsmall u) e).2

namespace TriangleFrame

variable {t : ℕ} (F : TriangleFrame S t)

/-- A periodic graph over the longitude in the cross is a circle. -/
theorem periodic_longitudeChart {h : ℝ → ℝ} (hh : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m) :
    Periodic (fun s => F.longitudeChart (s, h (s / (2 * Real.pi)))) (2 * Real.pi) := fun s => by
  obtain ⟨m, hm⟩ := hh (s / (2 * Real.pi))
  simp only [longitudeChart]
  rw [add_div, div_self Real.two_pi_pos.ne', hm]
  simpa using F.torus_periodic (s / (2 * Real.pi), h (s / (2 * Real.pi))) 1 m

/-- The coordinates along the longitude are local diffeomorphisms on the cross. -/
theorem isLocalDiffeomorphAt_longitudeChart {p : ℝ × ℝ}
    (hp : (p.1 / (2 * Real.pi), p.2) ∈ cross F.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ F.longitudeChart p := by
  set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.unitsEquivAut ℝ
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ) with hL
  have hL' : ∀ q : ℝ × ℝ, L q = (q.1 / (2 * Real.pi), q.2) := fun q => by
    simp [hL, div_eq_mul_inv]
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L p :=
    L.toDiffeomorph.isLocalDiffeomorph p
  have h2 := IsLocalDiffeomorphAt.comp (hf := h1) (g := F.torus)
    (hg := F.torus_isLocalDiffeomorphAt (L p) (by rwa [hL']))
  rwa [show F.torus ∘ L = F.longitudeChart from funext fun q => by
    simp [longitudeChart, hL']] at h2

/-- A graph over the longitude in the cross is an embedded circle. -/
theorem isSmoothEmbedding_longitudeChart [RiemannSurface S] {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hint : ∀ u : ℝ, ∃ m : ℤ, h (u + 1) = h u + m) (hmem : ∀ u, (u, h u) ∈ cross F.radius) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞
      (graphCircle F.longitudeChart fun s => h (s / (2 * Real.pi))) :=
  isSmoothEmbedding_graphCircle (hh.comp (contDiff_id.div_const _))
    (fun s => F.isLocalDiffeomorphAt_longitudeChart (hmem _)) (F.periodic_longitudeChart hint)
    fun s u e => by
      obtain ⟨m, hm⟩ := (F.torus_injective _ (hmem _) _ (hmem _) e).1
      refine ⟨m, ?_⟩
      dsimp only at hm
      rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at hm
      exact hm

/-- The axis of the meridian is in the cross. -/
theorem meridian_mem_cross (v : ℝ) : ((0 : ℝ), v) ∈ cross F.radius :=
  mem_cross.2 (Or.inl ⟨0, by simpa using F.radius_pos⟩)

/-- The axis of the longitude is in the cross. -/
theorem longitude_mem_cross (u : ℝ) : (u, (0 : ℝ)) ∈ cross F.radius :=
  mem_cross.2 (Or.inr ⟨0, by simpa using F.radius_pos⟩)

/-- The meridian is an embedded circle. -/
theorem isSmoothEmbedding_meridianChart [RiemannSurface S] :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle F.meridianChart 0) := by
  refine isSmoothEmbedding_graphCircle (G := F.meridianChart) (h := 0) contDiff_const
    (fun s => ?_) (fun s => ?_) fun s u e => ?_
  · set L : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).trans
      ((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.unitsEquivAut ℝ
        (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne')))) with hL
    have hL' : ∀ q : ℝ × ℝ, L q = (q.2, q.1 / (2 * Real.pi)) := fun q => by
      simp [hL, div_eq_mul_inv]
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ L (s, (0 : ℝ → ℝ) s) :=
      L.toDiffeomorph.isLocalDiffeomorph _
    have h2 := IsLocalDiffeomorphAt.comp (hf := h1) (g := F.torus)
      (hg := F.torus_isLocalDiffeomorphAt (L (s, (0 : ℝ → ℝ) s))
        (by rw [hL']; exact F.meridian_mem_cross _))
    rwa [show F.torus ∘ L = F.meridianChart from funext fun q => by
      simp [meridianChart, hL']] at h2
  · simp only [meridianChart, Pi.zero_apply, add_div, div_self Real.two_pi_pos.ne']
    simpa using F.torus_periodic ((0 : ℝ), s / (2 * Real.pi)) 0 1
  · obtain ⟨m, hm⟩ := (F.torus_injective _ (F.meridian_mem_cross _) _ (F.meridian_mem_cross _) e).2
    refine ⟨m, ?_⟩
    dsimp only at hm
    rw [← sub_div, div_eq_iff Real.two_pi_pos.ne'] at hm
    exact hm

section Systems

variable [RiemannSurface S]

/-- The cores and the meridian are embedded circles. -/
theorem isSmoothEmbedding_meridianSystem (k : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (F.meridianSystem k) := by
  induction k using Fin.lastCases with
  | last =>
    simp only [meridianSystem, Fin.snoc_last]
    exact F.isSmoothEmbedding_meridianChart
  | cast i =>
    simp only [meridianSystem, Fin.snoc_castSucc]
    exact (F.isBand i).isSmoothEmbedding_graph contDiff_const (fun _ => rfl) fun _ => by simp

omit [RiemannSurface S] in
/-- Circles in different tunnels, or in a tunnel and in the cross, are disjoint. -/
theorem disjoint_snoc {c : Fin t → Circle → S} {γ : Circle → S}
    (hc : ∀ i u, ∃ p : ℝ × ℝ, |p.2| < 1 ∧ c i u = F.band i p)
    (hγ : ∀ u, ∃ x ∈ cross F.radius, γ u = F.torus x) :
    Pairwise fun k k' => Disjoint (range (Fin.snoc (α := fun _ => Circle → S) c γ k))
      (range (Fin.snoc (α := fun _ => Circle → S) c γ k')) := by
  have hct : ∀ i, Disjoint (range (c i)) (range γ) := fun i => by
    rw [Set.disjoint_left]
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨p, hp, e⟩ := hc i u
    obtain ⟨x, hx, e'⟩ := hγ v
    exact F.band_ne_torus i p hp x hx ((e.symm.trans hv.symm).trans e')
  intro k k' hne
  induction k using Fin.lastCases with
  | last =>
    induction k' using Fin.lastCases with
    | last => exact absurd rfl hne
    | cast j => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using (hct j).symm
  | cast i =>
    induction k' using Fin.lastCases with
    | last => simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hct i
    | cast j =>
      simp only [Fin.snoc_castSucc]
      rw [Set.disjoint_left]
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      obtain ⟨p, hp, e⟩ := hc i u
      obtain ⟨q, hq, e'⟩ := hc j v
      exact hne (congrArg Fin.castSucc
        (F.band_disjoint i j p q hp hq ((e.symm.trans hv.symm).trans e')))

omit [RiemannSurface S] in
/-- The cores and the meridian are disjoint. -/
theorem disjoint_meridianSystem :
    Pairwise fun k k' => Disjoint (range (F.meridianSystem k)) (range (F.meridianSystem k')) :=
  F.disjoint_snoc (fun _ _ => ⟨(_, 0), by simp, rfl⟩)
    fun u => ⟨(0, Complex.arg (u : ℂ) / (2 * Real.pi)), F.meridian_mem_cross _, rfl⟩

end Systems

end TriangleFrame

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
