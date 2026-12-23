/-
Parallel sections of connections which are flat over a part of a bifold with an odd surface.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.SurfaceParity
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ParallelExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Critical

/-!
# Parallel sections over parts with an odd surface

Let an open connected part of a closed bifold of dimension three contain a closed oriented surface
which meets the singular set in an odd number of points, or misses it and meets the curve of a
marked bundle in an odd number of points.  Then a connection which is flat over the part has no
parallel sections with imaginary values there off the singular set and the curve.

## Main results

* `FurtherProofs.Orbifold.Official.not_odd_of_covForm_eq_zero`: no connection which is flat near
  the surface has a parallel section without zeros there.
* `FurtherProofs.Orbifold.Official.eq_zero_of_odd`: parallel sections vanish.
-/

open scoped Manifold Quaternion Topology
open Set InstantonWeb InstantonFloer GaugeAnalysis FarTopology.Excision
open FarTopology.Excision.ParallelFrame (imQuaternion_vecPart spinCLM)
open FurtherProofs.Orbifold.OrbifoldSpace

noncomputable section

namespace FurtherProofs.Orbifold.Official

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K w : Set M} {A : BifoldAtlas 3 (𝓡 3) M K}
  (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {c : MarkedConnection A univ w}

/-- A one-form vanishes in the charts at the points where its function does. -/
private theorem apply_eq_zero {P : BifoldBundle A} {b : FrameOneForm A} (hb : P.IsOneForm b)
    {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) (h : toForm g hA b (A.chart i x) = 0) :
    b i x = 0 := by
  have h0 := toForm_sub g hA b b
  rw [sub_self, sub_self] at h0
  have h1 := congrFun (congrFun (ofForm_toForm g hA hb) i) x
  have h2 := congrFun (congrFun (ofForm_toForm g hA (P := P) isOneForm_zero) i) x
  unfold ofForm at h1 h2
  rw [if_pos hx, h] at h1
  rw [if_pos hx, h0] at h2
  exact h1.symm.trans h2

/-- The curvature vanishes in the charts at the points where that of the quaternion bundle does. -/
private theorem curvature_eq_zero {P : BifoldBundle A} {B B' : FrameOneForm A}
    (hB : P.IsConnection B) (hB' : P.IsConnection B') {i : A.Index} {x : Coord 3}
    (hx : x ∈ A.domain i) (h : ∀ j k, (quaternionBundle g ho hA hB).curvature
      (toForm g hA (B' - B)) j k (A.chart i x) = 0) (μ ν : Fin 3) : curvature B' i x μ ν = 0 := by
  have h1 : P.IsOneForm fun i => (A.domain i).indicator (starTwo g (curvature B') i) := by
    convert isOneForm_starTwo g ho (isTwoForm_curvature g ho hA hB') using 2 with i
    exact indicator_congr fun x hx => funext fun μ => by simp [starTwo, indicator_of_mem hx]
  refine (starTwo_eq_zero_iff g (curvature_swap B') hx).1 ?_ μ ν
  refine (indicator_of_mem hx _).symm.trans (apply_eq_zero g hA h1 hx (PiLp.ext fun j => ?_))
  rw [toForm_indicator]
  exact (toForm_starTwo g hA (curvature_swap B') j (A.chart i x)).trans
    ((curvature_toForm g ho hA hB hB' _ _ _).symm.trans (h _ _))

/-- **Near an odd surface** no flat connection has a parallel section without zeros. -/
theorem not_odd_of_covForm_eq_zero (hK : IsClosed K) {U S : Set M} (hU : IsOpen U) (hSU : S ⊆ U)
    {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA c.isConnection).IsConnection a) {φ : Bifold A → ℍ[ℝ]}
    (hφ : ∀ y ∈ U, (quaternionBundle g ho hA c.isConnection).IsSmoothAt φ y ∧ (φ y).re = 0 ∧
      φ y ≠ 0 ∧ (quaternionBundle g ho hA c.isConnection).covForm a φ y = 0)
    (hflat : ∀ y ∈ U, ∀ i j, (quaternionBundle g ho hA c.isConnection).curvature a i j y = 0) :
    ¬((∃ F, IsTransverseSurface K S F ∧ Odd F.card) ∨
      Disjoint S K ∧ ∃ G, IsTransverseSurface w S G ∧ Odd G.card) := fun h => by
  set F := quaternionBundle g ho hA c.isConnection
  have hS : IsCompact S := h.elim (fun ⟨_, h, _⟩ => h.1) fun ⟨_, _, h, _⟩ => h.1
  obtain ⟨L, hL, hSL, hLU⟩ := exists_compact_between hS hU hSU
  have hS' : IsClosed (X := Bifold A) S := hS.isClosed
  obtain ⟨χ, hχ, hχ1, hχ0, -⟩ := exists_isSmoothFunction_one_nhds 𝓘(ℝ, Coord 3) hS' hSL
  set ψ : Bifold A → ℍ[ℝ] := fun y => χ y • φ y
  have hψ : F.IsSmooth ψ := MetricBundle.isSmooth_iff.2 fun y => by
    by_cases hy : y ∈ U
    · exact .smul (hχ.isSmoothFunctionAt y) (hφ y hy).1
    · refine (MetricBundle.isSmooth_zero.isSmoothAt y).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds fun h => hy (hLU h)] with z hz
      exact (congrArg (· • φ z) (hχ0 z hz)).trans (zero_smul ℝ _)
  have hψre (y : Bifold A) : (ψ y).re = 0 := by
    by_cases hy : y ∈ U
    · exact (Quaternion.re_smul _ _).trans (by rw [(hφ y hy).2.1, smul_zero])
    · exact (Quaternion.re_smul _ _).trans (by rw [hχ0 y fun h => hy (hLU h), zero_smul])
  have hu := isZeroForm_ofSection g ho hA c.isConnection hψ
  set V : Set M := U ∩ interior {y | χ y = 1}
  have hSV : S ⊆ V := subset_inter hSU (subset_interior_iff_mem_nhdsSet.2 hχ1)
  have hV : IsOpen V := hU.inter isOpen_interior
  -- the connection
  have hB := isConnection_add c.isConnection (isOneForm_ofForm g ho hA c.isConnection ha.1)
  have hBa : toForm g hA (c.form + ofForm g hA c.bundle a - c.form) = a := by
    rw [add_sub_cancel_left, toForm_ofForm g hA _ ha.2]
  let c' : MarkedConnection A univ w := ⟨c.bundle, _, hB, c.spin, c.isMarking⟩
  have hcov (y : Bifold A) (h : ψ =ᶠ[𝓝 y] φ) : F.covForm a ψ y = F.covForm a φ y :=
    PiLp.ext fun j => by
      rw [QuaternionBundle.covForm_apply, QuaternionBundle.covForm_apply,
        MetricBundle.deriv_congr_of_eventuallyEq h, h.self_of_nhds]
  have hpar (i) (y) (hy : y ∈ A.domain i) (hyV : A.chart i y ∈ V) :
      (∀ μ, covDeriv c'.form (ofSection c.bundle ψ) i y μ = 0) ∧ ofSection c.bundle ψ i y ≠ 0 ∧
        ∀ μ ν, curvature c'.form i y μ ν = 0 := by
    have h1 : ψ =ᶠ[nhds (X := Bifold A) (A.chart i y)] φ := by
      filter_upwards [isOpen_interior.mem_nhds hyV.2] with z hz
      have h2 : z ∈ {y | χ y = 1} := interior_subset hz
      exact (congrArg (· • φ z) h2).trans (one_smul ℝ _)
    refine ⟨?_, fun h2 => ?_, curvature_eq_zero g ho hA c.isConnection hB hy fun j k => by
      rw [hBa]
      exact hflat _ hyV.1 j k⟩
    · have h2 := covForm_toSection g ho hA c.isConnection hB hu
      rw [hBa, toSection_ofSection _ hψre] at h2
      refine congrFun ((indicator_of_mem hy _).symm.trans
        (apply_eq_zero g hA (isOneForm_covDeriv hB hu) hy ?_))
      rw [toForm_indicator, ← h2]
      exact (hcov _ h1).trans (hφ _ hyV.1).2.2.2
    · obtain ⟨W, t, ht, hyW, -, hty⟩ := exists_isFrameChange_toChosen c.bundle hy
      rw [ofSection, if_pos hy, ← hty] at h2
      have h3 := FrameHolonomy.mul_star_of_isRotation (ht.isRotation hyW)
      have h4 : skewOf (ψ (A.chart i y)) = 0 := by
        have h5 := congrArg (fun a => t y * a * star (t y)) h2
        simp only [mul_assoc, h3, mul_one, mul_zero, zero_mul] at h5
        rwa [← mul_assoc, h3, one_mul] at h5
      refine (hφ _ hyV.1).2.2.1 (h1.self_of_nhds.symm.trans ?_)
      rw [← imQuaternion_vecPart (hψre (A.chart i y)), ← spinValue_skewOf, h4]
      exact map_zero spinCLM
  rcases h with ⟨F, hF, hodd⟩ | ⟨hSK, G, hG, hodd⟩
  · exact Nat.not_even_iff_odd.2 hodd (BifoldPart.even_card_link (c := c') hK hu hV hpar hSV hF)
  · exact Nat.not_even_iff_odd.2 hodd (BifoldPart.even_card_curve (c := c') hu (hV.sdiff hK)
      disjoint_sdiff_left (fun i y hy hyV => hpar i y hy hyV.1) (subset_sdiff.2 ⟨hSV, hSK⟩) hG)

/-- **Parallel sections vanish** over a part with an odd surface. -/
theorem eq_zero_of_odd (hK : IsClosed K)
    (hD : IsSlight (𝓡 3) (proj ⁻¹' ((K ∪ w)ᶜ : Set (Bifold A)) : Set (Cover (𝓡 3) (Bifold A)))ᶜ)
    {U S : Set M} (hU : IsOpen U) (hUc : IsPreconnected U) (hSU : S ⊆ U)
    {a : Bifold A → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (quaternionBundle g ho hA c.isConnection).IsConnection a)
    (hflat : ∀ y ∈ U, ∀ i j, (quaternionBundle g ho hA c.isConnection).curvature a i j y = 0)
    (h : (∃ F, IsTransverseSurface K S F ∧ Odd F.card) ∨
      Disjoint S K ∧ ∃ G, IsTransverseSurface w S G ∧ Odd G.card) {f : Bifold A → ℍ[ℝ]}
    (hf : ∀ x ∈ U \ (K ∪ w), (quaternionBundle g ho hA c.isConnection).IsSmoothAt f x ∧
      (f x).re = 0 ∧ (quaternionBundle g ho hA c.isConnection).covForm a f x = 0) {x : M}
    (hx : x ∈ U \ (K ∪ w)) : f x = 0 := by
  by_contra h0
  obtain ⟨φ, hφ⟩ := QuaternionBundle.exists_covForm_eq_zero_of_isSlight ha hD hU hUc hf hx h0
  refine not_odd_of_covForm_eq_zero g ho hA hK hU hSU ha (φ := φ) (fun y hy => ?_) hflat h
  obtain ⟨h1, h2, h3, h4⟩ := hφ y hy
  exact ⟨h1, h3, norm_ne_zero_iff.1 (by simp [h2]), h4⟩

end FurtherProofs.Orbifold.Official
