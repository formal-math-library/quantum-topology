/-
A continuous field of unit normals on a surface minus its boundary curve extends to the curve.
-/
import Canon.Lemmas.Knot.ChartNormal
import Canon.Lemmas.Knot.SeifertBoundary
import Canon.Lemmas.Knot.SeifertNormal
import Canon.Lemmas.Knot.SurfaceLocal

/-!
# Extension of a unit normal field to the boundary curve

Let `F` be a subset of Euclidean 3-space that is a smooth surface near its points off a set `C`
and a smooth surface with boundary curve `C` near the points of `C`.  A continuous field of unit
normals on `F` minus `C` extends to a continuous field of unit normals on `F`
(`Knot.exists_isUnitNormal_of_diff`).

Near a point of `C` a flattening chart gives a continuous unit normal of `F`
(`Knot.chartNormal`); there the surface without its boundary curve is connected, and two unit
normals at a point differ by a sign, so the given field is a constant sign times the normal of
the chart (`Knot.exists_normal_near_edge`).  The extension takes the value of this local field at
the points of `C`; the values do not depend on the chart, being limits of the given field.
-/

open scoped Manifold ContDiff
open Set Topology Filter

namespace Knot

/-- Let `F` be a smooth surface off the set `C` and a smooth surface with boundary curve `C`
along `C`.  Then every point of `F` off `C` has an open neighbourhood that misses `C`: a point
near which `F` is a surface without boundary is not a boundary point. -/
theorem exists_isOpen_disjoint_of_mem_diff {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ F \ C) :
    ∃ O : Set (EuclideanSpace ℝ (Fin 3)), IsOpen O ∧ q ∈ O ∧ Disjoint O C := by
  obtain ⟨ψ, hψ, hqψ, hF⟩ := hint q hq
  refine ⟨ψ.source, ψ.open_source, hqψ, Set.disjoint_left.2 fun x hx hxC => ?_⟩
  exact (IsSurfaceAt.not_isSurfaceWithEdgeAt ⟨ψ, hψ, hx, hF⟩ hxC) (hedge x hxC)

/-- Near a point `p` of the boundary curve `C` of a surface `F`, a continuous field `ν` of unit
normals on `F` minus `C` is the restriction of a continuous field `N` of unit normals of `F`
that is defined on an open neighbourhood `U` of `p`: a flattening chart at `p` has a continuous
unit normal, the surface without its boundary curve is connected near `p`, and two unit normals
at a point differ by a sign. -/
theorem exists_normal_near_edge {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal (F \ C) ν)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ C) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 3)))
      (N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      IsOpen U ∧ p ∈ U ∧ ContinuousOn N U ∧ (∀ q ∈ U, ‖N q‖ = 1) ∧
      (∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ F) → γ 0 ∈ U → HasDerivWithinAt γ w (Ici 0) 0 →
          inner ℝ (N (γ 0)) w = 0) ∧
      (∀ q ∈ U ∩ (F \ C), ν q = N q) ∧ p ∈ closure (U ∩ (F \ C)) := by
  obtain ⟨φ, hφ, hpφ, hF, -⟩ := hedge p hp
  have hS : φ '' (φ.source ∩ F) ⊆ {y : EuclideanSpace ℝ (Fin 3) | y 0 = 0} := by
    rw [hF]
    exact fun y hy => hy.2.1
  -- the surface without its boundary curve is connected near `p`, inside the chart domain
  have hedge' : IsSurfaceWithEdgeAt (F ∩ φ.source) (C ∩ φ.source) p :=
    (hedge p hp).of_inter_eq φ.open_source hpφ (by rw [inter_assoc, inter_self])
      (by rw [inter_assoc, inter_self])
  obtain ⟨U₀, hU₀, hpU₀, hconn, hcl⟩ := hedge'.exists_isOpen_isPreconnected_diff ⟨hp, hpφ⟩
  have hW : U₀ ∩ ((F ∩ φ.source) \ (C ∩ φ.source)) = (U₀ ∩ φ.source) ∩ (F \ C) := by
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  rw [hW] at hconn hcl
  set W : Set (EuclideanSpace ℝ (Fin 3)) := (U₀ ∩ φ.source) ∩ (F \ C) with hWdef
  -- on this set the two normals agree up to sign
  have hpm : ∀ q ∈ W, ν q = chartNormal φ q ∨ ν q = -chartNormal φ q := by
    intro q hq
    obtain ⟨O, hO, hqO, hOC⟩ := exists_isOpen_disjoint_of_mem_diff hint hedge hq.2
    have hsurf : IsSurfaceAt (F \ C) q := (hint q hq.2).of_inter_eq hO hqO (by
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff]
      exact ⟨fun ⟨hxF, hxO⟩ => ⟨⟨hxF, fun hxC => Set.disjoint_left.1 hOC hxO hxC⟩, hxO⟩,
        fun ⟨⟨hxF, _⟩, hxO⟩ => ⟨hxF, hxO⟩⟩)
    refine normal_eq_or_eq_neg (C := C) hq.2 (Or.inl hsurf) (norm_chartNormal hφ hq.1.2)
      (hν.norm_eq_one q hq.2) (fun γ w hγ h0 hw => ?_) (fun γ w hγ h0 hw => ?_)
    · have := inner_chartNormal_eq_zero hφ hS (fun s hs => (hγ s hs).1)
        (by rw [h0]; exact hq.1.2) hw
      rwa [h0] at this
    · have := hν.inner_eq_zero γ w hγ hw
      rwa [h0] at this
  have hcont : ContinuousOn (fun q => inner ℝ (ν q) (chartNormal φ q)) W :=
    (hν.continuousOn.mono fun q hq => hq.2).inner
      ((continuousOn_chartNormal hφ).mono fun q hq => hq.1.2)
  have hval : ∀ q ∈ W, inner ℝ (ν q) (chartNormal φ q) = 1 ∨
      inner ℝ (ν q) (chartNormal φ q) = -1 := by
    intro q hq
    have h1 := norm_chartNormal hφ hq.1.2
    rcases hpm q hq with h | h
    · left
      rw [h, real_inner_self_eq_norm_sq, h1, one_pow]
    · right
      rw [h, inner_neg_left, real_inner_self_eq_norm_sq, h1, one_pow]
  -- the sign is constant, since the set is connected
  obtain ⟨ε, hε, hεW⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ q ∈ W, inner ℝ (ν q) (chartNormal φ q) = ε := by
    by_cases hex : ∃ q ∈ W, inner ℝ (ν q) (chartNormal φ q) = 1
    · refine ⟨1, Or.inl rfl, fun q hq => ?_⟩
      obtain ⟨q₀, hq₀, h₀⟩ := hex
      rcases hval q hq with h | h
      · exact h
      · exfalso
        have h0 : (0 : ℝ) ∈ (fun q => inner ℝ (ν q) (chartNormal φ q)) '' W :=
          (hconn.image _ hcont).Icc_subset ⟨q, hq, h⟩ ⟨q₀, hq₀, h₀⟩
            ⟨by norm_num, by norm_num⟩
        obtain ⟨x, hx, hx0⟩ := h0
        have hx0' : inner ℝ (ν x) (chartNormal φ x) = 0 := hx0
        rcases hval x hx with h' | h' <;> rw [hx0'] at h' <;> norm_num at h'
    · refine ⟨-1, Or.inr rfl, fun q hq => ?_⟩
      rcases hval q hq with h | h
      · exact absurd ⟨q, hq, h⟩ hex
      · exact h
  have hνN : ∀ q ∈ W, ν q = ε • chartNormal φ q := by
    intro q hq
    have h1 := norm_chartNormal hφ hq.1.2
    have hεq := hεW q hq
    rcases hpm q hq with h | h
    · have : ε = 1 := by rw [← hεq, h, real_inner_self_eq_norm_sq, h1, one_pow]
      rw [this, one_smul, h]
    · have : ε = -1 := by
        rw [← hεq, h, inner_neg_left, real_inner_self_eq_norm_sq, h1, one_pow]
      rw [this, neg_smul, one_smul, h]
  refine ⟨U₀ ∩ φ.source, fun q => ε • chartNormal φ q, hU₀.inter φ.open_source, ⟨hpU₀, hpφ⟩,
    ?_, ?_, ?_, hνN, hcl⟩
  · exact ((continuousOn_chartNormal hφ).mono inter_subset_right).const_smul ε
  · intro q hq
    rw [norm_smul, norm_chartNormal hφ hq.2, mul_one, Real.norm_eq_abs]
    rcases hε with rfl | rfl <;> simp
  · intro γ w hγ h0 hw
    rw [real_inner_smul_left, inner_chartNormal_eq_zero hφ hS hγ h0.2 hw, mul_zero]

/-- **The normal extends to the edge.**  A continuous field of unit normals on a smooth surface
with boundary curve minus the boundary curve extends to a continuous field of unit normals on
the surface with its boundary curve. -/
theorem exists_isUnitNormal_of_diff {F C : Set (EuclideanSpace ℝ (Fin 3))}
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : IsUnitNormal (F \ C) ν) :
    ∃ ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsUnitNormal F ν' := by
  classical
  choose! U N hU hpU hNc hN1 hN0 hνN hcl using
    fun p (hp : p ∈ C) => exists_normal_near_edge hint hedge hν hp
  set ν' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun q => if q ∈ C then N q q else ν q with hν'
  -- near a point of the boundary curve the new field is the local field of that point
  have key : ∀ p ∈ C, ∀ q ∈ U p ∩ F, ν' q = N p q := by
    intro p hp q hq
    by_cases hqC : q ∈ C
    · have h1 : ν' q = N q q := if_pos hqC
      rw [h1]
      set A : Set (EuclideanSpace ℝ (Fin 3)) := (U p ∩ U q) ∩ (F \ C) with hA
      have hqA : q ∈ closure A := by
        have h2 := (hU p hp).inter_closure (t := U q ∩ (F \ C)) ⟨hq.1, hcl q hqC⟩
        rwa [← inter_assoc] at h2
      have hne : (𝓝[A] q).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hqA
      have t1 : Tendsto (N q) (𝓝[A] q) (𝓝 (N q q)) :=
        ((hNc q hqC).continuousAt ((hU q hqC).mem_nhds (hpU q hqC))).tendsto.mono_left
          nhdsWithin_le_nhds
      have t2 : Tendsto (N p) (𝓝[A] q) (𝓝 (N p q)) :=
        ((hNc p hp).continuousAt ((hU p hp).mem_nhds hq.1)).tendsto.mono_left
          nhdsWithin_le_nhds
      have heq : N q =ᶠ[𝓝[A] q] N p := by
        filter_upwards [self_mem_nhdsWithin] with x hx
        rw [← hνN q hqC x ⟨hx.1.2, hx.2⟩, hνN p hp x ⟨hx.1.1, hx.2⟩]
      exact tendsto_nhds_unique (t1.congr' heq) t2
    · have h1 : ν' q = ν q := if_neg hqC
      rw [h1]
      exact hνN p hp q ⟨hq.1, hq.2, hqC⟩
  refine ⟨ν', ⟨?_, ?_, ?_⟩⟩
  · intro q hqF
    by_cases hqC : q ∈ C
    · have hcN : ContinuousWithinAt (N q) F q :=
        ((hNc q hqC).continuousAt ((hU q hqC).mem_nhds (hpU q hqC))).continuousWithinAt
      refine hcN.congr_of_eventuallyEq ?_ (key q hqC q ⟨hpU q hqC, hqF⟩)
      filter_upwards [inter_mem_nhdsWithin F ((hU q hqC).mem_nhds (hpU q hqC))] with x hx
      exact key q hqC x ⟨hx.2, hx.1⟩
    · obtain ⟨O, hO, hqO, hOC⟩ := exists_isOpen_disjoint_of_mem_diff hint hedge ⟨hqF, hqC⟩
      have hmem : F \ C ∈ 𝓝[F] q := by
        filter_upwards [inter_mem_nhdsWithin F (hO.mem_nhds hqO)] with x hx
        exact ⟨hx.1, fun hxC => Set.disjoint_left.1 hOC hx.2 hxC⟩
      have hc' : ContinuousWithinAt ν F q :=
        (hν.continuousOn q ⟨hqF, hqC⟩).mono_of_mem_nhdsWithin hmem
      refine hc'.congr_of_eventuallyEq ?_ (if_neg hqC)
      filter_upwards [hmem] with x hx
      exact if_neg hx.2
  · intro q hqF
    by_cases hqC : q ∈ C
    · rw [show ν' q = N q q from if_pos hqC]
      exact hN1 q hqC q (hpU q hqC)
    · rw [show ν' q = ν q from if_neg hqC]
      exact hν.norm_eq_one q ⟨hqF, hqC⟩
  · intro γ w hγ hw
    by_cases hqC : γ 0 ∈ C
    · rw [show ν' (γ 0) = N (γ 0) (γ 0) from if_pos hqC]
      exact hN0 (γ 0) hqC γ w hγ (hpU _ hqC) hw
    · rw [show ν' (γ 0) = ν (γ 0) from if_neg hqC]
      have hqF : γ 0 ∈ F := hγ 0 le_rfl
      obtain ⟨O, hO, hqO, hOC⟩ := exists_isOpen_disjoint_of_mem_diff hint hedge ⟨hqF, hqC⟩
      -- the curve stays off the boundary curve for a short time
      have hev : ∀ᶠ s in 𝓝[Ici 0] (0 : ℝ), γ s ∈ O := hw.continuousWithinAt (hO.mem_nhds hqO)
      obtain ⟨δ, hδ, hδO⟩ : ∃ δ > 0, ∀ s, 0 ≤ s → s < δ → γ s ∈ O := by
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
        obtain ⟨δ, hδ, h⟩ := hev
        exact ⟨δ, hδ, fun s hs hsδ =>
          h (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hs]; exact hsδ) hs⟩
      have hγ'F : ∀ s, 0 ≤ s → γ (min s (δ / 2)) ∈ F \ C := by
        intro s hs
        have h1 : 0 ≤ min s (δ / 2) := le_min hs (by positivity)
        have h2 : min s (δ / 2) < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        exact ⟨hγ _ h1, fun hC => Set.disjoint_left.1 hOC (hδO _ h1 h2) hC⟩
      have hγ'0 : γ (min 0 (δ / 2)) = γ 0 := by
        rw [min_eq_left (by positivity : (0 : ℝ) ≤ δ / 2)]
      have hw' : HasDerivWithinAt (fun s => γ (min s (δ / 2))) w (Ici 0) 0 := by
        refine hw.congr_of_eventuallyEq ?_ hγ'0
        filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (by positivity : (0 : ℝ) < δ / 2))] with s hs
        rw [min_eq_left (le_of_lt hs)]
      have := hν.inner_eq_zero (fun s => γ (min s (δ / 2))) w hγ'F hw'
      rwa [hγ'0] at this

end Knot
