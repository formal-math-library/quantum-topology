/-
The corners of an action, as its linear fixed points.
-/
import Canon.Lemmas.CassonGordon.Model.CornerEnd
import Canon.Published3.Manifold.FreeOffFixedPoints

/-!
# Corners of an action

A smooth action on a 4-manifold with corners is free off finitely many fixed points and linear near
these.  Conversely the fixed points of such an action are its corners, if the representations at
them are one and the same.

## Main result

* `Published3.Links.CassonGordon.exists_cornerData_iff`.
-/

open Filter Metric Set
open scoped Manifold ContDiff Topology

namespace Published3.Links.CassonGordon

variable {Γ M : Type} [CommGroup Γ] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [MulAction Γ M]

/-- Off its corners a smooth action is free, and near them it is linear. -/
theorem isFreeOffFixedPoints_range_centre {ι : Type} [Finite ι]
    (C : _root_.CassonGordon.CornerData Γ M ι)
    (h : ∀ g : Γ, ContMDiff (𝓡 4) (𝓡 4) ∞ fun x : M => g • x) :
    IsFreeOffFixedPoints 4 ∞ Γ (range C.centre) where
  contMDiff_smul := h
  finite := finite_range C.centre
  exists_chart := by
    rintro _ ⟨q, rfl⟩
    exact ⟨C.chart q, (C.chart q).mem_maximalAtlas_of_contMDiffOn (C.contMDiffOn_chart q)
      (C.contMDiffOn_symm q), C.centre_mem q, C.chart_centre q, C.rot,
      fun g y hy => ⟨C.smul_mem g q y hy, C.chart_smul g q y hy⟩⟩
  eq_one_of_smul_eq := C.free

/-- **Corners of an action.**  The points of a finite set `P` are the corners of a smooth action,
with the representation `ρ`, exactly if the action is free off `P` and linear near the points of
`P`, and is given by `ρ` in suitable charts at each of them. -/
theorem exists_cornerData_iff [T2Space M] {P : Set M}
    {ρ : Γ →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))} :
    (P.Finite ∧ (∀ g : Γ, ContMDiff (𝓡 4) (𝓡 4) ∞ fun x : M => g • x) ∧
      ∃ C : _root_.CassonGordon.CornerData Γ M P, C.rot = ρ ∧ C.centre = Subtype.val) ↔
    IsFreeOffFixedPoints 4 ∞ Γ P ∧
      ∀ x ∈ P, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, x ∈ φ.source ∧ φ x = 0 ∧
        ∀ g, ∀ y ∈ φ.source, g • y ∈ φ.source ∧ φ (g • y) = ρ g (φ y) := by
  constructor
  · rintro ⟨hP, h, C, rfl, hC⟩
    have := hP.to_subtype
    refine ⟨by simpa [hC] using isFreeOffFixedPoints_range_centre C h, fun x hx => ?_⟩
    have hx' : C.centre ⟨x, hx⟩ = x := by rw [hC]
    exact ⟨C.chart ⟨x, hx⟩, (C.chart _).mem_maximalAtlas_of_contMDiffOn (C.contMDiffOn_chart _)
      (C.contMDiffOn_symm _), by simpa [hx'] using C.centre_mem ⟨x, hx⟩,
      by simpa [hx'] using C.chart_centre ⟨x, hx⟩,
      fun g y hy => ⟨C.smul_mem g _ y hy, C.chart_smul g _ y hy⟩⟩
  · rintro ⟨h, hρ⟩
    have := h.finite.to_subtype
    choose φ hφ hxφ h0 hφρ using fun x : P => hρ x x.2
    obtain ⟨U, hU, hdis⟩ := h.finite.t2_separation
    have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : P, ball 0 r ⊆ (φ x).target ∩ (φ x).symm ⁻¹' U x := by
      refine eventually_all.2 fun x => ?_
      have ht : (0 : EuclideanSpace ℝ (Fin 4)) ∈ (φ x).target := h0 x ▸ (φ x).map_source (hxφ x)
      obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem ((φ x).open_target.mem_nhds ht)
        ((φ x).continuousAt_symm ht ((hU x).2.mem_nhds
          (by rw [← h0 x, (φ x).left_inv (hxφ x)]; exact (hU x).1))))
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr using (ball_subset_ball hr.2.le).trans hb
    obtain ⟨r, hr, hr0 : 0 < r⟩ := (hev.and self_mem_nhdsWithin).exists
    have hs (x : P) : ((φ x).symm.restrOpen (ball 0 r) isOpen_ball).symm.source =
        {y ∈ (φ x).source | φ x y ∈ ball 0 r} := by
      ext y
      simp
    refine ⟨h.finite, h.contMDiff_smul,
      ⟨fun x => ((φ x).symm.restrOpen (ball 0 r) isOpen_ball).symm, fun x => ?_, fun x => ?_, ρ,
        Subtype.val, fun x => ?_, h0, fun g x y hy => ?_, fun g x y hy => ?_, fun x x' hne => ?_,
        r / 2, half_pos hr0, fun x => ?_, fun g x hx => ?_⟩, rfl, rfl⟩
    · exact (contMDiffOn_of_mem_maximalAtlas (hφ x)).mono fun y hy => ((hs x).subset hy).1
    · exact (contMDiffOn_symm_of_mem_maximalAtlas (hφ x)).mono fun y hy => hy.1
    · exact (hs x).superset ⟨hxφ x, by rw [h0]; exact mem_ball_self hr0⟩
    · obtain ⟨h1, h2⟩ := (hs x).subset hy
      refine (hs x).superset ⟨(hφρ x g y h1).1, ?_⟩
      rw [(hφρ x g y h1).2]
      simpa using h2
    · exact (hφρ x g y ((hs x).subset hy).1).2
    · have hU' (x : P) : ((φ x).symm.restrOpen (ball 0 r) isOpen_ball).symm.source ⊆ U x :=
        fun y hy => (φ x).left_inv ((hs x).subset hy).1 ▸ (hr x ((hs x).subset hy).2).2
      exact (hdis x.2 x'.2 (Subtype.coe_injective.ne hne)).mono (hU' x) (hU' x')
    · exact fun v hv => have hv' := closedBall_subset_ball (half_lt_self hr0) hv
        ⟨(hr x hv').1, hv'⟩
    · exact h.eq_one_of_smul_eq g x (by simpa using hx)

end Published3.Links.CassonGordon
