/-
Actions that fix marked points of a 4-manifold, as actions with linear fixed points.
-/
import Canon.Lemmas.Links3.Proofs.CassonGordon.CornerData
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.CornerEnds

/-!
# Corners of an action in the rational surgery

The extension of the Casson-Gordon invariants to rational surgery has its own form of the corners of
an action.  It also admits actions with different representations at the corners.

## Main results

* `Published3.Links.CornerAction.exists_cornerData_iff`: an action with corners is free off these,
  and is given by one representation in charts at them.
* `Published3.Links.CornerAction.exists_isCornerAction_iff`: an action that fixes marked points is
  free off these and linear near them.
-/

open Filter Metric Set
open scoped Manifold ContDiff Topology

namespace Published3.Links.CornerAction

open FurtherProofs.RationalSurgery.CassonGordon

variable {G M : Type} [CommGroup G] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [MulAction G M]

/-- **Corners of an action.**  The points of a finite set `P` are the corners of a smooth action,
with the representation `ρ`, exactly if the action is free off `P` and linear near the points of
`P`, and is given by `ρ` in suitable charts at each of them. -/
theorem exists_cornerData_iff [T2Space M] {P : Set M}
    {ρ : G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))} :
    (P.Finite ∧ (∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ fun x : M => g • x) ∧
      ∃ C : CornerData G M P, C.rot = ρ ∧ C.centre = Subtype.val) ↔
    IsFreeOffFixedPoints 4 ∞ G P ∧
      ∀ x ∈ P, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, x ∈ φ.source ∧ φ x = 0 ∧
        ∀ g, ∀ y ∈ φ.source, g • y ∈ φ.source ∧ φ (g • y) = ρ g (φ y) := by
  rw [← CassonGordon.exists_cornerData_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩, h⟩
    exact ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩, h⟩
  · rintro ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩, h⟩
    exact ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14⟩, h⟩

omit [IsManifold (𝓡 4) ∞ M] in
/-- Charts at finitely many points that are carried to themselves by the elements of a group, in
which these are orthogonal maps, can be made so small that they are disjoint; they all contain a
ball of the same radius. -/
theorem exists_disjoint_charts [T2Space M] {P : Set M} (hP : P.Finite)
    {ρ : P → G → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}
    (h : ∀ x : P, ∃ φ ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M, (x : M) ∈ φ.source ∧ φ x = 0 ∧
      ∀ g, ∀ y ∈ φ.source, g • y ∈ φ.source ∧ φ (g • y) = ρ x g (φ y)) :
    ∃ (φ : P → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 4))) (r : ℝ), 0 < r ∧
      (Pairwise fun x y => Disjoint (φ x).source (φ y).source) ∧
      ∀ x, φ x ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ (x : M) ∈ (φ x).source ∧ φ x x = 0 ∧
        closedBall 0 r ⊆ (φ x).target ∧
          ∀ g, ∀ y ∈ (φ x).source, g • y ∈ (φ x).source ∧ φ x (g • y) = ρ x g (φ x y) := by
  have := hP.to_subtype
  choose φ hφ hxφ h0 hφρ using h
  obtain ⟨U, hU, hdis⟩ := hP.t2_separation
  -- a ball in all charts, whose points lie in the separating neighbourhoods
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x : P, ball 0 r ⊆ (φ x).target ∩ (φ x).symm ⁻¹' U x := by
    refine eventually_all.2 fun x => ?_
    have ht : (0 : EuclideanSpace ℝ (Fin 4)) ∈ (φ x).target := h0 x ▸ (φ x).map_source (hxφ x)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem ((φ x).open_target.mem_nhds ht)
      ((φ x).continuousAt_symm ht ((hU x).2.mem_nhds
        (by rw [← h0 x, (φ x).left_inv (hxφ x)]; exact (hU x).1))))
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr using (ball_subset_ball hr.2.le).trans hb
  obtain ⟨r, hr, hr0 : 0 < r⟩ := (hev.and self_mem_nhdsWithin).exists
  have hopen (x : P) : IsOpen ((φ x).source ∩ φ x ⁻¹' ball 0 r) :=
    (φ x).isOpen_inter_preimage isOpen_ball
  have hs (x : P) : ((φ x).restr ((φ x).source ∩ φ x ⁻¹' ball 0 r)).source =
      (φ x).source ∩ φ x ⁻¹' ball 0 r := by
    rw [(φ x).restr_source' _ (hopen x), ← inter_assoc, inter_self]
  refine ⟨fun x => (φ x).restr ((φ x).source ∩ φ x ⁻¹' ball 0 r), r / 2, half_pos hr0,
    fun x y hxy => ?_, fun x => ⟨?_, ?_, h0 x, fun v hv => ?_, fun g y hy => ?_⟩⟩
  · have hU' (x : P) : ((φ x).restr ((φ x).source ∩ φ x ⁻¹' ball 0 r)).source ⊆ U x :=
      fun y hy => (φ x).left_inv ((hs x).subset hy).1 ▸ (hr x ((hs x).subset hy).2).2
    exact (hdis x.2 y.2 (Subtype.coe_injective.ne hxy)).mono (hU' x) (hU' y)
  · exact restr_mem_maximalAtlas _ (hφ x) (hopen x)
  · exact (hs x).superset ⟨hxφ x, by rw [mem_preimage, h0]; exact mem_ball_self hr0⟩
  · have hv' := closedBall_subset_ball (half_lt_self hr0) hv
    have hv₁ := (hr x hv').1
    rw [OpenPartialHomeomorph.restr_target, (hopen x).interior_eq]
    exact ⟨hv₁, (φ x).map_target hv₁, by rwa [mem_preimage, (φ x).right_inv hv₁]⟩
  · obtain ⟨h1, h2⟩ := (hs x).subset hy
    refine ⟨(hs x).superset ⟨(hφρ x g y h1).1, ?_⟩, (hφρ x g y h1).2⟩
    rw [mem_preimage, (hφρ x g y h1).2]
    simpa using h2

/-- **Actions that fix marked points.**  An action of a commutative group is free off the points of
a finite set `P` and linear near these exactly if it is smooth and fixes the points of `P`, marked
by disjoint charts, as a corner action: it is orthogonal in the charts, by representations `R` that
may differ from point to point, and free off `P`. -/
theorem exists_isCornerAction_iff [T2Space M] {P : Set M} [Finite P] :
    ((∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ fun x : M => g • x) ∧
      ∃ (C : CornerData (⊥ : Subgroup G) M P)
        (R : P → G →* (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))),
        C.centre = Subtype.val ∧ C.IsCornerAction R) ↔ IsFreeOffFixedPoints 4 ∞ G P := by
  constructor
  · rintro ⟨h, C, R, hC, h1, h2, h3⟩
    refine ⟨h, toFinite P, fun x hx => ?_, fun g x hx => h3 g x (by simpa [hC] using hx)⟩
    have hx' : C.centre ⟨x, hx⟩ = x := by rw [hC]
    exact ⟨C.chart ⟨x, hx⟩, (C.chart _).mem_maximalAtlas_of_contMDiffOn (C.contMDiffOn_chart _)
      (C.contMDiffOn_symm _), by simpa [hx'] using C.centre_mem ⟨x, hx⟩,
      by simpa [hx'] using C.chart_centre ⟨x, hx⟩, R ⟨x, hx⟩,
      fun g y hy => ⟨h1 g _ y hy, h2 g _ y hy⟩⟩
  · intro h
    choose φ hφ hxφ h0 ρ hρ using fun x : P => h.exists_chart x x.2
    obtain ⟨ψ, r, hr, hdis, hψ⟩ := exists_disjoint_charts h.finite (ρ := fun x g => ρ x g)
      fun x => ⟨φ x, hφ x, hxφ x, h0 x, hρ x⟩
    refine ⟨h.contMDiff_smul, ⟨ψ, fun x => contMDiffOn_of_mem_maximalAtlas (hψ x).1,
      fun x => contMDiffOn_symm_of_mem_maximalAtlas (hψ x).1, 1, Subtype.val, fun x => (hψ x).2.1,
      fun x => (hψ x).2.2.1, fun g x y hy => ((hψ x).2.2.2.2 g y hy).1, fun g x y hy => ?_, hdis, r,
      hr, fun x => (hψ x).2.2.2.1, fun g x _ _ => Subsingleton.elim g 1⟩, ρ, rfl,
      fun g x y hy => ((hψ x).2.2.2.2 g y hy).1, fun g x y hy => ((hψ x).2.2.2.2 g y hy).2,
      fun g x hx => h.eq_one_of_smul_eq g x (by simpa using hx)⟩
    rw [Subsingleton.elim g 1, one_smul, map_one]
    rfl

end Published3.Links.CornerAction
