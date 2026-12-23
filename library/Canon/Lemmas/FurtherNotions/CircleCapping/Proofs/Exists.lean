/-
Collars about half discs that are alone on their boundary circles.
-/
import Canon.Lemmas.Manifold.ShrunkCollar
import Canon.Lemmas.FurtherNotions.CircleCapping.Proofs.HalfDiscs
import Canon.Lemmas.StatementNotions.OpenModuli.BoundaryCollars
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Squeeze

/-!
# Collars about half discs exist

Half discs of a capped surface that are alone on their boundary circles lie in disjoint collars of
these circles, off the other half discs, and in each collar the half disc is a given half disc of
the cylinder.

## Main results

* `FurtherNotions.CircleCapping.exists_isCollars`.
-/

open Set Filter Function Topology Manifold StatementNotions.OpenModuli BordismB OpenClosedTFT
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.CircleCapping

variable {ι κ : Type} {M : CappedSurface ι} [Finite ι] [Finite κ] {s : κ → ι} {r R : ℝ}

/-- The boundary circles of half discs that are alone have disjoint collars that do not meet the
other half discs. -/
theorem exists_circle_collars_off (hs : Injective s)
    (halone : ∀ k i, M.cap i ((𝓡∂ 2).symm 0) ∈
      connectedComponentIn ((𝓡∂ 2).boundary M.carrier) (M.cap (s k) ((𝓡∂ 2).symm 0)) → i = s k)
    (R : ℝ) :
    ∃ d : κ → Cylinder → M.carrier, (∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ (d k)) ∧
      (∀ k, Injective (d k)) ∧ (Pairwise fun k k' => Disjoint (range (d k)) (range (d k'))) ∧
      (∀ k, M.cap (s k) (edgePoint 0) ∈ range (d k)) ∧
      ∀ k, ∀ i ∉ range s, ∀ y, ‖y.1‖ ≤ R → M.cap i y ∉ range (d k) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨d, hd, hdi, hdd, hd0⟩ := exists_circle_collars M.orientation
  have he : edgePoint 0 = (𝓡∂ 2).symm 0 := Subtype.ext (by
    rw [edgePoint_val, zero_smul, HalfSpace.val_symm (by simp)])
  have hmem : ∀ i u, M.cap i (edgePoint u) ∈ (𝓡∂ 2).boundary M.carrier := fun i u => by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary hn (M.isLocalDiffeomorph_cap i)]
    exact isBoundaryPoint_edgePoint u
  choose p q hpq using fun k => hd0 _ (hmem (s k) 0)
  have hdmem : ∀ j z, d j (halfLineMk 0, z) ∈ (𝓡∂ 2).boundary M.carrier := fun j z => by
    rw [← mem_preimage, IsLocalDiffeomorph.preimage_boundary hn (hd j),
      ModelWithCorners.boundary_of_boundaryless_right]
    exact ⟨(mem_boundary_euclideanHalfSpace_iff _).2 (halfLineCoord_mk_of_nonneg le_rfl), trivial⟩
  have hcap : ∀ i k u z, M.cap i (edgePoint u) = d (p k) (halfLineMk 0, z) → i = s k := by
    intro i k u z h
    have h1 := (isPreconnected_range ((M.isLocalDiffeomorph_cap i).contMDiff.continuous.comp
      continuous_edgePoint)).subset_connectedComponentIn (mem_range_self u)
        (range_subset_iff.2 (hmem i)) (mem_range_self 0)
    have h2 := (isPreconnected_range ((hd (p k)).contMDiff.continuous.comp
      (Continuous.prodMk_right (halfLineMk 0)))).subset_connectedComponentIn (mem_range_self (q k))
        (range_subset_iff.2 (hdmem (p k))) (mem_range_self z)
    simp only [comp_apply] at h1 h2
    rw [hpq] at h2
    rw [h, ← connectedComponentIn_eq h2, he] at h1
    exact halone k i h1
  have hp : Injective p := fun k k' h => hs (hcap (s k) k' 0 (q k) (h ▸ (hpq k).symm))
  have hK : IsClosed (⋃ i ∈ (range s)ᶜ, M.cap i '' {y | ‖y.1‖ ≤ R}) :=
    (toFinite _).isClosed_biUnion fun i _ => ((CappedSurface.isCompact_halfPlane R).image
      (M.isLocalDiffeomorph_cap i).contMDiff.continuous).isClosed
  have hoff : ∀ k z, d (p k) (halfLineMk 0, z) ∉ ⋃ i ∈ (range s)ᶜ, M.cap i '' {y | ‖y.1‖ ≤ R} := by
    intro k z h
    obtain ⟨i, hi, y, -, hy⟩ := mem_iUnion₂.1 h
    have hyb : y ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) := by
      rw [← IsLocalDiffeomorph.preimage_boundary hn (M.isLocalDiffeomorph_cap i), mem_preimage, hy]
      exact hdmem _ z
    have hye : y = edgePoint (y.1 1) := by
      refine Subtype.ext ?_
      ext j
      fin_cases j
      · exact (mem_boundary_euclideanHalfSpace_iff y).1 hyb
      · rfl
    exact hi ⟨k, (hcap i k _ z (hye ▸ hy)).symm⟩
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ∀ k (z : Cylinder), halfLineCoord z.1 < ε →
      d (p k) z ∉ ⋃ i ∈ (range s)ᶜ, M.cap i '' {y | ‖y.1‖ ≤ R} := by
    have h1 : ∀ k, ∀ᶠ t in 𝓝 (halfLineMk 0), ∀ z ∈ (univ : Set Circle),
        d (p k) (t, z) ∉ ⋃ i ∈ (range s)ᶜ, M.cap i '' {y | ‖y.1‖ ≤ R} := fun k =>
      isCompact_univ.eventually_forall_of_forall_eventually fun z _ =>
        (hd (p k)).contMDiff.continuous.continuousAt.eventually_mem
          (hK.isOpen_compl.mem_nhds (hoff k z))
    obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1
      (continuous_halfLineMk.continuousAt.eventually (eventually_all.2 h1))
    refine ⟨ε, hε, fun k z hz => ?_⟩
    have h3 := h2 (y := halfLineCoord z.1) (by
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (halfLineCoord_nonneg _)]) k z.2 (mem_univ _)
    rwa [halfLineMk_coord] at h3
  refine ⟨fun k => shrunkCollar (d (p k)) ε, fun k => isLocalDiffeomorph_shrunkCollar (hd _) hε,
    fun k => injective_shrunkCollar (hdi _) hε, fun k k' h => ?_, fun k => ?_,
    fun k i hi y hy => ?_⟩
  · refine (hdd (hp.ne h)).mono ?_ ?_ <;>
    · rintro _ ⟨z, rfl⟩
      exact mem_range_self _
  · refine ⟨(halfLineMk 0, q k), (shrunkCollar_of_lt hε ?_).trans (hpq k)⟩
    exact (halfLineCoord_mk_of_nonneg le_rfl).trans_lt (by positivity)
  · rintro ⟨z, hz⟩
    obtain ⟨w, hw, hwz⟩ := shrunkCollar_mem_image (d (p k)) hε z
    exact hε' k w hw (mem_iUnion₂.2 ⟨i, hi, y, hy, hz.symm.trans hwz.symm⟩)

/-- Half discs that are alone on their boundary circles lie in collars like a given half disc
in the cylinder. -/
theorem exists_isCollars {a : EuclideanHalfSpace 2 → Cylinder}
    (ha : IsLocalDiffeomorph (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ a) (ha' : Injective a)
    (hao : planeOrientation.Preserves (halfLine.prod circle.orientation) a) (hr : 0 < r)
    (har : ∀ y, ‖y.1‖ ≤ r → halfLineCoord (a y).1 < 1) (hR : r < R) (hs : Injective s)
    (halone : ∀ k i, M.cap i ((𝓡∂ 2).symm 0) ∈
      connectedComponentIn ((𝓡∂ 2).boundary M.carrier) (M.cap (s k) ((𝓡∂ 2).symm 0)) → i = s k) :
    ∃ c : κ → Cylinder → M.carrier, IsCollars M s r R c ∧
      ∀ k y, ‖y.1‖ ≤ r → c k (a y) = M.cap (s k) y := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hR0 : 0 < R := hr.trans hR
  obtain ⟨D, hD, hDi, hDD, hD0, hDR⟩ := exists_circle_collars_off hs halone R
  -- small half discs lie in the collars
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, ∀ y : EuclideanHalfSpace 2, ‖y.1‖ ≤ δ →
      ∀ k, M.cap (s k) y ∈ range (D k) := by
    have h1 : ∀ᶠ y in 𝓝 (edgePoint 0), ∀ k, M.cap (s k) y ∈ range (D k) := eventually_all.2 fun k =>
      (M.isLocalDiffeomorph_cap _).contMDiff.continuous.continuousAt.eventually_mem
        ((hD k).isLocalHomeomorph.isOpenMap.isOpen_range.mem_nhds (hD0 k))
    obtain ⟨U, hU, h2⟩ := mem_nhds_induced Subtype.val (edgePoint 0) _ |>.1 h1
    rw [show (edgePoint 0).1 = 0 by rw [edgePoint_val, zero_smul]] at hU
    obtain ⟨δ, hδ, h3⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
    exact ⟨δ, hδ, fun y hy => h2 (h3 (mem_closedBall_zero_iff.2 hy))⟩
  -- squeeze the half discs
  obtain ⟨κ', hκ, hκ1, hκδ⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' ≤ 1 ∧ κ' * R ≤ δ :=
    ⟨min 1 (δ / R), lt_min one_pos (div_pos hδ hR0), min_le_left _ _,
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hR0.le).trans_eq (div_mul_cancel₀ _ hR0.ne')⟩
  obtain ⟨P, hP, hP'⟩ := exists_halfPlane_shrink hκ hκ1 hR0.le (lt_add_one _)
  obtain ⟨Ψ, hΨ⟩ := M.exists_move P hP'
  have hPn : ∀ y, ‖y.1‖ ≤ R → ‖(P y).1‖ = κ' * ‖y.1‖ := fun y hy => by
    rw [hP y hy, norm_smul, Real.norm_of_nonneg hκ.le]
  obtain ⟨ρ, hρ, hρi, -, hρr, hρid, -⟩ := exists_halfPlaneSqueeze hr hR
  have hρR : ∀ y, ‖(ρ y).1‖ < R := fun y => (Set.ext_iff.1 hρr _).1 (mem_range_self y)
  let f : κ → EuclideanHalfSpace 2 → M.carrier := fun k y => Ψ (M.cap (s k) (ρ y))
  have hf : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ (f k) := fun k y =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hρ y)
      (M.isLocalDiffeomorph_cap _ _)) (Ψ.isLocalDiffeomorph _)
  have hfD : ∀ k y, f k y ∈ range (D k) := fun k y => by
    show Ψ _ ∈ _
    rw [hΨ]
    refine hδ' _ ?_ k
    rw [hPn _ (hρR y).le]
    exact (mul_le_mul_of_nonneg_left (hρR y).le hκ.le).trans hκδ
  have hb : ∀ k, IsLocalDiffeomorph (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ fun y => invFun (D k) (f k y) := by
    intro k y
    obtain ⟨z, hz⟩ := hfD k y
    have h2 : IsLocalDiffeomorphAt (𝓡∂ 2) ((𝓡∂ 1).prod (𝓡 1)) ∞ (invFun (D k)) (f k y) := by
      rw [← hz]
      exact isLocalDiffeomorphAt_invFun_apply (hD k) (hDi k) z
    exact IsLocalDiffeomorphAt.comp _ _ (hf k y) h2
  have hb' : ∀ k, Injective fun y => invFun (D k) (f k y) := fun k y z h =>
    hρi (M.injective_cap _ (Ψ.injective ((invFun_eq (hfD k y)).symm.trans
      ((congrArg (D k) h).trans (invFun_eq (hfD k z))))))
  choose Θ hΘ hΘi hΘa using fun k => exists_embedding ha ha' (hb k) (hb' k) r
  have hca : ∀ k y, ‖y.1‖ ≤ r → Ψ.symm (D k (Θ k (a y))) = M.cap (s k) y := fun k y hy => by
    rw [hΘa k y hy, invFun_eq (hfD k y)]
    exact (Ψ.symm_apply_apply _).trans (congrArg _ (hρid y hy))
  have hc : ∀ k, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ fun z => Ψ.symm (D k (Θ k z)) :=
    fun k z => IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hΘ k z) (hD k _))
      (Ψ.symm.isLocalDiffeomorph _)
  refine ⟨fun k z => Ψ.symm (D k (Θ k z)),
    { isLocalDiffeomorph := hc
      injective := fun k z w h => hΘi k (hDi k (Ψ.symm.injective h))
      preserves := fun k z => ?_
      disjoint := fun k k' h => ?_
      subset := fun k => ?_
      notMem := fun k i hi y hy => ?_ }, hca⟩
  · refine Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      isPreconnected_univ (fun y _ => hc k y) (mem_univ (a (edgePoint 0))) ?_ (mem_univ z)
    refine (hao _).of_comp_right ?_ ((hc k).mdifferentiable hn _) (ha.mdifferentiable hn _)
    refine (M.preserves_cap (s k) _).congr_of_eventuallyEq ?_
    have h1 : ∀ᶠ y : EuclideanHalfSpace 2 in 𝓝 (edgePoint 0), ‖y.1‖ < r :=
      continuous_subtype_val.norm.continuousAt.eventually_lt_const (by simpa [edgePoint_val])
    exact h1.mono fun y hy => (hca k y hy.le).symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
    exact disjoint_left.1 (hDD h) (mem_range_self (Θ k z)) ⟨Θ k' w, Ψ.symm.injective hw⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨a y, har y hy, hca k y hy⟩
  · rintro ⟨z, hz⟩
    refine hDR k i hi (P y) ?_ ⟨Θ k z, ?_⟩
    · rw [hPn y hy]
      exact (mul_le_of_le_one_left (norm_nonneg _) hκ1).trans hy
    · rw [← hΨ, ← hz]
      exact (Ψ.apply_symm_apply _).symm

end FurtherNotions.CircleCapping
