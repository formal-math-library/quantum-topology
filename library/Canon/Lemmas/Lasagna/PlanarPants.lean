/-
A round annulus less an open disc, as an oriented surface with boundary.
-/
import Canon.Lemmas.PlanarDomain.Collar
import Canon.Lemmas.Bordism.PlanarCollar

/-!
# An annulus with a hole

The closed unit disc less the open discs of radius `1/6` about `0` and of radius `1/16` about
`-3/8`, with the smooth structure of the collars of its three circles and the orientation of the
plane.

## Main definitions and results

* `Lasagna.PlanarPants.Pants`: the surface.
* `Lasagna.PlanarPants.mem_boundary_iff`: its boundary is made of the three circles.
* `Lasagna.PlanarPants.exists_basis`: positive bases from two vectors of the plane.
-/

open Set Function Manifold Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna.PlanarPants

open PlanarDomain

/-- The centres of the two holes. -/
def centre : Fin 2 → ℂ := ![0, -3 / 8]

/-- The radii of the two holes. -/
def holeRadius : Fin 2 → ℝ := ![1 / 6, 1 / 16]

theorem holeRadius_pos (i : Fin 2) : 0 < holeRadius i := by
  fin_cases i <;> norm_num [holeRadius]

theorem centre_lt (i : Fin 2) : ‖centre i‖ + 3 * holeRadius i / 2 < 1 / 2 := by
  fin_cases i <;> norm_num [centre, holeRadius]

theorem centre_sep :
    Pairwise fun i j => 3 * holeRadius i / 2 + 3 * holeRadius j / 2 < ‖centre i - centre j‖ := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | exact absurd rfl hij | norm_num [centre, holeRadius]

/-- The annulus with a hole. -/
abbrev Pants : Type := region centre holeRadius

theorem mem_iff {z : ℂ} :
    z ∈ region centre holeRadius ↔ ‖z‖ ≤ 1 ∧ 1 / 6 ≤ ‖z‖ ∧ 1 / 16 ≤ ‖z + 3 / 8‖ := by
  simp only [mem_region, Fin.forall_fin_two, centre, holeRadius, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero]
  norm_num [sub_eq_add_neg, neg_div]

/-- The collar of the three circles. -/
def collar : EuclideanHalfSpace 1 × ((Circle ⊕ Circle) ⊕ Circle) → Pants :=
  BordismB.elimCollar
    (BordismB.elimCollar (holeCollar holeRadius_pos centre_lt centre_sep 0)
      (holeCollar holeRadius_pos centre_lt centre_sep 1))
    (outerCollar holeRadius_pos centre_lt)

theorem isPlanarCollar_collar :
    BordismB.IsPlanarCollar (region centre holeRadius) collar := by
  refine (((isPlanarCollar_holeCollar holeRadius_pos centre_lt centre_sep 0).elim
    (isPlanarCollar_holeCollar holeRadius_pos centre_lt centre_sep 1)
    (disjoint_range_holeCollar _ _ _ (by decide))).elim
    (isPlanarCollar_outerCollar holeRadius_pos centre_lt) ?_)
  rw [BordismB.range_elimCollar, Set.disjoint_union_left]
  exact ⟨disjoint_range_holeCollar_outerCollar _ _ _ 0,
    disjoint_range_holeCollar_outerCollar _ _ _ 1⟩

theorem cover_collar (z : Pants) :
    (z : ℂ) ∈ interior (region centre holeRadius) ∨ z ∈ range collar := by
  rw [collar, BordismB.range_elimCollar, BordismB.range_elimCollar]
  rcases mem_interior_or_mem_range holeRadius_pos centre_lt centre_sep z
    with h | ⟨i, h⟩ | h
  · exact Or.inl h
  · fin_cases i
    · exact Or.inr (Or.inl (Or.inl h))
    · exact Or.inr (Or.inl (Or.inr h))
  · exact Or.inr (Or.inr h)

instance chartedSpace : ChartedSpace (EuclideanHalfSpace 2) Pants :=
  isPlanarCollar_collar.chartedSpace cover_collar

instance isManifold : IsManifold (𝓡∂ 2) ∞ Pants :=
  isPlanarCollar_collar.isManifold cover_collar

instance compactSpace : CompactSpace Pants :=
  isCompact_iff_compactSpace.1 (isCompact_region _ _)

theorem contMDiff_val : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ (Subtype.val : Pants → ℂ) :=
  isPlanarCollar_collar.contMDiff_subtypeVal cover_collar

theorem bijective_mfderiv_val (z : Pants) :
    Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) z) := by
  refine isPlanarCollar_collar.bijective_mfderiv_subtypeVal cover_collar ?_ z
  refine BordismB.bijective_mfderiv_of_inl_of_inr (fun p => ?_) fun p => ?_
  · exact ((Manifold.Orientation.preserves_prod_sum_iff _ _ _ _ _).2
      ⟨preserves_holeCollar holeRadius_pos centre_lt centre_sep 0,
        preserves_holeCollar holeRadius_pos centre_lt centre_sep 1⟩ p).bijective_mfderiv
  · exact (reverses_outerCollar holeRadius_pos centre_lt p).bijective_mfderiv

/-- The orientation of the plane on the surface. -/
def orientation : Manifold.Orientation (𝓡∂ 2) Pants :=
  planeOrientation.comap Subtype.val (contMDiff_val.of_le (by simp)) bijective_mfderiv_val

/-- The boundary is made of the three circles. -/
theorem mem_boundary_iff (z : Pants) :
    z ∈ (𝓡∂ 2).boundary Pants ↔
      ‖(z : ℂ)‖ = 1 ∨ ‖(z : ℂ)‖ = 1 / 6 ∨ ‖(z : ℂ) + 3 / 8‖ = 1 / 16 := by
  rw [isPlanarCollar_collar.boundary_eq cover_collar]
  have hr : ∀ i : Fin 2, 0 < holeRadius i := holeRadius_pos
  have h0 : ∀ w : Circle, ‖polar (0 : ℂ) (1 / 6) (0, w) - 0‖ = 1 / 6 := fun w => by
    rw [norm_polar_sub 0 (by norm_num), kappa_zero, mul_one]
  have h1 : ∀ w : Circle, ‖polar (-3 / 8 : ℂ) (1 / 16) (0, w) - (-3 / 8)‖ = 1 / 16 := fun w => by
    rw [norm_polar_sub (-3 / 8) (by norm_num), kappa_zero, mul_one]
  have hc : ∀ s : EuclideanHalfSpace 1, s.1 0 = 0 → halfLineCoord s = 0 := fun s hs => by
    simp [halfLineCoord, hs]
  constructor
  · rintro ⟨⟨s, (b | b) | b⟩, hs, rfl⟩
    · refine Or.inr (Or.inl ?_)
      change ‖polar (centre 0) (holeRadius 0) (halfLineCoord s, b)‖ = 1 / 6
      simpa [hc s hs, centre, holeRadius] using h0 b
    · refine Or.inr (Or.inr ?_)
      change ‖polar (centre 1) (holeRadius 1) (halfLineCoord s, b) + 3 / 8‖ = 1 / 16
      rw [hc s hs]
      have h := h1 b
      rw [neg_div, sub_neg_eq_add] at h
      simpa [centre, holeRadius, neg_div] using h
    · refine Or.inl ?_
      change ‖polar 0 1 (-halfLineCoord s, b)‖ = 1
      rw [hc s hs, neg_zero, norm_polar_zero_one, kappa_zero]
  · intro h
    have hz : (z : ℂ) ∉ openRegion centre holeRadius := by
      rintro ⟨ho, hi⟩
      rcases h with h | h | h
      · linarith
      · have := hi 0
        simp [centre, holeRadius] at this
        linarith
      · have := hi 1
        simp [centre, holeRadius, neg_div, sub_neg_eq_add] at this
        linarith
    have hs : (halfLineMk 0).1 0 = 0 := by simp [halfLineMk]
    have hh : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
    rcases mem_openRegion_or_of_mem_region hr z.2 with h' | ⟨i, w, h'⟩ | ⟨w, h'⟩
    · exact absurd h' hz
    · fin_cases i
      · refine ⟨(halfLineMk 0, Sum.inl (Sum.inl w)), hs, Subtype.ext ?_⟩
        change polar (centre 0) (holeRadius 0) (halfLineCoord (halfLineMk 0), w) = z
        rw [hh]
        exact h'
      · refine ⟨(halfLineMk 0, Sum.inl (Sum.inr w)), hs, Subtype.ext ?_⟩
        change polar (centre 1) (holeRadius 1) (halfLineCoord (halfLineMk 0), w) = z
        rw [hh]
        exact h'
    · refine ⟨(halfLineMk 0, Sum.inr w), hs, Subtype.ext ?_⟩
      change polar 0 1 (-halfLineCoord (halfLineMk 0), w) = z
      rw [hh, neg_zero]
      exact h'

/-- Two vectors of positive determinant at a point are the images of a positive basis. -/
theorem exists_basis (z : Pants) {u v : ℂ} (hd : 0 < u.re * v.im - u.im * v.re) :
    ∃ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) z),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) z)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (orientation.toFun z) ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) z (b 0) = u ∧
        mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) z (b 1) = v := by
  obtain ⟨A, hA, hA'⟩ := Manifold.Orientation.preserves_comap planeOrientation
    (Subtype.val : Pants → ℂ) (contMDiff_val.of_le (by simp)) bijective_mfderiv_val z
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ := A
  have hL : ∀ x, L x = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (Subtype.val : Pants → ℂ) z x := fun x => hA x
  have hli : LinearIndependent ℝ ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro a c h
    have h0 := congrArg Complex.re h
    have h1 := congrArg Complex.im h
    simp at h0 h1
    constructor
    · have : a * (u.re * v.im - u.im * v.re) = 0 := by linear_combination v.im * h0 - v.re * h1
      exact (mul_eq_zero.1 this).resolve_right hd.ne'
    · have : c * (u.re * v.im - u.im * v.re) = 0 := by linear_combination u.re * h1 - u.im * h0
      exact (mul_eq_zero.1 this).resolve_right hd.ne'
  let e : Basis (Fin 2) ℝ ℂ :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [Complex.finrank_real_complex])
  have he : ⇑e = ![u, v] := coe_basisOfLinearIndependentOfCardEqFinrank hli _
  let b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := e.map L.symm
  have hbi : ∀ i, L (b i) = ![u, v] i := fun i => by simp [b, he]
  refine ⟨b, ?_, (hL _).symm.trans (hbi 0), (hL _).symm.trans (hbi 1)⟩
  have hb : e.orientation = Complex.orientation := by
    rw [Complex.orientation, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply,
      Matrix.det_fin_two]
    simp [Basis.toMatrix_apply, he]
    linarith
  set σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))
  have key : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L
      (b.reindex σ.symm).orientation =
      _root_.Orientation.reindex ℝ ℂ σ.symm e.orientation := by
    rw [← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    refine Basis.eq_of_apply_eq fun i => ?_
    simp [b]
  have h2 : orientation.toFun z = (b.reindex σ.symm).orientation := by
    refine (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) L).injective ?_
    rw [key, hb]
    refine (_root_.Orientation.reindex ℝ ℂ
      (finCongr (Complex.finrank_real_complex.trans finrank_euclideanSpace_fin.symm).symm)
      ).injective ?_
    exact hA'
  rw [h2, Basis.orientation_reindex, ← _root_.Orientation.reindex_symm]
  exact (Equiv.apply_symm_apply _ _).symm

end Lasagna.PlanarPants

end
