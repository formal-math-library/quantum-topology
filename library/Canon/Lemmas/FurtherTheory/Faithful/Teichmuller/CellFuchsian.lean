/-
Smooth coordinates of the discrete faithful representations of a surface group in PGL₂(ℝ).
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.CellSpace
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.SmoothCoord
import Canon.Lemmas.FurtherTheory.HitchinProperties
import Canon.Lemmas.GarsideBaxter.Anosov.PositiveRep
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.CellContinuity
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Cell.ModelExists
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Orientation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Presentation
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Positivity.RankTwo
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Smooth coordinates of Fuchsian representations

For the group of a closed surface of genus at least two, the representations in `PGL₂(ℝ)` that are
faithful with discrete image are the positive ones.  The coordinates of the cell parametrise them,
up to conjugation, by a Euclidean space, smoothly in both directions.

## Main statements

* `FurtherTheory.Faithful.isPositiveRep_iff_isDiscreteFaithful`
* `FurtherTheory.Faithful.exists_smoothCellCoord`
-/

open FockGoncharov GarsideBaxter.HigherTeichmuller
open scoped ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {r : ℕ}

/-- The standard surface of genus `r + 2` has the group of the cell. -/
theorem nonempty_fundamentalGroup_mulEquiv_cellGroup (r : ℕ) :
    ∃ x₀ : Surface.standard (r + 2),
      Nonempty (FundamentalGroup (Surface.standard (r + 2)) x₀ ≃* CellGroup r) := by
  have hS : Surface.IsOfType (Surface.standard (r + 2)) (r + 2) 0 0 :=
    Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)
  have : ConnectedSpace (Surface.standard (r + 2)) := hS.connectedSpace
  obtain ⟨x₀⟩ : Nonempty (Surface.standard (r + 2)) := inferInstance
  exact ⟨x₀, nonempty_fundamentalGroup_mulEquiv_symmetricWord hS (n := 2 * r + 3) (by omega) x₀⟩

/-- The group of the cell is torsion-free. -/
instance isMulTorsionFree_cellGroup (r : ℕ) : IsMulTorsionFree (CellGroup r) := by
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨e⟩ := nonempty_presentedGroup_symmetricWord_mulEquiv (r + 2)
  exact Hyperbolic.FuchsianSurface.isMulTorsionFree_of_injective M.hol M.isDiscreteFaithful.1
    fun x n hn hx => (map_eq_one_iff e e.injective).1 <|
      Surface.eq_one_of_pow_eq_one_surfaceRelator (by omega) hn (by rw [← map_pow, hx, map_one])

/-- A discrete faithful representation of the group of the cell is cocompact. -/
theorem isCocompactRep_cellGroup {ρ : CellGroup r →* PSL(2, ℝ)} (h : IsDiscreteFaithful ρ) :
    IsCocompactRep ρ := by
  obtain ⟨x₀, ⟨e⟩⟩ := nonempty_fundamentalGroup_mulEquiv_cellGroup r
  have := e.injective.isMulTorsionFree e.toMonoidHom
  obtain ⟨hi, hd⟩ := isDiscreteFaithful_comp_mulEquiv h e
  obtain ⟨C, hC, hcov⟩ := GarsideBaxter.Fuchsian.exists_isCompact_cover_of_surface
    (Surface.isOfType_of_homeomorph_standard (Homeomorph.refl _)) (by omega) x₀ _ hi hd
  refine ⟨C, hC, fun a => ?_⟩
  obtain ⟨γ, M, c, hc, hM, rfl⟩ := hcov a
  exact ⟨e γ, M, hM, by rwa [inv_mul_cancel_left]⟩

/-- A discrete faithful representation in `PGL₂(ℝ)` has values in `PSL₂(ℝ)`. -/
theorem exists_pslToPGL_comp_eq_cellGroup {ρ : CellGroup r →* RealPGL 2}
    (h : IsDiscreteFaithful ρ) :
    ∃ ρ' : CellGroup r →* PSL(2, ℝ), pslToPGL.comp ρ' = ρ ∧ IsDiscreteFaithful ρ' := by
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨e⟩ := nonempty_presentedGroup_symmetricWord_mulEquiv (r + 2)
  exact exists_pslToPGL_comp_eq_of_mulEquiv (by omega) e ρ h M.hol M.isDiscreteFaithful

/-- A discrete faithful representation in `PSL₂(ℝ)` is positive. -/
theorem isPositiveRep_pslToPGL_comp (M : PolygonModel r) {ρ : CellGroup r →* PSL(2, ℝ)}
    (h : IsDiscreteFaithful ρ) : IsPositiveRep M.hol (pslToPGL.comp ρ) := by
  rw [isPositiveRep_congr M.isDiscreteFaithful (isCocompactRep_cellGroup M.isDiscreteFaithful)
    h (isCocompactRep_cellGroup h)]
  exact isPositiveRep_self ρ

/-- **In `PGL₂(ℝ)` the positive representations are the discrete faithful ones.** -/
theorem isPositiveRep_iff_isDiscreteFaithful (M : PolygonModel r) {ρ : CellGroup r →* RealPGL 2} :
    IsPositiveRep M.hol ρ ↔ IsDiscreteFaithful ρ := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_cellGroup M.isDiscreteFaithful
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact isDiscreteFaithful_of_isBorelAnosov le_rfl
      (GarsideBaxter.Anosov.isBorelAnosov_of_isPositiveRep M.isDiscreteFaithful hC hcov
        (Set.finite_range _) (PresentedGroup.closure_range_of _) h)
  · obtain ⟨ρ', rfl, h'⟩ := exists_pslToPGL_comp_eq_cellGroup h
    exact isPositiveRep_pslToPGL_comp M h'

/-- The representations of the cell are positive. -/
theorem isPositiveRep_cellHom {m : ℕ} (hm : 2 ≤ m) (M : PolygonModel r) (c : CellParam r m) :
    IsPositiveRep M.hol (cellHom c) := by
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_cellGroup M.isDiscreteFaithful
  obtain ⟨e⟩ := nonempty_cellParam_homeomorph (r := r) hm
  have : ConnectedSpace (CellParam r m) := e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨coord, -, -, hright, -⟩ := exists_cellCoord (M := M) (m := m) (by omega) hC hcov
    fun γ h => (isOfFinOrder_iff_eq_one γ).1 h
  have h₀ : IsPositiveRep M.hol (fuchsianLift m (pslToPGL.comp M.hol)) :=
    isPositiveRep_fuchsianLift m M.hol
  obtain ⟨g, hg⟩ := hright ⟨_, _, h₀, rfl⟩
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  refine forall_of_isClopen ⟨isClosed_setOf_isPositiveRep M.isDiscreteFaithful hC hcov,
    isOpen_setOf_isPositiveRep M.isDiscreteFaithful hC hcov⟩ cellHom (continuous_cellHom (by omega))
      (c₀ := coord ⟨_, _, h₀, rfl⟩) (IsPositiveRep.conj h₀ A⁻¹ fun γ => ?_) c
  simp [show fuchsianLift m (pslToPGL.comp M.hol) γ = _ from hg γ, mul_assoc]

/-- **Smooth coordinates of the discrete faithful representations in `PGL₂(ℝ)`**: they are, up to
conjugation, a smooth family `Φ` over a Euclidean space, and the parameter `Θ` is a smooth function
of the representation. -/
theorem exists_smoothCellCoord (r : ℕ) :
    ∃ (N : ℕ) (Φ : EuclideanSpace ℝ (Fin N) → CellGroup r →* RealPGL 2)
      (Θ : (CellGroup r →* RealPGL 2) → EuclideanSpace ℝ (Fin N)),
      (∀ w, IsDiscreteFaithful (Φ w)) ∧
      (∀ γ, SmoothClassOn Set.univ Set.univ fun w => pglHom (Φ w) γ) ∧
      (∀ ρ, IsDiscreteFaithful ρ → ∃ g : RealPGL 2, ∀ γ, ρ γ = g * Φ (Θ ρ) γ * g⁻¹) ∧
      (∀ ρ ρ', IsDiscreteFaithful ρ → IsDiscreteFaithful ρ' →
        (∃ g : RealPGL 2, ∀ γ, ρ' γ = g * ρ γ * g⁻¹) → Θ ρ' = Θ ρ) ∧
      (∀ w, Θ (Φ w) = w) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E} {z : E}
        (f : E → CellGroup r →* RealPGL 2), (∀ y, IsDiscreteFaithful (f y)) → z ∈ R →
        (∀ γ, SmoothClassOn R {z} fun y => pglHom (f y) γ) →
        ∃ T : E → EuclideanSpace ℝ (Fin N), ContDiffAt ℝ ∞ T z ∧
          ∀ᶠ y in 𝓝[R] z, Θ (f y) = T y := by
  classical
  obtain ⟨M⟩ := nonempty_polygonModel r
  obtain ⟨C, hC, hcov⟩ := isCocompactRep_cellGroup M.isDiscreteFaithful
  have htf : ∀ γ : CellGroup r, IsOfFinOrder γ → γ = 1 := fun γ h =>
    (isOfFinOrder_iff_eq_one γ).1 h
  obtain ⟨N, c, p, hc, hc', hp, hcp, hpc⟩ := exists_cellParam_chart r 2
  let coord (ρ : CellGroup r →* RealPGL 2) (h : IsPositiveRep M.hol ρ) : CellParam r 2 :=
    cellCoord two_pos hC hcov htf ⟨ρ, ρ, h, rfl⟩
  let Θ (ρ : CellGroup r →* RealPGL 2) : EuclideanSpace ℝ (Fin N) :=
    if h : IsPositiveRep M.hol ρ then p ((coord ρ h).1.1, (coord ρ h).2) else 0
  have hΘ : ∀ ρ (h : IsPositiveRep M.hol ρ), Θ ρ = p ((coord ρ h).1.1, (coord ρ h).2) :=
    fun ρ h => dif_pos h
  have hpos := fun w => isPositiveRep_cellHom le_rfl M (c w)
  refine ⟨N, fun w => cellHom (c w), Θ,
    fun w => (isPositiveRep_iff_isDiscreteFaithful M).1 (hpos w),
    fun γ => smoothClassOn_cellHom (fun _ _ => hc.contDiffAt) (fun _ _ => hc'.contDiffAt)
      subset_rfl γ, fun ρ h => ?_, fun ρ ρ' h h' hg => ?_, fun w => ?_, ?_⟩
  · rw [← isPositiveRep_iff_isDiscreteFaithful M] at h
    simp only [hΘ ρ h, hcp]
    exact exists_conj_cellCoord two_pos hC hcov htf ⟨ρ, ρ, h, rfl⟩
  · rw [← isPositiveRep_iff_isDiscreteFaithful M] at h h'
    have e : coord ρ' h' = coord ρ h := cellCoord_conj two_pos hC hcov htf _ _ hg
    rw [hΘ ρ h, hΘ ρ' h', e]
  · have e : coord _ (hpos w) = c w := cellCoord_cellHom two_pos hC hcov htf _ (hpos w)
    rw [hΘ _ (hpos w), e, hpc]
  · intro E _ _ R z f hf hz hs
    replace hf := fun y => (isPositiveRep_iff_isDiscreteFaithful M).2 (hf y)
    let F (y : E) : RepSubspace (IsPositiveRep (m := 2) M.hol) := ⟨f y, f y, hf y, rfl⟩
    have hF : ∀ y, readHom M (F y) = f y := fun y => DFunLike.coe_injective (coe_readHom M (F y))
    have hΨ : ∀ y, IsPositiveMapOf M.hol (f y) (readMap M (F y)) := fun y =>
      hF y ▸ isPositiveMapOf_readMap M (F y)
    obtain ⟨T, hT, hTe⟩ := exists_contDiffAt_readCoord hΨ hs hz hC hcov htf
    obtain ⟨T', hT', hTe'⟩ := exists_contDiffAt_twistCoord hΨ hs hz hC hcov htf
    have e : ∀ᶠ y in 𝓝[R] z, ((coord (f y) (hf y)).1.1, (coord (f y) (hf y)).2) = (T y, T' y) := by
      filter_upwards [hTe, hTe'] with y hy hy'
      rw [← hF y] at hy hy'
      exact Prod.ext hy hy'
    refine ⟨fun y => p (T y, T' y), ContDiffAt.comp z ?_ (hT.prodMk hT'), ?_⟩
    · rw [← e.self_of_nhdsWithin hz]
      exact hp _
    · filter_upwards [e] with y hy
      rw [hΘ _ (hf y), hy]

end FurtherTheory.Faithful
