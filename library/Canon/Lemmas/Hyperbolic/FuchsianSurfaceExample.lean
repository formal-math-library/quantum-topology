/-
A closed surface group of every genus at least two as a Fuchsian group of hyperbolic space.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.Hyperbolic.CocompactSurfaceRep
import Canon.Lemmas.Hyperbolic.FuchsianShearBend
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Hyperbolic.Manifold
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Model.Surface
import Canon.Lemmas.Surface.SurfaceGroupCentre

/-!
# Fuchsian surface groups

For every `g ≥ 2` there is a group of orientation-preserving isometries of hyperbolic 3-space,
isomorphic to the group of the closed surface of genus `g`, which acts freely and properly
discontinuously, leaves the vertical plane over the real axis invariant, has a bounded part of
that plane meeting all orbits, and whose orbit of `(0, 1)` accumulates at infinity exactly at the
real axis with `∞`.  The representation is that of the symmetric polygon.

## Main results

* `Hyperbolic.FuchsianSurface.exists_surfaceGroup`: the group of isometries.
-/

open Filter Topology Matrix Set
open scoped MatrixGroups UpperHalfPlane OnePoint

noncomputable section

namespace Hyperbolic.FuchsianSurface

/-- A matrix of `SL(2, ℝ)` as an isometry of hyperbolic 3-space. -/
def planeIsometry : SL(2, ℝ) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
  moebius.comp (Matrix.SpecialLinearGroup.map Complex.ofRealHom)

/-- On the vertical plane the isometry is the Möbius transformation. -/
theorem planeIsometry_verticalPlane (M : SL(2, ℝ)) (z : ℍ) :
    planeIsometry M (Pleated.verticalPlane z) = Pleated.verticalPlane (M • z) :=
  (Pleated.verticalPlane_sl2_smul M z).symm

/-- The kernel is the centre. -/
theorem planeIsometry_eq_one_iff (M : SL(2, ℝ)) :
    planeIsometry M = 1 ↔ (M : PSL(2, ℝ)) = 1 := by
  rw [planeIsometry, MonoidHom.comp_apply, moebius_eq_one_iff, QuotientGroup.eq_one_iff,
    Matrix.SpecialLinearGroup.mem_center_iff]
  have hmap : ∀ N : SL(2, ℝ), Function.Injective
      (Matrix.SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom) := fun _ x y h =>
    Subtype.ext (Matrix.ext fun i j => Complex.ofReal_injective
      (congrArg (fun N : SL(2, ℂ) => N i j) h))
  have hneg : Matrix.SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom (-1) = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← map_one (Matrix.SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom), (hmap M).eq_iff,
    map_one, ← hneg, (hmap M).eq_iff]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨1, by simp, by simp⟩
    · exact ⟨-1, by simp, by simp [← Matrix.diagonal_neg]⟩
  · rintro ⟨r, hr, hM⟩
    rcases sq_eq_one_iff.1 (by simpa using hr : r ^ 2 = 1) with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa using hM.symm))
    · exact Or.inr (Subtype.ext (by simpa [← Matrix.diagonal_neg] using hM.symm))

/-- If a compact set of matrices meets every coset of a group, the orbit of `(0, 1)` in the vertical
plane accumulates at every point of the real axis and at `∞`. -/
theorem neBot_idealNhds_of_cover {Γ : Subgroup SL(2, ℝ)} {C : Set SL(2, ℝ)} (hC : IsCompact C)
    (hcover : ∀ e : SL(2, ℝ), ∃ M ∈ Γ, ∃ c ∈ C, e = M * c) (x : OnePoint ℝ) :
    (idealNhds (x.map (↑)) ⊓ 𝓟 (range fun f : Γ.map planeIsometry =>
      (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Pleated.verticalPlane UpperHalfPlane.I))).NeBot := by
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn (f := fun c : SL(2, ℝ) =>
    dist UpperHalfPlane.I (c • UpperHalfPlane.I))
    (continuous_const.dist (continuous_id.smul continuous_const)).continuousOn
  -- a sequence of orbit points at bounded distance from any given sequence
  have hnear : ∀ z : ℕ → ℍ, ∃ w : ℕ → ℍ, (∀ k, dist (w k) (z k) ≤ D) ∧
      ∀ k, Pleated.verticalPlane (w k) ∈ range fun f : Γ.map planeIsometry =>
        (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Pleated.verticalPlane UpperHalfPlane.I) := by
    intro z
    have : ∀ k, ∃ w : ℍ, dist w (z k) ≤ D ∧ Pleated.verticalPlane w ∈
        range fun f : Γ.map planeIsometry =>
          (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Pleated.verticalPlane UpperHalfPlane.I) := by
      intro k
      obtain ⟨e, he⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I (z k)
      obtain ⟨M, hM, c, hc, rfl⟩ := hcover e
      refine ⟨M • UpperHalfPlane.I, ?_, ⟨⟨_, M, hM, rfl⟩, planeIsometry_verticalPlane M _⟩⟩
      rw [← he, mul_smul, dist_smul]
      exact (le_abs_self _).trans (hD c hc)
    choose w hw hw' using this
    exact ⟨w, hw, hw'⟩
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨w, hw, hw'⟩ := hnear fun k => ⟨⟨0, (k : ℝ) + 1⟩, show (0 : ℝ) < k + 1 by positivity⟩
    refine neBot_of_le (f := map (Pleated.verticalPlane ∘ w) atTop)
      (le_inf ?_ (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hw'))))
    rw [OnePoint.map_infty]
    refine Pleated.tendsto_verticalPlane_idealNhds_infty (tendsto_atTop_mono
      (f := fun k : ℕ => ((k : ℝ) + 1) / Real.exp D) (fun k => ?_) ?_)
    · refine le_trans ?_ (UpperHalfPlane.im_div_exp_dist_le
        ⟨⟨0, (k : ℝ) + 1⟩, show (0 : ℝ) < k + 1 by positivity⟩ (w k))
      rw [dist_comm]
      show ((k : ℝ) + 1) / Real.exp D ≤ ((k : ℝ) + 1) / _
      gcongr
      exact hw k
    · exact Tendsto.atTop_div_const (Real.exp_pos D)
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  | coe a =>
    obtain ⟨w, hw, hw'⟩ := hnear fun k =>
      ⟨⟨a, 1 / ((k : ℝ) + 1)⟩, show (0 : ℝ) < 1 / (k + 1) by positivity⟩
    refine neBot_of_le (f := map (Pleated.verticalPlane ∘ w) atTop)
      (le_inf ?_ (le_principal_iff.2 (mem_map.2 (Eventually.of_forall hw'))))
    rw [OnePoint.map_some]
    refine Pleated.tendsto_verticalPlane_idealNhds_coe ?_
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun k : ℕ => 1 / ((k : ℝ) + 1) * (Real.exp D - 1) +
      1 / ((k : ℝ) + 1)) (fun _ => dist_nonneg) (fun k => ?_) ?_
    · refine (dist_triangle _ (⟨a, 1 / ((k : ℝ) + 1)⟩ : ℂ) _).trans (add_le_add ?_ (le_of_eq ?_))
      · refine (UpperHalfPlane.dist_coe_le (w k)
          ⟨⟨a, 1 / ((k : ℝ) + 1)⟩, show (0 : ℝ) < 1 / (k + 1) by positivity⟩).trans ?_
        show 1 / ((k : ℝ) + 1) * _ ≤ _
        gcongr
        exact hw k
      · rw [Complex.dist_of_re_eq (by simp), Real.dist_eq]
        simp only [Complex.ofReal_im, sub_zero]
        exact abs_of_pos (by positivity)
    · simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
        (Real.exp D - 1)).add tendsto_one_div_add_atTop_nhds_zero_nat

/-- An orbit of the vertical plane does not accumulate off the real axis. -/
theorem mem_range_of_neBot_idealNhds {Γ : Subgroup SL(2, ℝ)} {w : OnePoint ℂ}
    (h : (idealNhds w ⊓ 𝓟 (range fun f : Γ.map planeIsometry =>
      (f : UpperHalfSpace ≃ᵢ UpperHalfSpace) (Pleated.verticalPlane UpperHalfPlane.I))).NeBot) :
    w ∈ range (OnePoint.map ((↑) : ℝ → ℂ)) := by
  induction w using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe b =>
    by_cases hb : b.im = 0
    · exact ⟨(b.re : OnePoint ℝ), by simp [Complex.ext_iff, hb]⟩
    exfalso
    have hev : ∀ᶠ p in idealNhds (b : OnePoint ℂ), p.z.im ≠ 0 :=
      (((Complex.continuous_im.comp continuous_fst).tendsto (b, (0 : ℝ))).comp
        (tendsto_idealNhds_coe_iff.1 tendsto_id)).eventually_ne hb
    refine (inf_principal_eq_bot.2 ?_ : _ = ⊥) ▸ h |>.ne rfl
    filter_upwards [hev] with p hp
    rintro ⟨⟨_, M, hM, rfl⟩, rfl⟩
    apply hp
    show (planeIsometry M (Pleated.verticalPlane UpperHalfPlane.I)).z.im = 0
    rw [planeIsometry_verticalPlane]
    simp [Pleated.verticalPlane]

/-- **A closed surface group as a Fuchsian group.**  For every genus at least two: the group, its
action on hyperbolic space, a bounded part of the invariant plane that meets all orbits of the
plane, and the extended real axis as the set of accumulation points of an orbit at infinity. -/
theorem exists_surfaceGroup {g : ℕ} (hg : 2 ≤ g) :
    ∃ H : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace),
      Nonempty (H ≃* SurfaceGroup g) ∧
      H ≤ orientationPreserving ∧
      (∀ f ∈ H, ∃ A : SpecialLinearGroup (Fin 2) ℂ, (∀ i j, (A i j).im = 0) ∧ moebius A = f) ∧
      (∀ f ∈ H, ∀ p : UpperHalfSpace, f p = p → f = 1) ∧
      (∀ (c : UpperHalfSpace) (r : ℝ), {f : UpperHalfSpace ≃ᵢ UpperHalfSpace |
        f ∈ H ∧ (f '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite) ∧
      (∃ R : ℝ, ∀ z : ℍ, ∃ f ∈ H, dist (f (Pleated.verticalPlane UpperHalfPlane.I))
        (Pleated.verticalPlane z) ≤ R) ∧
      ∀ w : OnePoint ℂ, (idealNhds w ⊓ 𝓟 (range fun f : H =>
        (f : UpperHalfSpace ≃ᵢ UpperHalfSpace)
          (Pleated.verticalPlane UpperHalfPlane.I))).NeBot ↔
        w ∈ range (OnePoint.map ((↑) : ℝ → ℂ)) := by
  obtain ⟨ρ, hinj, hdisc, C, hC, hcov⟩ := exists_cocompact_rep hg
  set Γ := ρ.range.comap (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) with hΓ
  have : DiscreteTopology Γ := GarsideBaxter.Fuchsian.discreteTopology_comap_mk ρ.range
  have hcover : ∀ e : SL(2, ℝ), ∃ M ∈ Γ, ∃ c ∈ C, e = M * c := fun e => by
    obtain ⟨γ, M, c, hc, hM, he⟩ := hcov e
    exact ⟨M, ⟨γ, hM.symm⟩, c, hc, he⟩
  -- the isometries of the classes
  let ι : PSL(2, ℝ) →* (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    QuotientGroup.lift _ planeIsometry fun M hM =>
      MonoidHom.mem_ker.2 ((planeIsometry_eq_one_iff M).2 ((QuotientGroup.eq_one_iff M).2 hM))
  have hι : Function.Injective ι := (injective_iff_map_eq_one ι).2 fun m hm => by
    obtain ⟨M, rfl⟩ := QuotientGroup.mk_surjective m
    exact (planeIsometry_eq_one_iff M).1 hm
  have hH : (ι.comp ρ).range = Γ.map planeIsometry := by
    ext f
    constructor
    · rintro ⟨γ, rfl⟩
      obtain ⟨M, hM⟩ := QuotientGroup.mk_surjective (ρ γ)
      exact ⟨M, ⟨γ, hM.symm⟩, by simp [← hM, ι]⟩
    · rintro ⟨M, ⟨γ, hγ⟩, rfl⟩
      exact ⟨γ, by simp [hγ, ι]⟩
  refine ⟨Γ.map planeIsometry, ⟨(MulEquiv.subgroupCongr hH.symm).trans
    ((MonoidHom.ofInjective (f := ι.comp ρ) (hι.comp hinj)).symm.trans ?_)⟩, ?_, ?_, ?_, ?_, ?_,
    fun w => ⟨
      mem_range_of_neBot_idealNhds, ?_⟩⟩
  · exact QuotientGroup.congr _ _ (MulEquiv.refl _) (by
      simp [Surface.surfaceRelator, SurfaceGroup.relator,
        commutatorElement_def])
  · rintro _ ⟨M, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨M, -, rfl⟩
    exact ⟨Matrix.SpecialLinearGroup.map Complex.ofRealHom M,
      fun i j => Complex.ofReal_im (M i j), rfl⟩
  · rintro _ ⟨M, ⟨γ, hγ⟩, rfl⟩ p hp
    rcases (UpperHalfSpace.exists_smul_eq_self_iff _).1 ⟨p, hp⟩ with h | h | ⟨-, htr⟩
    · exact (moebius_eq_one_iff _).2 (Or.inl h)
    · exact (moebius_eq_one_iff _).2 (Or.inr h)
    refine (planeIsometry_eq_one_iff M).2 ?_
    have htr' : (M 0 0 + M 1 1) ^ 2 < 4 := by
      have : |M 0 0 + M 1 1| < 2 := by simpa using htr
      nlinarith [abs_lt.1 this]
    obtain ⟨z, hz⟩ := Teichmuller.exists_fix_of_trace_sq_lt M htr'
    obtain ⟨n, hn, hpow⟩ := Teichmuller.exists_pow_eq_one_of_fix Γ M ⟨γ, hγ⟩ z hz
    have hγ1 : γ = 1 := Surface.eq_one_of_pow_eq_one_surfaceRelator hg hn (hinj (by
      rw [map_pow, hγ, map_one]
      change (M : PSL(2, ℝ)) ^ n = 1
      rw [← QuotientGroup.mk_pow, hpow, QuotientGroup.mk_one]))
    rw [hγ1, map_one] at hγ
    exact hγ.symm
  · intro c r
    rw [planeIsometry, ← Subgroup.map_map]
    refine (discreteTopology_iff_finite_closedBall_inter _).1 ?_ c r
    have hcont : Continuous (Matrix.SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom) :=
      (continuous_subtype_val.matrix_map Complex.continuous_ofReal).subtype_mk _
    have hemb : IsEmbedding (Matrix.SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom) :=
      .of_comp hcont continuous_subtype_val
        ((IsEmbedding.piMap fun _ => IsEmbedding.piMap fun _ =>
          Complex.isometry_ofReal.isEmbedding).comp IsEmbedding.subtypeVal)
    exact (hemb.homeomorphImage (Γ : Set SL(2, ℝ))).discreteTopology
  · obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn (f := fun c : SL(2, ℝ) =>
      dist (Pleated.verticalPlane UpperHalfPlane.I)
        (planeIsometry c (Pleated.verticalPlane UpperHalfPlane.I)))
      (Continuous.continuousOn (by
        have : Continuous Pleated.verticalPlane :=
          ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_re).prodMk
            UpperHalfPlane.continuous_im).subtype_mk _
        simp only [planeIsometry_verticalPlane]
        exact continuous_const.dist (this.comp (continuous_id.smul continuous_const))))
    refine ⟨D, fun z => ?_⟩
    obtain ⟨e, he⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I z
    obtain ⟨M, hM, c, hc, rfl⟩ := hcover e
    refine ⟨_, ⟨M, hM, rfl⟩, ?_⟩
    rw [← he, mul_smul, ← planeIsometry_verticalPlane M, ← planeIsometry_verticalPlane c,
      IsometryEquiv.dist_eq]
    exact (le_abs_self _).trans (hD c hc)
  · rintro ⟨x, rfl⟩
    exact neBot_idealNhds_of_cover hC hcover x

end Hyperbolic.FuchsianSurface
