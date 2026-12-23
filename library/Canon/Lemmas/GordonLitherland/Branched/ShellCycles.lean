/-
Cycles of the cut ball outside a radial bound.
-/
import Canon.Lemmas.GordonLitherland.Branched.CutBall
import Canon.Lemmas.SingularHomology.ChainHom
import Canon.Lemmas.SingularHomology.LoopSimplex
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.AlgebraicTopology.ChainPush

/-!
# Cycles of the cut ball outside a radial bound

Let `k` be a radial bound below the cut.  The part of the cut ball beyond `k` is deformed along
radii onto a section over the three-sphere, so its one- and two-cycles bound in it.

## Main results

* `Knot.GordonLitherland.IsDepth.exists_boundary_eq_of_shell`
-/

open scoped Manifold ContDiff
open Set Metric AlgebraicTopology CategoryTheory

noncomputable section

namespace Knot.GordonLitherland

/-- The part of the cut ball beyond the radial bound `k`. -/
def shell (F : Set E3) (f : E3 → ℝ) (k : E4 → ℝ) : Set E4 :=
  {y | y ∈ cutBall F f ∧ y ≠ 0 ∧ k (‖y‖⁻¹ • y) < ‖y‖}

namespace IsDepth

variable {F C : Set E3} {f : E3 → ℝ}

/-- A point of a ray is in the shell when it is beyond the bound and short of the cut. -/
theorem smul_mem_shell (h : IsDepth F C f) {k : E4 → ℝ} {u : E4} (hu : ‖u‖ = 1) {ρ : ℝ}
    (hk : k u < ρ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hF : ∀ x ∈ F, (stereoInv x : E4) = u → ρ < 1 - f x) : ρ • u ∈ shell F f k := by
  have hn : ‖ρ • u‖ = ρ := by rw [norm_smul, Real.norm_of_nonneg hρ.le, hu, mul_one]
  refine ⟨⟨mem_closedBall_zero_iff.2 (hn.symm ▸ hρ1), fun hc => ?_⟩, fun h0 => ?_, ?_⟩
  · obtain ⟨x, hx, h1, -, he⟩ := h.mem_cutSet_iff.1 hc
    rw [hn] at he h1
    exact (hF x hx (smul_right_injective E4 hρ.ne' he).symm).not_ge h1
  · rw [h0, norm_zero] at hn
    exact hρ.ne hn
  · rwa [hn, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]

/-- **Cycles of the shell bound.**  If the bound lies below the cut, every cycle of dimension `1`
or `2` in the part of the cut ball beyond it is a boundary there. -/
theorem exists_boundary_eq_of_shell (h : IsDepth F C f) (hF : IsCompact F) {k : E4 → ℝ}
    (hkc : ContinuousOn k (sphere 0 1)) (hk0 : ∀ u ∈ sphere (0 : E4) 1, 0 ≤ k u)
    (hk1 : ∀ u ∈ sphere (0 : E4) 1, k u < 1) (hkF : ∀ x ∈ F, k (stereoInv x) < 1 - f x) {d : ℕ}
    (hd : d ≠ 0) (hd3 : d ≠ 3) {c : singularChain E4 d}
    (hc : c ∈ singularChainsIn E4 (shell F f k) d) (hc0 : singularChainBoundary E4 d c = 0) :
    ∃ w ∈ singularChainsIn E4 (shell F f k) (d + 1), singularChainBoundary E4 (d + 1) w = c := by
  -- a constant gap between the bound and the cut
  obtain ⟨δ₁, hδ₁, hδ₁k⟩ := (isCompact_sphere (0 : E4) 1).exists_forall_le'
    (f := fun u => 1 - k u) (continuousOn_const.sub hkc) (a := 0) fun u hu => sub_pos.2 (hk1 u hu)
  have hσ : Continuous fun x : E3 => k (stereoInv x : E4) :=
    hkc.comp_continuous (continuous_subtype_val.comp continuous_stereoInv) fun x => (stereoInv x).2
  obtain ⟨δ₂, hδ₂, hδ₂k⟩ := hF.exists_forall_le' (f := fun x => 1 - f x - k (stereoInv x))
    ((continuous_const.sub h.continuous).sub hσ).continuousOn (a := 0)
    fun x hx => sub_pos.2 (hkF x hx)
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₁ ∧ δ < δ₂ :=
    ⟨min δ₁ (δ₂ / 2), by positivity, min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩
  -- the section and the projection
  have hmem : ∀ {u : E4}, ‖u‖ = 1 → ∀ ρ, k u < ρ → ρ ≤ 1 →
      (∀ x ∈ F, (stereoInv x : E4) = u → ρ < 1 - f x) → ρ • u ∈ shell F f k := fun hu ρ h1 h2 h3 =>
    h.smul_mem_shell hu h1 ((hk0 _ (mem_sphere_zero_iff_norm.2 hu)).trans_lt h1) h2 h3
  have hsec : ∀ u : E4, ‖u‖ = 1 → k u + δ ≤ 1 ∧
      ∀ x ∈ F, (stereoInv x : E4) = u → k u + δ < 1 - f x := fun u hu =>
    ⟨by linarith [hδ₁k u (mem_sphere_zero_iff_norm.2 hu)], fun x hx he => by
      rw [← he]; linarith [hδ₂k x hx]⟩
  let s : C(sphere (0 : E4) 1, shell F f k) :=
    ⟨fun u => ⟨(k u + δ) • (u : E4), hmem (mem_sphere_zero_iff_norm.1 u.2) _ (by linarith)
        (hsec u (mem_sphere_zero_iff_norm.1 u.2)).1 (hsec u (mem_sphere_zero_iff_norm.1 u.2)).2⟩,
      (((hkc.comp_continuous continuous_subtype_val fun u => u.2).add continuous_const).smul
        continuous_subtype_val).subtype_mk _⟩
  have hdir : Continuous fun y : shell F f k => ‖(y : E4)‖⁻¹ • (y : E4) :=
    ((continuous_norm.comp continuous_subtype_val).inv₀
      fun y => norm_ne_zero_iff.2 y.2.2.1).smul continuous_subtype_val
  have hdir1 : ∀ y : shell F f k, ‖‖(y : E4)‖⁻¹ • (y : E4)‖ = 1 := fun y => by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 y.2.2.1)]
  let r : C(shell F f k, sphere (0 : E4) 1) :=
    ⟨fun y => ⟨_, mem_sphere_zero_iff_norm.2 (hdir1 y)⟩, hdir.subtype_mk _⟩
  have hHmem : ∀ p : unitInterval × shell F f k,
      ((1 - (p.1 : ℝ)) * (k (r p.2) + δ) + p.1 * ‖(p.2 : E4)‖) • (r p.2 : E4) ∈ shell F f k := by
    intro p
    obtain ⟨⟨t, ht⟩, y⟩ := p
    obtain ⟨⟨hyb, hyc⟩, hy0, hyk⟩ := y.2
    obtain ⟨hs1, hs2⟩ := hsec _ (hdir1 y)
    rw [mem_closedBall_zero_iff] at hyb
    refine hmem (hdir1 y) _ ?_ ?_ fun x hx he => ?_
    · show k (‖(y : E4)‖⁻¹ • (y : E4)) <
          (1 - t) * (k (‖(y : E4)‖⁻¹ • (y : E4)) + δ) + t * ‖(y : E4)‖
      rcases ht.1.eq_or_lt with rfl | ht0
      · simpa using hδ
      · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) hδ.le, mul_lt_mul_of_pos_left hyk ht0]
    · show (1 - t) * (k (‖(y : E4)‖⁻¹ • (y : E4)) + δ) + t * ‖(y : E4)‖ ≤ 1
      nlinarith [mul_le_mul_of_nonneg_left hs1 (sub_nonneg.2 ht.2),
        mul_le_mul_of_nonneg_left hyb ht.1]
    · have hlt : ‖(y : E4)‖ < 1 - f x := lt_of_not_ge fun hge => hyc
        (h.mem_cutSet_iff.2 ⟨x, hx, hge, hyb, by
          rw [he, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hy0), one_smul]⟩)
      show (1 - t) * (k (‖(y : E4)‖⁻¹ • (y : E4)) + δ) + t * ‖(y : E4)‖ < 1 - f x
      rcases ht.1.eq_or_lt with rfl | ht0
      · simpa using hs2 x hx he
      · nlinarith [mul_le_mul_of_nonneg_left (hs2 x hx he).le (sub_nonneg.2 ht.2),
          mul_lt_mul_of_pos_left hlt ht0]
  have hsr : (s.comp r).Homotopic (ContinuousMap.id _) :=
    ⟨{toFun := fun p => ⟨_, hHmem p⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ hHmem
        have hr : Continuous fun p : unitInterval × shell F f k => (r p.2 : E4) :=
          hdir.comp continuous_snd
        have hkr : Continuous fun p : unitInterval × shell F f k => k (r p.2) :=
          hkc.comp_continuous hr fun p => (r p.2).2
        have ht : Continuous fun p : unitInterval × shell F f k => ((p.1 : ℝ)) :=
          continuous_subtype_val.comp continuous_fst
        exact (((continuous_const.sub ht).mul (hkr.add continuous_const)).add
          (ht.mul (continuous_norm.comp (continuous_subtype_val.comp continuous_snd)))).smul hr
      map_zero_left := fun y => Subtype.ext (by simp [s])
      map_one_left := fun y => Subtype.ext (by
        simp [r, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 y.2.2.1)]) }⟩
  -- cycles of the shell vanish in homology
  rw [singularChainsIn_eq_range_singularChainPush] at hc
  obtain ⟨z, rfl⟩ := hc
  have hz : singularChainBoundary (shell F f k) d z = 0 := by
    refine singularChainPush_injective (d - 1)
      (f := (ContinuousMap.id E4).restrict (shell F f k)) Subtype.val_injective ?_
    rw [map_zero, ← hc0]
    exact (singularChainBoundary_singularChainPush _ _ _).symm
  have : Subsingleton ((singularChainComplexB ℤ (sphere (0 : E4) 1)).homology d) :=
    subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ))
    (k := d) (d := 3) hd hd3
  have hzero : cycleClass ℤ (singularChainComplexB ℤ (shell F f k)) d
      ((singularChainLinearEquivFinsupp ℤ (shell F f k) d).symm z) = 0 := by
    set x := cycleClass ℤ (singularChainComplexB ℤ (shell F f k)) d
      ((singularChainLinearEquivFinsupp ℤ (shell F f k) d).symm z)
    have h1 := congrArg (fun m => m.hom x) (homologyMap_singularChainMap_eq_of_homotopic ℤ hsr d)
    have hcomp : singularChainMap ℤ (s.comp r) = singularChainMap ℤ r ≫ singularChainMap ℤ s :=
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj _).map_comp
        (TopCat.ofHom r) (TopCat.ofHom s)
    have hid : singularChainMap ℤ (ContinuousMap.id (shell F f k)) = 𝟙 _ :=
      ((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj _).map_id _
    simp only [hcomp, hid, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_id,
      ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [← h1, Subsingleton.elim ((HomologicalComplex.homologyMap (singularChainMap ℤ r) d).hom x) 0,
      map_zero]
  obtain ⟨a, ha⟩ := (cycleClass_symm_eq_iff z 0 hz (map_zero _)).1
    (hzero.trans (by rw [map_zero, cycleClass_zero]))
  rw [sub_zero] at ha
  exact ⟨_, singularChainsIn_eq_range_singularChainPush (shell F f k) (d + 1) ▸ ⟨a, rfl⟩,
    (singularChainBoundary_singularChainPush _ _ _).trans (congrArg _ ha)⟩

end IsDepth

end Knot.GordonLitherland
