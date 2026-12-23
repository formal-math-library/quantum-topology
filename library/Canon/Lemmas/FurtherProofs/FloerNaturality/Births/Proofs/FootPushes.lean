/-
Composites, inverses and conjugates of pushes of the second new point.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLifts
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.DiffeoLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FootPush

/-!
# Composites of pushes

Pushes of the second new point along loops compose like the loops, inverses are pushes along the
reversed loops, and conjugates of pushes are pushes along the image loops.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsFootPush.congr`: homotopic loops;
* `FurtherProofs.FloerNaturality.Cut.IsFootPush.trans`: composites;
* `FurtherProofs.FloerNaturality.Cut.IsFootPush.symm`: inverses;
* `FurtherProofs.FloerNaturality.Cut.IsFootPush.conj`: conjugates;
* `FurtherProofs.FloerNaturality.Cut.IsFootPush.isTrivial`: without the new points;
* `FurtherProofs.FloerNaturality.Cut.exists_isFootPush_of_curve`: pushes round a circle.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff unitInterval
open Homeomorph (fixing)

namespace FurtherProofs.FloerNaturality

/-- The band with its circles turned by `x`. -/
theorem isAnnularBand_shift {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {b : ℝ × ℝ → M} (hb : IsAnnularBand (𝓡 2) b)
    (x : ℝ) : IsAnnularBand (𝓡 2) (b ∘ Prod.map (x + ·) id) :=
  Band.isAnnularBand_comp_prod hb (contDiff_const.add contDiff_id) (fun t => by ring)
    (fun t => by simp) contDiff_id fun t => by simp

open BasedSurface

namespace Cut

variable {F : BasedSurface} {K : Cut F} {γ γ' : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)}
  {h h' : Diffeo K.base K.base}

namespace IsFootPush

/-- A push along a loop is a push along every homotopic loop. -/
theorem congr (hh : K.IsFootPush γ h) (H : γ.Homotopy γ') (hH : ∀ z, H z ∈ K.offFoot) :
    K.IsFootPush γ' h := by
  obtain ⟨he, G, τ, H', hG, hGU, hG0, hG1, hτ, hH'⟩ := hh
  refine ⟨he, G, τ, H'.trans H, hG, hGU, hG0, hG1, hτ, fun z => ?_⟩
  rw [Path.Homotopy.trans_apply]
  split_ifs
  exacts [hH' _, hH _]

/-- **Composites.** -/
theorem trans (hh : K.IsFootPush γ h) (hh' : K.IsFootPush γ' h') :
    K.IsFootPush (γ.trans γ') (h.trans h') := by
  obtain ⟨he, G, τ, H, hG, hGU, hG0, hG1, hτ, hH⟩ := hh
  obtain ⟨he', G', τ', H', hG', hGU', hG0', hG1', hτ', hH'⟩ := hh'
  let a : I → I := fun t => projIcc 0 1 zero_le_one (2 * t)
  let b : I → I := fun t => projIcc 0 1 zero_le_one (2 * t - 1)
  have ha : Continuous a := continuous_projIcc.comp (by fun_prop)
  have hb : Continuous b := continuous_projIcc.comp (by fun_prop)
  have ha1 : a 1 = 1 := projIcc_of_right_le _ (by simp)
  have hb1 : b 1 = 1 := projIcc_of_right_le _ (by norm_num)
  refine ⟨fun z hz => ?_, fun t => G' (b t) * G (a t), τ.trans τ', H.hcomp H', ?_,
    fun t => mul_mem (hGU' _) (hGU _), ?_, fun y => ?_, fun t => ?_, fun z => ?_⟩
  · filter_upwards [he z hz, he' z hz] with y hy hy'
    exact (congrArg h' hy).trans hy'
  · exact hG'.comp ((hb.comp continuous_fst).prodMk (hG.comp ((ha.comp continuous_fst).prodMk
      continuous_snd)))
  · show G' (b 0) * G (a 0) = 1
    rw [show a 0 = 0 from projIcc_of_le_left _ (by simp),
      show b 0 = 0 from projIcc_of_le_left _ (by simp), hG0, hG0', mul_one]
  · show G' (b 1) (G (a 1) y) = h' (h y)
    rw [ha1, hb1, hG1, hG1']
  · show _ = G' (b t) (G (a t) (K.cap.disc₂ 0))
    rw [Path.trans_apply]
    split_ifs with ht
    · rw [show b t = 0 from projIcc_of_le_left _ (by linarith), hG0', ← hτ]
      exact congrArg τ (projIcc_of_mem _ _).symm
    · rw [show a t = 1 from projIcc_of_right_le _ (by linarith), ← hτ, τ.target, ← hτ']
      exact congrArg τ' (projIcc_of_mem _ _).symm
  · rw [Path.Homotopy.hcomp_apply]
    split_ifs
    exacts [hH _, hH' _]

/-- **Inverses.** -/
theorem symm (hh : K.IsFootPush γ h) : K.IsFootPush γ.symm h.symm := by
  obtain ⟨he, G, τ, H, hG, hGU, hG0, hG1, hτ, hH⟩ := hh
  have hq : (G 1)⁻¹ (K.cap.disc₂ 0 : K.base) = K.cap.disc₂ 0 :=
    (G 1).symm_apply_eq.2 (τ.target.symm.trans (hτ 1))
  refine ⟨fun z hz => (he z hz).mono fun y hy =>
      (congrArg h.symm hy.symm).trans (h.toDiffeomorph.symm_apply_apply y),
    fun t => G (unitInterval.symm t) * (G 1)⁻¹, τ.symm, H.symm₂, ?_,
    fun t => mul_mem (hGU _) (inv_mem (hGU 1)), ?_, fun y => ?_, fun t => ?_, fun z => hH _⟩
  · exact hG.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk
      ((G 1).symm.continuous.comp continuous_snd))
  · simp
  · show G (unitInterval.symm 1) ((G 1)⁻¹ y) = _
    rw [unitInterval.symm_one, hG0]
    exact (G 1).symm_apply_eq.2 ((hG1 _).trans (h.toDiffeomorph.apply_symm_apply y)).symm
  · show τ (unitInterval.symm t) = G (unitInterval.symm t) ((G 1)⁻¹ (K.cap.disc₂ 0))
    rw [hq, hτ]

/-- **Conjugates.** -/
theorem conj (hh : K.IsFootPush γ h) {k : Diffeo K.base K.base}
    (hk : ∀ z ∈ K.cap.centres, ∀ᶠ y in 𝓝 z, k y = y) (hγ : ∀ t, γ' t = k (γ t)) :
    K.IsFootPush γ' (k.symm.trans (h.trans k)) := by
  obtain ⟨he, G, τ, H, hG, hGU, hG0, hG1, hτ, hH⟩ := hh
  have hk0 : ∀ z ∈ K.cap.centres, k z = z := fun z hz => (hk z hz).self_of_nhds
  have hkq : k (K.cap.disc₂ 0) = K.cap.disc₂ 0 := hk0 _ (.inr rfl)
  have hkU : ∀ z ∉ K.offFoot, k z = z := fun z hz => by
    by_cases hzw : z = K.base.point
    · exact hzw ▸ k.map_point
    · exact hk0 z (.inl (by_contra fun h => hz ⟨hzw, h⟩))
  have hks : ∀ z, k z = z → k.symm z = z := fun z hz =>
    (congrArg k.symm hz.symm).trans (k.toDiffeomorph.symm_apply_apply z)
  let κ : K.base ≃ₜ K.base := k.toDiffeomorph.toHomeomorph
  have hκ : κ ∈ fixing (K.offFoot : Set K.base)ᶜ := hkU
  let τ' : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0) :=
    ⟨⟨fun t => k (τ t), κ.continuous.comp τ.continuous⟩, (congrArg k τ.source).trans hkq,
      (congrArg k τ.target).trans hkq⟩
  let H' : τ'.Homotopy γ' :=
    { toFun := fun z => k (H z)
      continuous_toFun := κ.continuous.comp H.continuous
      map_zero_left := fun t => congrArg k (H.apply_zero t)
      map_one_left := fun t => (congrArg k (H.apply_one t)).trans (hγ t).symm
      prop' := fun t x hx => congrArg k (H.eq_fst t hx) }
  refine ⟨fun z hz => ?_, fun t => κ * G t * κ⁻¹, τ', H', ?_, fun t =>
    mul_mem (mul_mem hκ (hGU t)) (inv_mem hκ), ?_, fun y => ?_, fun t => ?_, fun z => ?_⟩
  · filter_upwards [he z hz, hk z hz] with y hy hy'
    show k (h (k.symm y)) = y
    rw [hks y hy', hy, hy']
  · exact κ.continuous.comp
      (hG.comp (continuous_fst.prodMk (κ.symm.continuous.comp continuous_snd)))
  · show κ * G 0 * κ⁻¹ = 1
    rw [hG0, mul_one, mul_inv_cancel]
  · exact congrArg k (hG1 _)
  · show k (τ t) = k (G t (k.symm (K.cap.disc₂ 0)))
    rw [hks _ hkq, hτ]
  · by_contra h'
    exact h' ((κ.injective (hkU _ h') : k (H z) = H z) ▸ hH z)

/-- Without the new points pushes are isotopic to the identity. -/
theorem isTrivial (hh : K.IsFootPush γ h) : h.IsTrivial := by
  obtain ⟨-, G, -, -, hG, hGU, hG0, hG1, -, -⟩ := hh
  refine h.isTrivial_of_loops_eq (MonoidHom.ext fun x => ?_)
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective x
  erw [h.loops_mk]
  refine Path.Homotopic.Quotient.eq.2 (Path.Homotopic.symm ⟨⟨⟨⟨fun z => G z.1 (p z.2),
    hG.comp (continuous_fst.prodMk (p.continuous.comp continuous_snd))⟩, fun t => ?_,
    fun t => hG1 _⟩, fun t x hx => ?_⟩⟩)
  · show G 0 (p t) = p t
    rw [hG0]
    rfl
  · have hw : p x = K.base.point := by rcases hx with rfl | rfl <;> simp
    exact hGU t _ fun h => h.1 hw

end IsFootPush

/-- **Pushes round a circle** through the second new point. -/
theorem exists_isFootPush_of_curve {c : SimpleClosedCurve (𝓡 2) K.base} (hc : c.range ⊆ K.offFoot)
    {x : ℝ} (hx : c x = K.cap.disc₂ 0) : ∃ (ζ : SimpleClosedCurve (𝓡 2) K.base)
      (γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)) (g : Diffeo F F)
      (h : Diffeo K.base K.base), (∀ t, ζ t = c (x + t)) ∧ (∀ t, γ t = ζ t) ∧ K.IsFootPush γ h ∧
        K.Induces K g h := by
  obtain ⟨b, hb, hbc, hbU⟩ := c.exists_band_subset K.base.surface.orientation K.offFoot.isOpen hc
  let γ : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0) :=
    ⟨⟨fun t => b (x + t, 0), hb.contMDiff.continuous.comp (by fun_prop)⟩,
      (hbc _).trans ((congrArg c (by simp)).trans hx),
      (hbc _).trans ((congrArg c (by simp)).trans ((c.periodic x).trans hx))⟩
  obtain ⟨h, hh, -⟩ := exists_isFootPush (isAnnularBand_shift hb x) (γ := γ) (fun _ => rfl)
    ((range_comp_subset_range _ b).trans hbU)
  obtain ⟨g, hg, -⟩ := K.exists_induces_of_eventually_eq h hh.eventually_eq
  exact ⟨(isAnnularBand_shift hb x).parallel 0, γ, g, h, fun t => hbc _, fun _ => rfl, hh, hg⟩

end Cut

end FurtherProofs.FloerNaturality

end
