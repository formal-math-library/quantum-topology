/-
A map to the circle with pairing one with another map is homotopic to a crossing map.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.BandLevels
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.LoopClasses
import Canon.Bridge.Proofs.Surface.DehnLickorish.StandardSystem
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ClassLattice
import Canon.Bridge.Proofs.Surface.DehnLickorish.ExistsHumphriesCurves
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer

/-!
# Crossing maps

On a closed oriented surface with three dual pairs of curves and maps to the circle, a smooth map
to the circle whose pairing with a second map is one is homotopic, through the maps
`f * exp (i t η)`, to the map across a band around a curve that does not separate, on which the
second map has degree one.

## Main results

* `FurtherProofs.PropertyP.exists_isCrossing`
-/

noncomputable section

open Set Function Topology Bruschlinsky
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)
open Canon.IsAnnularBand (dualMap)

variable {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

/-- A surface of genus at least two has a band whose core does not separate it, and off the band
another one that a closed curve crosses once. -/
theorem exists_crossing_band {g : ℕ} (o : Manifold.Orientation (𝓡 2) S)
    (hS : Surface.IsOfType S g 0 0) (hg : 2 ≤ g) :
    ∃ e : ℝ × ℝ → S, IsAnnularBand (𝓡 2) e ∧ IsConnected {x | dualMap e x = 1} ∧
      (∃ c, IsClosedCurve univ c ∧ HasDegree (fun x => (dualMap e x : ℂ)) c 1) ∧
      ∃ (w : S → ℂ) (c : ℝ → S), Continuous w ∧ (∀ s, ‖w s‖ = 1) ∧
        (∀ s, w s ≠ 1 → dualMap e s = 1) ∧ IsClosedCurve {x | dualMap e x = 1} c ∧
        HasDegree w c 1 := by
  obtain ⟨c, hcn, hc⟩ := Canon.ClosedOrientedManifold.exists_humphriesCurves
    { carrier := S, orientation := o.toOther } (by omega) hS.isSurfaceOfType_other
  have hm : ∀ i, i ≤ 4 → i ∈ Surface.humphriesIndices g := fun i hi => by
    rw [Surface.humphriesIndices, if_pos hg, Finset.mem_range]
    omega
  have hcross : ∀ i, 1 ≤ i → i ≤ 3 → (c i).IsTransverse (c (i + 1)) ∧
      ((c i).range ∩ (c (i + 1)).range).ncard = 1 := fun i h1 h3 =>
    (hc i (hm i (by omega)) _ (hm _ (by omega))).1 (.inl ⟨h1, rfl⟩)
  have hdis : ∀ i, 3 ≤ i → i ≤ 4 → Disjoint (c 1).range (c i).range := fun i h3 h4 =>
    (hc 1 (hm 1 (by omega)) i (hm i h4)).2 (by omega) (by unfold Surface.humphriesMeets; omega)
  obtain ⟨e, he, he0, hec⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 1)
    ((c 3).isCompact_range.union (c 4).isCompact_range).isClosed.isOpen_compl
    (subset_compl_iff_disjoint_right.2 ((hdis 3 le_rfl (by omega)).union_right
      (hdis 4 (by omega) le_rfl)))
  obtain ⟨e', he', he0', hec'⟩ := Canon.exists_annularBand_subset o.toOther (γ := c 3)
    ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed.isOpen_compl
    (U := (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))ᶜ)
    fun x hx ⟨q, _, hq⟩ => hec ⟨q, hq⟩ (.inl hx)
  obtain ⟨d, hd, hd1⟩ := exists_dualMap_hasDegree_one he (c 2)
    (he0 ▸ (hcross 1 le_rfl (by omega)).1) (he0 ▸ (hcross 1 le_rfl (by omega)).2)
  obtain ⟨d', hd', hd1'⟩ := exists_dualMap_hasDegree_one he' (c 4)
    (he0' ▸ (hcross 3 (by omega) le_rfl).1) (he0' ▸ (hcross 3 (by omega) le_rfl).2)
  refine ⟨e, he, isConnected_dualMap_eq_one he (he0 ▸ hcn 1 (hm 1 (by omega))),
    ⟨d, ⟨hd.continuous, hd.periodic, fun t => mem_univ _⟩, hd1⟩, fun x => dualMap e' x, d',
    he'.contMDiff_dualMap.continuous, fun s => Circle.norm_coe _, fun s hs => ?_,
    ⟨hd'.continuous, hd'.periodic, fun t => ?_⟩, hd1'⟩
  · by_contra h
    refine hs (congrArg ((↑) : Circle → ℂ) (extend_apply' _ _ _ fun hse => h ?_))
    exact he.dualMap_eq_one (hec' hse)
  · exact extend_apply' _ _ _ fun h => hec h (.inr (hd'.mem t))

/-- **A smooth map to the circle whose pairing with another map is one is homotopic to the map
across a band whose core does not separate and has degree one under the other map**, if the surface
has three dual pairs of curves and maps to the circle. -/
theorem exists_isCrossing [ConnectedSpace S] (o : Manifold.Orientation (𝓡 2) S) {f b : S → ℂ}
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)
    (h3 : HasDualCurves (univ : Set S) 3) (hp : |circlePairing o f b| = 1) :
    ∃ η : S → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η ∧
      IsCrossing (fun s => f s * Complex.exp (η s * Complex.I)) b := by
  obtain ⟨n, hS⟩ := exists_isOfType o
  have hn := two_le_genus hS h3
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := hS.pathConnectedSpace
  obtain ⟨e, he, hcon, ⟨c₁, hc₁, hd₁⟩, w, c, hw, hw1, hwe, hc, hwc⟩ := exists_crossing_band o hS hn
  let γ : C(S, Circle) :=
    ⟨fun x => ⟨f x, mem_sphere_zero_iff_norm.2 (hf1 x)⟩, hf.continuous.subtype_mk _⟩
  let d : C(S, Circle) := ⟨dualMap e, continuous_induced_rng.2 he.contMDiff_dualMap.continuous⟩
  have hd : Surjective (loopDegree (c₁ 0) d) := fun y => by
    obtain ⟨a, ha⟩ := exists_loopDegree_eq (c₁ 0) hc₁.continuous hc₁.periodic
    exact ⟨a ^ y.toAdd, by
      rw [map_zpow, ha d 1 hd₁, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_cls_eq o hS hd
    (surjective_loopDegree_of_circlePairing o (γ := γ) hf hb hb1 hp (c₁ 0))
  obtain ⟨η, hη⟩ := cls_eq_cls_iff.1 hΦ
  have he' := Surface.isAnnularBand_comp Φ.symm he
  have hΦe : ∀ x, dualMap (Φ.symm ∘ e) x = dualMap e (Φ x) := fun x => by
    by_cases hx : Φ x ∈ range e
    · obtain ⟨q, hq⟩ := hx
      rw [← hq, he.dualMap_apply, ← he'.dualMap_apply, comp_apply, hq, Φ.symm_apply_apply]
    · rw [dualMap, dualMap, extend_apply' _ _ _ hx, extend_apply']
      rintro ⟨q, rfl⟩
      exact hx ⟨q, (Φ.apply_symm_apply _).symm⟩
  have key : ∀ x, f x * Complex.exp (η x * Complex.I) = dualMap (Φ.symm ∘ e) x := fun x => by
    have h : dualMap e (Φ x) / γ x = Circle.exp (η x) := hη x
    rw [hΦe, ← Circle.coe_exp, div_eq_iff_eq_mul'.1 h, Circle.coe_mul]
    rfl
  have hηs := contMDiff_of_mul_exp_eq hf he'.contMDiff_dualMap
    (fun x => norm_ne_zero_iff.1 (by simp [hf1])) η.continuous key
  have hpe : |circlePairing o (fun x => (dualMap (Φ.symm ∘ e) x : ℂ)) b| = 1 := by
    rw [← funext key, circlePairing_mul_exp_left o hηs hf hf1 hb hb1, hp]
  obtain ⟨k, hk⟩ := exists_hasDegree (f := b) (c := fun t => (Φ.symm ∘ e) (t, 0))
    (hb.continuous.comp (he'.contMDiff.continuous.comp (by fun_prop))) (fun t => hb1 _)
    fun t => he'.periodic t 0
  have hreg : ∀ s, (dualMap (Φ.symm ∘ e) s : ℂ) ≠ 1 →
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun x => (dualMap (Φ.symm ∘ e) x : ℂ)) s ≠ 0 := fun s hs =>
    mfderiv_dualMap_ne_zero he' fun h => hs (congrArg ((↑) : Circle → ℂ) h)
  have hkk : k * k = 1 := by
    have h1 := isClosedCurve_core he' (one_mul 1)
    simp only [Int.cast_one, one_mul] at h1
    rw [abs_circlePairing_eq o he'.contMDiff_dualMap (fun _ => Circle.norm_coe _) hb hb1
      (fun s hs => hreg s (by rw [hs]; norm_num)) h1.1 h1.2.1 h1.2.2 hk] at hpe
    have h2 : |k| = 1 := mod_cast hpe
    rw [← abs_mul_abs_self, h2, one_mul]
  obtain ⟨h1, h2, h3⟩ := isClosedCurve_core he' hkk
  have hmove : ∀ {g : S → ℂ} {c : ℝ → S} {n : ℤ}, HasDegree g c n →
      HasDegree (fun x => g (Φ x)) (fun t => Φ.symm (c t)) n := fun ⟨θ, hθ, hθ1, h⟩ =>
    ⟨θ, hθ, hθ1, fun t => (congrArg _ (Φ.apply_symm_apply _)).trans (h t)⟩
  refine ⟨η, hηs, ?_⟩
  rw [funext key]
  refine ⟨he'.contMDiff_dualMap, fun _ => Circle.norm_coe _, hreg, ?_, ⟨_, h1, h2, h3, ?_⟩,
    ⟨fun t => Φ.symm (c₁ t), ⟨Φ.symm.continuous.comp hc₁.continuous,
      fun t => congrArg Φ.symm (hc₁.periodic t), fun t => mem_univ _⟩, ?_⟩,
    fun x => w (Φ x), fun t => Φ.symm (c t), hw.comp Φ.continuous, fun s => hw1 _, fun s hs => ?_,
    ⟨Φ.symm.continuous.comp hc.continuous, fun t => congrArg Φ.symm (hc.periodic t), fun t => ?_⟩,
    hmove hwc⟩
  · simp only [hΦe, Circle.coe_eq_one]
    exact Φ.toHomeomorph.isConnected_preimage.2 hcon
  · have h4 := hk.comp (u := fun t => k * t) (by fun_prop) (k := k) fun t => by ring
    rwa [hkk] at h4
  · simpa only [hΦe] using hmove hd₁
  · rw [hΦe, hwe _ hs, Circle.coe_one]
  · have h4 : dualMap e (c t) = 1 := hc.mem t
    simp [hΦe, h4]

end FurtherProofs.PropertyP
