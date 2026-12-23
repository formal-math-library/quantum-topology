/-
A curve on a band of a tangle that turns back touches a line along the band.
-/
import Canon.Lemmas.Links2.TransverseTangle.Core

/-!
# Curves on a band that turn back

Let the points of a closed band be swept out by two maps.  A curve on the band over a subset `c` of
the surface, which begins and ends at the same height of the second map, is tangent to one of the
lines along the second band by Rolle's theorem.  So this line is not transverse to `c`.

* `Published2.TransverseTangle.exists_not_isTransverseAtB`: there is such a line.
-/

open scoped Manifold ContDiff Topology
open Set Skein

namespace Published2.TransverseTangle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n n' : ℕ} {b : Fin n → ℝ × ℝ → S × ℝ} {b' : Fin n' → ℝ × ℝ → S × ℝ}

/-- **A curve that turns back touches a line along the band.**  Let `ζ` be a curve on a closed band
that lies over `c`.  If it begins and ends at the same height of another map with the same band,
then one of the lines along the band that belong to this map is not transverse to `c`. -/
theorem exists_not_isTransverseAtB [T2Space S] (hb : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b)
    (hb' : IsBandFamily (I.prod 𝓘(ℝ, ℝ)) b') {i : Fin n} {i' : Fin n'} (h : band b i = band b' i')
    {c : Set S} {ζ : ℝ → ℝ × ℝ} {α β : ℝ} (hαβ : α < β) (hζ : ContinuousOn ζ (Icc α β))
    (hd : ∀ u ∈ Ioo α β, ∃ v ≠ 0, HasDerivAt ζ v u) (hs : ∀ u ∈ Icc α β, |(ζ u).2| ≤ 1)
    (hc : ∀ u ∈ Ioo α β, (b i (ζ u)).1 ∈ c)
    (hend : bandHeight b' i' (b i (ζ α)) = bandHeight b' i' (b i (ζ β))) :
    ∃ p : ℝ × ℝ, |p.2| ≤ 1 ∧ (b' i' p).1 ∈ c ∧
      ¬ IsTransverseAtB I c (fun t => (b' i' (t, p.2)).1) p.1 := by
  have hcont : ContinuousOn (fun u => bandHeight b' i' (b i (ζ u))) (Icc α β) :=
    (hb.continuousOn_bandHeight hb' h.subset).comp hζ fun u hu => ⟨mem_univ _, abs_le.1 (hs u hu)⟩
  obtain ⟨u, hu, hext⟩ := exists_isLocalExtr_Ioo hαβ hcont hend
  have hu1 : |(ζ u).2| ≤ 1 := hs u (Ioo_subset_Icc_self hu)
  obtain ⟨h1, s, h2⟩ := exists_apply_bandHeight (b := b') (i := i') (x := b i (ζ u))
    (h ▸ ⟨ζ u, ⟨mem_univ _, abs_le.1 hu1⟩, rfl⟩)
  obtain ⟨θ, hθ, hθ0, hev, hinj⟩ := hb.exists_transition hb' h.subset hu1
    (p₀' := (s, bandHeight b' i' (b i (ζ u)))) h1 h2.symm
  obtain ⟨v, hv, hζv⟩ := hd u hu
  have hθd : HasDerivAt (θ ∘ ζ) (fderiv ℝ θ (ζ u) v) u :=
    (hθ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u hζv
  -- near `u` the curve is seen through the other map
  have hnear : ∀ᶠ x in 𝓝 u, |(θ (ζ x)).2| ≤ 1 ∧ b' i' (θ (ζ x)) = b i (ζ x) ∧
      (b i (ζ x)).1 ∈ c := by
    filter_upwards [hζv.continuousAt.eventually hev, Ioo_mem_nhds hu.1 hu.2] with x hx hx'
    have h3 := hx (hs x (Ioo_subset_Icc_self hx'))
    exact ⟨h3.1, h3.2, hc x hx'⟩
  set w : ℝ × ℝ := fderiv ℝ θ (ζ u) v with hw
  have hw0 : w ≠ 0 := fun h0 => hv (hinj (h0.trans (map_zero _).symm))
  have hw2 : w.2 = 0 := by
    have h3 : HasDerivAt (fun x => (θ (ζ x)).2) w.2 u := hθd.snd
    refine IsLocalExtr.hasDerivAt_eq_zero (hext.congr ?_) h3
    filter_upwards [hnear] with x hx
    rw [← hx.2.1]
    exact hb'.bandHeight_apply i' hx.1
  have hw1 : w.1 ≠ 0 := fun h0 => hw0 (Prod.ext h0 hw2)
  refine ⟨θ (ζ u), hnear.self_of_nhds.1, ?_, ?_⟩
  · rw [hnear.self_of_nhds.2.1]
    exact hnear.self_of_nhds.2.2
  rintro ⟨U, hU, φ, hφ, hcU, d, hd0, hder⟩
  set p : ℝ × ℝ := θ (ζ u) with hp
  have hfst : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q => (b' i' q).1 := contMDiff_fst.comp (hb'.1 i')
  have hU' : U ∈ 𝓝 (b' i' p).1 := hU
  have hg : DifferentiableAt ℝ (fun q => φ (b' i' q).1) p := by
    rw [← mdifferentiableAt_iff_differentiableAt]
    exact ((hφ.contMDiffAt hU').mdifferentiableAt (by simp)).comp p
      (hfst.mdifferentiable (by simp) p)
  have h3 : HasDerivAt (fun t => φ (b' i' (t, p.2)).1)
      (fderiv ℝ (fun q => φ (b' i' q).1) p (1, 0)) p.1 :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (t, p.2)) p.1 hg.hasFDerivAt
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))
  have h4 : HasDerivAt (fun x => φ (b' i' (θ (ζ x))).1)
      (fderiv ℝ (fun q => φ (b' i' q).1) p w) u :=
    HasFDerivAt.comp_hasDerivAt (f := θ ∘ ζ) u hg.hasFDerivAt hθd
  have h5 : (fun x => φ (b' i' (θ (ζ x))).1) =ᶠ[𝓝 u] fun _ => 0 := by
    have h6 : ContinuousAt (fun x => (b' i' (θ (ζ x))).1) u :=
      ContinuousAt.comp (f := θ ∘ ζ) (g := fun q => (b' i' q).1) hfst.continuous.continuousAt
        hθd.continuousAt
    filter_upwards [hnear, h6.preimage_mem_nhds hU'] with x hx hxU
    have h7 : (b' i' (θ (ζ x))).1 ∈ c ∩ U := ⟨hx.2.1 ▸ hx.2.2, hxU⟩
    rw [hcU] at h7
    exact h7.2
  have h6 : fderiv ℝ (fun q => φ (b' i' q).1) p w = 0 :=
    h4.unique ((hasDerivAt_const u 0).congr_of_eventuallyEq h5)
  have h7 : w = w.1 • ((1 : ℝ), (0 : ℝ)) := Prod.ext (by simp) (by simp [hw2])
  rw [h7, map_smul, ← hder.unique h3, smul_eq_mul] at h6
  exact mul_ne_zero hw1 hd0 h6

end Published2.TransverseTangle
