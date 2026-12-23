/-
The wound longitude and the cores have no differential.
-/
import Canon.FloerAnalysis.CountsInNiceDiagrams.Proofs
import Canon.Lemmas.FloerAnalysis.HAT.Proofs.RealisationOne
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaDifferential
import Canon.Lemmas.FurtherProofs.ContactClass.TwistStep.SingleCrossing
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump

/-!
# The differential of the wound longitude and the cores

The translates bound two lenses each with their cores, the wound longitude crosses the meridian
once, and the surface is connected off the wound family and the meridian.  So the lenses are all
the regions without the basepoint, the diagram is nice and its hat differential vanishes.

## Main results

* `FurtherNotions.SteinFillable.isPreconnected_wound_core`: the complement.
* `FurtherNotions.SteinFillable.exists_lensTable_wound_core`: the table of the lenses.
* `FurtherNotions.SteinFillable.holdsForGenericPath_wound_core`: the differential.
-/

open Set Function HeegaardFloer Manifold3
open FloerAnalysis FloerAnalysis.Isotopy FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open scoped Manifold Real ContDiff

noncomputable section

namespace FurtherNotions.SteinFillable

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {F : WindingFrame S d} {δ : ℝ} {f : ℝ → ℝ}

/-- **The wound family and the meridian do not disconnect the surface.** -/
theorem isPreconnected_wound_core (hf : IsShift δ f) :
    IsPreconnected (circleSet (F.wound f) ∪ range (F.core F.μ))ᶜ := by
  set e := (F.isBand F.μ).shiftDiffeomorph hf
  have hcoe : ⇑e = bandShift (F.band F.μ) f := rfl
  have hw : ∀ j, range (F.wound f j) = e '' range (F.longFamily j) := by
    intro j
    rw [← range_comp]
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [wound_self, longFamily, update_self, hcoe]
    · refine congrArg range (funext fun u => ?_)
      have hl : F.wound f j = F.longFamily j := by
        rw [longFamily, wound, update_of_ne hj, update_of_ne hj]
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [comp_apply, ← hl, hcoe, F.wound_exp f hj, bandShift_of_notMem]
      exact fun p hp h => hj (F.band_disjoint j F.μ _ p
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hp h.symm)
  have hc : range (F.core F.μ) = e '' range (F.core F.μ) := by
    have hs : ∀ s, e (F.core F.μ (Circle.exp s)) = F.core F.μ (Circle.exp (s + f 0)) := fun s => by
      rw [hcoe, F.core_exp, F.core_exp, (F.isBand F.μ).bandShift_apply _ (p := (s, 0)) (by simp)]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨_, mem_range_self (Circle.exp (s - f 0)), by rw [hs, sub_add_cancel]⟩
    · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      exact ⟨_, (hs s).symm⟩
  rw [hc, circleSet, iUnion_congr hw, ← image_iUnion, ← image_union,
    ← image_compl_eq (f := ⇑e) e.bijective]
  exact F.isPreconnected_long_core.image _ e.continuous.continuousOn

/-- **The table of the wound family and the cores** with a basepoint in the strip of the meridian:
the lenses of the translates and their cores are the regions without it. -/
theorem exists_lensTable_wound_core (hf : IsShift δ f) {w : S}
    (hws : w ∈ F.band F.μ '' {p | |p.2| < 1})
    (hw : w ∉ circleSet (F.wound f) ∪ circleSet F.core) :
    ∃ n, ∃ T : RegionTable (range ∘ F.wound f) (range ∘ F.core) (range fun _ : Fin 1 => w)
        (Fin n × Bool) ((Fin n × Bool) ⊕ Unit),
      (0 < n → 2 ≤ d) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none := by
  obtain ⟨n, em, G, -, hemr, hG, hpos, hlow, hup, -⟩ := F.exists_lensBands 0 0
  have hne : ∀ i, em i ≠ F.μ := fun i =>
    (show em i ∈ ({F.μ}ᶜ : Set (Fin d)) from hemr ▸ mem_range_self i)
  have hcore : range (F.core F.μ) ⊆ F.band F.μ '' {p | |p.2| < 1} := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨s, -, hs⟩ := F.exists_core_eq F.μ u
    exact ⟨(s, 0), by simp, hs.symm⟩
  have hsm : ∀ c : Circle → S, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ) := fun c hc =>
    (hc.contMDiff.comp contMDiff_circleExp).of_le (by simp)
  have hself : F.wound f F.μ (Circle.exp 0) = F.core F.μ (Circle.exp (F.s₀ + f 0)) := by
    rw [F.core_exp, F.wound_self_exp f (by simp)]
  have hfam : IsBandFamily (insert w (range (F.wound f F.μ) ∪ range (F.core F.μ))) G := by
    refine ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp h => hG.notMem i p hp ?_⟩
    rcases h with h | ⟨u, hu⟩ | h
    · exact Or.inl (h ▸ hws)
    · rcases F.wound_cases hf F.μ u with ⟨h, -⟩ | ⟨-, θ, hθ, -, hs⟩ | ⟨-, -, hs⟩
      · exact absurd rfl h
      · exact Or.inl ⟨(_, θ), hθ, hs.symm.trans hu⟩
      · exact Or.inr ⟨u, hs.symm.trans hu⟩
    · exact Or.inl (hcore h)
  have hq : range (F.wound f F.μ) ∩ range (F.core F.μ) = {F.wound f F.μ (Circle.exp 0)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_range_self _, _, hself.symm⟩)
    rintro _ ⟨⟨u, rfl⟩, v, hv⟩
    obtain ⟨-, s, r, rfl, -, ⟨h, -⟩ | ⟨-, rfl, -⟩⟩ := wound_core_cases hf hv.symm
    exacts [absurd rfl h, rfl]
  obtain ⟨T, hT⟩ := FurtherProofs.ContactClass.exists_lensTable_of_single
    (F.isCurveFamily_wound hf) F.isCurveFamily_core (crosses_wound_core hf)
    (fun i => hsm _ (F.isSmoothEmbedding_wound hf i)) (fun i => hsm _ (F.isSmoothEmbedding_core i))
    hemr hfam hpos (fun i => by
      rw [← hlow i, wound, update_of_ne (hne i), F.winding_eq_longFamily 0 0 (hne i), longFamily,
        update_of_ne (hne i)]) hup hq hw (isPreconnected_wound_core hf)
  refine ⟨n, T, fun hn => ?_, hT⟩
  by_contra hd
  exact hne ⟨0, hn⟩ (Fin.ext (by omega))

/-- **The wound longitude and the cores have no differential** at generic paths. -/
theorem holdsForGenericPath_wound_core [Nonempty S] {n j : ℕ} (hj : j < n)
    (B : AnalyticData ((F.bumpTriple n (F.bumpPoint_notMem hj)).pair 1 2 (by decide))) :
    B.HoldsForGenericPath fun J =>
      ((F.bumpTriple n (F.bumpPoint_notMem hj)).pair 1 2 (by decide)).hatDifferential J = 0 := by
  let D := (F.bumpTriple n (F.bumpPoint_notMem hj)).pair 1 2 (by decide)
  obtain ⟨m, T, hm, hq, hq'⟩ : ∃ m, ∃ T : RegionTable (range ∘ D.lower) (range ∘ D.upper)
      (range D.w) (Fin m × Bool) ((Fin m × Bool) ⊕ Unit), (0 < m → 2 ≤ d) ∧
      (∀ c j, T.quarter (.inl c) j = (lensQuarter c.2 j).map (Prod.mk c.1)) ∧
      ∀ j, T.quarter (.inr ()) j = none :=
    exists_lensTable_wound_core (isShift_bumpShift n) ⟨_, by
      obtain ⟨h, -⟩ := bumpPoint_height hj
      show |returnHeight n (j + 1 / 2)| < 1
      rw [abs_of_pos (by linarith [h.1])]
      linarith [h.2], rfl⟩ fun h => F.bumpPoint_notMem hj (h.imp Or.inr id)
  have hout : ∀ c : (Fin m × Bool) ⊕ Unit, c ∉ range Sum.inl → ∀ j, T.quarter c j = none := by
    rintro (c | ⟨⟩) hc j
    exacts [absurd ⟨c, rfl⟩ hc, hq' j]
  have hnice : IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    LensTable.isNiceDiagram Sum.inl_injective hq hout
  obtain ⟨G, hG, hd, hP⟩ := counts_in_nice_diagrams_polygonDomain D B hnice
  exact ⟨G, hG, hd, fun J hJ => LensTable.hatDifferential_eq_zero Sum.inl_injective hq hout
    (fun x y φ => ⟨TR.existsUnique_isMaslovIndex φ,
      fun _ _ hμ hf => D.maslovIndex_eq_measures x y hμ hf⟩)
    (fun ⟨i⟩ x y v _ hK => D.exists_isDomain_of_hasCorners
      (hm (lt_of_le_of_lt (Nat.zero_le _) i.isLt)) x y
      (fun p hp q hq => T.spread_constant v p hp q hq) hK)
    (CodeCells.indexOneDomainsArePolygons hnice) fun x y φ hw hμ =>
      ⟨fun f hf hp => ((hP J hJ x y φ hw hμ).1 f hf hp).2, (hP J hJ x y φ hw hμ).2⟩⟩

end FurtherNotions.SteinFillable

end
