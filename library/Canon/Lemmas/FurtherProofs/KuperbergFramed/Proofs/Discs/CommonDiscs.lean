/-
Two fans with the same circles can be given the same discs.
-/
import Canon.Lemmas.Manifold.Orientation.SupportedDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.DiscDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanCharts
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.RimIsotopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SurfaceFixed

/-!
# Fans with the same discs

Two fans of a handlebody with the same circles may cut it along different discs. First an isotopy
near the circles gives the discs of the first fan the germs of the discs of the second. Then a
diffeomorphism of the manifold which is the identity near the other handlebody takes the discs of
the first fan to those of the second.

## Main results

* `HasLooseFan.exists_same_discs`.
-/

open Set Metric Function Filter Canon.Chartwise Kuperberg Manifold
open IsPresentedFraming (IsFan fanInversion)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- A meridian chart followed by a diffeomorphism which keeps the side of the surface. -/
theorem isMeridianChart_transDiffeomorph {k : M → ℝ} {e : OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : IsMeridianChart k e) (φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M) (hfix : ∀ p, k p = 0 → φ p = p)
    (hpos : ∀ p, 0 < k (φ p) ↔ 0 < k p) :
    IsMeridianChart k (e.transHomeomorph φ.toHomeomorph) where
  contMDiffOn := φ.contMDiff.comp_contMDiffOn he.contMDiffOn
  contMDiffOn_symm := he.contMDiffOn_symm.comp φ.symm.contMDiff.contMDiffOn fun p hp => hp
  disc_subset := he.disc_subset
  pos_iff p hp := (hpos _).trans (he.pos_iff p hp)
  eq_zero_iff p hp := by
    rw [← he.eq_zero_iff p hp]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h1 : φ (e p) = e p := φ.injective (hfix _ h)
      exact h1 ▸ h
    · exact (congrArg k (hfix _ h)).trans h

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ} {σ : ℝ} {g : ℕ}
  {γ : Fin g → Circle → M} {χ Θ' : EuclideanSpace ℝ (Fin 3) → M}
  {F G' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **Two fans with the same circles get the same discs** by a diffeomorphism which is the identity
near the other side of the surface and near the ball in which the fans start. -/
theorem HasLooseFan.exists_same_discs [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (hF : HasLooseFan o h σ γ χ F) (hσ : σ = 1 ∨ σ = -1) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hχ : IsSurfaceChart o h χ)
    (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hΘ' : IsFan G' {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ') :
    ∃ (T : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M)
      (G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (Θ : EuclideanSpace ℝ (Fin 3) → M), o.Preserves o T ∧
      (∀ᶠ p in 𝓝ˢ ({p | σ * h p ≤ 0} ∪ χ '' startBall σ), T p = p) ∧
      IsSideHomotopic o h σ γ χ (mapFraming T (by simp) F) G ∧
      IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ ∧
      Θ '' {v | 0 < σ * v 2} = Θ' '' {v | 0 < σ * v 2} := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  obtain ⟨G, Θ, hFG, hΘ⟩ := hF
  have hG : IsFraming o G := by
    obtain ⟨_, _, K, _, _, rfl, hK⟩ := hFG
    exact (hK 1).1
  obtain ⟨e, he, heγ, hed, heA, heΘ⟩ := exists_fanCharts hσ hG hh hreg hχ hoff hΘ
  obtain ⟨e', he', heγ', hed', heA', heΘ'⟩ := exists_fanCharts hσ hG hh hreg hχ hoff hΘ'
  have hA : IsClosed (χ '' startBall σ) :=
    ((isCompact_closedBall _ _).image hχ.1.continuous).isClosed
  have hγ0 : ∀ j z, h (γ j z) = 0 := fun j z => by
    obtain ⟨p, hp, hpz⟩ := (heγ j).superset (mem_range_self z)
    have h1 := ((he j).eq_zero_iff p ((he j).disc_subset ⟨sphere_subset_closedBall hp.1, hp.2⟩)).2
      (mem_sphere_zero_iff_norm.1 hp.1)
    exact hpz ▸ (mul_eq_zero.1 h1).resolve_left hσ0
  -- the isotopy near the circles
  obtain ⟨Φ, hΦ, hΦ0, hΦf, hΦp, hΦA, hflat⟩ := exists_isotopy_flat he he'
    (fun j => (heγ j).trans (heγ' j).symm) hed' hA heA'
  have hfix : ∀ t p, h p = 0 → Φ t p = p := fun t p hp => hΦf t p (by rw [hp, mul_zero])
  have hside : ∀ t p, (h (Φ t p) ≤ 0 ↔ h p ≤ 0) ∧ (0 ≤ h (Φ t p) ↔ 0 ≤ h p) := fun t =>
    side_iff_of_fix hσ (Φ t).injective (hfix t) (hΦp t)
  have hΦAp : ∀ t, ∀ᶠ p in 𝓝ˢ (χ '' startBall σ), Φ t p = p := fun t => hΦA.mono fun p hp => hp t
  have ho : ∀ t, o.Preserves o (Φ t) :=
    o.preserves_of_diffeomorph_family Φ hΦ (Diffeomorph.ext hΦ0)
  have hFG₁ : IsSideHomotopic o h σ γ χ F (mapFraming (Φ 1) (by simp) G) := by
    have h1 := hFG.carried hh hreg hγ0 hΦ ho hfix hside hΦAp
    rwa [show mapFraming (Φ 0) (by simp) F = F from funext fun p =>
      mapFraming_of_eventuallyEq _ (Eventually.of_forall hΦ0)] at h1
  have hΘ₁ := isFan_carried hσ hΘ (Φ 1) (fun j z => hfix 1 _ (hγ0 j z)) (hside 1) fun v hv =>
    (hΦAp 1).self_of_nhdsSet _ (mem_image_of_mem χ hv)
  -- the diffeomorphism
  have hE : ∀ j, IsMeridianChart (fun p => σ * h p) ((e j).transHomeomorph (Φ 1).toHomeomorph) :=
    fun j => isMeridianChart_transDiffeomorph (he j) (Φ 1) (hΦf 1) (hΦp 1)
  have hED : ∀ j, meridianDisc ((e j).transHomeomorph (Φ 1).toHomeomorph) =
      Φ 1 '' meridianDisc (e j) := fun j => image_comp (Φ 1) (e j) _
  have himage : ∀ φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ p, 0 < σ * h (φ p) ↔ 0 < σ * h p) → ∀ D : Set M,
      φ '' (({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ D) =
        ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \ φ '' D := fun φ hφ D => by
    have hi : Injective φ := φ.injective
    have h1 : {p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0} = {p | 0 < σ * h p} := by
      ext p
      exact ⟨fun hp => show 0 < σ * h p from not_le.1 hp.2,
        fun (hp : 0 < σ * h p) => ⟨hp.le, hp.not_ge⟩⟩
    rw [image_sdiff hi, h1]
    congr 1
    refine subset_antisymm (image_subset_iff.2 fun p hp => (hφ p).2 hp) fun p hp => ?_
    obtain ⟨y, rfl⟩ : ∃ y, φ y = p := φ.surjective p
    exact ⟨y, (hφ y).1 hp, rfl⟩
  have hΘ₁D : (Φ 1 ∘ Θ) '' {v | 0 < σ * v 2} = ({p | 0 ≤ σ * h p} \ {p | σ * h p ≤ 0}) \
      ⋃ j, meridianDisc ((e j).transHomeomorph (Φ 1).toHomeomorph) := by
    rw [image_comp, heΘ, himage (Φ 1) (hΦp 1), image_iUnion, iUnion_congr hED]
  obtain ⟨θ, hθ, hθi, hθr⟩ := exists_fanBall hσ hχ.2.2.2 hΘ₁.2.1 hΘ₁.2.2.1 hΘ₁.2.2.2.1 hΘ₁D
    hΘ₁.2.2.2.2.2.1
  obtain ⟨θ', hθ', hθi', hθr'⟩ := exists_fanBall hσ hχ.2.2.2 hΘ'.2.1 hΘ'.2.2.1 hΘ'.2.2.2.1
    heΘ' hΘ'.2.2.2.2.2.1
  have hEγ : ∀ j, (e j).transHomeomorph (Φ 1).toHomeomorph '' (sphere 0 1 ×ˢ {0}) =
      e' j '' (sphere 0 1 ×ˢ {0}) := fun j => by
    refine (image_comp (Φ 1) (e j) _).trans ?_
    rw [heγ, heγ', ← range_comp]
    exact congrArg range (funext fun z => hfix 1 _ (hγ0 j z))
  have hEd : Pairwise fun i j => Disjoint (meridianDisc ((e i).transHomeomorph (Φ 1).toHomeomorph))
      (meridianDisc ((e j).transHomeomorph (Φ 1).toHomeomorph)) := fun i j hij => by
    simp only [hED]
    exact disjoint_image_of_injective (Φ 1).injective (hed hij)
  have hEA : ∀ j, Disjoint (χ '' startBall σ)
      (meridianDisc ((e j).transHomeomorph (Φ 1).toHomeomorph)) := fun j => by
    rw [hED]
    refine disjoint_left.2 fun x hx ⟨y, hy, hyx⟩ => ?_
    have h1 : y = x := (Φ 1).injective (hyx.trans ((hΦAp 1).self_of_nhdsSet x hx).symm)
    exact disjoint_left.1 (heA j) hx (h1 ▸ hy)
  obtain ⟨T, hT, hTd⟩ := exists_diffeomorph_discs hE he' hEγ hflat hEd hed' hA hEA heA' hθ hθi hθr
    hθ' hθi' hθr'
  have hTfix : ∀ p, σ * h p ≤ 0 → T p = p := fun p hp => hT.self_of_nhdsSet p (.inl hp)
  have hTp : ∀ p, 0 < σ * h (T p) ↔ 0 < σ * h p := fun p => by
    rw [← not_le, ← not_le, not_iff_not]
    refine ⟨fun h1 => ?_, fun h1 => by rwa [hTfix p h1]⟩
    have h2 : T p = p := T.injective (hTfix _ h1)
    rwa [h2] at h1
  have hTs := side_iff_of_fix hσ T.injective (fun p hp => hTfix p (by rw [hp, mul_zero])) hTp
  have hTo : o.Preserves o T := by
    obtain ⟨U, hU, hAU, hTU⟩ := eventually_nhdsSet_iff_exists.1 hT
    exact o.preserves_diffeomorph_of_eq_off (by simp) T isPreconnected_univ hU.isClosed_compl
      (subset_univ _) (fun x hx => hTU x (not_not.1 hx)) (mem_univ (χ !₂[0, σ / 2, 0]))
      (not_not.2 (hAU (.inr (mem_image_of_mem χ (mem_closedBall_self (by norm_num))))))
  refine ⟨T, mapFraming T (by simp) (mapFraming (Φ 1) (by simp) G), T ∘ (Φ 1 ∘ Θ), hTo, hT, ?_, ?_,
    ?_⟩
  · exact hFG₁.carried hh hreg hγ0 (Φ := fun _ => T) (T.contMDiff.comp contMDiff_snd)
      (fun _ => hTo) (fun _ p hp => hTfix p (by rw [hp, mul_zero])) (fun _ => hTs)
      fun _ => hT.filter_mono (nhdsSet_mono subset_union_right)
  · exact isFan_carried hσ hΘ₁ T (fun j z => hTfix _ (by rw [hγ0, mul_zero])) hTs fun v hv =>
      hT.self_of_nhdsSet _ (.inr (mem_image_of_mem χ hv))
  · rw [image_comp, hΘ₁D, himage T hTp, image_iUnion, iUnion_congr hTd, heΘ']

end FurtherProofs.KuperbergFramed
