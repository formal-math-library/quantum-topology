/-
Lemmas only: the classes of the regions at the tops of two waves, in the order of the bands.
-/
import Canon.Lemmas.FloerApplications.Signs.Finger.Proofs.FingerRegions
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Exclusion.Proofs.BandAdjust
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Proofs.ThinMarks
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.Renumber

/-!
# Thin classes at two waves

Regions at the tops of two waves, one in each band, give a class of triangles of the waves in the
order of the bands, of index zero, with a non-negative domain that vanishes outside the parts of
the bands away from the angles opposite to the tops.

## Main results

* `FloerTheory.BorderedUniqueness.exists_class_of_reorder`: classes and the order of the circles.
* `FloerTheory.BorderedUniqueness.exists_thinClass_of_waveRegions`: the classes.
-/

open Set Function Filter Metric Complex HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open SymmetricProductSpace Manifold3
open FloerAnalysis.Isotopy (IsBandFamily bandCurve wave topPoint topAngle abs_wave_le)
open FarFloer.Signs (HasWaveRegion)
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {m : ℕ}
  {a b c : Fin m → Circle → S}

/-- A class of triangles of two reordered families is one of the families, with the same index
and multiplicities. -/
theorem exists_class_of_reorder (σ : Equiv.Perm (Fin m)) {x y z : SymmetricProductSpace S m}
    {ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ (b ∘ σ))) (torus (range ∘ (c ∘ σ)))
      x y z} {μ : ℤ} (hμ : IsTriangleIndex (range ∘ a) (range ∘ (b ∘ σ)) (range ∘ (c ∘ σ)) ψ μ)
    {f : S → ℤ} (hf : HS.IsTriangleMultiplicities a (b ∘ σ) (c ∘ σ) ψ f) :
    ∃ ψ' : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z,
      IsTriangleIndex (range ∘ a) (range ∘ b) (range ∘ c) ψ' μ ∧
        HS.IsTriangleMultiplicities a b c ψ' f := by
  have hb : torus (range ∘ (b ∘ σ)) = torus (range ∘ b) := torus_comp_perm (range ∘ b) σ
  have hc : torus (range ∘ (c ∘ σ)) = torus (range ∘ c) := torus_comp_perm (range ∘ c) σ
  obtain ⟨ψ', hψ'⟩ := exists_class_of_eq rfl hb hc ψ
  have hiff : ∀ {u}, IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ (b ∘ σ)))
      (torus (range ∘ (c ∘ σ))) x y z u →
      IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y z u :=
    fun h => by rwa [hb, hc] at h
  refine ⟨ψ', ?_, fun p h₁ h₂ h₃ => ?_⟩
  · obtain ⟨u, hu, he, hi⟩ := hμ
    have h := hasTriangleIndex_renumber 1 σ.symm σ.symm hi
    simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id,
      Equiv.Perm.coe_one] at h
    exact ⟨u, hiff hu, (hψ' u hu _).1 he, h⟩
  · obtain ⟨u, hu, he, hn⟩ := hf p h₁ (fun k => h₂ (σ k)) fun k => h₃ (σ k)
    exact ⟨u, hiff hu, (hψ' u hu _).1 he, hn⟩

variable {K₀ : Set S} {G : Fin m → ℝ × ℝ → S} {v v' : ℝ × ℝ} {ε : ℝ}
  {σ : Equiv.Perm (Fin m)} {x y : Fin m → S}

/-- **The class of the regions at the tops**, in the order of the bands. -/
theorem exists_thinClass_of_waveRegions (hG : IsBandFamily K₀ G) (hv : |v.1| + |v.2| < 1)
    (hv' : |v'.1| + |v'.2| < 1) (ha : IsCurveFamily a)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hab : Crosses a (bandCurve G v)) (hbc : Crosses (bandCurve G v) (bandCurve G v'))
    (hac : Crosses a (bandCurve G v'))
    (h3 : circleSet a ∩ circleSet (bandCurve G v) ∩ circleSet (bandCurve G v') = ∅)
    (hreg : ∀ k, HasWaveRegion G a ε v v' k (σ k) (x k) (y k)) :
    ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ bandCurve G v))
        (torus (range ∘ bandCurve G v')) (SymmetricProductSpace.mk x)
        (SymmetricProductSpace.mk (topPoint G v v')) (SymmetricProductSpace.mk y)) (f : S → ℤ),
      IsTriangleIndex (range ∘ a) (range ∘ bandCurve G v) (range ∘ bandCurve G v') ψ 0 ∧
      HS.IsTriangleMultiplicities a (bandCurve G v) (bandCurve G v') ψ f ∧
      ∀ p, p ∉ circleSet a → p ∉ circleSet (bandCurve G v) → p ∉ circleSet (bandCurve G v') →
        0 ≤ f p ∧ ((∀ i (q : ℝ × ℝ), |q.2| < 1 → ε - 1 < Real.cos (q.1 - topAngle G v v' i) →
          G i q ≠ p) → f p = 0) := by
  choose S' E Φ Ψ φ hT hS hx hy hθ using hreg
  have hperm : ∀ w : ℝ × ℝ, circleSet (bandCurve G w ∘ σ) = circleSet (bandCurve G w) :=
    fun w => σ.surjective.iUnion_comp fun k => range (bandCurve G w k)
  have hfam : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → IsCurveFamily (bandCurve G w ∘ σ) := fun hw =>
    have h := hG.isCurveFamily_bandCurve hw
    ⟨fun k => h.injective _, h.disjoint.comp_of_injective σ.injective, fun k => h.contMDiff _,
      fun k s => h.velocity_ne_zero _ s⟩
  have hindex : ∀ k j, ∀ q : ℝ × ℝ, |q.2| < 1 → G j q ∈ S' k → j = σ k := fun k j q hq h => by
    obtain ⟨r, ⟨hr, -⟩, hrq⟩ := hS k h
    exact hG.eq_of_apply_eq j (σ k) q r hq hr hrq.symm
  have hband : ∀ {w : ℝ × ℝ}, |w.1| + |w.2| < 1 → ∀ k, ∀ p ∈ S' k,
      p ∈ circleSet (bandCurve G w ∘ σ) → p ∈ range (bandCurve G w (σ k)) := by
    intro w hw k p hp h
    rw [hperm] at h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain ⟨t, ht⟩ := (hG.range_bandCurve w j).le hj
    rwa [← hindex k j _ ((abs_wave_le w t).trans_lt hw) (ht ▸ hp)]
  have hdisj : Pairwise (onFun Disjoint S') := fun k l hkl => disjoint_left.2 fun p hpk hpl => by
    obtain ⟨r, ⟨hr, -⟩, rfl⟩ := hS k hpk
    exact hkl (σ.injective (hindex l (σ k) r hr hpl))
  have hKc : IsClosed (⋃ k, S' k) := isClosed_iUnion_of_finite fun k =>
    IsCompact.isClosed ((hT k).region.image_eq ▸
      (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn (hT k).region.inv_continuousOn)
  have hdense : (⋃ k, S' k)ᶜ ⊆ closure ((⋃ k, S' k) ∪
      (circleSet a ∪ circleSet (bandCurve G v) ∪ circleSet (bandCurve G v')))ᶜ := by
    have h := dense_compl_iUnion_curves ha (hG.isCurveFamily_bandCurve hv)
      (hG.isCurveFamily_bandCurve hv')
    simp only [comp_apply, iUnion_union_distrib] at h
    rw [compl_union]
    exact h.open_subset_closure_inter hKc.isOpen_compl
  have hthin := isThinTriangles_of_translateRegions (U := univ) (P := (⋃ k, S' k)ᶜ)
    (β := bandCurve G v ∘ σ) (γ := bandCurve G v' ∘ σ) hT hdisj
    (fun k p hp h => h.imp (hband hv k p hp) (hband hv' k p hp)) ha (hfam hv) (hfam hv')
    (fun k c hc => ?_) (fun i j s t h => hab i (σ j) s t h)
    (fun i j s t h => hbc (σ i) (σ j) s t h) (fun i j s t h => hac i (σ j) s t h)
    (by simpa only [hperm] using h3)
    (fun k => subset_univ _) (fun k => disjoint_compl_right.mono_left (subset_iUnion S' k)) hdense
    (fun p hp h => hp (Or.inr (by simpa only [hperm] using h)))
    fun p hp => ⟨p, Or.inl fun h => hp (Or.inl h),
      mem_connectedComponentIn fun h => hp (Or.inr (by simpa only [hperm] using h))⟩
  · rw [funext hx, funext hy, funext hθ] at hthin
    obtain ⟨ψ, f, hμ, hf, -, hnn⟩ := hthin.exists_class
    obtain ⟨ψ', hμ', hf'⟩ := exists_class_of_reorder σ hμ hf
    have htop : SymmetricProductSpace.mk (fun k => topPoint G v v' (σ k)) =
        SymmetricProductSpace.mk (topPoint G v v') := Transport.mk_comp_perm (topPoint G v v') σ
    revert ψ'
    rw [htop]
    intro ψ' hμ' hf'
    refine ⟨ψ', f, hμ', hf', fun p h₁ h₂ h₃ => ?_⟩
    obtain ⟨h0, hz⟩ := hnn p h₁ (by rwa [hperm]) (by rwa [hperm])
    refine ⟨h0, fun hp => hz.2 fun k ⟨z, hk⟩ => ?_⟩
    obtain ⟨q, ⟨hq₁, hq₂⟩, hqz⟩ := hS k ((hT k).region.inv_mapsTo z.2)
    exact hp (σ k) q hq₁ hq₂ (hqz.trans hk)
  · rcases hc with rfl | rfl | rfl
    · exact has k
    all_goals exact contMDiff_bandCurve_exp hG _ (σ k)

end FloerTheory.BorderedUniqueness

end
