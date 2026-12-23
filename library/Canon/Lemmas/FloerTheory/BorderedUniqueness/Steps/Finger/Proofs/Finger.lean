/-
Lemmas only: a small finger of upper bands matches the generators of a based diagram.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Finger.Proofs.Transverse

/-!
# A small finger on a based diagram

The lower circles of a based diagram are some of a family of disjoint circles, one of which
touches the cores of upper bands.  If the tangency is on a lower circle, the two waves differ by a
birth; otherwise they are translates of transverse cores, a birth of no pairs.  In both cases
they are matched, in either order.  This covers the capped diagrams of a right piece at a finger
of the glued diagram, where the tangency may be on the arc that the cap leaves out.

## Main results

* `FloerTheory.BorderedUniqueness.Finger.eventually_isFingerBirth`: the finger.
-/

open Set Function Filter Topology HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness bandCurve wave)
open FarFloer.Based (BasedDiagram)
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FarFloer.Signs (IsTangencyAt)
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Finger

/-- **A small finger matches the generators.**  The lower circles are among the disjoint circles
`α`, which touch the cores of the bands at one point, with a witness of the lower circles and the
cores.  Then for small positive `c` both diagrams of the waves `-c a` and `c a` are admissible and
the second is a birth from the first, matched in either order. -/
theorem eventually_isFingerBirth {D : BasedDiagram} {Q : Set D.Surface}
    {G : Fin D.d → ℝ × ℝ → D.Surface} {a : ℝ} {i₀ : Fin D.d} {u₀ ρ : ℝ} {q : ℝ → ℝ}
    {m : Type} [Finite m] {α : m → Circle → D.Surface} {ι : Fin D.d → m}
    (hα : ∀ j, Continuous (α j)) (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hι : ∀ k, α (ι k) = D.lower k)
    (hc₀ : IsDiagramFamily D (bandCurve G 0)) (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower (bandCurve G 0))
    (hG : IsBandFamily (range D.w ∪ Q) G)
    (W : IsTangencyAt G (fun _ u => a * Real.sin u) (fun j => α j ∘ Circle.exp) i₀ u₀ q ρ) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ (hX : IsDiagramFamily D (bandCurve G (-(c * a), 0)))
      (hxX : CurveFamily.Crosses D.lower (bandCurve G (-(c * a), 0)))
      (hY : IsDiagramFamily D (bandCurve G (c * a, 0)))
      (hxY : CurveFamily.Crosses D.lower (bandCurve G (c * a, 0))),
      (withCircles (isDiagramFamily_lower D) hX hxX).IsAdmissible ∧
      (withCircles (isDiagramFamily_lower D) hY hxY).IsAdmissible ∧
      ∃ (E : Type) (_ : Fintype E)
        (e : Slide.CoreGenerator hX hxX ⊕ (E ⊕ E) ≃ Slide.CoreGenerator hY hxY),
        IsFingerBirth D G (-(c * a), 0) (c * a, 0) hX hY hxX hxY e := by
  have ha : a ≠ 0 := fun h => by simpa [h] using W.birth
  have hsub : ∀ {k : Fin D.d} {σ : ℝ}, α (ι k) (Circle.exp σ) = D.lower k (Circle.exp σ) :=
    fun {k σ} => congrFun (hι k) _
  set p₀ := G i₀ (u₀, 0) with hp₀
  by_cases hmem : p₀ ∈ circleSet D.lower
  · -- the tangency is on a lower circle
    obtain ⟨k, hk⟩ := mem_iUnion.1 hmem
    set C := ⋃ j : {j : m // j ≠ ι k}, range (α j)
    have hC : IsClosed C :=
      isClosed_iUnion_of_finite fun j => (isCompact_range (hα j)).isClosed
    have hpC : p₀ ∉ C := fun h => by
      obtain ⟨⟨j, hj⟩, h⟩ := mem_iUnion.1 h
      exact disjoint_left.1 (hαd hj) h (hι k ▸ hk)
    obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
      ((hG.isBand i₀).contMDiff.continuous.continuousAt.preimage_mem_nhds
        (hC.isOpen_compl.mem_nhds hpC))
    set ρ' := min ρ (η / 2)
    have hρ' : 0 < ρ' := lt_min W.radius_pos (half_pos hη)
    have W' := W.mono hρ' (min_le_left _ _)
    refine eventually_isFingerBirth_of_birth hc₀ hQ hwit hG
      (u₀ := u₀) (ρ := ρ') (q := q) (i₀ := i₀) ⟨W'.twoCrossing,
        fun i j σ u h e => W'.ne_of_eq_zero i (ι j) σ u h (hsub.trans e),
        fun i j σ u e hne => ?_, W'.radius_pos, W'.radius_lt, W'.contDiffOn, W'.apply_eq_zero,
        W'.deriv_eq_zero, W'.birth, fun u y hu hy => ⟨?_, fun hyq => ?_⟩⟩
    · have h := W'.transverse i (ι j) σ u (hsub.trans e) hne
      rwa [show (α (ι j) ∘ Circle.exp : ℝ → D.Surface) = D.lower j ∘ Circle.exp by rw [hι j]] at h
    · rintro ⟨j, σ, e⟩
      exact (W'.square u y hu hy).1 ⟨ι j, σ, hsub.trans e⟩
    · obtain ⟨j, σ, e⟩ := (W'.square u y hu hy).2 hyq
      obtain rfl : j = ι k := by
        by_contra hne
        refine (show G i₀ (u, y) ∈ Cᶜ from hη' ?_) (mem_iUnion.2 ⟨⟨j, hne⟩, _, e⟩)
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
        exact (max_le hu hy).trans_lt ((min_le_right ρ (η / 2)).trans_lt (half_lt_self hη))
      exact ⟨k, σ, hsub.symm.trans e⟩
  · -- otherwise the cores are transverse
    refine eventually_isFingerBirth_of_transverse hc₀ hQ hwit hG ha ?_ fun i u hu h => ?_
    · intro j i s t e
      obtain ⟨σ, rfl⟩ := Circle.exp_surjective s
      obtain ⟨u, rfl⟩ := Circle.exp_surjective t
      have hexp : (fun u : ℝ => bandCurve G 0 i (Circle.exp u)) = fun u => G i (u, 0) :=
        funext fun u => by rw [bandCurve_exp hG]; simp [wave]
      have e' : D.lower j (Circle.exp σ) = G i (u, 0) := e.trans (congrFun hexp u)
      have h := W.transverse i (ι j) σ u (hsub.trans e')
        fun h => hmem (mem_iUnion.2 ⟨j, _, e'.trans h⟩)
      rw [show (α (ι j) ∘ Circle.exp : ℝ → D.Surface) = fun x => D.lower j (Circle.exp x) by
          rw [hι j]; rfl, ← hexp,
        RegionIndex.curveVelocity_comp_exp (D.isCurveFamily_lower.contMDiff j),
        RegionIndex.curveVelocity_comp_exp
          ((Diag.isCurveFamily_of_isSmoothEmbedding hc₀.isSmoothEmbedding hc₀.disjoint).contMDiff
            i)] at h
      intro h0
      refine h ?_
      simp [signedArea] at h0 ⊢
      linarith
    · obtain ⟨j, z, e⟩ := mem_iUnion.1 h
      obtain ⟨σ, rfl⟩ := Circle.exp_surjective z
      exact W.ne_of_eq_zero i (ι j) σ u (by simp [hu]) (hsub.trans e)

end FloerTheory.BorderedUniqueness.Finger

end
