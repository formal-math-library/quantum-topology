/-
Bands about the circles of a family in given bands, and the points of wound generators.
-/
import Canon.Lemmas.FloerAnalysis.SURG.EndClassFamilies
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Generators
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerTurns.Proofs.TriangleClass

/-!
# Bands about graphs

Let all but the last circle of a family be graphs in given bands.  Then the family has bands of
which the first are parts of these, sheared along the graphs, and the last is off the other circles
and a given point.

## Main results

* `FurtherProofs.ContactClass.exists_bands_of_graphs`: the bands.
* `FloerAnalysis.Surgery.WindingFrame.exists_wound_eq`: the points of the generators of the wound
  family over one of the cores.
-/

open Set Function HeegaardFloer Manifold3 FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [SigmaCompactSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {t : ℕ}

/-- **Bands about graphs.** -/
theorem exists_bands_of_graphs {c : Fin (t + 1) → Circle → S}
    (hcs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c j))
    (hcd : Pairwise (Disjoint on (range ∘ c))) {z : S} (hz : ∀ j, z ∉ range (c j))
    {Γ : Fin t → ℝ × ℝ → S} (hΓ : ∀ j, IsBand (Γ j)) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfp : Periodic f (2 * π)) {b : ℝ} (hb : 0 < b) (hfb : ∀ s, |f s| + b ≤ 1)
    (hc : ∀ j s, c (Fin.castSucc j) (Circle.exp s) = Γ j (s, f s)) :
    ∃ G : Fin (t + 1) → ℝ × ℝ → S, (∀ i, IsBand (G i)) ∧
      (∀ i θ, c i (Circle.exp θ) = G i (θ, 0)) ∧
      (∀ j, G (Fin.castSucc j) = fun p => Γ j (p.1, f p.1 + b * p.2)) ∧
      ∀ i ∉ range (Fin.castSucc : Fin t → _), ∀ p : ℝ × ℝ, |p.2| < 1 →
        G i p ≠ z ∧ ∀ l φ, G i p = c l φ → p.2 = 0 := by
  have hcc : ∀ j, IsClosed (range (c j)) := fun j =>
    (isCompact_range (hcs j).contMDiff.continuous).isClosed
  obtain ⟨L, hL, hLU⟩ := FloerNaturality.exists_isBandFamily (c := fun _ : Fin 1 => c (Fin.last t))
    (fun _ => hcs _) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (U := ({z} ∪ ⋃ j : Fin t, range (c (Fin.castSucc j)))ᶜ)
    (isClosed_singleton.union (isClosed_iUnion_of_finite fun j => hcc _)).isOpen_compl fun _ => by
      rintro _ ⟨u, rfl⟩ (h | h)
      · exact hz _ ⟨u, h⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hcd (Fin.castSucc_lt_last j).ne) hj ⟨u, rfl⟩
  obtain ⟨G, hGc, hGl⟩ : ∃ G : Fin (t + 1) → ℝ × ℝ → S,
      (∀ j, G (Fin.castSucc j) = fun p => Γ j (p.1, f p.1 + b * p.2)) ∧ G (Fin.last t) = L 0 :=
    ⟨Fin.snoc (α := fun _ => ℝ × ℝ → S) (fun j p => Γ j (p.1, f p.1 + b * p.2)) (L 0),
      fun j => Fin.snoc_castSucc .., Fin.snoc_last ..⟩
  refine ⟨G, fun i => ?_, fun i θ => ?_, hGc, fun i hi p hp => ?_⟩
  · induction i using Fin.lastCases with
    | last => rw [hGl]; exact hL.isBand 0
    | cast j =>
      rw [hGc]
      exact FloerAnalysis.Surgery.isBand_shear (hΓ j) hf hfp hb hfb
  · induction i using Fin.lastCases with
    | last => rw [hGl]; exact (hL.core 0 θ).symm
    | cast j => simp only [hGc, hc, mul_zero, add_zero]
  · induction i using Fin.lastCases with
    | cast j => exact absurd ⟨j, rfl⟩ hi
    | last =>
      rw [hGl]
      have h := hLU 0 p hp
      refine ⟨fun e => h (Or.inl e), fun l φ e => ?_⟩
      induction l using Fin.lastCases with
      | cast j => exact (h (Or.inr (mem_iUnion.2 ⟨j, φ, e.symm⟩))).elim
      | last =>
        obtain ⟨θ, rfl⟩ := Circle.exp_surjective φ
        exact ((hL.isBand 0).injective p (θ, 0) hp (by simp) (e.trans (hL.core 0 θ).symm)).1

end FurtherProofs.ContactClass

namespace FloerAnalysis.Surgery.WindingFrame

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} {F : WindingFrame S d}

/-- **The points of the generators** over one of the cores lie on the radii of its points. -/
theorem exists_wound_eq {n k : ℕ} {σ τ : Fin d → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    (hτ : τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k) (j : Fin d) :
    ∃ s v : ℝ, |v| < 1 ∧ (j ≠ F.μ → v = translateHeight s) ∧ F.core j (σ j) = F.band j (s, 0) ∧
      F.wound (bumpShift n) j (τ j) = F.band j (s, v) := by
  obtain ⟨p, hp⟩ := hσ
  rcases eq_or_ne j F.μ with rfl | hj
  · obtain ⟨h1, h2⟩ := fallHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
    obtain ⟨h3, h4⟩ := returnHeight_spec (F.turnsAt_mem_Ioo (hp F.μ) hk)
    have key : ∀ t : ℝ, |t| < 1 → bumpTurns n t = F.turnsAt (σ F.μ) k → τ F.μ = Circle.exp t →
        ∃ s v : ℝ, |v| < 1 ∧ (F.μ ≠ F.μ → v = translateHeight s) ∧
          F.core F.μ (σ F.μ) = F.band F.μ (s, 0) ∧
          F.wound (bumpShift n) F.μ (τ F.μ) = F.band F.μ (s, v) := fun t ht he hte => by
      refine ⟨F.s₀ + bumpShift n t, t, ht, fun h => absurd rfl h, ?_, by
        rw [hte, F.wound_self_exp _ ht]⟩
      rw [← F.core_exp, bumpShift, he, ← sub_eq_add_neg, exp_turnsAt]
    rcases hτ with rfl | rfl
    · exact key _ (abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h1.1, h1.2.trans_le (by norm_num)⟩) h2
        (update_self ..)
    · exact key _ (abs_lt.2 ⟨lt_of_le_of_lt (by norm_num) h3.1, h3.2.trans_le (by norm_num)⟩) h4
        (update_self ..)
  · obtain ⟨s, hs⟩ := Circle.exp_surjective (σ j)
    have hτj : τ j = Circle.exp s := by
      rcases hτ with rfl | rfl <;> exact (update_of_ne hj ..).trans hs.symm
    exact ⟨s, translateHeight s, (translateHeight_spec.2.2 s).trans_lt (by norm_num), fun _ => rfl,
      by rw [← hs, F.core_exp], by rw [hτj, F.wound_exp _ hj]⟩

end FloerAnalysis.Surgery.WindingFrame

end
