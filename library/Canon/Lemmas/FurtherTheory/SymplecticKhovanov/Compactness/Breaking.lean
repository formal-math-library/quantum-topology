/-
Discs of index two of a confined pair subconverge or break into two discs of index one.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.DiscClasses
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Compactness.FiniteStrips

/-!
# Breaking in index two

Let all discs of a confined pair be regular, of index the difference of the degrees of their ends.
Then a sequence of discs of one class that lowers the degree by two has a subsequence that
converges up to translation, to a disc of the class, or that comes near a pair of consecutive discs
of index one with this juxtaposed class.

## Main results

* `SeidelSmith.IsConfinedPair.exists_tendsto_or_isNearBroken`: the alternative.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {Tα Tβ K : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {e : X → W}
  {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ} {x z : X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {deg : X → ℤ}

/-- **Breaking in index two.** -/
theorem IsConfinedPair.exists_tendsto_or_isNearBroken (h : IsConfinedPair Tα Tβ J e θ gα gβ K)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hreg : HasRegularDiscs p Tα Tβ J deg) (hx : x ∈ Tα ∩ Tβ)
    (hz : z ∈ Tα ∩ Tβ) (hxz : deg x - deg z = 2) {φ : WhitneyClass Tα Tβ x z}
    (w : ℕ → moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ) :
    (∃ q, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n =>
      UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin d → ℂ) J Tα Tβ x z φ (w (k n))) atTop (𝓝 q)) ∨
    ∃ y u v, ∃ hu : IsDiscBetween Tα Tβ J x y u, ∃ hv : IsDiscBetween Tα Tβ J y z v,
      deg x - deg y = 1 ∧ deg y - deg z = 1 ∧
      φ = juxtapose (Quot.mk _ ⟨u, hu.isWhitneyDisk⟩) (Quot.mk _ ⟨v, hv.isWhitneyDisk⟩) ∧
      ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        GLUB.IsNearBroken (GLUB.stripCurve e u) (GLUB.stripCurve e v) ε
          (GLUB.stripCurve e (w (k n)).1) := by
  have he := h.isClosedEmbedding.isEmbedding
  have : T2Space X := he.t2Space
  have hmem := fun {u : C(closedBall (0 : ℂ) 1, X)} =>
    mem_moduliSpace_iff (u := u) h.tamedPath.1 hx hz (φ := φ)
  choose hw hφ using fun n => hmem.1 (w n).2
  obtain ⟨j, hj, m, q, v, c, rfl, rfl, hv, hlim⟩ := h.exists_chain hw
  have hlt := fun i => h.straight.degree_lt h.tamedPath hp hp' hreg (hv i).1 (hv i).2
  have hm := natCast_le_sub_of_forall_lt (f := deg ∘ q) hlt
  match m with
  | 0 => simp at hxz
  | 1 =>
    have ht := hlim.tendsto_translate he.isInducing
    have htw := fun n => translate_mem_moduliSpace (w (j n)).2 (c n 0)
    obtain ⟨n, hn⟩ := (ht.eventually (h.straight.eventually_mk_eq h.tamedPath (hv 0).1)).exists
    obtain ⟨ht₁, ht₂⟩ := hmem.1 (htw n)
    have hvφ := hmem.2 ⟨(hv 0).1, (hn ht₁.isWhitneyDisk).symm.trans ht₂⟩
    refine Or.inl ⟨UnparametrizedModuliSpace.mk _ J _ _ _ _ φ ⟨v 0, hvφ⟩, j, hj, ?_⟩
    refine ((GLUB.isOpenQuotientMap_mk.continuous.tendsto _).comp
      (tendsto_subtype_rng.2 ht : Tendsto (fun n => (⟨_, htw n⟩ :
        moduliSpace 𝓘(ℝ, Fin d → ℂ) J Tα Tβ _ _ φ)) atTop (𝓝 ⟨v 0, hvφ⟩))).congr fun n => ?_
    exact ((GLUB.mk_eq_mk_iff _ _).2 (GLUB.isTranslate_translate _ _)).symm
  | 2 =>
    have hnear := fun {ε : ℝ} (hε : 0 < ε) => GLUA.eventually_isSplicedAt_of_isChainLimit hlim
      (f₁ := GLUB.stripCurve e (v 0)) (f₂ := GLUB.stripCurve e (v 1)) (r₁ := 0) (r₂ := 0)
      (fun s t => by rw [add_zero]; exact congrArg e (GLUB.apply_stripPointIn _ s t))
      (fun s t => by rw [add_zero]; exact congrArg e (GLUB.apply_stripPointIn _ s t)) hε
    have hcurve : ∀ n, GLUB.stripCurve e (w (j n)).1 = fun (s : Icc (0 : ℝ) 1) t =>
        e (stripForm (w (j n)).1 (↑s, t)) := fun n =>
      funext fun s => funext fun t => congrArg e (GLUB.apply_stripPointIn _ s t)
    have h₀ : deg (q 1) < deg (q 0) := hlt 0
    have h₁ : deg (q (Fin.last 2)) < deg (q 1) := hlt 1
    refine Or.inr ⟨q 1, v 0, v 1, (hv 0).1, (hv 1).1, by omega, by omega, ?_, j, hj,
      fun ε hε => ?_⟩
    · obtain ⟨ε, hε, H⟩ :=
        h.straight.exists_forall_mk_eq_juxtapose h.tamedPath he (hv 0).1 (hv 1).1
      obtain ⟨n, hn⟩ := (hnear hε).exists
      exact (hφ (j n)).symm.trans (H _ _ _ _ ((hcurve n).symm ▸ hn))
    · filter_upwards [hnear (half_pos hε)] with n hn
      exact hcurve n ▸ hn.isNearBroken (half_pos hε) (half_lt_self hε)
  | m + 3 =>
    simp only [Function.comp_apply] at hm
    push_cast at hm
    omega

end SeidelSmith
