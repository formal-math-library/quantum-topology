/-
Charts at the critical points of the heights of the outer pieces.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.FaceRate
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Swept.PieceZero

/-!
# Charts at finitely many critical points of a piece

At the critical points of a function on the model of a piece, all inside it and non-degenerate,
there are charts with disjoint compact neighbourhoods inside the piece along whose linear fields
the carried function rises.

## Main results

* `HandleCalculus.Trisect.exists_zeroCharts`: the charts.
* `HandleCalculus.Trisect.exists_pos_rate_succ`: the rate at a face from the piece before it.
-/

noncomputable section

open Set Filter Function Topology Canon
open scoped Manifold ContDiff

namespace HandleCalculus.Trisect

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E4 M] [IsManifold (𝓡 4) ∞ M] [T2Space M]
  {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M} (hT : IsTrisection g k T) {c : Fin 3}
  {f : E4 → M} (hfs : ContinuousOn f (Trisection.model (k c)))
  (hinj : InjOn f (Trisection.model (k c))) (himg : f '' Trisection.model (k c) = T c)
  (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k c) \ f ⁻¹' ⋂ d, T d))
include hT hfs hinj himg hfl

/-- **Charts at the critical points inside a piece.** -/
theorem exists_zeroCharts {h : E4 → ℝ} (hh : ContDiff ℝ ∞ h)
    (hint : f '' interior (Trisection.model (k c)) ⊆ interior (T c)) {P : Set E4} (hP : P.Finite)
    (hPm : ∀ q ∈ P, Model.height (k c) q < 0 ∧ fderiv ℝ h q = 0 ∧
      Injective (fderiv ℝ (fderiv ℝ h) q)) :
    ∃ (i : P → ℕ) (e : P → OpenPartialHomeomorph M E4) (N : P → Set M) (D : P → E4 ≃L[ℝ] E4),
      (∀ q, IsCompact (N q) ∧ f q ∈ interior (N q) ∧ N q ⊆ interior (T c) ∧ i q ≤ 4 ∧
        e q ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M ∧ N q ⊆ (e q).source ∧ e q (f q) = 0) ∧
      (Pairwise fun q q' => Disjoint (N q) (N q')) ∧
      (∀ q, ∀ y ∈ N q, y ≠ f q → 0 < fderiv ℝ
        ((fun z => h (invFunOn f (Trisection.model (k c)) z)) ∘ (e q).symm) (e q y)
          (linField (i q) (e q y))) ∧
      (∀ q : P, IsNondegenerateCriticalPoint (𝓡 4)
        (fun z => h (invFunOn f (Trisection.model (k c)) z)) (f q)) ∧
      ∀ (q : P) v, fderiv ℝ (fderiv ℝ h) q v v = 2 * morseForm (i q) (D q v) := by
  have hin : ∀ q ∈ P, q ∈ interior (Trisection.model (k c)) := fun q hq => by
    rw [Model.interior_model]
    exact (hPm q hq).1
  choose i e D hi he hqe he0 hesub hrise hnd hD using fun q : P =>
    exists_zeroChart hT hfs hinj himg hfl hh (hPm q q.2).1 (hint ⟨q, hin q q.2, rfl⟩)
      (hPm q q.2).2.1 (hPm q q.2).2.2
  obtain ⟨U, hU, hdis⟩ := (hP.image f).t2_separation
  have hN : ∀ q : P, ∃ N, IsCompact N ∧ f q ∈ interior N ∧ N ⊆ (e q).source ∩ U (f q) := fun q => by
    have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 4) (M := M)
    obtain ⟨N, hN, hqN, hNs⟩ := exists_compact_subset
      ((e q).open_source.inter (hU (f q)).2) ⟨hqe q, (hU (f q)).1⟩
    exact ⟨N, hN, hqN, hNs⟩
  choose N hNc hqN hNs using hN
  refine ⟨i, e, N, D, fun q => ⟨hNc q, hqN q, fun y hy => hesub q (hNs q hy).1, hi q, he q,
    fun y hy => (hNs q hy).1, he0 q⟩, fun q q' hne => ?_, fun q y hy hne => hrise q y (hNs q hy).1
      hne, hnd, hD⟩
  refine (hdis ⟨q, q.2, rfl⟩ ⟨q', q'.2, rfl⟩ fun hf => hne (Subtype.ext ?_)).mono
    (fun y hy => (hNs q hy).2) fun y hy => (hNs q' hy).2
  exact hinj (interior_subset (hin q q.2)) (interior_subset (hin q' q'.2)) hf

omit hfl

/-- On a face after a piece the next face function, read in the model of the piece, has the rate
of the height. -/
theorem exists_pos_rate_succ {u : Fin 3 → M → ℝ} (hu : IsFaceFunctions T u)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k c) \ f ⁻¹' ⋂ d, T d))
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : E4 | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x))
    {q : E4} (hq : q ∈ Trisection.model (k c)) (hfq : f q ∈ T (c + 1))
    (hnS : f q ∉ ⋂ d, T d) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w, differential (𝓡 4) 𝓘(ℝ, ℝ) (u (c + 1)) (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q w) = μ * fderiv ℝ (Model.height (k c)) q w := by
  have hmem : f q ∈ T c := himg.subset (mem_image_of_mem f hq)
  have hq0 : Model.height (k c) q = 0 := by
    have := (hT.mem_frontier_model_iff hfs hinj himg hfl hcorner hq).2 (.inl hfq)
    rwa [Model.frontier_model] at this
  refine exists_pos_rate (hu.contMDiff _) hq0 (hfl ⟨q, hq, hnS⟩)
    (fun z hz => hu.succ_nonpos c _ (himg.subset (mem_image_of_mem f hz)))
    ((hu.succ_eq_zero_iff c _ hmem).2 hfq) (hu.differential_ne_zero (c + 1) _ ⟨?_, hfq⟩)
  rwa [show c + 1 + 2 = c by fin_cases c <;> rfl]

/-- On a face before a piece the face function of the piece, read in its model, has the rate of
the height, negatively. -/
theorem exists_neg_rate_self {u : Fin 3 → M → ℝ} (hu : IsFaceFunctions T u)
    (hfl : IsLocalDiffeomorphOn (𝓡 4) (𝓡 4) ∞ f (Trisection.model (k c) \ f ⁻¹' ⋂ d, T d))
    (hcorner : ∀ q ∈ Trisection.model (k c), f q ∈ ⋂ c', T c' →
      ∃ a φ, IsOpenEmbedding a ∧ IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ a ∧ a 0 = q ∧
        a ⁻¹' Trisection.model (k c) = {x : E4 | 0 ≤ x 3} ∧
        IsTrisectionChart T φ ∧ ∀ x, 0 ≤ x 3 → f (a x) = φ (cornerMap c x))
    {q : E4} (hq : q ∈ Trisection.model (k c)) (hfq : f q ∈ T (c + 2))
    (hnS : f q ∉ ⋂ d, T d) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ w, differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) (f q)
        (mfderiv (𝓡 4) (𝓡 4) f q w) = -(μ * fderiv ℝ (Model.height (k c)) q w) := by
  have hmem : f q ∈ T c := himg.subset (mem_image_of_mem f hq)
  have hq0 : Model.height (k c) q = 0 := by
    have := (hT.mem_frontier_model_iff hfs hinj himg hfl hcorner hq).2 (.inr hfq)
    rwa [Model.frontier_model] at this
  have hd : ∀ v, differential (𝓡 4) 𝓘(ℝ, ℝ) (fun z => -u c z) (f q) v =
      -differential (𝓡 4) 𝓘(ℝ, ℝ) (u c) (f q) v := fun v =>
    DFunLike.congr_fun (((hu.contMDiff c (f q)).mdifferentiableAt
      (by simp)).hasMFDerivAt.neg).mfderiv v
  obtain ⟨μ, hμ, h⟩ := exists_pos_rate (G := fun z => -u c z) (hu.contMDiff c).neg hq0
    (hfl ⟨q, hq, hnS⟩)
    (fun z hz => neg_nonpos.2 (hu.nonneg c _ (himg.subset (mem_image_of_mem f hz))))
    (by simp [(hu.eq_zero_iff c _ hmem).2 hfq]) fun e =>
      hu.differential_ne_zero c _ ⟨hfq, hmem⟩ (ContinuousLinearMap.ext fun v => by
        have := hd v
        rw [e] at this
        simpa [eq_comm] using this)
  exact ⟨μ, hμ, fun w => by
    linarith [h w, hd (mfderiv (𝓡 4) (𝓡 4) f q w)]⟩

end HandleCalculus.Trisect

end
