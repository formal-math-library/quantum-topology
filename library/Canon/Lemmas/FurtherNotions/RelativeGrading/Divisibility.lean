/-
The indeterminacy of the relative grading is the divisibility of the first Chern class.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FactorizationHomology.ModelDisk
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.Diag.AdmissiblePullback
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.DualLift
import Canon.Lemmas.HeegaardFloer.ChernPairingNeg
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.FurtherNotions.RelativeGrading.LoopPairing

/-!
# The indeterminacy and the first Chern class

The indeterminacy of the relative grading of the generators of a `Spin^c` structure `s` is formed
from the numbers `μ - 2 n` of the classes of Whitney disks from a generator to itself.  These are
the values `⟨c₁(s), H(φ)⟩` of the first Chern class on the classes of the periodic domains `φ`: the
domain of a loop, less its multiplicity at the basepoint, is periodic and has this value, and every
periodic domain arises so.  Hence the indeterminacy is their greatest common divisor, the number
`d(s)` of Theorem 4.9 of Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*.

## Main results

* `FurtherNotions.RelativeGrading.dvd_gradingIndeterminacy_iff`: the common divisors of the values.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FurtherNotions.RelativeGrading

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {s : Manifold.VectorFieldClass (𝓡 3) M}

/-- The pairing sees the domain on the surface off the circles only. -/
theorem hasChernPairing_congr {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {φ φ' : M → ℤ}
    {k : ℤ} (h : HasChernPairing o H₁ H₂ α β φ s k)
    (he : ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ' y = φ y) :
    HasChernPairing o H₁ H₂ α β φ' s k := by
  obtain ⟨e, hf, u, hu, θ, ho, hs, hus, hθ, hθ1, ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, h₁, h₂, hj⟩,
    hk⟩ := h
  exact ⟨e, hf, u, hu, θ, ho, hs, hus, hθ, hθ1, ⟨F₁, F₂, f₁, f₂, hF₁, hF₂, hc₁, hc₂, h₁, h₂,
    fun y hy => (hj y hy).trans (congrArg Int.cast (he y hy).symm)⟩, hk⟩

/-- A domain that is zero pairs to zero. -/
theorem eq_zero_of_hasChernPairing_zero {n k : ℕ} {H₁ H₂ : Set M}
    {α β : Fin (n + k - 1) → Circle → M} {w : Fin k → M}
    (hD : Manifold3.IsPointedHeegaardDiagram n k H₁ H₂ α β w) {φ : M → ℤ} {a : ℤ}
    (h : HasChernPairing o H₁ H₂ α β φ s a)
    (h0 : ∀ y ∈ (H₁ ∩ H₂) \ (Manifold3.circleSet α ∪ Manifold3.circleSet β), φ y = 0) : a = 0 := by
  have := SpinAdmissible.hasChernPairing_unique hD h
    (hasChernPairing_congr h.neg fun y hy => by rw [h0 y hy, neg_zero])
  omega

omit [CompactSpace M] in
/-- Without circles there is no indeterminacy. -/
theorem gradingIndeterminacy_eq_zero_of_genus_eq_zero {D : AnalyticDiagram o} (hD : D.genus = 0)
    (G : Set D.Generator) : D.gradingIndeterminacy G = 0 := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  unfold AnalyticDiagram.gradingIndeterminacy gradingIndeterminacyModel
  rw [Int.natAbs_eq_zero, ← Submodule.IsPrincipal.eq_bot_iff_generator_eq_zero, eq_bot_iff,
    Ideal.span_le]
  rintro k ⟨x, -, ψ, μ, n, hμ, hn, rfl⟩
  have key := SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S) _ _ z ψ
  simp [key.1 μ hμ, key.2 n hn]

/-- **The indeterminacy is the divisibility of the first Chern class.**  In a manifold with a
positive frame an integer divides the indeterminacy of the relative grading of the generators of `s`
exactly when it divides the value of `c₁(s)` on each periodic domain. -/
theorem dvd_gradingIndeterminacy_iff {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (D : AnalyticDiagram o) (hs : (D.spinGenerators s).Nonempty) (m : ℤ) :
    m ∣ D.gradingIndeterminacy (D.spinGenerators s) ↔ ∀ (φ : M → ℤ) (k : ℤ),
      Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
        (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ →
      HasChernPairing o D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
        (fun i => D.inclusion ∘ D.upper i) φ s k → m ∣ k := by
  have hι := D.isDiagram.complexStructure
  have hsp := D.isDiagram.isPointed
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · -- without circles every periodic domain is zero
    rw [gradingIndeterminacy_eq_zero_of_genus_eq_zero hd]
    refine iff_of_true (dvd_zero m) fun φ k hφ hk =>
      (eq_zero_of_hasChernPairing_zero hsp hk fun y hy => ?_).symm ▸ dvd_zero m
    have : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => (hd ▸ i).elim0⟩
    have h0 : ∀ c : Fin (D.genus + 1 - 1) → Circle → M, Manifold3.circleSet c = ∅ := fun c =>
      iUnion_of_empty _
    have hz : D.inclusion D.basepoint ∈ D.lowerBody ∩ D.upperBody :=
      hι.range_eq.le (mem_range_self _)
    rw [h0, h0, union_empty, sdiff_empty] at hy
    refine (hφ.1 _ ?_ y ?_).trans (hφ.2.1 _ rfl)
    · rwa [h0, h0, union_empty, sdiff_empty]
    · rw [h0, h0, union_empty, sdiff_empty]
      exact hsp.isHeegaardSplitting.isConnected_inter.isPreconnected.subset_connectedComponentIn hz
        Subset.rfl hy
  set P := AnalyticBridge.pointed D hd
  have hb : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := P.w_notMem (0 : Fin 1)
  have hcirc : ∀ c : Fin (D.genus + 1 - 1) → Circle → D.Surface,
      (Manifold3.circleSet fun i => D.inclusion ∘ c i) = D.inclusion '' Manifold3.circleSet c :=
    fun c => Manifold3.circleSet_comp ..
  -- the pairing of a loop
  have hloop := fun {x : D.Generator} (hx : x ∈ D.spinGenerators s)
      {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1} {μ : ℤ}
      {f : D.Surface → ℤ} (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ)
      (hf : IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ f) =>
    hasChernPairing_loop he ho hsp hι.contMDiff hι.isEmbedding hι.injective_mfderiv hι.range_eq
      P.isCurveFamily_lower P.isCurveFamily_upper P.crosses P.contMDiff_lower P.contMDiff_upper
      x.2 hx hμ hf
  refine ⟨fun h φ k hφ hk => ?_, fun h => Int.dvd_natAbs.2 (Ideal.mem_span_singleton.1
    ((Ideal.span_le (I := Ideal.span {m})).2 ?_ (Submodule.IsPrincipal.generator_mem _)))⟩
  · -- a class from a generator to itself with this domain, up to a constant
    have h0 : φ (D.inclusion D.basepoint) = 0 := hφ.2.1 _ rfl
    obtain ⟨x, hx⟩ := hs
    have hQ : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet P.lower)
        (Manifold3.circleSet P.upper) {D.basepoint} (φ ∘ D.inclusion) := by
      refine Manifold3.IsPeriodicDomain.comp hι.isEmbedding ?_
      rw [image_univ, hι.range_eq, image_singleton]
      exact (hcirc D.lower) ▸ (hcirc D.upper) ▸ hφ
    obtain ⟨ψ, c, hf⟩ : ∃ (ψ : WhitneyClass (torus (range ∘ P.lower)) (torus (range ∘ P.upper))
        x.1 x.1) (c : ℤ), IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ
          fun p => φ (D.inclusion p) + c := by
      rcases (show 2 ≤ P.d ∨ P.d = 1 by have := P.d_pos; omega) with h2 | h1
      · obtain ⟨ψ, hψ⟩ := PointedDiagram.exists_isDomain_of_isPeriodicDomain h2 x hQ
        exact ⟨ψ, 0, by simp only [add_zero]; exact hψ⟩
      · exact PointedDiagram.exists_isDomain_add_of_isPeriodicDomain h1 x.2 hQ
    obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex P.isCurveFamily_lower
      P.isCurveFamily_upper P.crosses ψ
    have hk' := (hloop hx hμ hf).2
    simp only [h0, zero_add, add_sub_cancel_right] at hk'
    obtain rfl : k = μ - 2 * c := SpinAdmissible.hasChernPairing_unique hsp hk
      (hasChernPairing_congr hk' fun y hy => by
        obtain ⟨p, rfl⟩ := hι.range_eq.ge hy.1
        exact (hι.isEmbedding.injective.extend_apply (φ ∘ D.inclusion) 0 p).symm)
    exact h.trans (Int.natAbs_dvd.2 ((Submodule.IsPrincipal.mem_iff_generator_dvd _).1
      (Ideal.subset_span ⟨x, hx, ψ, μ, c, hμ, (hf _ hb c).2
        ((zero_add c).symm.trans (congrArg (· + c) h0.symm)), rfl⟩)))
  · rintro _ ⟨x, hx, ψ, μ, n, hμ, hn, rfl⟩
    obtain ⟨f, hf⟩ := exists_isDomain ψ
    obtain ⟨hP, hk⟩ := hloop hx hμ hf
    obtain rfl : n = f D.basepoint := (hf _ hb n).1 hn
    refine Ideal.mem_span_singleton.2 (h _ _ ?_ hk)
    have he : extend D.inclusion (fun p => f p - f D.basepoint) 0 ∘ D.inclusion =
        fun p => f p - f D.basepoint := funext fun x => hι.isEmbedding.injective.extend_apply ..
    have himg := Diag.isPeriodicDomain_image hι.isEmbedding (φ := extend D.inclusion
      (fun p => f p - f D.basepoint) 0) (he ▸ hP)
    rw [image_univ, hι.range_eq, image_singleton] at himg
    exact (hcirc D.lower).symm ▸ (hcirc D.upper).symm ▸ himg

end FurtherNotions.RelativeGrading

end
