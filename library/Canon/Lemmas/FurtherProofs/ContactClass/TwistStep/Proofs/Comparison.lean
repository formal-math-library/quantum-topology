/-
A generator is a boundary for one upper family if a generator beside it is one for another.
-/
import Canon.Lemmas.FloerApplications.Based.HS.SmallTranslateIso
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.PolygonPersistence
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.TriangleSequence

/-!
# Boundaries of two upper families

In an admissible triple let one rigid triangle lead from a generator `x` of the first two families
through a cycle `θ` to a generator `v` of the first and the third, and let every domain without
negative coefficients that avoids the basepoints and leads from `x` through `θ` to a generator lead
to `v`.  Then the triangles through `θ` are a chain map that carries `x` to `v`.  So `v` is a
boundary if `x` is one, for all regular paths near the complex structure.

## Main results

* `FurtherProofs.ContactClass.exists_open_mem_range`: this comparison.
-/

open scoped Manifold Topology Matrix
open Set Filter Function HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.HS (IsTriangleDomain)
open FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ContactClass

/-- The differential is the product of rows with its matrix. -/
theorem hatDifferential_eq_vecMul {D : BasedDiagram} [Fintype D.Generator]
    (J : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (c : D.Generator →₀ ZMod 2) : ⇑(D.hatDifferential J c) = ⇑c ᵥ* hatMatrix D J := by
  classical
  funext y
  conv_lhs => rw [← Finsupp.univ_sum_single c]
  rw [map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_one (c x), ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply,
    smul_eq_mul, smul_eq_mul, mul_one]
  rfl

variable {N : FarFloer.Based.MultiDiagram 3} (Δ : MultiAnalyticData N)

/-- **Boundaries of two upper families.**  Let one rigid triangle of families near the complex
structure lead from `x` through the cycle `θ` to `v`, and let the domains without negative
coefficients that avoid the basepoints lead from `x` and `θ` only to `v`.  Then for regular paths
near the complex structure `v` is a boundary if `x` is one. -/
theorem exists_open_mem_range (hadm : N.IsAdmissible)
    (E : AnalyticData (N.pair 0 1 (by decide))) (E' : AnalyticData (N.pair 0 2 (by decide)))
    (hE : Δ.nearDiagonal ⊆ E.nearDiagonal) (hE' : Δ.nearDiagonal ⊆ E'.nearDiagonal)
    {θ : N.Generator 1 2}
    (hθ : ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)), ∃ K ∈ O,
      (Δ.pairData 1 2 (by decide)).IsPath K ∧ IsRegularBothWays (N.pair 1 2 (by decide)) K ∧
      (N.pair 1 2 (by decide)).hatDifferential K (Finsupp.single θ 1) = 0)
    {x : N.Generator 0 1} {v : N.Generator 0 2}
    (hone : ∀ (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ)
        (SymmetricProductSpace N.Surface N.d))
      (F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)),
      (∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k)) →
      (∀ k, Tendsto (fun n => J n k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace N.Surface N.d)))) →
      (∀ n, IsTriangleFamily (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2) Δ.marked
        Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (F n)) →
      Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace N.Surface N.d)) →
      ∀ᶠ n in atTop, (rigidTriangles (range ∘ N.curve 0) (range ∘ N.curve 1) (range ∘ N.curve 2)
        N.w (F n) x.1 θ.1 v.1).ncard = 1)
    (honly : ∀ (v' : N.Generator 0 2) (f : N.Surface → ℤ),
      IsTriangleDomain (N.curve 0) (N.curve 1) (N.curve 2) x.1 θ.1 v'.1 f →
      (∀ p ∈ range N.w, f p = 0) →
      (∀ p ∈ (univ \ (circleSet (N.curve 0) ∪ circleSet (N.curve 1))) \ circleSet (N.curve 2),
        0 ≤ f p) → v' = v) :
    ∃ O, IsOpen O ∧ complexStructurePath (SymmetricProductSpace N.Surface N.d) ∈ O ∧
      ∃ O', IsOpen O' ∧ complexStructurePath (SymmetricProductSpace N.Surface N.d) ∈ O' ∧
      ∀ J ∈ O, ∀ J' ∈ O', E.IsPath J → E'.IsPath J' →
        IsRegularBothWays (N.pair 0 1 (by decide)) J →
        IsRegularBothWays (N.pair 0 2 (by decide)) J' →
        Finsupp.single x 1 ∈ LinearMap.range ((N.pair 0 1 (by decide)).hatDifferential J) →
        Finsupp.single v 1 ∈ LinearMap.range ((N.pair 0 2 (by decide)).hatDifferential J') := by
  classical
  have := (N.pair 0 1 (by decide)).finite_generator
  have := (N.pair 0 2 (by decide)).finite_generator
  have : Fintype (N.Generator 0 1) := Fintype.ofFinite _
  have : Fintype (N.Generator 0 2) := Fintype.ofFinite _
  -- sequences of paths along which the claim fails
  let T := EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)
  set c : T := complexStructurePath (SymmetricProductSpace N.Surface N.d)
  have hc := Δ.isNearlySymmetricPathFor_complexStructurePath
  set A : Set T := {J | E.IsPath J} ∩ {J | IsRegularBothWays (N.pair 0 1 (by decide)) J}
  set A' : Set T := {J | E'.IsPath J} ∩ {J | IsRegularBothWays (N.pair 0 2 (by decide)) J}
  set B : Set T := {K | (Δ.pairData 1 2 (by decide)).IsPath K} ∩
    {K | IsRegularBothWays (N.pair 1 2 (by decide)) K ∧
      (N.pair 1 2 (by decide)).hatDifferential K (Finsupp.single θ 1) = 0}
  suffices h : ∀ᶠ p in 𝓝[A] c ×ˢ 𝓝[A'] c,
      Finsupp.single x 1 ∈ LinearMap.range ((N.pair 0 1 (by decide)).hatDifferential p.1) →
      Finsupp.single v 1 ∈ LinearMap.range ((N.pair 0 2 (by decide)).hatDifferential p.2) by
    obtain ⟨_, h₁, _, h₂, h⟩ := eventually_prod_iff.1 h
    obtain ⟨O, hO, hcO, hs⟩ := mem_nhdsWithin.1 h₁
    obtain ⟨O', hO', hcO', hs'⟩ := mem_nhdsWithin.1 h₂
    exact ⟨O, hO, hcO, O', hO', hcO', fun J hJ J' hJ' e e' r r' => h (hs ⟨hJ, e, r⟩)
      (hs' ⟨hJ', e', r'⟩)⟩
  by_contra hcon
  have hcg {i j : Fin 3} {hij : i ≠ j} (A : AnalyticData (N.pair i j hij)) (R : Set T) :
      (𝓝[{J : T | A.IsPath J} ∩ R] c).IsCountablyGenerated := by
    have := A.isCountablyGenerated_nhdsWithin_isPath
      A.toNearlySymmetricData.isPath_complexStructurePath
    rw [nhdsWithin_inter']
    infer_instance
  have : (𝓝[A] c).IsCountablyGenerated := hcg E _
  have : (𝓝[A'] c).IsCountablyGenerated := hcg E' _
  have : (𝓝[B] c).IsCountablyGenerated := hcg (Δ.pairData 1 2 (by decide)) _
  have : (𝓝[B] c).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (mem_closure_iff_nhds.2 fun O hO => hθ O hO)
  obtain ⟨K, hK⟩ := exists_seq_tendsto (𝓝[B] c)
  obtain ⟨p, hp, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  obtain ⟨⟨hp, hpA⟩, hp', hpA'⟩ := (tendsto_prod_iff'.1 hp).imp tendsto_nhdsWithin_iff.1
    tendsto_nhdsWithin_iff.1
  obtain ⟨hK, hKB⟩ := tendsto_nhdsWithin_iff.1 hK
  -- paths of the data near the complex structure are tamed by the metric of the smaller data
  have htame {i j : Fin 3} {hij : i ≠ j} (A : AnalyticData (N.pair i j hij))
      (hA : Δ.nearDiagonal ⊆ A.nearDiagonal) {s : ℕ → T} (hs : Tendsto s atTop (𝓝 c))
      (hsA : ∀ᶠ n in atTop, A.IsPath (s n)) : ∀ᶠ n in atTop,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (s n) := by
    have : CompactSpace N.Surface := N.isOfType.compactSpace
    obtain ⟨_, h⟩ := Δ.exists_isNearlySymmetric
    exact (tendsto_nhdsWithin_iff.2 ⟨hs, hsA.mono fun n h => mem_smoothPaths_iff.2
      ⟨h.1, fun t ht x hx => h.2.1 t ht x (hA hx)⟩⟩).eventually
        (eventually_isNearlySymmetricPathFor (h i j).1.2.2.1 (h i j).1.2.2.2.1 hc)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 ((hpA.and hpA').and (hKB.and
    ((htame E hE hp (hpA.mono fun _ h => h.1)).and (htame E' hE' hp' (hpA'.mono fun _ h => h.1)))))
  have hsh := tendsto_add_atTop_nat n₀
  let J : ℕ → Fin 3 → T := fun n => ![(p (n + n₀)).1, K (n + n₀), (p (n + n₀)).2]
  have hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
      (J n k) := fun n k => by
    have h := (hn₀ _ (n₀.le_add_left n)).2
    fin_cases k
    exacts [h.2.1, h.1.1, h.2.2]
  have hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 c) := fun k => by
    fin_cases k
    exacts [hp.comp hsh, hK.comp hsh, hp'.comp hsh]
  have hR n := hn₀ _ (n₀.le_add_left n)
  obtain ⟨F, hF, hev⟩ := exists_seq_hatMatrix_mul_triangleMatrix Δ hadm (fun _ => hc) le_rfl
    (Δ.isTriangleFamily_complexStructure 0 1 2) hJ hlim (fun n => (hR n).1.1.2)
    (fun n => (hR n).2.1.2.1) (fun n => (hR n).1.2.2) θ fun n => (hR n).2.1.2.2
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  have hsh := tendsto_add_atTop_nat n₁
  obtain ⟨n, hn⟩ := (hone (fun n => J (n + n₁)) (fun n => F (n + n₁)) (fun n => hJ _)
    (fun k => (hlim k).comp hsh) (fun n => (hn₁ _ (n₁.le_add_left n)).1) (hF.comp hsh)).exists
  obtain ⟨hfam, hmul⟩ := hn₁ _ (n₁.le_add_left n)
  refine hbad (n + n₁ + n₀) ?_
  rintro ⟨c, hc⟩
  -- the row of `x` in the triangle matrix
  have hrow : ∀ v' : N.Generator 0 2, triangleMatrix (i := 0) (F (n + n₁)) θ x v' =
      Finsupp.single v 1 v' := fun v' => by
    by_cases hv : v' = v
    · rw [hv, Finsupp.single_eq_same, triangleMatrix, hn, Nat.cast_one]
    · rw [Finsupp.single_eq_of_ne hv]
      by_contra h0
      obtain ⟨u, ψ, hψ, -, hu⟩ := nonempty_rigidTriangles_of_triangleMatrix_ne_zero h0
      obtain ⟨f, hf, hf0, hfn, -⟩ := FarFloer.Based.HS.exists_nonneg_domain_of_mem_moduli Δ hfam
        hψ hu
      exact hv (honly v' f hf hf0 hfn)
  have h₁ : ⇑c ᵥ* hatMatrix (N.pair 0 1 (by decide)) (J (n + n₁) 0) = Pi.single x 1 := by
    rw [← Finsupp.single_eq_pi_single, ← hc]
    exact (hatDifferential_eq_vecMul _ _).symm
  refine ⟨Finsupp.equivFunOnFinite.symm (⇑c ᵥ* triangleMatrix (F (n + n₁)) θ), ?_⟩
  refine DFunLike.coe_injective ((hatDifferential_eq_vecMul _ _).trans ?_)
  rw [Finsupp.coe_equivFunOnFinite_symm]
  refine (Matrix.vecMul_vecMul _ _ _).trans ?_
  refine (congrArg (⇑c ᵥ* ·) hmul.symm).trans ((Matrix.vecMul_vecMul _ _ _).symm.trans ?_)
  refine (congrArg (· ᵥ* triangleMatrix (F (n + n₁)) θ) h₁).trans ?_
  rw [Matrix.single_one_vecMul]
  exact funext hrow

end FurtherProofs.ContactClass

end
