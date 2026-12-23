/-
Signed counts of solutions of equations which are almost complex linear.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Charts

/-!
# Signed counts for almost complex linear equations

If the linearised equations are complex linear up to compact operators, then their kernels along a
path of equations are oriented by this complex structure.  So the numbers of solutions at the ends,
counted with the signs of the linearised equations, agree.

## Main results

* `Invariance.sum_complexSign_eq`: the signed counts at the ends agree.
-/

open Set Filter Topology Module
open scoped NNReal ENNReal RealInnerProductSpace

namespace FurtherProofs.PropertyP.Invariance

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace E]
  [CompleteSpace F] {G S : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {σ : S → S → ℝ≥0∞} {j : E →L[ℝ] H} {L : S → ℝ × E →L[ℝ] F}
  {D : S → S → ℝ × H}

/-- **The signed counts of solutions at the ends of a regular path agree.**  Near each solution the
classes have a chart by zeros; the linearised equations are onto with kernels of dimension one and
almost complex linear; the group acts by complex linear isometries; to first order the pairing with
a vector of the kernel is constant on orbits; and the solutions over `[a, b]` are compact modulo
the group.  The solutions over the ends are regular, and are counted with the signs of their
linearised equations. -/
theorem sum_complexSign_eq [IsIsometricSMul G S] (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (hj : Function.Injective j) (hreg : ∀ y, IsRegular (L y))
    (hL : ∀ y, IsAlmostComplex J J' (L y ∘L .inr ℝ ℝ E))
    (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
    (hchart : ∀ z, ∃ (U : Set (ℝ × E)) (Ψ : ℝ × E → F) (χ : ℝ × E → S),
      IsZeroChart G σ j D z U Ψ χ ∧ fderiv ℝ Ψ 0 = L z ∧
        Tendsto (L ∘ χ) (𝓝[{x | Ψ x = 0}] 0) (𝓝 (L z)))
    (hG : ∀ (g : G) (y : S), ∃ (A : E →L[ℝ] E) (B : F →L[ℝ] F) (R : H →ₗᵢ[ℝ] H),
      IsComplexIso J J A ∧ IsComplexIso J' J' B ∧ (∀ w, L (g • y) (w.1, A w.2) = B (L y w)) ∧
        (∀ w, j (A w) = R (j w)) ∧ ∀ y', D (g • y) (g • y') = ((D y y').1, R (D y y').2))
    (hfirst : ∀ z k, L z k = 0 → ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z), (∃ g : G, g • p.1 = p.2) →
      ENNReal.ofReal |⟪j k.2, (D z p.1).2 - (D z p.2).2⟫| ≤ c * (σ p.1 z + σ p.2 z))
    {τ : S → ℝ} (hτc : Continuous τ) (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y)
    (hτD : ∀ z y, (D z y).1 = τ y - τ z) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b → (L z ∘L .inr ℝ ℝ E).IsInvertible)
    {Ra Rb : Finset S} (hRa : ∀ r ∈ Ra, τ r = a) (hRb : ∀ r ∈ Rb, τ r = b)
    (hRa' : ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r)
    (hRb' : ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) :
    ∑ r ∈ Ra, complexSign J J' (L r ∘L .inr ℝ ℝ E) =
      ∑ r ∈ Rb, complexSign J J' (L r ∘L .inr ℝ ℝ E) := by
  have hpos (y : S) : ∃ k, IsPositive J J' (L y) k := by
    obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.1 (hreg y).2
    have hv0' : (v : ℝ × E) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
    rcases isPositive_or_isPositive_neg hJ hJ' (hreg y) (hL y) v.2 hv0' with h1 | h1
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  choose k hk using hpos
  have hsign (r : S) (hr : τ r = a ∨ τ r = b) :
      complexSign J J' (L r ∘L .inr ℝ ℝ E) = SignType.sign (k r).1 :=
    ((hk r).sign_fst hJ hJ' (hreg r) (hL r) (hend r hr)).1
  rw [Finset.sum_congr rfl fun r hr => hsign r (.inl (hRa r hr)),
    Finset.sum_congr rfl fun r hr => hsign r (.inr (hRb r hr))]
  refine sum_sign_fst_eq (F := F) hj (fun y => (hk y).2.1) hσ (fun z => ?_) (fun g y => ?_)
    (fun z => hfirst z (k z) (hk z).1) hτc hτ hτD hab hcompact
    (fun z hz => ((hk z).sign_fst hJ hJ' (hreg z) (hL z) (hend z hz)).2) hRa hRb hRa' hRb'
  · obtain ⟨U, Ψ, χ, h, hΨ, hχ⟩ := hchart z
    obtain ⟨v, hvc, hvz, hv⟩ := (hk z).exists_continuousAt hJ hJ' (hreg z) (hL z)
    refine ⟨U, Ψ, χ, h, hΨ ▸ hreg z, by rw [hΨ, (hk z).1], ?_⟩
    have h1 : Tendsto (fun x => v (L (χ x))) (𝓝[{x | Ψ x = 0}] 0) (𝓝 (k z)) := by
      have h2 := hvc.tendsto.comp hχ
      rwa [hvz] at h2
    refine ((continuousAt_unitVector hj (hk z).2.1).tendsto.comp h1).congr' ?_
    filter_upwards [hχ.eventually hv] with x hx
    obtain ⟨c, hc, hck⟩ := (hx (hreg _) (hL _)).exists_smul_eq hJ hJ' (hreg _) (hL _) (hk (χ x))
    rw [hck, unitVector_smul j hc]
    rfl
  · obtain ⟨A, B, R, hA, hB, hAB, hjA, hD⟩ := hG g y
    exact ⟨A, R, ((hk y).map hJ hJ' (hreg y) (hL y) hA hB hAB).exists_smul_eq hJ hJ' (hreg _) (hL _)
      (hk _), hjA, hD⟩

end FurtherProofs.PropertyP.Invariance
