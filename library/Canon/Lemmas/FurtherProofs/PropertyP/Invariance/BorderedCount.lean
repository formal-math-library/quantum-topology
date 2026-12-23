/-
Signed counts of solutions of almost complex linear equations with finitely many conditions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BorderedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.Charts

/-!
# Signed counts with conditions

The solutions of a path of equations, which satisfy finitely many conditions with finitely many
further unknowns, are counted with the signs of the linearised equations and conditions.  If the
linearised equations are complex linear up to compact operators, then the numbers of solutions at
the ends agree.

## Main results

* `Invariance.sum_complexSign_border_eq`: the signed counts at the ends agree.
-/

open Set Filter Topology Module
open scoped NNReal ENNReal RealInnerProductSpace

namespace FurtherProofs.PropertyP.Invariance

variable {E F V W H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace E]
  [CompleteSpace F] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  {G S : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S]
  {J : E →L[ℝ] E} {J' : F →L[ℝ] F} {K : W →L[ℝ] W} {K' : V →L[ℝ] V} {σ : S → S → ℝ≥0∞}
  {j : E × W →L[ℝ] H} {L : S → ℝ × E →L[ℝ] F} {l : S → ℝ × E →L[ℝ] V} {m : S → W →L[ℝ] V}
  {D : S → S → ℝ × H}

/-- **The signed counts of solutions with conditions at the ends of a regular path agree.**  The
conditions `l y` are only determined on the kernels of the linearised equations `L y`; there they
are continuous in charts, and the group carries them along up to isomorphisms of a connected set
`Q`. -/
theorem sum_complexSign_border_eq [IsIsometricSMul G S] (hJ : J ∘L J = -.id ℝ E)
    (hJ' : J' ∘L J' = -.id ℝ F) (hK : K ∘L K = -.id ℝ W) (hK' : K' ∘L K' = -.id ℝ V)
    (hj : Function.Injective j)
    (hreg : ∀ y, IsRegular (X := ℝ × E × W) (pathBorder (L y) (l y) (m y)))
    (hL : ∀ y, IsAlmostComplex J J' (L y ∘L .inr ℝ ℝ E))
    (hσ : ∀ (g : G) (y y' : S), σ (g • y) (g • y') = σ y y')
    (hchart : ∀ z, ∃ (U : Set (ℝ × E × W)) (Ψ : ℝ × E × W → F × V) (χ : ℝ × E × W → S)
      (l₀ : ℝ × E →L[ℝ] V) (l' : ℝ × E × W → ℝ × E →L[ℝ] V),
      IsZeroChart G σ j D z U Ψ χ ∧ fderiv ℝ Ψ 0 = pathBorder (L z) l₀ (m z) ∧
        (∀ v, L z v = 0 → l₀ v = l z v) ∧
        (∀ᶠ x in 𝓝[{x | Ψ x = 0}] 0, ∀ v, L (χ x) v = 0 → l' x v = l (χ x) v) ∧
        Tendsto (fun x => pathBorder (L (χ x)) (l' x) (m (χ x))) (𝓝[{x | Ψ x = 0}] 0)
          (𝓝 (pathBorder (L z) l₀ (m z))))
    {Q : Set (V →L[ℝ] V)} (hQ : IsPreconnected Q) (hQ1 : .id ℝ V ∈ Q)
    (hQi : ∀ T ∈ Q, T.IsInvertible)
    (hG : ∀ (g : G) (y : S), ∃ (A : E →L[ℝ] E) (B : F →L[ℝ] F) (R : H →ₗᵢ[ℝ] H), ∃ T ∈ Q,
      IsComplexIso J J A ∧ IsComplexIso J' J' B ∧ (∀ w, L (g • y) (w.1, A w.2) = B (L y w)) ∧
        (∀ w, L y w = 0 → l (g • y) (w.1, A w.2) = T (l y w)) ∧ m (g • y) = T ∘L m y ∧
        (∀ w, j (A w.1, w.2) = R (j w)) ∧ ∀ y', D (g • y) (g • y') = ((D y y').1, R (D y y').2))
    (hfirst : ∀ z (k : ℝ × E × W), L z (k.1, k.2.1) = 0 → ∀ c : ℝ≥0, 0 < c → ∀ᶠ p in 𝓝 (z, z),
      (∃ g : G, g • p.1 = p.2) →
        ENNReal.ofReal |⟪j k.2, (D z p.1).2 - (D z p.2).2⟫| ≤ c * (σ p.1 z + σ p.2 z))
    {τ : S → ℝ} (hτc : Continuous τ) (hτ : ∀ (g : G) (y : S), τ (g • y) = τ y)
    (hτD : ∀ z y, (D z y).1 = τ y - τ z) {a b : ℝ} (hab : a < b)
    (hcompact : ∀ y : ℕ → S, (∀ n, τ (y n) ∈ Icc a b) → ∃ (z : S) (φ : ℕ → ℕ) (g : ℕ → G),
      StrictMono φ ∧ Tendsto (fun n => g n • y (φ n)) atTop (𝓝 z))
    (hend : ∀ z, τ z = a ∨ τ z = b →
      (border (L z ∘L .inr ℝ ℝ E) (l z ∘L .inr ℝ ℝ E) (m z)).IsInvertible)
    {Ra Rb : Finset S} (hRa : ∀ r ∈ Ra, τ r = a) (hRb : ∀ r ∈ Rb, τ r = b)
    (hRa' : ∀ y, τ y = a → ∃! r, r ∈ Ra ∧ ∃ g : G, g • y = r)
    (hRb' : ∀ y, τ y = b → ∃! r, r ∈ Rb ∧ ∃ g : G, g • y = r) :
    ∑ r ∈ Ra, complexSign (J.prodMap K) (J'.prodMap K')
        (border (L r ∘L .inr ℝ ℝ E) (l r ∘L .inr ℝ ℝ E) (m r)) =
      ∑ r ∈ Rb, complexSign (J.prodMap K) (J'.prodMap K')
        (border (L r ∘L .inr ℝ ℝ E) (l r ∘L .inr ℝ ℝ E) (m r)) := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  have hJK := prodMap_comp_self hJ hK
  have hJK' := prodMap_comp_self hJ' hK'
  have hLm : ∀ y (l : ℝ × E →L[ℝ] V) (m : W →L[ℝ] V),
      IsAlmostComplex (J.prodMap K) (J'.prodMap K') (pathBorder (L y) l m ∘L .inr ℝ ℝ (E × W)) :=
    fun y l m => (hL y).border K K' (l ∘L .inr ℝ ℝ E) m
  have hpos (y : S) : ∃ k, IsPositive (J.prodMap K) (J'.prodMap K')
      (pathBorder (L y) (l y) (m y)) k := by
    obtain ⟨v, hv0, -⟩ := finrank_eq_one_iff'.1 (hreg y).2
    have hv0' : (v : ℝ × E × W) ≠ 0 := fun h0 => hv0 (Subtype.ext h0)
    rcases isPositive_or_isPositive_neg hJK hJK' (hreg y) (hLm y _ _) v.2 hv0' with h1 | h1
    exacts [⟨_, h1⟩, ⟨_, h1⟩]
  choose k hk using hpos
  have hsign (r : S) (hr : τ r = a ∨ τ r = b) : complexSign (J.prodMap K) (J'.prodMap K')
      (border (L r ∘L .inr ℝ ℝ E) (l r ∘L .inr ℝ ℝ E) (m r)) = SignType.sign (k r).1 :=
    ((hk r).sign_fst hJK hJK' (hreg r) (hLm r _ _) (hend r hr)).1
  rw [Finset.sum_congr rfl fun r hr => hsign r (.inl (hRa r hr)),
    Finset.sum_congr rfl fun r hr => hsign r (.inr (hRb r hr))]
  refine sum_sign_fst_eq (F := F × V) hj (fun y => (hk y).2.1) hσ (fun z => ?_) (fun g y => ?_)
    (fun z => hfirst z (k z) (congrArg Prod.fst (hk z).1)) hτc hτ hτD hab hcompact
    (fun z hz => ((hk z).sign_fst hJK hJK' (hreg z) (hLm z _ _) (hend z hz)).2) hRa hRb hRa' hRb'
  · obtain ⟨U, Ψ, χ, l₀, l', h, hΨ, hl₀, hl', hlim⟩ := hchart z
    have hreg₀ := (hreg z).pathBorder_congr hl₀
    have hk₀ := (hk z).pathBorder_congr hJ hJ' hK hK' (hL z) (hreg z) hl₀
    refine ⟨U, Ψ, χ, h, hΨ ▸ hreg₀, by rw [hΨ, hk₀.1], ?_⟩
    obtain ⟨v, hvc, hvz, hv⟩ := hk₀.exists_continuousAt hJK hJK' hreg₀ (hLm z _ _)
    have h1 : Tendsto (fun x => v (pathBorder (L (χ x)) (l' x) (m (χ x)))) (𝓝[{x | Ψ x = 0}] 0)
        (𝓝 (k z)) := by
      have h2 := hvc.tendsto.comp hlim
      rwa [hvz] at h2
    refine ((continuousAt_unitVector hj (hk z).2.1).tendsto.comp h1).congr' ?_
    filter_upwards [hlim.eventually hv, hl'] with x hx hlx
    have h2 := (hreg (χ x)).pathBorder_congr hlx
    obtain ⟨c, hc, hck⟩ := (hx h2 (hLm _ _ _)).exists_smul_eq hJK hJK' h2 (hLm _ _ _)
      ((hk (χ x)).pathBorder_congr hJ hJ' hK hK' (hL _) (hreg _) hlx)
    rw [hck, unitVector_smul j hc]
    rfl
  · obtain ⟨A, B, R, T, hT, hA, hB, hAB, hl, hm, hjA, hD⟩ := hG g y
    refine ⟨A.prodMap (.id ℝ W), R, ?_, hjA, hD⟩
    have h1 := (hreg y).pathBorder_comp (hQi T hT)
    have h2 := (hk y).pathBorder_comp hJ hJ' hK hK' (hL y) (hreg y) hQ (B := id)
      continuousOn_id hQi hQ1 hT rfl
    have h3 := h2.pathBorder_map hJ hJ' hK hK' (hL y) (hL (g • y)) h1.1 (hm ▸ hreg (g • y)) hA hB
      hAB hl
    exact (hm.symm ▸ h3).exists_smul_eq hJK hJK' (hreg _) (hLm _ _ _) (hk _)

end FurtherProofs.PropertyP.Invariance
