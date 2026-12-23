/-
Lists of instantons on the line over the neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Proofs.NeckLists
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveInstantons
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CurveMotion

/-!
# Lists of instantons on the line over the neck

On the product of the line with the neck of the curve of genus two there are instantons of charge
two between flat connections whose signs differ at the last place.  The instantons near them, over
one point at which a section of the neck vanishes, are counted with signs.

## Main result

* `FurtherProofs.PropertyP.exists_section_instantonLists`: the sums of the signs are not zero for
  one section of the neck.
-/

open scoped ComplexConjugate ContDiff Manifold Quaternion Real Topology
open Set Manifold Filter MeasureTheory
open FloerAnalysis.Diag.Hyperelliptic
open FarTopology.InstantonClosed (contMDiff_transition)
open InstantonFloer.Closed (Form OrientedFrame matForm)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

/-- The weights of the loops are bounded. -/
private theorem IsLoopProfile.exists_mem_Icc {κ : Fin 2 → ℝ → ℝ → ℝ} (hκ : IsLoopProfile κ)
    {σ : ℤˣ} (hσ : ∀ k t r, σ • κ k t r ≤ 0) : ∃ b, ∀ k t r, σ • κ k t r ∈ Icc (-b) 0 := by
  have h1 : ∀ k, ∃ C, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖κ k p.1 p.2‖ ≤ C := fun k =>
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => κ k p.1 p.2) (hκ.contDiff k).continuous.continuousOn
  choose C hC using h1
  refine ⟨max (C 0) (C 1), fun k t r => ⟨?_, hσ k t r⟩⟩
  have h2 := hκ.add_int k (Int.fract t) (Int.fract r) ⌊t⌋ ⌊r⌋
  rw [Int.fract_add_floor, Int.fract_add_floor] at h2
  have h3 : |κ k t r| ≤ max (C 0) (C 1) := by
    rw [h2]
    refine (hC k (Int.fract t, Int.fract r) ⟨⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩,
      Int.fract_nonneg r, (Int.fract_lt_one r).le⟩).trans ?_
    fin_cases k
    exacts [le_max_left _ _, le_max_right _ _]
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using (abs_le.1 h3).1
  · simpa using (abs_le.1 h3).2

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ} {up : ℂ → Curve 2}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction (Fin 2 → ℤˣ) M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  [MeasurableSpace (circleProductRoots α 0).Cover] [BorelSpace (circleProductRoots α 0).Cover]
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α 0).Cover) M}
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α 0).Cover} {f f₀ : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {p q : ℝ × ℂ → (circleProductRoots α 0).Cover} {χ : ℝ → ℝ} {P : M → ℂ}
  {x : (Fin 3 → ℤˣ) → Form (circleProductRoots α 0).Cover}

/-- **Lists of instantons on the line over the neck**: for each sign `σ` the neck has a section such
that the signs of the instantons of charge two with the end `x s` do not add up to zero. -/
theorem exists_section_instantonLists
    (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))
    (hα : ContMDiff 𝓘(ℝ, ℂ) (𝓡 1) ∞ (α 0)) (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r)
    (hf : f.toFun = (circleProductRoots α 0).liftFrame (circleProductFrame n u))
    (hN : IsFramedNeck (𝓡 3) f₀.toFun pairTwist d d' p q)
    (hp : ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
      (circleProductRoots α 0).proj (p x) = (Circle.exp (2 * π * x.1), up x.2))
    (hpq : ∀ i, endDegree 0 i = -1 → ∀ m, ∀ x ∈ sheet, (circleProductRoots α 0).toFun i
      ((circleProductRoots α 0).proj (![p, q] m x)) = Circle.exp (-(2 * π * x.1)))
    (ht₁ : IsTwist f.toFun pairTwist) (he : IsLocalFrameOn I E₄ ∞ e univ) (ht : IsTwist e pairTwist)
    (hj : IsProductPart (Fin 2 → ℤˣ) f.toFun e univ τ (fun _ => 1) j)
    (hP : ∀ t y, P (j (t, y)) = Complex.exp (2 * π * t) * conj ((circleProductRoots α 0).toFun 0
      ((circleProductRoots α 0).proj y)) - 1)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : χ 0 = 1) (hχs : tsupport χ ⊆ Ioo (-1 / 2) (1 / 2)) (σ : ℤˣ)
    (hx : ∀ s, IsConnection (𝓡 3) pairTwist (x s))
    (hxs : ∀ s, ∃ g g', IsNeckFrame f₀.isFrame pairTwist d d' p q (x s) s g g') :
    ∃ (ν : Type) (_ : Fintype ν) (γ : ν → PathSystem f₀.toFun (Fin 2 → ℤˣ) (p (0, ringPoint)))
      (w : ν → (circleProductRoots α 0).Cover → ℝ) (a : (Fin 3 → ℤˣ) → ℤ),
      IsNeckSection f₀.isFrame σ p q d d' γ w ∧ (∀ s, s 0 = σ → s 1 = σ → a s ≠ 0) ∧
      ∀ κ (hκ : IsLoopProfile κ), IsSmallProfile κ → (∀ k t r, σ • κ k t r ≤ 0) →
        ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ Q : Perturbation (I := I) e pairTwist,
          Q.IsProductTerm ((hN.term f₀.isFrame (hκ.const_mul fun _ => r)).moved hN.isTwist ht₁)
            (fun _ => 1) j (fun t => startCut (-t - 4) - startCut (t - 4)) ∧
          ∀ s, s 0 = σ → s 1 = σ → ∃ (A₀ : Fin 4 → M → ℍ[ℝ])
            (y y' : Form (circleProductRoots α 0).Cover) (l : ℕ) (D : Fin l → Fin 4 → M → ℍ[ℝ])
            (z : Fin l → Fin 1 → M) (η : Fin l → ℤ), IsConnection I pairTwist A₀ ∧
            charge he A₀ = 2 ∧
            IsGaugeEquivalent f.toFun pairTwist y (matForm (f₀.transition f) (x s)) ∧
            IsGaugeEquivalent f.toFun pairTwist y' (matForm (f₀.transition f) (x ![σ, σ, -s 2])) ∧
            (∀ᶠ t in atBot, IsConstantAt (fun _ => 1) j A₀ y t) ∧
            (∀ᶠ t in atTop, IsConstantAt (fun _ => 1) j A₀ y' t) ∧
            IsSignedList he Q (hj.sliceInsertion (Fin 1)
              (fun k => (γ k).inFrame f₀.isFrame f.isFrame) w χ {x | |τ x| < 1 / 2} P) A₀ D z η ∧
            ∑ k, η k = a s := by
  have : Nonempty (circleProductRoots α 0).Cover := ⟨p 0⟩
  obtain ⟨θ, hθ, hθT, hθt, hθG⟩ := hj.exists_isExhaustion_hasTranslations he
  obtain ⟨v, ϱ, μ, c, hμ, hμj, hϱ, hc, hc0, hI⟩ :=
    exists_isPlaneMotion_curve h hr (hf ▸ hj) hα hn he
  have hϱ1 := setOf_place_eq_one (hf ▸ hj) hN hpq hϱ
  have hPϱ : P = fun x => ϱ x - 1 := by
    funext x
    obtain ⟨y, hy⟩ := hj.exists_eq (mem_univ (τ x))
    rw [← hy, hP, hϱ]
  have hm : ∀ s, IsConnection (𝓡 3) pairTwist (matForm (f₀.transition f) (x s)) := fun s =>
    (hx s).matForm (contMDiff_transition f₀ f) (hN.isTwist.transition_smul ht₁)
  -- the starts
  have key : ∀ {F : Fin 3 → (y : (circleProductRoots α 0).Cover) → TangentSpace (𝓡 3) y}
      (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ),
      F = (circleProductRoots α 0).liftFrame (circleProductFrame n u) →
      IsProductPart (Fin 2 → ℤˣ) F e univ τ (fun _ => 1) j →
      ∀ {x : Form (circleProductRoots α 0).Cover} {s g g'}, IsConnection (𝓡 3) pairTwist x →
        IsNeckFrame hF pairTwist d d' p q x s g g' → s 1 = s 0 →
        ∃ A₀, IsInstantonStart he ht hθ hθG hF d d' p q τ (fun _ => 1) j (s 0) A₀ ∧
          (∀ᶠ t in atBot, IsConstantAt (fun _ => 1) j A₀ x t) ∧
          ∃ y k k', IsConnection (𝓡 3) pairTwist y ∧
            IsNeckFrame hF pairTwist d d' p q y (s * ![1, 1, -1]) k k' ∧
            ∀ᶠ t in atTop, IsConstantAt (fun _ => 1) j A₀ y t := by
    rintro F hF rfl hj x s g g' hx hs hs1
    exact hs.exists_isInstantonStart h hr hj hx hs1 hn hu he (by decide) hf hN hp ht hθ hθT hθt hθG
  have H : ∀ b : ℤˣ, ∃ A₀, IsInstantonStart he ht hθ hθG f.isFrame d d' p q τ (fun _ => 1) j σ A₀ ∧
      (∀ᶠ t in atBot, IsConstantAt (fun _ => 1) j A₀ (matForm (f₀.transition f) (x ![σ, σ, b])) t) ∧
      ∃ y', IsGaugeEquivalent f.toFun pairTwist y' (matForm (f₀.transition f) (x ![σ, σ, -b])) ∧
        ∀ᶠ t in atTop, IsConstantAt (fun _ => 1) j A₀ y' t := fun b => by
    obtain ⟨g, g', hg⟩ := hxs ![σ, σ, b]
    obtain ⟨A₀, hA, hAx, y, k, k', hy, hyk, hAy⟩ := key f.isFrame hf hj (hm _) (hg.matForm f) rfl
    obtain ⟨k₁, k₁', hk₁⟩ := hxs ![σ, σ, -b]
    have h1 : ![σ, σ, b] * ![1, 1, -1] = ![σ, σ, -b] := by
      funext i
      fin_cases i <;> simp
    rw [h1] at hyk
    exact ⟨A₀, hA, hAx, y, hyk.isGaugeEquivalent hN.toIsGenusTwoNeck ht₁ hy (hm _) (hk₁.matForm f),
      hAy⟩
  choose A₀ hA hAx y' hy' hAy using H
  obtain ⟨ν, _, γ, w, hs, H⟩ := hN.exists_isNeckSection_hasSignSum hA hj ht₁ hθT hθt hμ
    (fun t y => by rw [hμj, zero_add]) (fun z hz => hϱ1.subset hz) hc hc0 hI hχ hχ0 hχs
  choose a ha H using H
  refine ⟨ν, _, γ, w, fun s => a (s 2), hs, fun s _ _ => ha _, fun κ hκ hκ' hκσ => ?_⟩
  obtain ⟨Q, hQ, hQ'⟩ := hN.exists_isHeldTerm hκ hj he ht ht₁ 4
  filter_upwards [eventually_all.2 fun b =>
    H b κ hκ hκ' (hκ.exists_mem_Icc hκσ) Q hQ] with r hr
  refine ⟨r • Q, hN.isProductTerm_smul hQ' r, fun s h0 h1 => ?_⟩
  obtain ⟨l, B, z, ε, hB, hε⟩ := hr (s 2)
  have hs : s = ![σ, σ, s 2] := by
    funext i
    fin_cases i
    exacts [h0, h1, rfl]
  refine ⟨A₀ (s 2), _, y' (s 2), l, B, z, ε, (hA _).isConnection, (hA _).charge_eq, ?_, hy' _,
    hAx _, hAy _, hPϱ ▸ hB, hε⟩
  rw [← hs]
  exact .refl _

end FurtherProofs.PropertyP
