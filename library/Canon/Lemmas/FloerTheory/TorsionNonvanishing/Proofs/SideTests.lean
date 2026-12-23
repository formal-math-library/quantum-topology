/-
Test points for the jumps of multiplicities and the corners they see.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Domains
import Canon.Lemmas.FloerAnalysis.ISO.BandLens

/-!
# Tests on the sides of a circle

A jump of a function that is constant on the regions of two families is the difference of its
values at two fixed points, one on each side and as near to the circle as wanted.  If the jumps at
the two ends of a window of a circle vanish, the window holds a corner of the class beginning
there whenever it holds one ending there.  In band coordinates along a circle the difference of
the values above and below is the jump up to one sign for the whole circle.

## Main results

* `FloerTheory.TorsionNonvanishing.exists_sideTest`: the fixed points.
* `FloerTheory.TorsionNonvanishing.exists_upper_corner`, `exists_lower_corner`: the windows.
* `FloerTheory.TorsionNonvanishing.exists_band_jump`: the sign.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Function Filter HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis.Isotopy (IsBand IsPositiveAt)

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

omit [RiemannSurface S] in
/-- **Fixed points read a jump**: on the two sides, off a given closed set that misses the point of
the circle. -/
theorem exists_sideTest {C : Set S} {c : Circle → S} {θ : ℝ}
    (hoff : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sidePoint c θ ε ∈ Cᶜ ∧ sidePoint c θ (-ε) ∈ Cᶜ)
    {K : Set S} (hK : IsClosed K) (hθK : c (Circle.exp θ) ∉ K) :
    ∃ p q : S, p ∈ Cᶜ ∧ q ∈ Cᶜ ∧ p ∉ K ∧ q ∉ K ∧ ∀ f : S → ℤ,
      (∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) →
      ∀ m, HasJump f c θ m → f p - f q = m := by
  set x := c (Circle.exp θ)
  set g : ℝ → ℂ := fun ε =>
    chartAt ℂ x x + (ε : ℂ) * (Complex.I * velocity c (Circle.exp θ)) with hg
  have hg0 : g 0 = chartAt ℂ x x := by simp [g]
  have hgc : Continuous g := by fun_prop
  have htgt : ∀ᶠ ε in 𝓝 (0 : ℝ), g ε ∈ (chartAt ℂ x).target :=
    hgc.continuousAt.preimage_mem_nhds
      ((chartAt ℂ x).open_target.mem_nhds (hg0 ▸ mem_chart_target ℂ x))
  have hKc : ∀ᶠ ε in 𝓝 (0 : ℝ), sidePoint c θ ε ∈ Kᶜ :=
    (tendsto_sidePoint c θ).eventually (hK.isOpen_compl.mem_nhds hθK)
  have hneg := continuous_neg.tendsto' (0 : ℝ) 0 neg_zero
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (hoff.and (eventually_nhdsWithin_of_eventually_nhds
      ((htgt.and (hneg.eventually htgt)).and (hKc.and (hneg.eventually hKc)))))
  have hδ' : (0 : ℝ) < δ := hδ
  have hmid : δ / 2 ∈ Ioo (0 : ℝ) δ := ⟨by linarith, by linarith⟩
  have hside : ∀ {e : ℝ → ℝ}, Continuous e →
      (∀ ε ∈ Ioo (0 : ℝ) δ, g (e ε) ∈ (chartAt ℂ x).target ∧ sidePoint c θ (e ε) ∈ Cᶜ) →
      ∀ f : S → ℤ, (∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) →
        ∀ ε ∈ Ioo (0 : ℝ) δ, f (sidePoint c θ (e ε)) = f (sidePoint c θ (e (δ / 2))) := by
    intro e he h f hf ε hε
    have hcont : ContinuousOn (fun ε => sidePoint c θ (e ε)) (Ioo 0 δ) :=
      (chartAt ℂ x).continuousOn_symm.comp (hgc.comp he).continuousOn fun t ht => (h t ht).1
    exact hf _ (h _ hmid).2 _ ((isPreconnected_Ioo.image _ hcont).subset_connectedComponentIn
      ⟨_, hmid, rfl⟩ (by rintro _ ⟨t, ht, rfl⟩; exact (h t ht).2) ⟨ε, hε, rfl⟩)
  obtain ⟨⟨hp, hq⟩, -, hpK, hqK⟩ := hsub hmid
  refine ⟨_, _, hp, hq, hpK, hqK, fun f hf m hm => ?_⟩
  obtain ⟨ε, he, hε⟩ := (hm.and (Ioo_mem_nhdsGT hδ')).exists
  have h₁ := hside (e := id) continuous_id (fun t ht => ⟨(hsub ht).2.1.1, (hsub ht).1.1⟩)
    f hf ε hε
  have h₂ := hside continuous_neg (fun t ht => ⟨(hsub ht).2.1.2, (hsub ht).1.2⟩) f hf ε hε
  simp only [id] at h₁
  rw [← he, h₁, h₂]

/-- An end in a window whose passages are equal at both ends has the other end in it. -/
theorem exists_exp_eq_of_crossCount {θ₁ θ₂ s t : ℝ} (h₁₂ : θ₁ ≤ θ₂) (h2π : θ₂ < θ₁ + 2 * π)
    (hs : ∃ r ∈ Ico θ₁ θ₂, Circle.exp r = Circle.exp s)
    (e₁ : crossCount θ₁ s t = 0) (e₂ : crossCount θ₂ s t = 0) :
    ∃ r ∈ Ico θ₁ θ₂, Circle.exp r = Circle.exp t := by
  obtain ⟨r, hr, hrs⟩ := hs
  by_contra! hne
  have h := HS.crossCount_sub_crossCount θ₁ θ₂ s t
  rw [e₁, e₂, ← HS.windowCount_eq_of_exp_eq hrs, HS.windowCount_eq_one h2π hr,
    windowCount_eq_zero_of_forall h₁₂ hne] at h
  omega

variable [Nonempty S] {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b)
  {x y : SymmetricProductSpace S d}
  {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {f : S → ℤ}

include ha hb in
/-- **A window of an upper circle** with no jump at its ends and the corner at the second tuple
has the corner at the first. -/
theorem exists_upper_corner (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {u v : Fin d → Circle}
    (hu : SymmetricProductSpace.mk (fun k => b k (u k)) = x)
    (hv : SymmetricProductSpace.mk (fun k => b k (v k)) = y) {k : Fin d} {θ₁ θ₂ : ℝ}
    (h₁₂ : θ₁ ≤ θ₂) (h2π : θ₂ < θ₁ + 2 * π) (hoff₁ : ∀ j, b k (Circle.exp θ₁) ∉ range (a j))
    (hoff₂ : ∀ j, b k (Circle.exp θ₂) ∉ range (a j))
    (h₁ : ∀ m, HasJump f (b k) θ₁ m → m = 0) (h₂ : ∀ m, HasJump f (b k) θ₂ m → m = 0)
    (hvk : ∃ r ∈ Ico θ₁ θ₂, Circle.exp r = v k) : ∃ r ∈ Ico θ₁ θ₂, Circle.exp r = u k := by
  obtain ⟨-, -, s, t, -, -, hs, ht, -, hj⟩ := exists_boundary_jumps ha hb hf
  have hinj := (isClosedEmbedding_mk_curves hb).injective
  have hs' : Circle.exp (s k) = v k :=
    congrFun (hinj (a₁ := fun j => Circle.exp (s j)) (a₂ := v) (hs.trans hv.symm)) k
  have ht' : Circle.exp (t k) = u k :=
    congrFun (hinj (a₁ := fun j => Circle.exp (t j)) (a₂ := u) (ht.trans hu.symm)) k
  rw [← ht']
  exact exists_exp_eq_of_crossCount h₁₂ h2π (hs' ▸ hvk) (h₁ _ (hj k θ₁ hoff₁))
    (h₂ _ (hj k θ₂ hoff₂))

include ha hb in
/-- **A window of a lower circle** with no jump at its ends and the corner at the second tuple
has the corner at the first. -/
theorem exists_lower_corner (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {u v : Fin d → Circle}
    (hu : SymmetricProductSpace.mk (fun k => a k (u k)) = x)
    (hv : SymmetricProductSpace.mk (fun k => a k (v k)) = y) {k : Fin d} {θ₁ θ₂ : ℝ}
    (h₁₂ : θ₁ ≤ θ₂) (h2π : θ₂ < θ₁ + 2 * π) (hoff₁ : ∀ j, a k (Circle.exp θ₁) ∉ range (b j))
    (hoff₂ : ∀ j, a k (Circle.exp θ₂) ∉ range (b j))
    (h₁ : ∀ m, HasJump f (a k) θ₁ m → m = 0) (h₂ : ∀ m, HasJump f (a k) θ₂ m → m = 0)
    (hvk : ∃ r ∈ Ico θ₁ θ₂, Circle.exp r = v k) : ∃ r ∈ Ico θ₁ θ₂, Circle.exp r = u k := by
  obtain ⟨s, t, -, -, hs, ht, -, -, hj, -⟩ := exists_boundary_jumps ha hb hf
  have hinj := (isClosedEmbedding_mk_curves ha).injective
  have hs' : Circle.exp (s k) = u k :=
    congrFun (hinj (a₁ := fun j => Circle.exp (s j)) (a₂ := u) (hs.trans hu.symm)) k
  have ht' : Circle.exp (t k) = v k :=
    congrFun (hinj (a₁ := fun j => Circle.exp (t j)) (a₂ := v) (ht.trans hv.symm)) k
  rw [← hs']
  refine exists_exp_eq_of_crossCount h₁₂ h2π (ht' ▸ hvk) ?_ ?_ <;>
    rw [crossCount_swap, neg_eq_zero]
  exacts [h₁ _ (hj k θ₁ hoff₁), h₂ _ (hj k θ₂ hoff₂)]

omit [Nonempty S] in
/-- **Above less below is the jump**, up to one sign along the circle. -/
theorem exists_band_jump {G : ℝ × ℝ → S} (hG : IsBand G) {c : Circle → S} (hinj : Injective c)
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hv : ∀ s, velocity c s ≠ 0) (hcG : ∀ s, c (Circle.exp s) = G (s, 0)) :
    ∃ κ : ℤ, κ ≠ 0 ∧ ∀ (f : S → ℤ) (s : ℝ) (m : ℤ),
      (∀ᶠ y in 𝓝 (c (Circle.exp s)), y ∉ range c → ∀ᶠ z in 𝓝 y, f z = f y) → HasJump f c s m →
      ∀ᶠ r in 𝓝[>] (0 : ℝ), f (G (s, r)) - f (G (s, -r)) = κ * m := by
  classical
  refine ⟨if IsPositiveAt G 0 then 1 else -1, by split_ifs <;> decide, fun f s m hf hm => ?_⟩
  set p := G (s, 0) with hp
  have hps : c (Circle.exp s) = p := hcG s
  have hsrc : c (Circle.exp s) ∈ (chartAt ℂ p).source := hps ▸ mem_chart_source ℂ p
  have hD : HasFDerivAt (fun r => chartAt ℂ p (G r))
      (fderiv ℝ (fun r => chartAt ℂ p (G r)) (s, 0)) (s, 0) :=
    ((HS.contDiffAt_chart_band hG (mem_chart_source ℂ p)).differentiableAt
      one_ne_zero).hasFDerivAt
  set D := fderiv ℝ (fun r => chartAt ℂ p (G r)) (s, 0)
  have h10 : coordVelocity c p (Circle.exp s) = D (1, 0) := by
    refine (hasDerivAt_coordVelocity hc hsrc).unique ?_
    exact (hD.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s (0 : ℝ))))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun t => by simp [hcG])
  have h01 : HasDerivAt (fun r => chartAt ℂ p (G (s, r))) (D (0, 1)) 0 :=
    hD.comp_hasDerivAt 0 ((hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id (0 : ℝ)))
  have harea : (conj (coordVelocity c p (Circle.exp s)) * D (0, 1)).im =
      HS.bandArea G p (s, 0) := by
    rw [h10, HS.bandArea, signedArea, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hne : HS.bandArea G p (s, 0) ≠ 0 := by
    obtain ⟨δ, hδ, hbox⟩ := HS.exists_oriented_box hG (isClosed_empty (X := S)) (φ₀ := s) (by simp)
    exact left_ne_zero_of_mul (hbox (s, 0) (by simp [hδ.1.le]) (by simp [hδ.1.le])).2.2.ne'
  obtain ⟨n, -, hn⟩ := exists_eventually_hasJump hinj hc hv hsrc hf
  obtain ⟨hjn, hσ⟩ := hn.self_of_nhds
  obtain rfl := hjn.unique hm
  obtain ⟨hp', hn'⟩ := hσ (fun r => G (s, r)) (hcG s).symm
    (hG.contMDiff.continuous.comp (by fun_prop)).continuousAt _ h01
  rw [harea] at hp' hn'
  by_cases hpos : IsPositiveAt G 0
  · simpa [if_pos hpos] using hp' ((hG.isPositiveAt_iff 0 s).1 hpos)
  · simpa [if_neg hpos] using
      hn' (lt_of_le_of_ne (not_lt.1 fun h => hpos ((hG.isPositiveAt_iff 0 s).2 h)) hne)

end FloerTheory.TorsionNonvanishing

end
