/-
Lemmas only: one rigid triangle at regions in a triple with a wave in bands.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsCount
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Proofs.UnitsDomains

/-!
# One rigid triangle in a triple with a wave

Let a triple with a wave in bands be as for the vanishing of its periodic domains, its last
family the one that the regions cross, one region in each band, between angles away from a zero
of the wave.  Then it is admissible and has one rigid triangle at the corners of the regions.

## Main results

* `FloerTheory.BorderedUniqueness.Lower.corner_mem`: the corners of a region are on its sides.
* `FloerTheory.BorderedUniqueness.Lower.eventually_ncard_of_bandRegions`: the count.
-/

open Set Filter Topology Function HeegaardFloer Manifold3 FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open FloerAnalysis.Isotopy (IsBandFamily IsCircleWitness)
open scoped Manifold Real

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

/-- The corners of a region are on its sides. -/
theorem corner_mem {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {A : Set S}
    {α β γ : Circle → S} {K E : Set S} {Φ : S → ℂ} {Ψ : ℂ → S} {φ : OpenPartialHomeomorph S ℂ}
    (h : HS.IsTranslateRegion A α β γ K E Φ Ψ φ) :
    Ψ (-1) ∈ range β ∩ range γ ∧ Ψ Complex.I ∈ range γ ∩ range α ∧
      Ψ (-Complex.I) ∈ range β ∩ range α := by
  obtain ⟨σa, σb, σc, La, Lb, Lc, k1, k2, k3, -⟩ := h.directions
  have hπ := Real.pi_pos
  have e1 : Complex.exp ((π / 2 : ℝ) * Complex.I) = Complex.I := by
    simp [Complex.exp_pi_div_two_mul_I]
  have e2 : Complex.exp ((π : ℝ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have e3 : Complex.exp ((-(π / 2) : ℝ) * Complex.I) = -Complex.I := by
    simp [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I]
  have e4 : Complex.exp ((3 * π / 2 : ℝ) * Complex.I) = -Complex.I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + (π / 2 : ℝ) * Complex.I by
      push_cast; ring, Complex.exp_add, e1, e2, neg_one_mul]
  refine ⟨⟨⟨σb π, ?_⟩, σc π, ?_⟩, ⟨⟨σc (π / 2), ?_⟩, σa (π / 2), ?_⟩,
    ⟨σb (3 * π / 2), ?_⟩, σa (-(π / 2)), ?_⟩
  · rw [k3 π ⟨le_rfl, by linarith⟩, e2]
  · rw [k2 π ⟨by linarith, le_rfl⟩, e2]
  · rw [k2 (π / 2) ⟨le_rfl, by linarith⟩, e1]
  · rw [k1 (π / 2) ⟨by linarith, le_rfl⟩, e1]
  · rw [k3 (3 * π / 2) ⟨by linarith, le_rfl⟩, e4]
  · rw [k1 (-(π / 2)) ⟨le_rfl, by linarith⟩, e3]

variable {M : MultiDiagram 3} (Δ : MultiAnalyticData M)

/-- **The count in a triple with a wave.** -/
theorem eventually_ncard_of_bandRegions {j l : Fin 3} (h2j : (2 : Fin 3) ≠ j) (hjl : j ≠ l)
    (h2l : (2 : Fin 3) ≠ l) {Q : Set M.Surface}
    (hwit : IsCircleWitness (range M.w) Q (M.curve l) (M.curve 2))
    {G : Fin M.d → ℝ × ℝ → M.Surface} (hG : IsBandFamily (range M.w ∪ Q) G) {τ : ℝ} (hτ : 0 < τ)
    (hτ1 : τ < 1 / 2) (hW : ∀ k, range (M.curve j k) = range fun t => G k (t, τ * Real.sin t))
    (hC₁ : ∀ k t, G k (t, τ * Real.sin t) ∈ circleSet (M.curve l) → Real.sin t = 0)
    (hC₂ : ∀ k θ, Real.sin θ = 0 →
      ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), G k p ∈ circleSet (M.curve l) ↔ p.2 = 0)
    (s : Fin M.d) {R : Fin M.d → Set M.Surface} (hRs : ∀ k, k ≠ s → R k = ∅)
    (hRQ : ∀ k, Disjoint (range M.w ∪ Q) (closure (R k)))
    (hR₁ : ∀ k, ∀ x ∉ circleSet (M.curve l), (∀ t, G k (t, 0) ≠ x) →
      ∀ᶠ y in 𝓝 x, y ∈ R k ↔ x ∈ R k)
    (hR₂ : ∀ k t, G k (t, 0) ∉ circleSet (M.curve l) → Real.sin t < 0 ∧
      ∀ᶠ p in 𝓝 (t, (0 : ℝ)), G k p ∈ R k ↔ 0 ≤ p.2)
    (hR₃ : ∀ k k' θ, Real.sin θ = 0 → ∃ above : Prop,
      ∀ᶠ p in 𝓝 (θ, (0 : ℝ)), p.2 ≠ 0 → (G k' p ∈ R k ↔ above ∧ 0 < p.2))
    {θ : ℝ} (hθ : Real.sin θ = 0) (hθR : G s (θ, 0) ∉ closure (R s))
    (π' : Equiv.Perm (Fin M.d)) {K E : Fin M.d → Set M.Surface} {Φ : Fin M.d → M.Surface → ℂ}
    {Ψ : Fin M.d → ℂ → M.Surface} {χ : Fin M.d → OpenPartialHomeomorph M.Surface ℂ}
    (hreg : ∀ k, HS.IsTranslateRegion (circleSet (M.curve 2)) (M.curve 2 (π' k)) (M.curve 0 k)
      (M.curve 1 k) (K k) (E k) (Φ k) (Ψ k) (χ k))
    {lo hi r : Fin M.d → ℝ} (hr : ∀ k, r k < 1)
    (hK : ∀ k, K k ⊆ G k '' (Icc (lo k) (hi k) ×ˢ Icc (-r k) (r k)))
    (hθK : ∀ k (m : ℤ), θ + m * (2 * π) ∉ Icc (lo k) (hi k))
    (hfirst : ∀ k, circleSet (M.curve 0) ∩ K k ⊆ range (M.curve 0 k))
    (hsecond : ∀ k, circleSet (M.curve 1) ∩ K k ⊆ range (M.curve 1 k))
    {X Y V : SymmetricProductSpace M.Surface M.d}
    (hX : X = SymmetricProductSpace.mk fun k => Ψ k (-1))
    (hY : Y = SymmetricProductSpace.mk fun k => Ψ k Complex.I)
    (hV : V = SymmetricProductSpace.mk fun k => Ψ k (-Complex.I))
    {T : ℝ} (hT : 1 ≤ T)
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hJlim : Tendsto (fun n => J n 1) atTop
      (𝓝 (complexStructurePath (SymmetricProductSpace M.Surface M.d))))
    {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    (hF : ∀ n, IsTriangleFamily (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) T (F n))
    (hFlim : Tendsto F atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace M.Surface M.d))) :
    ∀ᶠ n in atTop, (rigidTriangles (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) M.w
      (F n) X Y V).ncard = 1 := by
  have habs : ∀ k, ∀ q ∈ Icc (lo k) (hi k) ×ˢ Icc (-r k) (r k), |(q : ℝ × ℝ).2| < 1 :=
    fun k q hq => (abs_le.2 hq.2).trans_lt (hr k)
  have hKdisj : Pairwise (onFun Disjoint K) := fun k k' hkk => disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, hp, rfl⟩ := hK k hx
    obtain ⟨q, hq, e⟩ := hK k' hx'
    exact hkk (hG.eq_of_apply_eq k k' p q (habs k p hp) (habs k' q hq) e.symm)
  have hKQ : ∀ k, Disjoint (range M.w ∪ Q) (K k) := fun k => disjoint_right.2 fun x hx => by
    obtain ⟨p, hp, rfl⟩ := hK k hx
    exact hG.notMem k p (habs k p hp)
  have hEc : IsClosed (⋃ k, K k) := isClosed_iUnion_of_finite fun k =>
    ((hreg k).region.image_eq ▸ (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (hreg k).region.inv_continuousOn).isClosed
  have hθE : ∀ k, G k (θ, 0) ∉ ⋃ k', K k' := fun k h => by
    obtain ⟨k', hk'⟩ := mem_iUnion.1 h
    obtain ⟨p, hp, e⟩ := hK k' hk'
    obtain rfl := hG.eq_of_apply_eq k' k p (θ, 0) (habs k' p hp) (by simp) e
    obtain ⟨-, m, hm⟩ := (hG.isBand k').injective p (θ, 0) (habs k' p hp) (by simp) e
    exact hθK k' m (by rw [← show p.1 = θ + m * (2 * π) by simp only at hm; linarith]; exact hp.1)
  have hadm : M.IsAdmissible := isAdmissible_of_nonneg fun φ hφ hpos q hq =>
    eq_zero_of_bands h2j hjl h2l hwit isClosed_empty (disjoint_empty Q) hG hτ hτ1 hW hC₁ hC₂ s hRs
      hRQ hR₁ hR₂ hR₃ hθ (fun k => notMem_empty _) hθR hφ (fun x hx _ => hpos x hx) hq
  -- the regions numbered by the circles that they cross
  have hperm : ∀ f : Fin M.d → M.Surface,
      (SymmetricProductSpace.mk f : SymmetricProductSpace M.Surface M.d) =
        SymmetricProductSpace.mk fun k => f (π'.symm k) := fun f =>
    (SymmetricProductSpace.mk_eq_mk_iff f _).2 ⟨π'.symm, rfl⟩
  refine eventually_ncard_rigidTriangles_of_regions Δ (i := 0) (j := 1) (l := 2) (by decide)
    (by decide) (by decide) hT hadm
    (x := ⟨X, ⟨_, fun k => (corner_mem (hreg k)).1.1, hX.symm⟩,
      ⟨_, fun k => (corner_mem (hreg k)).1.2, hX.symm⟩⟩)
    (y := ⟨Y, ⟨_, fun k => (corner_mem (hreg k)).2.1.1, hY.symm⟩,
      ⟨_, fun k => ?_, ((hY.trans (hperm _))).symm⟩⟩)
    (v := ⟨V, ⟨_, fun k => (corner_mem (hreg k)).2.2.1, hV.symm⟩,
      ⟨_, fun k => ?_, ((hV.trans (hperm _))).symm⟩⟩)
    hJ hJlim hF hFlim π'.symm (K := fun k => K (π'.symm k)) (E := fun k => E (π'.symm k))
    (Φ := fun k => Φ (π'.symm k)) (Ψ := fun k => Ψ (π'.symm k)) (χ := fun k => χ (π'.symm k))
    (fun k => by simpa only [Equiv.apply_symm_apply] using hreg (π'.symm k))
    (fun k k' hkk => hKdisj (π'.symm.injective.ne hkk)) (fun k => hfirst _) (fun k => hsecond _)
    (hX.trans (hperm _)) (hY.trans (hperm _)) (hV.trans (hperm _))
    (fun m k => disjoint_left.1 (hKQ _) (Or.inl (mem_range_self m)))
    fun φ hφ hpos q hq => eq_zero_of_bands h2j hjl h2l hwit hEc
      (disjoint_iUnion_right.2 fun k => (disjoint_union_left.1 (hKQ k)).2) hG hτ hτ1 hW hC₁ hC₂ s
      hRs hRQ hR₁ hR₂ hR₃ hθ hθE hθR hφ (fun x hx hxE => hpos x hx fun h => hxE ?_) hq
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (corner_mem (hreg (π'.symm k))).2.1.2
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply] using
      (corner_mem (hreg (π'.symm k))).2.2.2
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨_, hk⟩

end FloerTheory.BorderedUniqueness.Lower

end
