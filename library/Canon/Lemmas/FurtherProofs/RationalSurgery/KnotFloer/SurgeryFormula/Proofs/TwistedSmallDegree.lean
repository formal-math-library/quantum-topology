/-
The index of the small triangles of the first map.
-/
import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieDomains
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTieTriangles
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedWindowProduct
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.TwistedEntries

/-!
# The index of a small triangle

A triangle of the first map without weight at the far points runs at most two windows of the
first curve from its corner, so the corner may be taken in the first period and the turns at its
source are bounded by a number that depends neither on the number of turns nor on the shift.  So
the matched generator of each generator of the first family has the degree of the latter at an
index in a fixed range.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_smallArcs`: the arcs of the triangle.
* `KnotFloer.SurgeryFormula.exists_turns_bound`: one bound for the turns on the first family.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_smallDegree`, `exists_degreeAt_firstMap`: the
  degree and the index, of a triangle and of the leading entry.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Weighted HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {q : ℕ} {n : ℤ} {ε b φ : ℝ} {γ : Circle → S} {M : Fin (t + 1) → ℝ × ℝ → ℝ}
  {R : ℝ × ℝ → ℝ} {Hγ : ℝ → ℝ}

/-- **One bound for the turns** of tuples on the first family with bounded angles at the
meridian. -/
theorem exists_turns_bound (hM : IsBandLifts F M)
    (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
    (hq : 0 < q) :
    ∃ L : ℤ, ∀ y : Fin (t + 1) → ℝ, |(q : ℝ) * y F.μ - a₀| ≤ (q + 3) * (2 * π) →
      ∀ ℓ : ℤ, ∑ k, update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ k (y k) = ℓ * (2 * π) →
        |ℓ| ≤ L := by
  set H := update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ
  obtain ⟨hh, hhp, -⟩ := shiftHeight_spec φ
  -- a bound at each curve
  have hb : ∀ k, ∃ B, ∀ y : ℝ, (k = F.μ → |(q : ℝ) * y - a₀| ≤ (q + 3) * (2 * π)) →
      |H k y| ≤ B := fun k => by
    rcases eq_or_ne k F.μ with rfl | hk
    · obtain ⟨B, hB⟩ := (isCompact_Icc (a := (a₀ - (q + 3) * (2 * π)) / q)
        (b := (a₀ + (q + 3) * (2 * π)) / q)).exists_bound_of_continuousOn
          hγ.isLift.1.continuousOn
      refine ⟨B, fun y hy => ?_⟩
      obtain ⟨h1, h2⟩ := abs_le.1 (hy rfl)
      have hq' : (0 : ℝ) < q := by exact_mod_cast hq
      simpa [H] using hB y ⟨by rw [div_le_iff₀ hq']; linarith,
        by rw [le_div_iff₀ hq']; linarith⟩
    · have hc : Continuous (H k) := by
        simp only [H, update_of_ne hk]
        exact (hM.continuous k).comp (continuous_id.prodMk hh.continuous)
      have hp : Periodic (H k) (2 * π) := fun s => by
        simp [H, hk, hhp s, hM.period]
      obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * π)).exists_bound_of_continuousOn
        hc.continuousOn
      refine ⟨B, fun y _ => ?_⟩
      obtain ⟨z, hz, e⟩ := hp.exists_mem_Ico₀ Real.two_pi_pos y
      rw [e]
      exact hB z (Ico_subset_Icc_self hz)
  choose B hB using hb
  refine ⟨⌈(∑ k, B k) / (2 * π)⌉, fun y hy ℓ hℓ => ?_⟩
  have h : |(ℓ : ℝ)| * (2 * π) ≤ ∑ k, B k := by
    rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, ← hℓ]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ => hB k (y k) fun hk => hk ▸ hy)
  have h' : ((|ℓ| : ℤ) : ℝ) ≤ (⌈(∑ k, B k) / (2 * π)⌉ : ℤ) := by
    push_cast
    exact ((le_div_iff₀ Real.two_pi_pos).2 h).trans (Int.le_ceil _)
  exact_mod_cast h'

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} [RiemannSurface S] [Nonempty S] {ι : S → Y}
  {σ : ℝ × ℝ → ℝ} {m a : ℕ} [NeZero m] {c η : ℝ} {δ : Circle → S} {Hδ : ℝ → ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {p : S}
  (hp : ∀ i, p ∉ circleSet (families F φ γ δ i)) (Δ : MultiAnalyticData (D.quadruple p hp))
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)
  (wt : Gen F.lower F.core × Fin q → ZMod m) {z : Finset S}
  {e : ℕ} {cs : Fin e → Circle → S} {Q K' C : Set S} {circ : S → Fin (t + 1)}
  {lo hi : S → ℝ} {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S}
  {Rf : Set ℝ} (Pf : IsFarPicture F cs Q K' C circ lo hi ch qf z p Rf)
  (G : IsFarGap T φT ι F σ (K' ∪ C) Rf η)
  {A : ∀ i j, (D.quadruple p hp).Generator i j → ℚ}
  (hA : (D.quadruple p hp).IsLevelSystem z A)
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {L : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {τ : ℝ} (hL : IsTriangleFamily (range ∘ (D.quadruple p hp).curve 0)
      (range ∘ (D.quadruple p hp).curve 1) (range ∘ (D.quadruple p hp).curve 2) Δ.marked
      Δ.nearDiagonal Δ.metric Jab Jbc Jac τ L)
  (hι : Topology.IsEmbedding ι) {x : Gen F.lower (shiftedFamily F φ γ)} {i : Fin q}
  (u : Weighted.Triangle F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) L x
    (D.firstCorner ((i : ℕ) : ℤ)) (D.generators hX hη wt (.inl x)))
  (hu : IsTriangleMultiplicity p u.1.1 0)
  (hlevel : A 0 2 (D.generators hX hη wt (.inl x)) =
    A 0 1 x + A 1 2 (D.firstCorner ((i : ℕ) : ℤ)))

include Pf G hA hL hι hu hlevel

/-- **The arcs of a small triangle**: a class of degree zero from a window of the first period,
whose arc on the first curve stays in a fixed range. -/
theorem exists_smallArcs :
    ∃ w ∈ Ico (0 : ℤ) q, ∃ Δa Δb Δc,
      HasArcs F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p x.1 (D.firstCorner (n * w)).1
        (D.generators hX hη wt (.inl x)).1 Δa Δb Δc 0 ∧
      |(q : ℝ) * (cornerAngles F a₀ δ₀ q m a c φ w F.μ + Δb F.μ) - a₀| ≤ (q + 3) * (2 * π) := by
  have hz : ∀ w ∈ z, ∀ j, w ∉ circleSet (families F φ γ δ j) := fun w hw j =>
    D.far_notMem Pf G (Pf.subset hw) j
  obtain ⟨f, sa, ea, sb, eb, sc, ec, hd, hw, -, hc, hb, hsum, harcs⟩ :=
    D.exists_countedDomain_first hp Δ hz hA hL u hu
  have hw0 : ∑ w ∈ z, f w = 0 := by
    rw [hlevel, sub_self] at hw
    exact_mod_cast hw.symm
  obtain ⟨top, h1, h2, h3, hend, -, -⟩ := hd.exists_top D Pf G hw0
  have hjγ := fun y (hy : γ (Circle.exp y) ∉ circleSet F.lower ∪
      circleSet (fractionalFamily F δ) ∪ circleSet F.core) => show
      HasJump f γ y (crossCount y (sb F.μ) (eb F.μ)) by
    have := hb.jump F.μ y
    rw [shiftedFamily_self] at this
    exact this fun h => hy (Or.inl h)
  have hjδ := fun y (hy : δ (Circle.exp y) ∉ circleSet F.lower ∪
      circleSet (shiftedFamily F φ γ) ∪ circleSet F.core) => show
      HasJump f δ y (crossCount y (sc F.μ) (ec F.μ)) by
    have := hc.jump F.μ y
    rw [fractionalFamily_self] at this
    exact this fun h => hy (Or.inl h)
  obtain ⟨-, -, hlen⟩ := D.tie_first hX hη wt hd.const h1 h2 h3 hend hι ((i : ℕ) : ℤ)
    (x := x) (x' := x) rfl hb.start hb.finish hc.start hc.finish hjγ hjδ hsum
  -- the window of the first period
  obtain ⟨u', v', huv⟩ := D.first.strands.coprime
  have hq : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  refine ⟨v' * (i : ℕ) % q, ⟨Int.emod_nonneg _ hq.ne', Int.emod_lt_of_pos _ hq⟩,
    ea - sa, eb - sb, ec - sc, ?_, ?_⟩
  · have hθ : D.firstCorner (n * (v' * (i : ℕ) % q)) = D.firstCorner ((i : ℕ) : ℤ) := by
      rw [← D.firstCorner_add_mul (n * (v' * (i : ℕ) % q))
        (u' * (i : ℕ) + n * (v' * (i : ℕ) / q))]
      congr 1
      linear_combination n * Int.mul_ediv_add_emod (v' * (i : ℕ)) q + ((i : ℕ) : ℤ) * huv
    rwa [hθ]
  · have hw₀ : (0 : ℝ) ≤ ((v' * (i : ℕ) % q : ℤ) : ℝ) := by
      exact_mod_cast Int.emod_nonneg _ hq.ne'
    have hw₁ : ((v' * (i : ℕ) % q : ℤ) : ℝ) ≤ (q : ℤ) := by
      exact_mod_cast (Int.emod_lt_of_pos _ hq).le
    push_cast at hw₁
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
    obtain ⟨l1, l2⟩ := abs_le.1 hlen
    have hh := D.cornerHeight_spec.1
    have b₁ : δ₀ * cornerHeight m a c ≤ 1 :=
      mul_le_one₀ D.first.frame.le_one (by linarith [hh.1]) (by linarith [hh.2])
    have b₂ : 0 ≤ δ₀ * cornerHeight m a c :=
      mul_nonneg D.first.frame.pos.le (by linarith [hh.1])
    have hπ := Real.pi_gt_three
    have hqπ : 0 ≤ (q : ℝ) * π := mul_nonneg (Nat.cast_nonneg q) Real.pi_pos.le
    rw [cornerAngles, update_self, mul_add, mul_div_cancel₀ _ hq', Pi.sub_apply, abs_le]
    constructor <;>
      linarith [mul_le_mul_of_nonneg_right hw₁ Real.two_pi_pos.le,
        mul_nonneg hw₀ Real.two_pi_pos.le]

variable (hM : IsBandLifts F M)
  (hγ : IsFractionalLift F a₀ δ₀ q n ε b (fun j θ => b + turnLevel q n ε j θ) γ (M F.μ) R Hγ)
  (hδ : IsFractionalLift F a₀ δ₀ q (n + q * m) ε (b + c) (twistLevel q n m a ε (b + c)) δ
    (M F.μ) R Hδ)
  {B : ℤ} (hB : ∀ y : Fin (t + 1) → ℝ, |(q : ℝ) * y F.μ - a₀| ≤ (q + 3) * (2 * π) →
    ∀ ℓ : ℤ, ∑ k, update (fun k s => M k (s, shiftHeight φ s)) F.μ Hγ k (y k) = ℓ * (2 * π) →
      |ℓ| ≤ B)
  {M₁ : ↥(torus (range ∘ F.lower) ∩ torus (range ∘ shiftedFamily F φ γ)) → ℤ}

include hM hγ hδ hB

/-- **The matched generator has the degree of its generator** at an index in a fixed range. -/
theorem exists_smallDegree :
    ∃ j : ℤ, |j| ≤ |n| * q + q * B ∧
      DegreeAt F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p F.μ
        (fun w => (D.firstCorner (n * w)).1) (fun w => cornerAngles F a₀ δ₀ q m a c φ w F.μ)
        (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) q
        (fun w => (n + q * m) * (w - 1)) M₁ (D.generators hX hη wt (.inl x)).1 j (M₁ x) := by
  obtain ⟨w, ⟨hw0, hwq⟩, Δa, Δb, Δc, h, hy⟩ :=
    D.exists_smallArcs hp Δ hX hη wt Pf G hA hL hι u hu hlevel
  obtain ⟨hlγ, -, -⟩ := isMeridianLift (φ := φ) hM hγ hδ
  -- the angles at the source have whole turns
  obtain ⟨_, _, _, _, _, sb, eb, _, _, -, -, -, -, hb, -, -, -, rfl, -, -⟩ := id h
  have hsrc : SymmetricProductSpace.mk (fun k => shiftedFamily F φ γ k
      (Circle.exp (cornerAngles F a₀ δ₀ q m a c φ w k + (eb - sb) k))) = x.1 := by
    refine (congrArg _ (funext fun k => congrArg (shiftedFamily F φ γ k) ?_)).trans hb.finish
    rw [Pi.sub_apply, Circle.exp_add, Circle.exp_sub,
      exp_eq_of_mk_eq D.isCurveFamily_first (D.firstCorner_window hM hγ hδ w).1 hb.start k,
      mul_div_cancel]
  obtain ⟨ℓ, hℓ⟩ := hlγ.exists_turns (a := F.lower) F.map_lower (hsrc ▸ x.2.1)
  refine ⟨_, ?_, by simpa using D.degreeAt_small hM hγ hδ (M₁ := M₁) h hℓ⟩
  have h1 := hB _ hy ℓ hℓ
  have h2 : |w - 1| ≤ (q : ℤ) := abs_le.2 ⟨by linarith, by linarith⟩
  have h3 : |(q : ℤ) * ℓ| ≤ q * B := by
    rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg q)]
    exact mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg q)
  have h4 : |n * (w - 1)| ≤ |n| * q := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h2 (abs_nonneg n)
  exact (abs_sub _ _).trans (add_le_add h4 h3)

variable {N : ℕ} {Jαγ Jαδ Jαβ Jγδ Jδβ : ℝ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {K₂ K₃ K₄ : ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {Jr : ℝ × ℂ → ∀ x : SymmetricProductSpace S (t + 1),
    TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (t + 1) → ℂ) x}
  {κ : Type*} {θ' : κ → Gen (fractionalFamily F δ) F.core}

omit hu hlevel in
/-- **The degree at the leading entry of the first map.** -/
theorem exists_degreeAt_firstMap (hN : 0 < N)
    {θ : Fin q → Gen (shiftedFamily F φ γ) (fractionalFamily F δ)}
    (hθ : ∀ i, θ i = D.firstCorner ((i : ℕ) : ℤ))
    (h : TwistedInputs N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) F.core
      (twistedPoints F p) Jαγ Jαδ Jαβ Jγδ Jδβ L K₂ K₃ K₄ Jr θ θ')
    (hlevels : ∀ x, A 0 2 (D.generators hX hη wt (.inl x)) =
      A 0 1 x + A 1 2 (D.firstCorner ((D.smallIndex hX hη x : ℕ) : ℤ)))
    (hcorner : ∀ i j : Fin q, A 1 2 (D.firstCorner ((i : ℕ) : ℤ)) =
      A 1 2 (D.firstCorner ((j : ℕ) : ℤ))) (y : Gen F.lower (shiftedFamily F φ γ))
    (hne : coefficientsAt (firstMap N m F.lower (shiftedFamily F φ γ) (fractionalFamily F δ)
      (twistedPoints F p) L θ) y (D.generators hX hη wt (.inl y)) 0 ≠ 0) :
    ∃ j : ℤ, |j| ≤ |n| * q + q * B ∧
      DegreeAt F.lower (shiftedFamily F φ γ) (fractionalFamily F δ) p F.μ
        (fun w => (D.firstCorner (n * w)).1) (fun w => cornerAngles F a₀ δ₀ q m a c φ w F.μ)
        (update (fun k s => M k (s, translateHeight s)) F.μ Hδ) q
        (fun w => (n + q * m) * (w - 1)) M₁ (D.generators hX hη wt (.inl y)).1 j (M₁ y) := by
  obtain rfl : θ = fun i : Fin q => D.firstCorner ((i : ℕ) : ℤ) := funext hθ
  obtain ⟨k, v, hv⟩ := h.exists_of_firstMap (n := 0) (by exact_mod_cast hN) hne
  exact D.exists_smallDegree hp Δ hX hη wt Pf G hA hL hι v hv (by rw [hlevels y, hcorner]) hM hγ
    hδ hB

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
