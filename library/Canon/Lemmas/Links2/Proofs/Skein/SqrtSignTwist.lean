import Canon.Lemmas.FundamentalGroup.WindingSign
import Canon.Lemmas.Skein.SqrtSignTwist
import Canon.Published2.SkeinSignAction

/-!
# Signs of square roots and the first cohomology with two elements

A continuous complex function without zeros on a connected surface has a winding number around the
origin along each closed curve.  It has a continuous square root along a framed link exactly when
this number is even, so multiplying each link by its sign for the function is the action on the
skein algebra of the parity of the winding number, a class in the first cohomology.

## Main results

* `Published2.Links.SqrtSign.exists_direction`: the direction of a function without zeros.
* `Published2.Links.SqrtSign.hasSqrtOn_band_iff`: square roots on an annulus and winding numbers.
* `Published2.Links.SqrtSign.sqrtSignTwist_eq`: the automorphism of the skein algebra.
-/

open Function Set SqrtSection Skein
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SqrtSign

/-- Every continuous complex function without zeros has a direction at each point. -/
theorem exists_direction {X : Type*} [TopologicalSpace X] {u : X → ℂ} (hu : Continuous u)
    (hne : ∀ x, u x ≠ 0) : ∃ p : C(X, Circle), ∀ x, u x = ‖u x‖ * p x :=
  ⟨⟨fun x => ⟨u x / ‖u x‖, mem_sphere_zero_iff_norm.2 (by simp [hne x])⟩,
    (hu.div (by fun_prop) fun x => by simp [hne x]).subtype_mk _⟩,
    fun x => (mul_div_cancel₀ _ (by simp [hne x])).symm⟩

section Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

/-- A continuous function `u` without zeros has a continuous square root on an annulus exactly when
its direction `p` winds an even number of times around the circle along the centre line. -/
theorem hasSqrtOn_band_iff {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) {u : M → ℂ}
    (hu : Continuous u) (hne : ∀ x, u x ≠ 0) {p : C(M, Circle)} (hp : ∀ x, u x = ‖u x‖ * p x)
    {i : Fin n} {c : C(Circle, M)} (hc : ∀ s, c (Circle.exp (2 * Real.pi * s)) = b i (s, 0)) :
    HasSqrtOn u (band b i) ↔ Even (Circle.degree (p.comp c)) := by
  obtain ⟨S, hS⟩ := exists_continuousMap_sq_eq
    ⟨fun q : ℝ × ℝ => u (b i q), hu.comp (hb.continuous i)⟩ fun q => hne _
  have hS' : ∀ q, S q ^ 2 = u (b i q) := hS
  rw [hb.hasSqrtOn_band_iff hne i S.continuous hS']
  obtain ⟨F, hF⟩ := Circle.exists_lift (p.comp c)
  let σ : ℝ → ℂ := fun s => (Real.sqrt ‖u (b i (s, 0))‖ : ℂ) *
    Circle.exp (F (2 * Real.pi * s) / 2)
  have hσ : Continuous σ :=
    (Complex.continuous_ofReal.comp (hu.comp ((hb.continuous i).comp (by fun_prop))).norm.sqrt).mul
      (by fun_prop)
  have hσ2 : ∀ s, σ s ^ 2 = u (b i (s, 0)) := fun s => by
    rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg _), ← Circle.coe_pow, sq,
      ← Circle.exp_add, add_halves, hF, ContinuousMap.comp_apply, hc, ← hp]
  obtain ⟨κ, -, hκ⟩ := (show IsSqrtOn (fun s : ℝ => u (b i (s, 0))) (fun s => S (s, 0)) univ from
    ⟨(S.continuous.comp (by fun_prop)).continuousOn, fun s _ => hS' _⟩).exists_sign
    ⟨hσ.continuousOn, fun s _ => hσ2 s⟩ isPreconnected_univ fun s _ => hne _
  have hσ1 : σ 1 = (-1) ^ Circle.degree (p.comp c) * σ 0 := by
    have h1 : b i (1, 0) = b i (0, 0) := by simpa using hb.2.1 i 0 0
    have h2 : F (2 * Real.pi * 1) / 2 =
        F (2 * Real.pi * 0) / 2 + Circle.degree (p.comp c) * Real.pi := by
      have := Circle.lift_add_two_pi F.continuous hF 0
      rw [mul_one, mul_zero, ← zero_add (2 * Real.pi), this]
      ring
    have h3 : ((Circle.exp Real.pi : Circle) : ℂ) = -1 := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    simp only [σ]
    rw [h1, h2, Circle.exp_add, Circle.exp_intCast_mul, Circle.coe_mul, Circle.coe_zpow, h3]
    ring
  have h0 : κ * σ 0 ≠ 0 := fun h => hne (b i (0, 0)) (by
    rw [← hS', show S (0, 0) = κ * σ 0 from hκ (mem_univ 0), h, zero_pow two_ne_zero])
  rw [show S (1, 0) = κ * σ 1 from hκ (mem_univ 1), show S (0, 0) = κ * σ 0 from hκ (mem_univ 0),
    hσ1, mul_left_comm, mul_eq_right₀ h0]
  rcases Int.even_or_odd (Circle.degree (p.comp c)) with h | h
  · simp [h.neg_one_zpow, h]
  · norm_num [h.neg_one_zpow, Int.not_even_iff_odd.2 h]

end Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  [ConnectedSpace S] (o : Manifold.Orientation I S) (R : Type*) [CommRing R] (A : Rˣ)

/-- **The automorphism by the signs of square roots** of a function `u₀` without zeros on a
connected surface is the action of the parity of the winding number of `u₀` around the origin. -/
theorem sqrtSignTwist_eq {u₀ : S → ℂ} (hu₀ : Continuous u₀) (hne : ∀ y, u₀ y ≠ 0)
    {p : C(S, Circle)} (hp : ∀ y, u₀ y = ‖u₀ y‖ * p y) (x : S) :
    Skein.SkeinAlgebra.sqrtSignTwist o R A u₀ hu₀ hne =
      Published2.SkeinAlgebra.signAction o R A x (FundamentalGroup.windingSign p x) := by
  have : PathConnectedSpace S := ChartedSpace.pathConnectedSpace_of_modelWithCorners I S
  have : PathConnectedSpace (S × ℝ) :=
    ChartedSpace.pathConnectedSpace_of_modelWithCorners (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)
  refine AlgHom.toLinearMap_injective (SkeinModule.hom_ext _ R A fun L => ?_)
  obtain ⟨n, c, -, ⟨b, hb, hL, hcb⟩, -⟩ := L.exists_hasCores_forall_representsLoop (x, 0)
  choose γ hγ using fun i => FundamentalGroup.exists_representsLoop x (ContinuousMap.fst.comp (c i))
  refine (Skein.SkeinAlgebra.sqrtSignTwist_mk o R A u₀ hu₀ hne L).trans (Eq.trans ?_
    (Published2.SkeinAlgebra.signAction_mk o R A _ ⟨b, hb, hL, hcb⟩ hγ).symm)
  rw [Int.cast_smul_eq_zsmul, Units.smul_def, L.sqrtSign_eq_prod_band hb hL, Units.coe_prod]
  refine congrArg (· • _) (Finset.prod_congr rfl fun i _ => ?_)
  rw [FundamentalGroup.windingSign_of_representsLoop p (hγ i)]
  have h : _ ↔ Even (Circle.degree (p.comp (ContinuousMap.fst.comp (c i)))) :=
    hasSqrtOn_band_iff hb (hu₀.comp continuous_fst) (fun q => hne q.1)
      (p := p.comp ContinuousMap.fst) (fun q => hp q.1) (hcb i)
  rcases Int.even_or_odd (Circle.degree (p.comp (ContinuousMap.fst.comp (c i)))) with h' | h'
  · rw [h'.neg_one_zpow, Units.val_one]
    exact pieceSign_of_hasSqrtOn (h.2 h')
  · rw [h'.neg_one_zpow, Units.val_neg, Units.val_one]
    exact pieceSign_of_not_hasSqrtOn fun hs => Int.not_even_iff_odd.2 h' (h.1 hs)

end Published2.Links.SqrtSign
