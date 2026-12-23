/-
The parity of the Maslov index of a class is read off from the signs of its two ends.
-/
import Canon.Lemmas.HeegaardFloer.DiagramClasses
import Mathlib.Algebra.Field.NegOnePow

/-!
# The parity of the Maslov index

Orient the curves of the two families by their parameters.  The frames of velocities along the
boundary arcs of a disk are continuous, so the halves of the boundary angles compare the
directions of their determinants, and at an end the two directions differ by the sign of the end
and the angle of its corner.  So a class from `x` to `y` has an even Maslov index exactly when
`x` and `y` have the same sign.

## Main results

* `HeegaardFloer.MaslovParity.negOnePow_eq`: the parity, for a model of the symmetric product.
* `HeegaardFloer.MaslovParity.negOnePow_eq_of_isMaslovIndex`: the same in the symmetric product.
-/

noncomputable section

namespace HeegaardFloer

namespace MaslovParity

open Complex Metric Set ClassMaslov CurveFamily TrivializationFamily
open scoped Manifold Topology Real ContDiff

/-- A continuous lift of the angle of the square of a function without zeros carries its
direction from one end of an interval to the other by half the angle. -/
theorem direction_eq_of_turn_lift {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {D : ℝ → ℂ}
    (hD : ContinuousOn D (Icc t₀ t₁)) (hD0 : ∀ t ∈ Icc t₀ t₁, D t ≠ 0) {ϑ : ℝ → ℝ}
    (hϑ : ContinuousOn ϑ (Icc t₀ t₁))
    (he : ∀ t ∈ Icc t₀ t₁, Complex.exp (ϑ t * I) = turn (D t)) :
    direction (D t₁) =
      direction (D t₀) * Complex.exp ((((ϑ t₁ - ϑ t₀) / 2 : ℝ) : ℂ) * I) := by
  set E : ℝ → ℂ := fun t => direction (D t) * Complex.exp (-((ϑ t / 2 : ℝ) : ℂ) * I) with hE
  have hEc : ContinuousOn E (Icc t₀ t₁) := by
    refine ContinuousOn.mul (hD.div (continuous_ofReal.comp_continuousOn hD.norm) fun t h => ?_) ?_
    · simpa using hD0 t h
    · exact Complex.continuous_exp.comp_continuousOn
        (((continuous_ofReal.comp_continuousOn (hϑ.div_const 2)).neg).mul continuousOn_const)
  have hsq : ∀ t ∈ Icc t₀ t₁, E t = 1 ∨ E t = -1 := fun t h => by
    refine mul_self_eq_one_iff.1 ?_
    rw [hE, ← sq, mul_pow, direction_sq, ← he t h, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast
    ring
  have hconst : E t₁ = E t₀ := by
    refine isPreconnected_Icc.constant_of_mapsTo (T := ({1, -1} : Set ℂ))
      (Set.Finite.isDiscrete (by simp)) hEc (fun t h => ?_) (right_mem_Icc.2 ht)
      (left_mem_Icc.2 ht)
    rcases hsq t h with e | e <;> simp [e]
  calc direction (D t₁) = E t₁ * Complex.exp ((ϑ t₁ / 2 : ℝ) * I) := by
        simp only [hE, mul_assoc, ← Complex.exp_add]
        simp
    _ = E t₀ * Complex.exp ((ϑ t₁ / 2 : ℝ) * I) := by rw [hconst]
    _ = _ := by
        simp only [hE, mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [T2Space X] {q : (Fin d → S) → X}

/-- **The parity of the Maslov index**: a class of index `μ` from `x` to `y` has
`(-1) ^ μ` equal to the product of the signs of `x` and `y`. -/
theorem negOnePow_eq
    (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
    (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
    (hbij : ∀ p : Fin d → S, Function.Injective p → Function.Bijective
      (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))
    {a b : Fin d → Circle → S} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
    {x y : X}
    {φ : WhitneyClass (torus.model q fun k => range (a k)) (torus.model q fun k => range (b k))
      x y} {μ : ℤ}
    (hμ : HasClassMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) φ μ)
    {σx τx σy τy : Fin d → Circle} {ρx ρy : Equiv.Perm (Fin d)}
    (hx : q (fun j => a j (σx j)) = x) (hρx : (fun j => b j (τx j)) = (fun j => a j (σx j)) ∘ ρx)
    (hy : q (fun j => a j (σy j)) = y) (hρy : (fun j => b j (τy j)) = (fun j => a j (σy j)) ∘ ρy) :
    μ.negOnePow = cornerSign a b σx τx ρx * cornerSign a b σy τy ρy := by
  obtain ⟨⟨u, hu⟩, rfl⟩ := Quot.exists_rep φ
  set K : Set (ℝ × ℂ) := Icc (0 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 with hK
  set f : ℝ × ℂ → X := fun p => diskExtension u p.2 with hf
  have hfc : ContinuousOn f K :=
    (MultiplicityUnique.continuousOn_diskExtension u).comp continuousOn_snd fun p hp => hp.2
  have hray : ∀ z ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ K := by
    rintro ⟨s, z⟩ ⟨hs, hz⟩ t ⟨ht0, ht1⟩
    refine ⟨⟨mul_nonneg ht0 hs.1, mul_le_one₀ ht1 hs.1 hs.2⟩, ?_⟩
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_one₀ ht1 (norm_nonneg z) hz
  obtain ⟨Ψ, hΨ⟩ := exists_frame (d := d) (isCompact_Icc.prod (isCompact_closedBall 0 1)) hray hfc
  have hball : ∀ t : ℝ, Complex.exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I _).le
  have hexpK : ∀ t₀ t₁ : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁,
      (p.1, Complex.exp (p.2 * I)) ∈ K := fun t₀ t₁ p hp => ⟨hp.1, hball _⟩
  have hfu : ∀ (s : ℝ) (z : ℂ) (h : z ∈ closedBall (0 : ℂ) 1), f (s, z) = u ⟨z, h⟩ :=
    fun s z h => dif_pos h
  obtain ⟨σa, hDa, hA'⟩ := exists_frameDet_family hq hfib hbij ha hfc hΨ
    (t₀ := -(π / 2)) (t₁ := π / 2) (hexpK _ _) fun p hp => by
    rw [hfu p.1 _ (hball p.2)]
    exact hu.2.2.1 _ (Complex.norm_exp_ofReal_mul_I _)
      (by rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc hp.2)
  obtain ⟨σb, hDb, hB'⟩ := exists_frameDet_family hq hfib hbij hb hfc hΨ
    (t₀ := π / 2) (t₁ := 3 * π / 2) (hexpK _ _) fun p hp => by
    rw [hfu p.1 _ (hball p.2)]
    exact hu.2.2.2 _ (Complex.norm_exp_ofReal_mul_I _)
      (by
        rw [Complex.exp_ofReal_mul_I_re]
        exact Real.cos_nonpos_of_pi_div_two_le_of_le hp.2.1 (by linarith [hp.2.2]))
  obtain ⟨ϑa, hϑac, hA⟩ := exists_turn_lift hDa fun p hp => (hA' p hp).2
  obtain ⟨ϑb, hϑbc, hB⟩ := exists_turn_lift hDb fun p hp => (hB' p hp).2
  have hπ : 0 < π := Real.pi_pos
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have ma₀ : ((0 : ℝ), -(π / 2)) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(π / 2)) (π / 2) :=
    ⟨h0, le_rfl, by linarith⟩
  have ma₁ : ((0 : ℝ), π / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-(π / 2)) (π / 2) :=
    ⟨h0, by linarith, le_rfl⟩
  have mb₀ : ((0 : ℝ), π / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) (3 * π / 2) :=
    ⟨h0, le_rfl, by linarith⟩
  have mb₁ : ((0 : ℝ), 3 * π / 2) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (π / 2) (3 * π / 2) :=
    ⟨h0, by linarith, le_rfl⟩
  have ea₀ : Complex.exp ((-(π / 2) : ℝ) * I) = -I := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im]
  have ea₁ : Complex.exp ((π / 2 : ℝ) * I) = I := by
    apply Complex.ext <;> simp
  have eb₁ : Complex.exp ((3 * π / 2 : ℝ) * I) = -I := by
    rw [show ((3 * π / 2 : ℝ) : ℂ) * I = ((-(π / 2) : ℝ) : ℂ) * I + 2 * π * I by push_cast; ring,
      Complex.exp_add, ea₀, Complex.exp_two_pi_mul_I, mul_one]
  have hu₀ : f (0, -I) = x := by
    rw [hfu 0 _ (by simp)]
    exact hu.1 _ rfl
  have hu₁ : f (0, I) = y := by
    rw [hfu 0 _ (by simp)]
    exact hu.2.1 _ rfl
  have hia := (isClosedEmbedding_torus hq hfib ha).injective
  have hib := (isClosedEmbedding_torus hq hfib hb).injective
  have hτx : q (fun j => b j (τx j)) = x := ((hfib _ _).2 ⟨ρx, hρx⟩).symm.trans hx
  have hτy : q (fun j => b j (τy j)) = y := ((hfib _ _).2 ⟨ρy, hρy⟩).symm.trans hy
  have ra₀ : σa (0, -(π / 2)) = σx :=
    hia ((hA' _ ma₀).1.trans ((congrArg (fun z => f (0, z)) ea₀).trans (hu₀.trans hx.symm)))
  have ra₁ : σa (0, π / 2) = σy :=
    hia ((hA' _ ma₁).1.trans ((congrArg (fun z => f (0, z)) ea₁).trans (hu₁.trans hy.symm)))
  have rb₀ : σb (0, π / 2) = τy :=
    hib ((hB' _ mb₀).1.trans ((congrArg (fun z => f (0, z)) ea₁).trans (hu₁.trans hτy.symm)))
  have rb₁ : σb (0, 3 * π / 2) = τx :=
    hib ((hB' _ mb₁).1.trans ((congrArg (fun z => f (0, z)) eb₁).trans (hu₀.trans hτx.symm)))
  set Θx := cornerAngle a b σx τx ρx with hΘx
  set Θy := cornerAngle a b σy τy ρy with hΘy
  set Φ : ℝ := (ϑa (0, π / 2) - ϑa (0, -(π / 2))) + (ϑb (0, 3 * π / 2) - ϑb (0, π / 2)) +
    2 * (Θy - Θx) with hΦ
  have hline : ∀ t₀ t₁ : ℝ, ∀ t ∈ Icc t₀ t₁, ((0 : ℝ), t) ∈ Icc (0 : ℝ) 1 ×ˢ Icc t₀ t₁ :=
    fun t₀ t₁ t ht => ⟨h0, ht⟩
  have da := direction_eq_of_turn_lift (by linarith : -(π / 2) ≤ π / 2)
    (hDa.comp (Continuous.continuousOn (by fun_prop)) (hline _ _))
    (fun t ht => (hA' _ (hline _ _ t ht)).2)
    (hϑac.comp (Continuous.continuousOn (by fun_prop)) (hline _ _))
    fun t ht => hA _ (hline _ _ t ht)
  have db := direction_eq_of_turn_lift (by linarith : π / 2 ≤ 3 * π / 2)
    (hDb.comp (Continuous.continuousOn (by fun_prop)) (hline _ _))
    (fun t ht => (hB' _ (hline _ _ t ht)).2)
    (hϑbc.comp (Continuous.continuousOn (by fun_prop)) (hline _ _))
    fun t ht => hB _ (hline _ _ t ht)
  simp only [Function.comp_apply, ra₀, ra₁, rb₀, rb₁, ea₀, ea₁, eb₁] at da db
  have hne : direction (frameDet q a σx (Ψ (0, -I))) ≠ 0 := by
    have h := (hA' _ ma₀).2
    rw [ra₀, show ((0 : ℝ), Complex.exp ((-(π / 2) : ℝ) * I)) = (0, -I) by rw [ea₀]] at h
    exact div_ne_zero h (by simpa using h)
  have key : ((cornerSign a b σx τx ρx : ℤ) : ℂ) =
      ((cornerSign a b σy τy ρy : ℤ) : ℂ) * Complex.exp ((Φ / 2 : ℝ) * I) := by
    rw [direction_frameDet (hq.mdifferentiable one_ne_zero) hfib ha hb hρx,
      direction_frameDet (hq.mdifferentiable one_ne_zero) hfib ha hb hρy, da, ← hΘx, ← hΘy] at db
    refine mul_right_cancel₀ (mul_ne_zero (Complex.exp_ne_zero ((Θx : ℂ) * I)) hne) ?_
    rw [← mul_assoc, db,
      show ((Φ / 2 : ℝ) : ℂ) * I = ((((ϑa (0, π / 2) - ϑa (0, -(π / 2))) / 2 : ℝ) : ℂ) * I +
        (((ϑb (0, 3 * π / 2) - ϑb (0, π / 2)) / 2 : ℝ) : ℂ) * I) + ((Θy : ℂ) * I - (Θx : ℂ) * I) by
        simp only [hΦ]; push_cast; ring,
      Complex.exp_add, Complex.exp_add, Complex.exp_sub]
    field_simp
  obtain ⟨n, hn⟩ : ∃ n : ℤ, Φ = 2 * π * n := by
    have hsq := congrArg (fun z : ℂ => z ^ 2) key
    have hs : ∀ ε : ℤˣ, (((ε : ℤ) : ℂ)) ^ 2 = 1 := fun ε => by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
    simp only [mul_pow, hs, one_mul, ← Complex.exp_nat_mul] at hsq
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 hsq.symm
    refine ⟨n, ?_⟩
    have h := congrArg Complex.im hn
    simp at h
    linarith
  have hindex : HasMaslovIndex q (fun k => range (a k)) (fun k => range (b k)) x y u n :=
    hasMaslovIndex_slice ha hb hΨ hϑac (fun p hp => ⟨(hA' p hp).1, (hA' p hp).2, hA p hp⟩) hϑbc
      (fun p hp => ⟨(hB' p hp).1, (hB' p hp).2, hB p hp⟩)
      (hx ▸ isCornerAngle_cornerAngle ha hb hρx) (hy ▸ isCornerAngle_cornerAngle ha hb hρy) h0
      (fun z _ => rfl) hn.symm
  obtain rfl : μ = n :=
    (existsUnique_hasClassMaslovIndex hq hfib hbij ha hb hab _).unique hμ ⟨u, hu, rfl, hindex⟩
  have hexp : Complex.exp ((Φ / 2 : ℝ) * I) = ((μ.negOnePow : ℤ) : ℂ) := by
    rw [show ((Φ / 2 : ℝ) : ℂ) * I = μ * ((π : ℂ) * I) by rw [hn]; push_cast; ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, Int.cast_negOnePow ℂ]
  rw [hexp, ← Int.cast_mul, ← Units.val_mul] at key
  have h := Units.ext (Int.cast_injective key)
  rw [h, mul_comm (cornerSign a b σy τy ρy), mul_assoc, Int.units_mul_self, mul_one]

/-- The parity of the Maslov index in the symmetric product of a Riemann surface. -/
theorem negOnePow_eq_of_isMaslovIndex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S} (ha : IsCurveFamily a)
    (hb : IsCurveFamily b) (hab : Crosses a b) {x y : SymmetricProductSpace S d}
    {φ : WhitneyClass (torus fun k => range (a k)) (torus fun k => range (b k)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (fun k => range (a k)) (fun k => range (b k)) φ μ)
    {σx τx σy τy : Fin d → Circle} {ρx ρy : Equiv.Perm (Fin d)}
    (hx : SymmetricProductSpace.mk (fun j => a j (σx j)) = x)
    (hρx : (fun j => b j (τx j)) = (fun j => a j (σx j)) ∘ ρx)
    (hy : SymmetricProductSpace.mk (fun j => a j (σy j)) = y)
    (hρy : (fun j => b j (τy j)) = (fun j => a j (σy j)) ∘ ρy) :
    μ.negOnePow = cornerSign a b σx τx ρx * cornerSign a b σy τy ρy := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  exact negOnePow_eq SymmetricProductSpace.contMDiff_mk SymmetricProductSpace.mk_eq_mk_iff
    (fun p hp => SymmetricProductSpace.bijective_mfderiv_mk hp) ha hb hab hμ hx hρx hy hρy

end MaslovParity

end HeegaardFloer

end
