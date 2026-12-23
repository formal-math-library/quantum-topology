/-
Alternating forms on the representations of a group in the real units.
-/
import Canon.Lemmas.Goldman.Representation.TorusLogarithms
import Canon.Lemmas.FurtherTheorems.GoldmanNaturality.CupForm

/-!
# Forms on representations in the real units

The adjoint action of the real units is trivial, so the cocycles are the additive functions.  The
values at pairs of commuting elements of the group give alternating forms.

## Main results

* `FurtherTheorems.GoldmanNaturality.exists_bilinForm_pairSum`: these forms on first cohomology.
* `FurtherTheorems.GoldmanNaturality.exists_closed_pair`: on smooth families they are closed.
-/

open Goldman Goldman.TorusLog LieGroup.ChartCalculus groupCohomology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GoldmanNaturality

variable {π : Type} [Group π]

/-- The real line as a module of `π` through the adjoint action of the real units. -/
abbrev unitsCoeff (φ : π →* ℝˣ) : Rep ℝ π :=
  Rep.of ((LieGroup.adRepresentation 𝓘(ℝ, ℝ) ℝˣ).comp φ)

/-- The cocycles are the additive functions. -/
theorem cocycle_units_mul (φ : π →* ℝˣ) (u : cocycles₁ (unitsCoeff φ)) (γ δ : π) :
    @id ℝ (u (γ * δ)) = @id ℝ (u γ) + @id ℝ (u δ) :=
  ((mem_cocycles₁_iff u.1).1 u.2 γ δ).trans
    ((add_comm _ _).trans (congrArg (fun z : ℝ => @id ℝ (u γ) + z) (ad_eq _ _)))

/-- An additive function is a cocycle. -/
theorem exists_cocycle_units (φ : π →* ℝˣ) {f : π → ℝ} (hf : ∀ γ δ, f (γ * δ) = f γ + f δ) :
    ∃ u : cocycles₁ (unitsCoeff φ), ∀ γ, @id ℝ (u γ) = f γ :=
  ⟨⟨f, (mem_cocycles₁_iff _).2 fun γ δ => (hf γ δ).trans
    ((add_comm _ _).trans (congrArg (fun z : ℝ => z + f γ) (ad_eq _ _).symm))⟩, fun _ => rfl⟩

/-- Only the zero cocycle is a coboundary. -/
theorem H1π_units_eq_zero_iff (φ : π →* ℝˣ) (u : cocycles₁ (unitsCoeff φ)) :
    H1π (unitsCoeff φ) u = 0 ↔ ∀ γ, @id ℝ (u γ) = 0 := by
  have hX (γ : π) (X : ℝ) : chartAd 𝓘(ℝ, ℝ) (φ γ) X - X = 0 :=
    (congrArg (fun z : ℝ => z - X) ((adRepresentation_apply (φ γ) X).symm.trans
      (ad_eq (φ γ) X))).trans (sub_self X)
  exact (H1π_eq_zero_iff_cocycleValues u).trans
    ⟨fun ⟨X, h⟩ γ => (h γ).trans (hX γ X), fun h => ⟨0, fun γ => (h γ).trans (hX γ 0).symm⟩⟩

variable {ι : Type} [Fintype ι]

omit [Group π] in
/-- The sum of the forms `u (a i) v (b i) - u (b i) v (a i)` with coefficients `m i`. -/
def pairSum (m : ι → ℝ) (a b : ι → π) : LinearMap.BilinForm ℝ (π → ℝ) :=
  let e (γ : π) : (π → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj γ
  ∑ i, m i • ((e (a i)).smulRight (e (b i)) - (e (b i)).smulRight (e (a i)))

omit [Group π] in
theorem pairSum_apply (m : ι → ℝ) (a b : ι → π) (u v : π → ℝ) :
    pairSum m a b u v = ∑ i, m i * (u (a i) * v (b i) - u (b i) * v (a i)) := by
  simp [pairSum]

/-- If the functions `x i` and `y i` are dual to the pairs and an additive function is determined by
its values at the pairs, then the sum is a nondegenerate alternating form on first cohomology. -/
theorem exists_bilinForm_pairSum [DecidableEq ι] (φ : π →* ℝˣ) {m : ι → ℝ} (hm : ∀ i, m i ≠ 0)
    {a b : ι → π} {x y : ι → π → ℝ} (hx : ∀ i γ δ, x i (γ * δ) = x i γ + x i δ)
    (hy : ∀ i γ δ, y i (γ * δ) = y i γ + y i δ) (hxa : ∀ i j, x i (a j) = if j = i then 1 else 0)
    (hxb : ∀ i j, x i (b j) = 0) (hya : ∀ i j, y i (a j) = 0)
    (hyb : ∀ i j, y i (b j) = if j = i then 1 else 0)
    (h0 : ∀ f : π → ℝ, (∀ γ δ, f (γ * δ) = f γ + f δ) → (∀ i, f (a i) = 0 ∧ f (b i) = 0) →
      ∀ γ, f γ = 0) :
    ∃ β : LinearMap.BilinForm ℝ (H1 (unitsCoeff φ)), β.IsAlt ∧ β.Nondegenerate ∧
      ∀ u v : cocycles₁ (unitsCoeff φ), β (H1π _ u) (H1π _ v) = pairSum m a b u v := by
  refine exists_bilinForm_H1 (unitsCoeff φ)
    ((pairSum m a b).compl₁₂ (cocycleValues φ) (cocycleValues φ)) (fun u v => ?_) fun u =>
      (H1π_units_eq_zero_iff φ u).trans ⟨fun h v => ?_, fun h => h0 _ (cocycle_units_mul φ u)
        fun i => ?_⟩
  · simp only [LinearMap.compl₁₂_apply, pairSum_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  · have hu : cocycleValues φ u = 0 := funext h
    rw [LinearMap.compl₁₂_apply, hu, map_zero, LinearMap.zero_apply]
  · obtain ⟨v, hv⟩ := exists_cocycle_units φ (hx i)
    obtain ⟨w, hw⟩ := exists_cocycle_units φ (hy i)
    have h1 := h v
    have h2 := h w
    rw [LinearMap.compl₁₂_apply, pairSum_apply, show cocycleValues φ v = x i from funext hv] at h1
    rw [LinearMap.compl₁₂_apply, pairSum_apply, show cocycleValues φ w = y i from funext hw] at h2
    simp only [hxa, hxb, mul_zero, zero_sub, mul_neg, mul_ite, mul_one, Finset.sum_neg_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, neg_eq_zero, mul_eq_zero, hm i, false_or] at h1
    simp only [hya, hyb, mul_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, mul_eq_zero, hm i, false_or] at h2
    exact ⟨h2, h1⟩

/-- On a smooth family the form of a pair of commuting elements is smooth and closed. -/
theorem exists_closed_pair {a b : π} (hab : a * b = b * a) {P : Type} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] {V : Set P} (hV : IsOpen V) {ψ : P → π →* ℝˣ}
    (hψ : ∀ γ, ContMDiffOn 𝓘(ℝ, P) 𝓘(ℝ, ℝ) ∞ (fun y => ψ y γ) V) :
    ∃ η : P → P [⋀^Fin 2]→L[ℝ] ℝ, ContDiffOn ℝ ∞ η V ∧ (∀ y ∈ V, extDeriv η y = 0) ∧
      ∀ y ∈ V, ∀ v w, η y ![v, w] =
        @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ψ (y + t • v)) a) *
            @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ψ (y + t • w)) b) -
          @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ψ (y + t • v)) b) *
            @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ψ (y + t • w)) a) := by
  let c : π × π →₀ ℤ := Finsupp.single (a, b) 1 - Finsupp.single (b, a) 1
  have hc (f : π × π → ℝ) : ∑ x ∈ c.support, (c x : ℝ) * f x = f (a, b) - f (b, a) := by
    have h : Finsupp.linearCombination ℤ f c = ∑ x ∈ c.support, (c x : ℝ) * f x := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, zsmul_eq_mul]
    rw [← h, map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul,
      one_smul]
  have hid (k : ℝˣ) (X : ℝ) : chartAd 𝓘(ℝ, ℝ) k X = X :=
    (adRepresentation_apply k X).symm.trans (ad_eq k X)
  obtain ⟨η, hη, hd, hv⟩ := exists_closed_cupForm (G := ℝˣ) (B := ContinuousLinearMap.mul ℝ ℝ)
    (c := c) (fun k X Y => by rw [hid, hid]) (fun X Y => mul_comm X Y)
    (fun h => by rw [hc, hab]; ring) hV hψ
  refine ⟨η, hη, hd, fun y hy v w => (hv y hy v w).trans ?_⟩
  have hl (γ δ : π) : cupForm 𝓘(ℝ, ℝ) (ContinuousLinearMap.mul ℝ ℝ) ψ γ δ y v w =
      @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ψ (y + t • v)) γ) *
        @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => ψ (y + t • w)) δ) :=
    congrArg₂ (fun s t : ℝ => s * t)
      (velocity_line ((hψ γ).contMDiffAt (hV.mem_nhds hy)) v).symm
      ((hid _ _).trans (velocity_line ((hψ δ).contMDiffAt (hV.mem_nhds hy)) w).symm)
  rw [hc fun x => cupForm 𝓘(ℝ, ℝ) (ContinuousLinearMap.mul ℝ ℝ) ψ x.1 x.2 y v w, hl, hl]

/-- An additive function on integral powers. -/
theorem additive_zpow {f : π → ℝ} (hf : ∀ γ δ, f (γ * δ) = f γ + f δ) (γ : π) (n : ℤ) :
    f (γ ^ n) = n * f γ := by
  let F : Additive π →+ ℝ := AddMonoidHom.mk' (fun a => f a.toMul) fun a b => hf a.toMul b.toMul
  exact (map_zsmul F n (Additive.ofMul γ)).trans (zsmul_eq_mul _ _)

/-- An additive function on the group of the torus is determined by its values at the generators. -/
theorem additive_torus_eq_zero {f : Z2 → ℝ} (hf : ∀ γ δ, f (γ * δ) = f γ + f δ) (hA : f genA = 0)
    (hB : f genB = 0) (γ : Z2) : f γ = 0 := by
  rw [eq_zpow_mul_zpow γ, hf, additive_zpow hf, additive_zpow hf, hA, hB, mul_zero, mul_zero,
    add_zero]

section Family

open Goldman.RealLine (expUnit contMDiff_expUnit)

variable {n : ℕ} {z : Fin n → π → ℝ} (hz : ∀ i γ δ, z i (γ * δ) = z i γ + z i δ)

include hz in
/-- An additive function vanishes at `1`. -/
theorem additive_one (i : Fin n) : z i 1 = 0 := by simpa using hz i 1 1

/-- The positive representation whose logarithm is a combination of additive functions. -/
def linRep (y : EuclideanSpace ℝ (Fin n)) : π →* ℝˣ where
  toFun γ := expUnit (∑ i, y i * z i γ)
  map_one' := Units.ext (by simp [expUnit, additive_one hz])
  map_mul' γ δ := Units.ext (by simp [expUnit, hz, mul_add, Finset.sum_add_distrib, Real.exp_add])

theorem linRep_apply (y : EuclideanSpace ℝ (Fin n)) (γ : π) :
    ((linRep hz y γ : ℝˣ) : ℝ) = Real.exp (∑ i, y i * z i γ) := rfl

theorem contMDiff_linRep (γ : π) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, ℝ) ∞ fun y => linRep hz y γ :=
  contMDiff_expUnit.comp (ContDiff.contMDiff (ContDiff.sum fun i _ =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.mul contDiff_const))

/-- The velocity of this family along a vector is the combination with the vector as
coefficients. -/
theorem velocity_linRep (y v : EuclideanSpace ℝ (Fin n)) (γ : π) :
    @id ℝ (velocity 𝓘(ℝ, ℝ) (fun t : ℝ => linRep hz (y + t • v)) γ) = ∑ i, v i * z i γ := by
  have h1 (t : ℝ) : ((linRep hz (y + t • v) γ * (linRep hz (y + (0 : ℝ) • v) γ)⁻¹ : ℝˣ) : ℝ) =
      Real.exp (t * ∑ i, v i * z i γ) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, linRep_apply, linRep_apply, ← Real.exp_neg,
      ← Real.exp_add]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (t * ∑ i, v i * z i γ)) (∑ i, v i * z i γ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (∑ i, v i * z i γ)).exp
  exact Units.mfderiv_curve_apply_one (h2.congr_of_eventuallyEq (.of_forall h1))

end Family

end FurtherTheorems.GoldmanNaturality
