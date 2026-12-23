/-
Operators of order at most two on modules over the smooth functions.
-/
import Canon.Lemmas.Manifold.SuperPoint.Coordinates

/-!
# Operators of order two on modules over the smooth functions

Let `S` be a module over the smooth functions on a manifold, such as the sections of a line bundle,
with derivatives `N i` that obey the rule of Leibniz for vector fields spanning the tangent spaces.
An operator on `S` that kills at every point the products with three functions which vanish there
is a combination of the products `N j N i`, of the `N i` and of an operator that commutes with the
functions.

## Main results

* `FurtherNotions.OperatorForm.exists_eventuallyEq_sum_mul`: Hadamard's lemma to second order.
* `FurtherNotions.OperatorForm.exists_eq_sum_of_order_two`: the operators of order two.
-/

open Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.OperatorForm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Hadamard's lemma to second order**: near a point where a smooth function and its differential
vanish, the function is a sum of products of two smooth functions that vanish there. -/
theorem exists_eventuallyEq_sum_mul [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]
    [T2Space M] (m : M) {f : C^∞⟮I, M; ℝ⟯} (h0 : f m = 0) (h1 : mfderiv I 𝓘(ℝ) f m = 0) :
    ∃ (N : ℕ) (a b : Fin N → C^∞⟮I, M; ℝ⟯), (∀ i, a i m = 0) ∧ (∀ i, b i m = 0) ∧
      f =ᶠ[𝓝 m] ⇑(∑ i, a i * b i) := by
  obtain ⟨Y, P, hY, hP, hPY, hdP⟩ := Manifold.SuperPoint.exists_coords I m (Module.finBasis ℝ E)
  obtain ⟨g, hg⟩ := hY f
  rw [h0, map_zero, zero_add] at hg
  refine ⟨_, fun i => Y i - algebraMap ℝ _ (Y i m), g, fun i => sub_self _, fun j => ?_, hg⟩
  have hc : ∀ c : ℝ, P j (algebraMap ℝ _ c) m = 0 := fun c => by
    rw [← (hdP _).self_of_nhds j]
    exact congrArg (fun L : E →L[ℝ] ℝ => L _) (mfderiv_const (I := I) (I' := 𝓘(ℝ)) (c := c))
  have h2 : P j f m = 0 := by
    rw [← (hdP f).self_of_nhds j]
    exact congrArg (fun L : E →L[ℝ] ℝ => L _) h1
  have h3 : P j f m = P j (∑ i, (Y i - algebraMap ℝ _ (Y i m)) * g i) m := by
    rw [← (hdP _).self_of_nhds j, ← (hdP _).self_of_nhds j]
    exact congrArg (fun L : E →L[ℝ] ℝ => L _) hg.mfderiv_eq
  have h4 : ∀ i, P j ((Y i - algebraMap ℝ _ (Y i m)) * g i) m = if j = i then g i m else 0 :=
    fun i => by
    have h5 : P j (Y i - algebraMap ℝ _ (Y i m)) m = if j = i then 1 else 0 := by
      rw [map_sub]
      change P j (Y i) m - P j _ m = _
      rw [hc, sub_zero, (hPY j i).self_of_nhds]
    refine (hP j (Y i - algebraMap ℝ _ (Y i m)) (g i)).self_of_nhds.trans ?_
    change P j (Y i - algebraMap ℝ _ (Y i m)) m * g i m + (Y i m - Y i m) * _ = _
    rw [h5, sub_self, zero_mul, add_zero, ite_mul, one_mul, zero_mul]
  have h5 : ∀ f : C^∞⟮I, M; ℝ⟯, f m = ContMDiffMap.coeFnAlgHom (𝕜 := ℝ) f m := fun _ => rfl
  rw [h2, map_sum, h5, map_sum, Finset.sum_apply] at h3
  simp only [← h5, h4, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h3
  exact h3.symm

variable {S : Type*} [AddCommGroup S] [Module C^∞⟮I, M; ℝ⟯ S] [Module ℂ S]

section Form

variable [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ S] {m : M}

/-- A linear form on the product with a function, split at a value of the function. -/
theorem apply_smul_eq_add (ℓ : S →ₗ[ℂ] ℂ) (m : M) (f : C^∞⟮I, M; ℝ⟯) (s : S) :
    ℓ (f • s) = f m * ℓ s + ℓ ((f - algebraMap ℝ _ (f m)) • s) := by
  rw [sub_smul, algebraMap_smul, map_sub, LinearMap.map_smul_of_tower ℓ (f m) s, Complex.real_smul,
    add_sub_cancel]

/-- The value at a point of the commutator of an operator with a function. -/
theorem eval_commutator {ε : S →ₗ[ℂ] ℂ} (hε : ∀ (f : C^∞⟮I, M; ℝ⟯) (s : S), ε (f • s) = f m * ε s)
    {D : S →ₗ[ℂ] S} (h : C^∞⟮I, M; ℝ⟯) (s : S) :
    ε (D (h • s) - h • D s) = ε (D ((h - algebraMap ℝ _ (h m)) • s)) := by
  rw [map_sub, hε]
  exact sub_eq_of_eq_add' (apply_smul_eq_add (ε ∘ₗ D) m h s)

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] {ι : Type}
  [Fintype ι] {h : ι → C^∞⟮I, M; ℝ⟯} {V : ι → C^∞⟮I, M; ℝ⟯ → C^∞⟮I, M; ℝ⟯}
  (hV : ∀ f : C^∞⟮I, M; ℝ⟯, mfderiv I 𝓘(ℝ) f m = ∑ i, V i f m • mfderiv I 𝓘(ℝ) (h i) m)

include hV

/-- A linear form that kills the products with two functions which vanish at a point is given on
the products with one such function by its differential. -/
theorem apply_smul_eq_sum {ℓ : S →ₗ[ℂ] ℂ}
    (hℓ : ∀ f g : C^∞⟮I, M; ℝ⟯, f m = 0 → g m = 0 → ∀ s, ℓ (f • g • s) = 0)
    {f : C^∞⟮I, M; ℝ⟯} (hf : f m = 0) (s : S) :
    ℓ (f • s) = ∑ i, V i f m * ℓ ((h i - algebraMap ℝ _ (h i m)) • s) := by
  have hcoe : ⇑(f - ∑ i, V i f m • (h i - algebraMap ℝ _ (h i m))) =
      ⇑f - ∑ i, V i f m • (⇑(h i) - fun _ => h i m) := by
    have h1 : ∀ g : C^∞⟮I, M; ℝ⟯, ⇑g = ContMDiffMap.coeFnAlgHom (𝕜 := ℝ) g := fun _ => rfl
    simp only [h1, map_sub, map_sum, map_smul]
    rfl
  have hm : ∀ f : C^∞⟮I, M; ℝ⟯, HasMFDerivAt I 𝓘(ℝ) f m (mfderiv I 𝓘(ℝ) f m) := fun f =>
    (f.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨N, a, b, ha, hb, hab⟩ := exists_eventuallyEq_sum_mul m
    (f := f - ∑ i, V i f m • (h i - algebraMap ℝ _ (h i m))) (by simp [hcoe, hf]) (by
      rw [hcoe]
      exact ((hm f).sub (HasMFDerivAt.sum (t := Finset.univ) fun i _ =>
        ((hm (h i)).sub (hasMFDerivAt_const (h i m) m)).const_smul (V i f m))).mfderiv.trans
          (sub_eq_zero.2 ((hV f).trans (Finset.sum_congr rfl fun i _ =>
            congrArg (V i f m • ·) (sub_zero _).symm))))
  obtain ⟨χ, hχ, hr⟩ := Manifold.SuperPoint.exists_eq_mul_pow_of_eventuallyEq_zero
    (f := f - ∑ i, V i f m • (h i - algebraMap ℝ _ (h i m)) - ∑ i, a i * b i) (x₀ := m) (I := I)
    (hab.mono fun x hx => sub_eq_zero.2 hx)
  have h1 : f = ∑ i, V i f m • (h i - algebraMap ℝ _ (h i m)) + ∑ i, a i * b i + χ * (χ *
      (f - ∑ i, V i f m • (h i - algebraMap ℝ _ (h i m)) - ∑ i, a i * b i)) := by
    linear_combination hr 2
  conv_lhs => rw [h1, add_smul, add_smul, map_add, map_add, Finset.sum_smul, Finset.sum_smul,
    map_sum, map_sum, mul_smul, mul_smul, hℓ _ _ hχ hχ, add_zero,
    Finset.sum_eq_zero (f := fun i => ℓ ((a i * b i) • s)) fun i _ => by
      rw [mul_smul, hℓ _ _ (ha i) (hb i)], add_zero]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_assoc, LinearMap.map_smul_of_tower, Complex.real_smul]

variable {N : ι → S →ₗ[ℂ] S} (hN : ∀ i f s, N i (f • s) = V i f • s + f • N i s)
  {ε : S →ₗ[ℂ] ℂ} (hε : ∀ (f : C^∞⟮I, M; ℝ⟯) (s : S), ε (f • s) = f m * ε s) {D : S →ₗ[ℂ] S}

include hN hε

/-- The part of order one of an operator is given by its commutators with functions. -/
theorem eval_eq_sum (hD : ∀ f g : C^∞⟮I, M; ℝ⟯, f m = 0 → g m = 0 → ∀ s, ε (D (f • g • s)) = 0)
    {f : C^∞⟮I, M; ℝ⟯} (hf : f m = 0) (s : S) :
    ε (D (f • s)) = ∑ i, ε (D (h i • N i (f • s)) - h i • D (N i (f • s))) := by
  have h0 : ∀ f : C^∞⟮I, M; ℝ⟯, (f - algebraMap ℝ _ (f m) : C^∞⟮I, M; ℝ⟯) m = 0 :=
    fun f => sub_self _
  refine (apply_smul_eq_sum hV (ℓ := ε ∘ₗ D) hD hf s).trans (Finset.sum_congr rfl fun i _ => ?_)
  have h1 := apply_smul_eq_add (ε ∘ₗ D) m (V i f) ((h i - algebraMap ℝ _ (h i m)) • s)
  simp only [LinearMap.comp_apply] at h1 ⊢
  rw [eval_commutator hε, hN, smul_add, map_add, map_add, hD _ _ (h0 _) hf, add_zero,
    smul_comm _ (V i f), h1, hD _ _ (h0 _) (h0 _), add_zero]

/-- The part of order two of an operator is given by its commutators with functions. -/
theorem two_mul_eval_eq_sum [SMulCommClass C^∞⟮I, M; ℝ⟯ ℂ S]
    (hD : ∀ f g k : C^∞⟮I, M; ℝ⟯, f m = 0 → g m = 0 → k m = 0 → ∀ s, ε (D (f • g • k • s)) = 0)
    {f g : C^∞⟮I, M; ℝ⟯} (hf : f m = 0) (hg : g m = 0) (s : S) :
    2 * ε (D (f • g • s)) =
      ∑ i, ε (D (h i • N i (f • g • s)) - h i • D (N i (f • g • s))) := by
  have h0 : ∀ f : C^∞⟮I, M; ℝ⟯, (f - algebraMap ℝ _ (f m) : C^∞⟮I, M; ℝ⟯) m = 0 :=
    fun f => sub_self _
  have h1 : ∀ i, ε (D (h i • N i (f • g • s)) - h i • D (N i (f • g • s))) =
      V i f m * ε (D (g • (h i - algebraMap ℝ _ (h i m)) • s)) +
        V i g m * ε (D (f • (h i - algebraMap ℝ _ (h i m)) • s)) := fun i => by
    rw [eval_commutator hε, hN, hN, smul_add, smul_add, smul_add, map_add, map_add, map_add,
      map_add, hD _ _ _ (h0 _) hf hg, add_zero, smul_comm _ (V i f), smul_comm f (V i g),
      smul_comm _ (V i g)]
    have h2 := apply_smul_eq_add (ε ∘ₗ D) m (V i f) ((h i - algebraMap ℝ _ (h i m)) • g • s)
    have h3 := apply_smul_eq_add (ε ∘ₗ D) m (V i g) ((h i - algebraMap ℝ _ (h i m)) • f • s)
    simp only [LinearMap.comp_apply] at h2 h3
    rw [h2, h3, hD _ _ _ (h0 _) (h0 _) hg, hD _ _ _ (h0 _) (h0 _) hf, add_zero, add_zero,
      smul_comm g, smul_comm f]
  have h2 : ∀ {f g : C^∞⟮I, M; ℝ⟯}, f m = 0 → g m = 0 → ε (D (g • f • s)) =
      ∑ i, V i f m * ε (D (g • (h i - algebraMap ℝ _ (h i m)) • s)) := fun {f g} hf hg =>
    apply_smul_eq_sum hV (ℓ := ε ∘ₗ D ∘ₗ DistribSMul.toLinearMap ℂ S g)
      (fun f k hf hk s => hD _ _ _ hg hf hk s) hf s
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, ← h2 hf hg, ← h2 hg hf,
    smul_comm g f, two_mul]

end Form

variable [SMulCommClass C^∞⟮I, M; ℝ⟯ ℂ S]

/-- The commutator of an operator on a module over the smooth functions with a function. -/
def functionCommutator (D : S →ₗ[ℂ] S) (h : C^∞⟮I, M; ℝ⟯) : S →ₗ[ℂ] S :=
  D ∘ₗ DistribSMul.toLinearMap ℂ S h - DistribSMul.toLinearMap ℂ S h ∘ₗ D

variable [IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ S] [FiniteDimensional ℝ E] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] {ι : Type} [Fintype ι] {h : ι → C^∞⟮I, M; ℝ⟯}
  {V : ι → C^∞⟮I, M; ℝ⟯ → C^∞⟮I, M; ℝ⟯}
  (hV : ∀ m, ∀ f : C^∞⟮I, M; ℝ⟯, mfderiv I 𝓘(ℝ) f m = ∑ i, V i f m • mfderiv I 𝓘(ℝ) (h i) m)
  {N : ι → S →ₗ[ℂ] S} (hN : ∀ i f s, N i (f • s) = V i f • s + f • N i s)
  {P : Type*} {π : P → M} {ev : P → S →ₗ[ℂ] ℂ}
  (hev : ∀ p (f : C^∞⟮I, M; ℝ⟯) s, ev p (f • s) = f (π p) * ev p s)
  (h0 : ∀ D : S →ₗ[ℂ] S, (∀ p, ∀ f : C^∞⟮I, M; ℝ⟯, f (π p) = 0 → ∀ s, ev p (D (f • s)) = 0) →
    ∃ c : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ c ∧ ∀ p s, ev p (D s) = c (π p) * ev p s)
  {D : S →ₗ[ℂ] S}

include hV hN hev h0

/-- **Operators of order one** are combinations of derivatives, where the operators of order zero
are multiplications by functions. -/
theorem exists_eq_sum_of_order_one
    (hD : ∀ p, ∀ f g : C^∞⟮I, M; ℝ⟯, f (π p) = 0 → g (π p) = 0 → ∀ s, ev p (D (f • g • s)) = 0) :
    ∃ (b : ι → M → ℂ) (c : M → ℂ), (∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (b i)) ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ c ∧
      ∀ p s, ev p (D s) = ∑ i, b i (π p) * ev p (N i s) + c (π p) * ev p s := by
  choose b hb hbs using fun i => h0 (functionCommutator D (h i)) fun p f hf s =>
    (eval_commutator (hev p) (h i) (f • s)).trans (hD p _ _ (sub_self _) hf s)
  obtain ⟨c, hc, hcs⟩ := h0 (D - ∑ i, functionCommutator D (h i) ∘ₗ N i) fun p f hf s => by
    rw [LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, sub_eq_zero]
    exact eval_eq_sum (hV _) hN (hev p) (hD p) hf s
  refine ⟨b, c, hb, hc, fun p s => ?_⟩
  rw [← hcs, LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum]
  simp only [← hbs, LinearMap.comp_apply, add_sub_cancel]

/-- **Operators of order two** are combinations of products of derivatives, where the operators of
order zero are multiplications by functions. -/
theorem exists_eq_sum_of_order_two
    (hD : ∀ p, ∀ f g k : C^∞⟮I, M; ℝ⟯, f (π p) = 0 → g (π p) = 0 → k (π p) = 0 →
      ∀ s, ev p (D (f • g • k • s)) = 0) :
    ∃ (a : ι → ι → M → ℂ) (b : ι → M → ℂ) (c : M → ℂ),
      (∀ i j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (a i j)) ∧ (∀ i, ContMDiff I 𝓘(ℝ, ℂ) ∞ (b i)) ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ c ∧ ∀ p s, ev p (D s) =
        ∑ i, ∑ j, a i j (π p) * ev p (N j (N i s)) + ∑ i, b i (π p) * ev p (N i s) +
          c (π p) * ev p s := by
  choose a b ha hb hab using fun i => exists_eq_sum_of_order_one hV hN hev h0
    (D := functionCommutator D (h i)) fun p f g hf hg s =>
      (eval_commutator (hev p) (h i) (f • g • s)).trans (hD p _ _ _ (sub_self _) hf hg s)
  obtain ⟨b', c, hb', hc, hbc⟩ := exists_eq_sum_of_order_one hV hN hev h0
    (D := (2 : ℂ) • D - ∑ i, functionCommutator D (h i) ∘ₗ N i) fun p f g hf hg s => by
    rw [LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, LinearMap.smul_apply, map_smul,
      sub_eq_zero]
    exact two_mul_eval_eq_sum (hV _) hN (hev p) (hD p) hf hg s
  have hm : ∀ {f : M → ℂ}, ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ContMDiff I 𝓘(ℝ, ℂ) ∞ fun m => 2⁻¹ * f m :=
    fun hf => (ContinuousLinearMap.mul ℝ ℂ 2⁻¹).contMDiff.comp hf
  refine ⟨_, _, _, fun i j => hm (ha i j), fun i => hm ((hb i).add (hb' i)), hm hc, fun p s => ?_⟩
  have h1 := hbc p s
  rw [LinearMap.sub_apply, LinearMap.sum_apply, map_sub, map_sum, LinearMap.smul_apply, map_smul,
    sub_eq_iff_eq_add] at h1
  simp only [LinearMap.comp_apply, hab, smul_eq_mul, Finset.sum_add_distrib] at h1
  simp only [Pi.add_apply, mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  linear_combination 2⁻¹ * h1

end FurtherNotions.OperatorForm

end
