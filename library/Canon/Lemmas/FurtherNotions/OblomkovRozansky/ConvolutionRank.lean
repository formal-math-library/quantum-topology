import Canon.Lemmas.MatrixFactorization.EquivariantWeights
import Canon.OblomkovRozansky.Convolution
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-!
# The representation of a convolution has infinite dimension

The representation of a push-forward along a projection that forgets a copy of `G × 𝔫` consists of
the forms on this copy that are invariant under its torus.  For `n ≥ 2` it has infinite dimension,
unless the factorization that is pushed forward is zero.  So the representation of the convolution
of two factorizations that are not zero has infinite dimension, also if those of the factors have
finite dimension.

## Main results

* `FurtherNotions.OblomkovRozansky.not_finite_pushObj`: the case of push-forwards.
* `FurtherNotions.OblomkovRozansky.not_finite_convolutionObj`: the case of convolutions.
-/

noncomputable section

open Matrix MatrixFactorization OblomkovRozansky
open LinearAlgebraicGroup (regularFunctions)

namespace FurtherNotions.OblomkovRozansky

variable {n ℓ : ℕ}

/-- The combinations of monomials with integer exponents, as functions on the torus. -/
def laurentSpan (n : ℕ) : Submodule ℂ ((Fin n → ℂˣ) → ℂ) :=
  Submodule.span ℂ (Set.range fun (ν : Fin n → ℤ) c => ∏ i, (c i : ℂ) ^ ν i)

theorem monomial_mem_laurentSpan (ν : Fin n → ℤ) :
    (fun c => ∏ i, (c i : ℂ) ^ ν i) ∈ laurentSpan n :=
  Submodule.subset_span ⟨ν, rfl⟩

theorem const_mem_laurentSpan (r : ℂ) : (fun _ => r) ∈ laurentSpan n := by
  convert Submodule.smul_mem _ r (monomial_mem_laurentSpan (0 : Fin n → ℤ)) using 1
  funext c
  simp

/-- A character of the torus that is a combination of monomials is a monomial. -/
theorem exists_exponents {θ : (Fin n → ℂˣ) →* ℂ} (hθ : ⇑θ ∈ laurentSpan n) :
    ∃ ν : Fin n → ℤ, ∀ c, θ c = ∏ i, (c i : ℂ) ^ ν i := by
  by_contra hne
  refine (linearIndependent_monoidHom (Fin n → ℂˣ) ℂ).notMem_span_image
    (s := {χ | ∃ ν : Fin n → ℤ, ∀ c, χ c = ∏ i, (c i : ℂ) ^ ν i}) hne
    (Submodule.span_mono ?_ hθ)
  rintro _ ⟨ν, rfl⟩
  exact ⟨{ toFun := fun c => ∏ i, (c i : ℂ) ^ ν i
           map_one' := by simp
           map_mul' := fun c c' => by simp [mul_zpow, Finset.prod_mul_distrib] },
    ⟨ν, fun c => rfl⟩, rfl⟩

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- A regular function on `G × B^(ℓ+1) × T_sc` is a combination of monomials on the torus of each
copy. -/
theorem comp_copyTorus_mem (k : Fin (ℓ + 1)) {f : EquivGroup G n (ℓ + 1) → ℂ}
    (hf : f ∈ equivGroupRing R₀ n (ℓ + 1)) :
    (fun c => f (strongIncl G n (ℓ + 1) (copyTorus G k c))) ∈ laurentSpan n := by
  induction hf using Algebra.adjoin_induction with
  | algebraMap r => exact const_mem_laurentSpan r
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    refine Submodule.span_mono ?_ ((Submodule.span_mul_span ℂ _ _).le (Submodule.mul_mem_mul hx hy))
    rintro _ ⟨_, ⟨ν, rfl⟩, _, ⟨ν', rfl⟩, rfl⟩
    refine ⟨ν + ν', funext fun c => ?_⟩
    simp [zpow_add₀, Finset.prod_mul_distrib]
  | mem x hx =>
    have key : ∀ (j : Fin (ℓ + 1)) (p : Fin n) (s : ℤ), (fun c : Fin n → ℂˣ =>
        ((Function.update (1 : Fin (ℓ + 1) → Fin n → ℂˣ) k c j p : ℂˣ) : ℂ) ^ s) ∈
          laurentSpan n := fun j p s => by
      obtain rfl | hj := eq_or_ne j k
      · convert monomial_mem_laurentSpan (Pi.single p s) using 1
        funext c
        rw [Finset.prod_eq_single p (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]
        simp
      · simpa [Function.update_of_ne hj] using const_mem_laurentSpan 1
    rcases hx with ((⟨b, -, rfl⟩ | ⟨⟨j, p, q⟩, rfl⟩) | ⟨⟨j, p⟩, rfl⟩) | hx
    · exact const_mem_laurentSpan (b 1)
    · obtain rfl | hpq := eq_or_ne p q
      · simpa [strongIncl, copyTorus] using key j p 1
      · simpa [strongIncl, copyTorus, diagonal_apply_ne _ hpq] using const_mem_laurentSpan 0
    · simpa [strongIncl, copyTorus] using key j p (-1)
    · rcases hx with rfl | rfl | rfl | rfl <;>
        simpa [strongIncl, copyTorus] using const_mem_laurentSpan 1

variable {W : Type} [AddCommGroup W] [Module ℂ W] [Nontrivial W]

/-- A rational representation that is not zero has a vector that the torus of a given copy
multiplies by a monomial. -/
theorem exists_weightVector {ρ : Representation ℂ (EquivGroup G n (ℓ + 1)) W}
    (hρ : IsRationalRep R₀ ρ) (k : Fin (ℓ + 1)) :
    ∃ (v : W) (ν : Fin n → ℤ), v ≠ 0 ∧
      ∀ c, ρ (strongIncl G n (ℓ + 1) (copyTorus G k c)) v = (∏ i, (c i : ℂ) ^ ν i) • v := by
  obtain ⟨χ, hχ⟩ : ∃ χ, weightVectors (ρ.comp (torusIncl G n (ℓ + 1))) χ ≠ ⊥ := by
    by_contra! h
    exact bot_ne_top (α := Submodule ℂ W) ((iSup_eq_bot.2 h).symm.trans hρ.iSup_weightVectors)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  let θ : (Fin n → ℂˣ) →* ℂ := χ.comp ((MonoidHom.inl _ _).comp
    (MonoidHom.mulSingle (fun _ => Fin n → ℂˣ) k))
  have hθ : ∀ c, ρ (strongIncl G n (ℓ + 1) (copyTorus G k c)) v = θ c • v := fun c => hv _
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Module.Dual ℂ W, ξ v ≠ 0 := by
    by_contra! h
    exact hv0 ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  obtain ⟨ν, hν⟩ := exists_exponents (θ := θ) (by
    convert Submodule.smul_mem _ (ξ v)⁻¹ (comp_copyTorus_mem k
      (regularMaps_complex.1 (linearMap_comp_mem_regularMaps ξ (hρ v)))) using 1
    funext c
    simp [hθ, mul_comm (θ c), hξ])
  exact ⟨v, ν, hv0, fun c => by rw [hθ, hν]⟩

/-- A product of powers of the sums of the columns of `g` and of a power of its inverse
determinant. -/
def columnFunction (a : Fin n → ℕ) (M : ℕ) (z : ConfigPoint n 1) : ℂ :=
  (∏ j, (∑ i, (z.g 0).val i j) ^ a j) * ((z.g 0).val.det)⁻¹ ^ M

theorem columnFunction_mem (a : Fin n → ℕ) (M : ℕ) : columnFunction a M ∈ configRing n 1 := by
  refine mul_mem (a := fun z : ConfigPoint n 1 => ∏ j, (∑ i, (z.g 0).val i j) ^ a j)
    (b := fun z : ConfigPoint n 1 => ((z.g 0).val.det)⁻¹ ^ M) ?_
    (pow_mem (detInv_mem_configRing 0) M)
  convert prod_mem fun j (_ : j ∈ Finset.univ) =>
    pow_mem (sum_mem fun i (_ : i ∈ Finset.univ) => g_mem_configRing (ℓ := 1) 0 i j) (a j) using 1
  funext z
  simp

/-- The torus acts on the function by a monomial. -/
theorem columnFunction_mul {a : Fin n → ℕ} {M : ℕ} {ν : Fin n → ℤ} (ha : ∀ i, (a i : ℤ) = M - ν i)
    (c : Fin n → ℂˣ) {z z' : ConfigPoint n 1}
    (h : z'.g 0 = z.g 0 * (borelDiag c : GL (Fin n) ℂ)) :
    (∏ i, (c i : ℂ) ^ ν i) * columnFunction a M z' = columnFunction a M z := by
  have h₁ : ∀ j, ∑ i, (z'.g 0).val i j = (∑ i, (z.g 0).val i j) * c j := fun j => by
    simp [h, Finset.sum_mul]
  have h₂ : ((z'.g 0).val.det)⁻¹ = ((z.g 0).val.det)⁻¹ * ∏ j, (c j : ℂ)⁻¹ := by
    simp [h, mul_comm]
  have h₃ : (∏ i, (c i : ℂ) ^ ν i) * (∏ j, (c j : ℂ) ^ a j) * (∏ j, (c j : ℂ)⁻¹) ^ M = 1 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← zpow_natCast, ha, ← zpow_add₀ (c j).ne_zero, add_sub_cancel, zpow_natCast, ← mul_pow,
      mul_inv_cancel₀ (c j).ne_zero, one_pow]
  simp only [columnFunction, h₁, h₂, mul_pow, Finset.prod_mul_distrib]
  linear_combination (∏ j, (∑ i, (z.g 0).val i j) ^ a j) * ((z.g 0).val.det)⁻¹ ^ M * h₃

/-- The values of the function on a line are powers. -/
theorem columnFunction_transvection (a : Fin n → ℕ) (M : ℕ) {p q : Fin n} (h : p < q) (t : ℂ)
    {z : ConfigPoint n 1} (hz : z.g 0 = (borelTransvection p q h (t - 1) : GL (Fin n) ℂ)) :
    columnFunction a M z = t ^ a q := by
  have h₁ : ∀ j, ∑ i, (z.g 0).val i j = if j = q then t else 1 := fun j => by
    rw [hz, coe_borelTransvection]
    simp only [transvection, Matrix.add_apply, Finset.sum_add_distrib, one_apply, single_apply]
    obtain rfl | hj := eq_or_ne j q
    · simp
    · simp [hj, hj.symm]
  have h₂ : (z.g 0).val.det = 1 := by
    rw [hz, coe_borelTransvection, det_transvection_of_ne _ _ h.ne]
  simp only [columnFunction, h₁, h₂, inv_one, one_pow, mul_one, ite_pow]
  exact Finset.prod_ite_eq' _ _ _ |>.trans (by simp)

/-- The action of the torus of the copy `k` on the group element of this copy. -/
theorem inv_copyTorus_smul_g (k : Fin (ℓ + 1)) (c : Fin n → ℂˣ)
    (y : (forgetCopy n ℓ k).fibre.Point) :
    ((strongIncl (GL (Fin n) ℂ) n (ℓ + 1) (copyTorus (GL (Fin n) ℂ) k c))⁻¹ • y).1.g 0 =
      y.1.g 0 * (borelDiag c : GL (Fin n) ℂ) := by
  have h : ∀ s : EquivGroup (GL (Fin n) ℂ) n (ℓ + 1),
      (s • y).1.g 0 = s.1 * y.1.g 0 * (s.2.1 k : GL (Fin n) ℂ)⁻¹ := fun _ => rfl
  rw [h]
  simp [strongIncl, copyTorus]

/-- The space of the forms on a copy of `G × 𝔫` that are invariant under its torus has infinite
dimension. -/
theorem not_finite_fibreModule (hn : 2 ≤ n) (k : Fin (ℓ + 1))
    {ρ : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n (ℓ + 1)) W}
    (hρ : IsRationalRep (regularFunctions (Fin n) ℂ) ρ) :
    ¬ Module.Finite ℂ ((forgetCopy n ℓ k).fibreModule ρ) := fun hfin => by
  obtain ⟨v, ν, hv, hν⟩ := exists_weightVector hρ k
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Module.Dual ℂ W, ξ v ≠ 0 := by
    by_contra! h
    exact hv ((Module.forall_dual_apply_eq_zero_iff ℂ v).1 h)
  obtain ⟨M, a, ha⟩ : ∃ (M : ℕ) (a : Fin n → ℕ), ∀ i, (a i : ℤ) = M - ν i := by
    refine ⟨∑ i, (ν i).natAbs, fun i => ((∑ i, (ν i).natAbs : ℕ) - ν i).toNat, fun i =>
      Int.toNat_of_nonneg ?_⟩
    have : (ν i).natAbs ≤ ∑ i, (ν i).natAbs :=
      Finset.single_le_sum (f := fun i => (ν i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have ha' : ∀ (m : ℕ) i, ((a i + m : ℕ) : ℤ) = (M + m : ℕ) - ν i := fun m i => by
    have := ha i
    push_cast
    omega
  -- an invariant form for each exponent
  let w (m : ℕ) : (forgetCopy n ℓ k).fibreModule ρ :=
    ⟨fun V y => if V = ∅ then columnFunction (fun i => a i + m) (M + m) y.1 • v else 0, by
      refine ⟨fun V => ?_, fun c => funext fun V => funext fun y => ?_⟩
      · by_cases hV : V = ∅
        · simp only [hV, if_true]
          exact smul_vec_mem_regularMaps (R := (configRing n 1).map (restrictFlag n))
            ⟨_, columnFunction_mem _ _, rfl⟩ v
        · simp only [hV, if_false]
          exact Submodule.zero_mem _
      · by_cases hV : V = ∅
        · subst hV
          have h := columnFunction_mul (ha' m) c (inv_copyTorus_smul_g k c y)
          show (monomialWeight (GL (Fin n) ℂ) ((∅ : Finset (Root n 1)).map _) _ : ℂ) •
            ρ (strongIncl _ n (ℓ + 1) (copyTorus _ k c)) (columnFunction _ _ _ • v) =
              columnFunction _ _ y.1 • v
          rw [Finset.map_empty, monomialWeight_empty, MonoidHom.one_apply, Units.val_one, one_smul,
            map_smul, hν, smul_smul, ← h, mul_comm]
          rfl
        · simp [BorelSpace.Projection.torusAction, hV]⟩
  -- their values on a line are powers
  obtain ⟨p, q, hpq⟩ : ∃ p q : Fin n, p < q := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
  let y (t : ℂˣ) : (forgetCopy n ℓ k).fibre.Point :=
    (⟨⟨0, fun _ => borelTransvection p q hpq (t - 1), 0, fun _ _ _ _ => rfl⟩, rfl⟩ : flagFibre n)
  let L : (forgetCopy n ℓ k).fibreModule ρ →ₗ[ℂ] ℂˣ → ℂ := LinearMap.pi fun t =>
    (ξ v)⁻¹ • ξ ∘ₗ LinearMap.proj (y t) ∘ₗ LinearMap.proj ∅ ∘ₗ Submodule.subtype _
  let χ (m : ℕ) : ℂˣ →* ℂ := (Units.coeHom ℂ).comp (powMonoidHom (a q + m))
  have hL : L ∘ w = fun m => ⇑(χ m) := funext fun m => funext fun t => by
    have h := columnFunction_transvection (fun i => a i + m) (M + m) hpq t (z := (y t).1) rfl
    simp [L, w, χ, h, mul_left_comm (ξ v)⁻¹, hξ]
  have hχ : Function.Injective χ := fun m m' h => by
    have h₂ : (2 : ℂ) ^ (a q + m) = 2 ^ (a q + m') :=
      DFunLike.congr_fun h (Units.mk0 2 two_ne_zero)
    have h₃ := Nat.pow_right_injective le_rfl (Nat.cast_injective (R := ℂ) (by simpa using h₂))
    omega
  refine Module.Finite.not_linearIndependent_of_infinite (R := ℂ) w (.of_comp L ?_)
  rw [hL]
  exact (linearIndependent_monoidHom ℂˣ ℂ).comp χ hχ

/-- **The representation of a push-forward has infinite dimension** for `n ≥ 2`, unless the
factorization that is pushed forward is zero. -/
theorem not_finite_pushObj (hn : 2 ≤ n) (k : Fin (ℓ + 1)) {F : (configurationSpace n ℓ).Point → ℂ}
    (K : MixedFactorization (configurationSpace n (ℓ + 1))
      fun z => F ((forgetCopy n ℓ k).toMorphism.toFun z)) [Nontrivial K.carrier] :
    ¬ Module.Finite ℂ ((forgetCopy n ℓ k).pushObj K).carrier :=
  not_finite_fibreModule hn k K.rational

/-- **The representation of a convolution has infinite dimension** for `n ≥ 2`, unless one of the
factors is zero. -/
theorem not_finite_convolutionObj (hn : 2 ≤ n)
    (X Y : MixedFactorization (configurationSpace n 2) (potential n))
    [Nontrivial X.carrier] [Nontrivial Y.carrier] :
    ¬ Module.Finite ℂ (convolutionObj X Y).carrier := by
  have : Nontrivial (convolutionKernel X Y).carrier :=
    Module.FaithfullyFlat.lTensor_nontrivial ℂ X.carrier Y.carrier
  exact not_finite_pushObj hn 1 (convolutionKernel X Y)

end FurtherNotions.OblomkovRozansky
