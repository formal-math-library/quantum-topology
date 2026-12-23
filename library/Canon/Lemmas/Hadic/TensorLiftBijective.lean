import Canon.Lemmas.Hadic.FormalSeries

/-!
# The completed tensor product of two algebras of formal series

For two algebras `S`, `S₂` over `k`, the completed tensor product `S[[h]] ⊗̂ S₂[[h]]` over
`k⟦X⟧` is the algebra `(S ⊗ S₂)[[h]]`.  In the form used here: if two algebra maps `f : S → T`
and `g : S₂ → T` with commuting values identify `T` with `S ⊗ S₂`, then the induced map
`Hadic.FormalSeries.tensorLift f g` from `S[[h]] ⊗̂ S₂[[h]]` to `T[[h]]` is bijective.

The proof uses a criterion for the extension `Hadic.completionLift k Ψ` of an algebra map
`Ψ : S → B` into a separated and complete algebra without `X`-torsion to be bijective: it is
enough that `Ψ` is surjective modulo `X` and that an element whose image is divisible by `X` is
divisible by `X`.
-/

open PowerSeries TensorProduct

namespace Hadic

section Lift

variable (k : Type*) [CommRing k] {S : Type*} [Ring S] [Algebra k⟦X⟧ S] {B : Type*} [Ring B]
  [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- The extension to the completion of an algebra map `Ψ : S → B` into a separated and complete
algebra on which multiplication by `X` is injective is bijective, if every element of `B` is
the image of an element of `S` up to a multiple of `X`, and every element of `S` whose image is
a multiple of `X` is a multiple of `X`. -/
theorem completionLift_bijective (Ψ : S →ₐ[k⟦X⟧] B)
    (hX : ∀ b b' : B, (X : k⟦X⟧) • b = (X : k⟦X⟧) • b' → b = b')
    (hsurj : ∀ b : B, ∃ (s : S) (b' : B), b = Ψ s + (X : k⟦X⟧) • b')
    (hinj : ∀ s : S, (∃ b : B, Ψ s = (X : k⟦X⟧) • b) → ∃ s' : S, s = (X : k⟦X⟧) • s') :
    Function.Bijective (completionLift k Ψ) := by
  -- divisibility by every power of `X` is detected by `Ψ`
  have hpow : ∀ (n : ℕ) (s : S), (∃ b : B, Ψ s = (X : k⟦X⟧) ^ n • b) →
      ∃ s' : S, s = (X : k⟦X⟧) ^ n • s' := by
    intro n
    induction n with
    | zero => exact fun s _ => ⟨s, by rw [pow_zero, one_smul]⟩
    | succ n ih =>
      rintro s ⟨b, hb⟩
      obtain ⟨s₁, rfl⟩ := hinj s ⟨(X : k⟦X⟧) ^ n • b, by rw [hb, pow_succ', mul_smul]⟩
      obtain ⟨s₂, rfl⟩ := ih s₁ ⟨b, hX _ _ (by rw [← map_smul, hb, pow_succ', mul_smul])⟩
      exact ⟨s₂, by rw [pow_succ', mul_smul]⟩
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine (isHausdorff_span_iff (X : k⟦X⟧)).1 (isHausdorff_completion k S) x fun n => ?_
    obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k S x n
    rw [map_add, completionLift_toCompletion, map_smul] at hx
    obtain ⟨s', rfl⟩ := hpow n s ⟨-completionLift k Ψ y, by
      rw [smul_neg]
      exact eq_neg_of_add_eq_zero_left hx⟩
    exact ⟨toCompletion k S s' + y, by rw [smul_add, map_smul]⟩
  · intro b
    choose σ τ hστ using hsurj
    let c : ℕ → B := fun i => Nat.rec b (fun _ c => τ c) i
    have hc : ∀ n : ℕ, b = ∑ i ∈ Finset.range n, (X : k⟦X⟧) ^ i • Ψ (σ (c i)) +
        (X : k⟦X⟧) ^ n • c n := by
      intro n
      induction n with
      | zero =>
        rw [Finset.range_zero, Finset.sum_empty, zero_add, pow_zero, one_smul]
        rfl
      | succ n ih =>
        have h1 : c (n + 1) = τ (c n) := rfl
        rw [Finset.sum_range_succ, add_assoc, h1, pow_succ, mul_smul, ← smul_add, ← hστ (c n)]
        exact ih
    refine ⟨seriesSum k S fun i => toCompletion k S (σ (c i)), ?_⟩
    rw [← sub_eq_zero]
    refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
    refine ⟨completionLift k Ψ (seriesSum k S fun j => toCompletion k S (σ (c (n + j)))) - c n,
      ?_⟩
    rw [seriesSum_eq_add k S _ n, map_add, map_sum, map_smul, smul_sub]
    conv_lhs => rw [hc n]
    simp only [map_smul, completionLift_toCompletion]
    abel

end Lift

namespace FormalSeries

variable {k : Type*} [CommRing k] {S S₂ T : Type*} [Ring S] [Algebra k S] [Ring S₂]
  [Algebra k S₂] [Ring T] [Algebra k T]

/-- The constant series, as a ring homomorphism `S → S[[h]]`. -/
noncomputable def const : S →+* FormalSeries S :=
  (toPowerSeries (S := S)).symm.toRingHom.comp (PowerSeries.C (R := S))

theorem toPowerSeries_const (s : S) : toPowerSeries (const s) = PowerSeries.C s :=
  rfl

/-- The constant series of `r • s` is the constant series of `s` multiplied by the constant
`r` of `k⟦X⟧`. -/
theorem const_smul (r : k) (s : S) :
    const (r • s) = (PowerSeries.C r : k⟦X⟧) • (const s : FormalSeries S) := by
  apply toPowerSeries.injective
  rw [toPowerSeries_smul, toPowerSeries_const, toPowerSeries_const, PowerSeries.map_C,
    ← map_mul, Algebra.smul_def]

/-- Every series is its constant coefficient plus a multiple of `X`. -/
theorem exists_eq_const_add_smul (a : FormalSeries S) :
    ∃ a' : FormalSeries S,
      a = const (PowerSeries.coeff 0 (toPowerSeries a)) + (X : k⟦X⟧) • a' := by
  refine ⟨toPowerSeries.symm (PowerSeries.mk fun p =>
    PowerSeries.coeff (p + 1) (toPowerSeries a)), toPowerSeries.injective ?_⟩
  rw [map_add, toPowerSeries_const, toPowerSeries_smul, PowerSeries.map_X,
    RingEquiv.apply_symm_apply, add_comm, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact PowerSeries.eq_X_mul_shift_add_const (toPowerSeries a)

/-- The additive map from `S ⊗ S₂` to `S[[h]] ⊗ S₂[[h]]`, the tensor product over `k⟦X⟧`, that
sends `s ⊗ s'` to the tensor product of the constant series `s` and `s'`. -/
noncomputable def constTensor : S ⊗[k] S₂ →+ FormalSeries S ⊗[k⟦X⟧] FormalSeries S₂ :=
  TensorProduct.liftAddHom
    (((LinearMap.toAddMonoidHom'.comp
        (TensorProduct.mk k⟦X⟧ (FormalSeries S) (FormalSeries S₂)).toAddMonoidHom).comp
      (const (S := S)).toAddMonoidHom).compl₂ (const (S := S₂)).toAddMonoidHom)
    fun r s s' => by
      change (const (r • s) : FormalSeries S) ⊗ₜ[k⟦X⟧] (const s' : FormalSeries S₂) =
        (const s : FormalSeries S) ⊗ₜ[k⟦X⟧] (const (r • s') : FormalSeries S₂)
      rw [const_smul, const_smul, TensorProduct.smul_tmul]

theorem constTensor_tmul (s : S) (s' : S₂) :
    constTensor (s ⊗ₜ[k] s') =
      (const s : FormalSeries S) ⊗ₜ[k⟦X⟧] (const s' : FormalSeries S₂) :=
  rfl

/-- If `f : S → T` and `g : S₂ → T` identify `T` with the tensor product `S ⊗ S₂`, then the
induced map identifies the completed tensor product `S[[h]] ⊗̂ S₂[[h]]` with `T[[h]]`. -/
theorem tensorLift_bijective (f : S →ₐ[k] T) (g : S₂ →ₐ[k] T)
    (hfg : ∀ a b, Commute (f a) (g b))
    (h : Function.Bijective (Algebra.TensorProduct.lift f g hfg)) :
    Function.Bijective (tensorLift f g hfg) := by
  have hc : ∀ (a : FormalSeries S) (b : FormalSeries S₂), Commute (map f a) (map g b) := by
    intro a b
    change toPowerSeries (map f a) * toPowerSeries (map g b) =
      toPowerSeries (map g b) * toPowerSeries (map f a)
    rw [toPowerSeries_map, toPowerSeries_map]
    ext n
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [PowerSeries.coeff_map, Prod.fst_swap, Prod.snd_swap]
    exact (hfg _ _).eq
  change Function.Bijective (completionLift k (Algebra.TensorProduct.lift (map f) (map g) hc))
  -- the images of the constant tensors
  have F1 : ∀ w : S ⊗[k] S₂,
      Algebra.TensorProduct.lift (map f) (map g) hc (constTensor w) =
        const (Algebra.TensorProduct.lift f g hfg w) := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | tmul s s' =>
      rw [constTensor_tmul, Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
      apply toPowerSeries.injective
      rw [map_mul, toPowerSeries_map, toPowerSeries_map, toPowerSeries_const,
        toPowerSeries_const, toPowerSeries_const, PowerSeries.map_C, PowerSeries.map_C,
        ← map_mul]
      rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  -- every tensor is a constant tensor up to a multiple of `X`
  have F2 : ∀ m : FormalSeries S ⊗[k⟦X⟧] FormalSeries S₂,
      ∃ (w : S ⊗[k] S₂) (m' : FormalSeries S ⊗[k⟦X⟧] FormalSeries S₂),
        m = constTensor w + (X : k⟦X⟧) • m' ∧
        Algebra.TensorProduct.lift f g hfg w = PowerSeries.coeff 0
          (toPowerSeries (Algebra.TensorProduct.lift (map f) (map g) hc m)) := by
    intro m
    induction m using TensorProduct.induction_on with
    | zero => exact ⟨0, 0, by rw [map_zero, smul_zero, add_zero], by
        rw [map_zero, map_zero, map_zero, map_zero]⟩
    | tmul a b =>
      obtain ⟨a', ha⟩ := exists_eq_const_add_smul (k := k) a
      obtain ⟨b', hb⟩ := exists_eq_const_add_smul (k := k) b
      refine ⟨PowerSeries.coeff 0 (toPowerSeries a) ⊗ₜ[k] PowerSeries.coeff 0 (toPowerSeries b),
        const (PowerSeries.coeff 0 (toPowerSeries a)) ⊗ₜ[k⟦X⟧] b' + a' ⊗ₜ[k⟦X⟧] b, ?_, ?_⟩
      · rw [constTensor_tmul, smul_add, ← TensorProduct.tmul_smul, TensorProduct.smul_tmul',
          ← add_assoc, ← TensorProduct.tmul_add, ← hb, ← TensorProduct.add_tmul, ← ha]
      · rw [Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul,
          map_mul toPowerSeries, toPowerSeries_map, toPowerSeries_map, PowerSeries.coeff_mul,
          Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_map,
          PowerSeries.coeff_map]
        rfl
    | add x y hx hy =>
      obtain ⟨w, m', hm, hw⟩ := hx
      obtain ⟨w₂, m₂, hm₂, hw₂⟩ := hy
      refine ⟨w + w₂, m' + m₂, ?_, ?_⟩
      · rw [map_add, smul_add, add_add_add_comm, ← hm, ← hm₂]
      · rw [map_add, hw, hw₂, map_add, map_add, map_add]
  refine completionLift_bijective k _ (fun b b' hbb' => ?_) (fun b => ?_) ?_
  · apply toPowerSeries.injective
    have h1 := congrArg toPowerSeries hbb'
    rw [toPowerSeries_smul, toPowerSeries_smul, PowerSeries.map_X] at h1
    exact PowerSeries.X_mul_cancel h1
  · obtain ⟨w, hw⟩ := h.2 (PowerSeries.coeff 0 (toPowerSeries b))
    obtain ⟨b', hb'⟩ := exists_eq_const_add_smul (k := k) b
    exact ⟨constTensor w, b', by rw [F1, hw]; exact hb'⟩
  · rintro m ⟨b, hb⟩
    obtain ⟨w, m', rfl, hw⟩ := F2 m
    have h0 : Algebra.TensorProduct.lift f g hfg w = 0 := by
      rw [hw, hb, toPowerSeries_smul, PowerSeries.map_X, PowerSeries.coeff_zero_X_mul]
    have hw0 : w = 0 := h.1 (h0.trans (map_zero _).symm)
    exact ⟨m', by rw [hw0, map_zero, zero_add]⟩

end FormalSeries

end Hadic
