/-
Completeness and the universal property of the h-adic completion of an algebra.
-/
import Mathlib.LinearAlgebra.Quotient.Basic
import Canon.Hadic.Completion
import Canon.Lemmas.Hadic.Basic

/-!
# The `h`-adic completion of an algebra and completed tensor products

For a `k⟦X⟧`-algebra `S`, the completion `Hadic.completion k S` is separated and complete for
the ideal `(X)`, every element of it is congruent to an element of `S` modulo any power of
`X`, and algebra maps from `S` to a complete algebra extend uniquely to the completion. Its
underlying module is Mathlib's `AdicCompletion (Ideal.span {X}) S`, compatibly with the
canonical maps from `S` and with the projections to the quotients of `S`.

For completed tensor products `A ⊗̂ B`: rules for computing with the elements `a ⊗̂ b`, the
values of the maps `f ⊗̂ g`, of the two inclusions and of the flip on them, and the fact that
two algebra maps out of `A ⊗̂ B` into a separated algebra are equal when they agree on the
elements `a ⊗̂ 1` and `1 ⊗̂ b`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k⟦X⟧ S]

/-- Two elements of the completion with the same components are equal. -/
theorem completion_ext {x y : completion k S} (h : ∀ n : ℕ, x.1 n = y.1 n) : x = y :=
  Subtype.ext (funext h)

/-- The `n`-th component of the image of `s` in the completion is the class of `s`. -/
theorem toCompletion_apply (s : S) (n : ℕ) :
    (toCompletion k S s).1 n = Ideal.Quotient.mk (powIdeal k S n) s :=
  rfl

/-- The components of an element of the completion are compatible. -/
theorem completion_factor (x : completion k S) {m n : ℕ} (h : m ≤ n) :
    Ideal.Quotient.factor (powIdeal_le k S h) (x.1 n) = x.1 m :=
  x.2 m n h

/-- Multiplication by `Xⁱ` kills the quotient `S ⧸ Xᵐ S` when `m ≤ i`. -/
theorem pow_smul_quotient {m i : ℕ} (h : m ≤ i) (z : S ⧸ powIdeal k S m) :
    (X ^ i : k⟦X⟧) • z = 0 := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← Ideal.Quotient.mkₐ_eq_mk k⟦X⟧, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact powIdeal_le k S h ((mem_powIdeal k S).2 ⟨s, rfl⟩)

/-- The transition maps between the quotients `S ⧸ Xⁿ S` are `k⟦X⟧`-linear. -/
theorem factor_smul {m n : ℕ} (h : m ≤ n) (r : k⟦X⟧) (z : S ⧸ powIdeal k S n) :
    Ideal.Quotient.factor (powIdeal_le k S h) (r • z) =
      r • Ideal.Quotient.factor (powIdeal_le k S h) z :=
  map_smul (Ideal.Quotient.factorₐ k⟦X⟧ (powIdeal_le k S h)) r z

/-- The sum of the series `∑ Xⁱ • b i` in the completion: its `m`-th component is the finite
sum of the terms with `i < m`. -/
noncomputable def seriesSum (b : ℕ → completion k S) : completion k S :=
  ⟨fun m => ∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • (b i).1 m, fun m n h => by
    have e : ∀ i ∈ Finset.range n, Ideal.Quotient.factor (powIdeal_le k S h)
        ((X ^ i : k⟦X⟧) • (b i).1 n) = (X ^ i : k⟦X⟧) • (b i).1 m := fun i _ => by
      rw [factor_smul k S h, completion_factor k S _ h]
    rw [map_sum, Finset.sum_congr rfl e]
    exact (Finset.sum_subset (Finset.range_mono h) fun i _ hi =>
      pow_smul_quotient k S (not_lt.1 fun hlt => hi (Finset.mem_range.2 hlt)) _).symm⟩

/-- The components of a finite sum in the completion. -/
theorem completion_sum_apply {ι : Type*} (s : Finset ι) (f : ι → completion k S) (m : ℕ) :
    (∑ i ∈ s, f i).1 m = ∑ i ∈ s, (f i).1 m := by
  rw [show (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 from map_sum (completion k S).val f s,
    Finset.sum_apply]

/-- The sum of a series in the completion is the sum of its first `n` terms plus `Xⁿ` times
the sum of the shifted series. -/
theorem seriesSum_eq_add (b : ℕ → completion k S) (n : ℕ) :
    seriesSum k S b = ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • b i +
      (X ^ n : k⟦X⟧) • seriesSum k S fun j => b (n + j) := by
  refine completion_ext k S fun m => ?_
  have e1 : (seriesSum k S b).1 m = ∑ i ∈ Finset.range (n + m), (X ^ i : k⟦X⟧) • (b i).1 m :=
    Finset.sum_subset (Finset.range_mono (Nat.le_add_left m n)) fun i _ hi =>
      pow_smul_quotient k S (not_lt.1 fun hlt => hi (Finset.mem_range.2 hlt)) _
  have e2 : (∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • b i +
      (X ^ n : k⟦X⟧) • seriesSum k S fun j => b (n + j)).1 m =
      ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • (b i).1 m +
        (X ^ n : k⟦X⟧) • ∑ j ∈ Finset.range m, (X ^ j : k⟦X⟧) • (b (n + j)).1 m := by
    change (∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • b i).1 m + _ = _
    rw [completion_sum_apply]
    rfl
  rw [e1, e2, Finset.sum_range_add, Finset.smul_sum]
  simp only [smul_smul, pow_add]

/-- The completion is separated for the ideal `(X)`. -/
theorem isHausdorff_completion : IsHausdorff (Ideal.span {(X : k⟦X⟧)}) (completion k S) := by
  rw [isHausdorff_span_iff]
  intro x hx
  refine completion_ext k S fun n => ?_
  obtain ⟨y, rfl⟩ := hx n
  exact pow_smul_quotient k S le_rfl (y.1 n)

/-- The completion is precomplete for the ideal `(X)`. -/
theorem isPrecomplete_completion :
    IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) (completion k S) := by
  rw [isPrecomplete_span_iff]
  intro b
  refine ⟨seriesSum k S b, fun n => ⟨seriesSum k S fun j => b (n + j), ?_⟩⟩
  rw [seriesSum_eq_add k S b n, add_sub_cancel_left]

/-- The `h`-adic completion of a `k⟦X⟧`-algebra is separated and complete for the ideal
`(X)`. -/
instance isAdicComplete_completion :
    IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) (completion k S) :=
  { isHausdorff_completion k S, isPrecomplete_completion k S with }

/-- Lifts of the components of an element of the completion can be chosen as the partial sums
of a series `s + ∑ Xⁱ • u i` in `S`. -/
theorem exists_apply_eq_mk_add_sum (x : completion k S) :
    ∃ (s : S) (u : ℕ → S), ∀ m : ℕ, x.1 m =
      Ideal.Quotient.mk (powIdeal k S m) (s + ∑ i ∈ Finset.range m, (X ^ i : k⟦X⟧) • u i) := by
  have hl : ∀ m : ℕ, ∃ s : S, Ideal.Quotient.mk (powIdeal k S m) s = x.1 m := fun m =>
    Ideal.Quotient.mk_surjective _
  choose s hs using hl
  have hd : ∀ m : ℕ, ∃ u : S, s (m + 1) - s m = (X ^ m : k⟦X⟧) • u := fun m => by
    have h0 : Ideal.Quotient.mk (powIdeal k S m) (s (m + 1) - s m) = 0 := by
      rw [map_sub, hs m, ← completion_factor k S x (Nat.le_succ m), ← hs (m + 1),
        Ideal.Quotient.factor_mk, sub_self]
    obtain ⟨u, hu⟩ := (mem_powIdeal k S).1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
    exact ⟨u, hu.symm⟩
  choose u hu using hd
  refine ⟨s 0, u, fun m => ?_⟩
  rw [Finset.sum_congr rfl fun i _ => (hu i).symm, Finset.sum_range_sub, add_sub_cancel, hs]

/-- The image of `S` is dense in the completion: every element is the image of an element of
`S` up to a multiple of `Xⁿ`. -/
theorem exists_eq_toCompletion_add_smul (x : completion k S) (n : ℕ) :
    ∃ (s : S) (y : completion k S), x = toCompletion k S s + (X ^ n : k⟦X⟧) • y := by
  obtain ⟨s, u, hx⟩ := exists_apply_eq_mk_add_sum k S x
  have key : x = toCompletion k S s + seriesSum k S fun i => toCompletion k S (u i) := by
    refine completion_ext k S fun m => ?_
    rw [hx m, map_add, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ =>
      map_smul (Ideal.Quotient.mkₐ k⟦X⟧ (powIdeal k S m)) _ _)
  refine ⟨s + ∑ i ∈ Finset.range n, (X ^ i : k⟦X⟧) • u i,
    seriesSum k S fun j => toCompletion k S (u (n + j)), ?_⟩
  rw [key, seriesSum_eq_add k S _ n, map_add, map_sum, add_assoc]
  simp only [map_smul]

/-- An element of the completion whose `n`-th component vanishes is a multiple of `Xⁿ`. -/
theorem exists_eq_smul_of_apply_eq_zero {x : completion k S} {n : ℕ} (h : x.1 n = 0) :
    ∃ y : completion k S, x = (X ^ n : k⟦X⟧) • y := by
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k S x n
  have h0 : Ideal.Quotient.mk (powIdeal k S n) s = 0 := by
    have e : (toCompletion k S s + (X ^ n : k⟦X⟧) • y).1 n =
        Ideal.Quotient.mk (powIdeal k S n) s + (X ^ n : k⟦X⟧) • y.1 n := rfl
    rwa [e, pow_smul_quotient k S le_rfl, add_zero] at h
  obtain ⟨w, rfl⟩ := (mem_powIdeal k S).1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  exact ⟨toCompletion k S w + y, by rw [smul_add, map_smul]⟩

/-- The canonical map to the completion is injective when `S` is separated. -/
theorem toCompletion_injective [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) S] :
    Function.Injective (toCompletion k S) := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance s fun n => ?_
  have h0 : Ideal.Quotient.mk (powIdeal k S n) s = 0 := by
    rw [← toCompletion_apply, hs]
    rfl
  obtain ⟨y, hy⟩ := (mem_powIdeal k S).1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  exact ⟨y, hy.symm⟩

/-- The canonical map to the completion is surjective when `S` is precomplete. -/
theorem toCompletion_surjective [IsPrecomplete (Ideal.span {(X : k⟦X⟧)}) S] :
    Function.Surjective (toCompletion k S) := by
  intro x
  obtain ⟨s, u, hx⟩ := exists_apply_eq_mk_add_sum k S x
  obtain ⟨L, hL⟩ := exists_seriesLimit (X : k⟦X⟧) u
  refine ⟨s + L, completion_ext k S fun m => ?_⟩
  obtain ⟨y, hy⟩ := hL m
  rw [toCompletion_apply, hx m, ← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact (mem_powIdeal k S).2 ⟨y, by rw [← hy]; abel⟩

/-- The canonical map from a separated and complete algebra to its completion is bijective. -/
theorem toCompletion_bijective [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) S] :
    Function.Bijective (toCompletion k S) :=
  ⟨toCompletion_injective k S, toCompletion_surjective k S⟩

/-- `h⁰ S` is the whole algebra. -/
theorem powIdeal_zero : powIdeal k S 0 = ⊤ := by
  rw [powIdeal, pow_zero, map_one, Ideal.span_singleton_one]

/-- The kernel of the canonical map to the completion is the intersection of the ideals
`hⁿ S`. -/
theorem toCompletion_eq_zero_iff (s : S) :
    toCompletion k S s = 0 ↔ ∀ n : ℕ, s ∈ powIdeal k S n := by
  constructor
  · intro h n
    have e : (toCompletion k S s).1 n = Ideal.Quotient.mk (powIdeal k S n) s := rfl
    rw [h] at e
    exact Ideal.Quotient.eq_zero_iff_mem.1 e.symm
  · intro h
    exact completion_ext k S fun n => Ideal.Quotient.eq_zero_iff_mem.2 (h n)

/-- Cauchy sequences of `S` converge in the completion: a sequence whose terms `s m` and `s n`
differ by a multiple of `hᵐ` for `m ≤ n` defines an element with components the classes of the
`s n`. -/
theorem exists_completion_apply_eq_mk (s : ℕ → S)
    (hs : ∀ m n : ℕ, m ≤ n → ∃ y : S, s n - s m = (X ^ m : k⟦X⟧) • y) :
    ∃ x : completion k S, ∀ n : ℕ, x.1 n = Ideal.Quotient.mk (powIdeal k S n) (s n) := by
  refine ⟨⟨fun n => Ideal.Quotient.mk (powIdeal k S n) (s n), fun m n h => ?_⟩, fun n => rfl⟩
  obtain ⟨y, hy⟩ := hs m n h
  change Ideal.Quotient.mk (powIdeal k S m) (s n) = Ideal.Quotient.mk (powIdeal k S m) (s m)
  rw [Ideal.Quotient.eq, hy]
  exact (mem_powIdeal k S).2 ⟨y, rfl⟩

/-- A linear map into a separated module takes the same value at two elements of `S` with the
same image in the completion: the kernel of `S → completion k S` is the intersection of the
`hⁿ S`. -/
theorem apply_eq_of_toCompletion_eq {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] (φ : S →ₗ[k⟦X⟧] N) {s s' : S}
    (h : toCompletion k S s = toCompletion k S s') : φ s = φ s' := by
  rw [← sub_eq_zero, ← map_sub]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  have h0 : Ideal.Quotient.mk (powIdeal k S n) (s - s') = 0 := by
    have e : (toCompletion k S (s - s')).1 n = Ideal.Quotient.mk (powIdeal k S n) (s - s') := rfl
    rw [← e, map_sub, h, sub_self]
    rfl
  obtain ⟨w, hw⟩ := (mem_powIdeal k S).1 (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  exact ⟨φ w, by rw [← map_smul, hw]⟩

variable {S} {T : Type*} [Ring T] [Algebra k⟦X⟧ T]

/-- The map of completions induced by `f` acts on each component through `f`. -/
theorem completionMap_apply_mk (f : S →ₐ[k⟦X⟧] T) (x : completion k S) (n : ℕ) (s : S)
    (h : x.1 n = Ideal.Quotient.mk (powIdeal k S n) s) :
    (completionMap k f x).1 n = Ideal.Quotient.mk (powIdeal k T n) (f s) := by
  change Ideal.Quotient.liftₐ (powIdeal k S n) ((Ideal.Quotient.mkₐ k⟦X⟧ (powIdeal k T n)).comp f)
    (map_powIdeal_le k f n) (x.1 n) = _
  rw [h]
  rfl

/-- The map of completions induced by `f` extends `f`. -/
theorem completionMap_toCompletion (f : S →ₐ[k⟦X⟧] T) (s : S) :
    completionMap k f (toCompletion k S s) = toCompletion k T (f s) :=
  rfl

/-- Two linear maps from the completion to a separated module are equal when they agree on
the image of `S`. -/
theorem completion_linearMap_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] {g₁ g₂ : completion k S →ₗ[k⟦X⟧] N}
    (h : ∀ s : S, g₁ (toCompletion k S s) = g₂ (toCompletion k S s)) : g₁ = g₂ := by
  ext x
  rw [← sub_eq_zero]
  refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
  obtain ⟨s, y, rfl⟩ := exists_eq_toCompletion_add_smul k S x n
  exact ⟨g₁ y - g₂ y, by rw [map_add, map_add, h s, map_smul, map_smul, smul_sub]; abel⟩

/-- Two algebra maps from the completion to a separated algebra are equal when they agree on
the image of `S`. -/
theorem completion_algHom_ext {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B] {g₁ g₂ : completion k S →ₐ[k⟦X⟧] B}
    (h : ∀ s : S, g₁ (toCompletion k S s) = g₂ (toCompletion k S s)) : g₁ = g₂ := by
  have e : g₁.toLinearMap = g₂.toLinearMap := completion_linearMap_ext k h
  exact AlgHom.ext fun x => LinearMap.congr_fun e x

/-- The map of completions induced by the identity is the identity. -/
theorem completionMap_id : completionMap k (AlgHom.id k⟦X⟧ S) = AlgHom.id k⟦X⟧ (completion k S) :=
  completion_algHom_ext k fun _ => rfl

/-- The map of completions induced by a composite is the composite of the induced maps. -/
theorem completionMap_comp {U : Type*} [Ring U] [Algebra k⟦X⟧ U] (g : T →ₐ[k⟦X⟧] U)
    (f : S →ₐ[k⟦X⟧] T) :
    completionMap k (g.comp f) = (completionMap k g).comp (completionMap k f) :=
  completion_algHom_ext k fun _ => rfl

section Lift

variable {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]

/-- A separated and complete algebra is isomorphic to its completion by the canonical map. -/
noncomputable def toCompletionEquiv (B : Type*) [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] : B ≃ₐ[k⟦X⟧] completion k B :=
  AlgEquiv.ofBijective (toCompletion k B) (toCompletion_bijective k B)

/-- The extension of an algebra map `f : S → B` into a separated and complete algebra to the
completion of `S`. -/
noncomputable def completionLift (f : S →ₐ[k⟦X⟧] B) : completion k S →ₐ[k⟦X⟧] B :=
  ((toCompletionEquiv k B).symm : completion k B →ₐ[k⟦X⟧] B).comp (completionMap k f)

/-- The extension of `f` to the completion restricts to `f` on `S`. -/
theorem completionLift_toCompletion (f : S →ₐ[k⟦X⟧] B) (s : S) :
    completionLift k f (toCompletion k S s) = f s :=
  (toCompletionEquiv k B).symm_apply_apply (f s)

/-- The extension to the completion is the only algebra map that restricts to `f` on `S`. -/
theorem completionLift_unique (f : S →ₐ[k⟦X⟧] B) (g : completion k S →ₐ[k⟦X⟧] B)
    (h : ∀ s : S, g (toCompletion k S s) = f s) : g = completionLift k f :=
  completion_algHom_ext k fun s => by rw [h, completionLift_toCompletion]

end Lift

section Adic

variable (k : Type*) [CommRing k] (S : Type*) [Ring S] [Algebra k⟦X⟧ S]

/-- The ideal `Xⁿ S` of the ring `S` and the submodule `(X)ⁿ • ⊤` of the `k⟦X⟧`-module `S`
have the same elements. -/
theorem restrictScalars_powIdeal (n : ℕ) :
    (powIdeal k S n).restrictScalars k⟦X⟧ =
      (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ S) := by
  ext x
  rw [Submodule.restrictScalars_mem, mem_span_pow_smul_top, mem_powIdeal]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, hy.symm⟩⟩

/-- The quotient ring `S ⧸ Xⁿ S` is the quotient module `S ⧸ (X)ⁿ • ⊤`. -/
noncomputable def quotientEquiv (n : ℕ) :
    (S ⧸ powIdeal k S n) ≃ₗ[k⟦X⟧] S ⧸ (Ideal.span {(X : k⟦X⟧)} ^ n • ⊤ : Submodule k⟦X⟧ S) :=
  (Submodule.Quotient.restrictScalarsEquiv k⟦X⟧ (powIdeal k S n)).symm.trans
    (Submodule.quotEquivOfEq _ _ (restrictScalars_powIdeal k S n))

/-- The identification of the two quotients sends the class of `s` to the class of `s`. -/
theorem quotientEquiv_mk (n : ℕ) (s : S) :
    quotientEquiv k S n (Ideal.Quotient.mk (powIdeal k S n) s) = Submodule.Quotient.mk s :=
  rfl

/-- The identification of the two quotients is compatible with the transition maps. -/
theorem transitionMap_quotientEquiv {m n : ℕ} (h : m ≤ n) (z : S ⧸ powIdeal k S n) :
    AdicCompletion.transitionMap (Ideal.span {(X : k⟦X⟧)}) S h (quotientEquiv k S n z) =
      quotientEquiv k S m (Ideal.Quotient.factor (powIdeal_le k S h) z) := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective z
  rfl

/-- The `n`-th component of an element of the completion, as a linear map. -/
noncomputable def completionEval (n : ℕ) : completion k S →ₗ[k⟦X⟧] S ⧸ powIdeal k S n :=
  (LinearMap.proj n).comp (completion k S).val.toLinearMap

/-- The comparison map from the completion of the algebra `S` to the adic completion of the
module `S`. -/
noncomputable def completionToAdicCompletion :
    completion k S →ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) S :=
  AdicCompletion.lift (Ideal.span {(X : k⟦X⟧)})
    (fun n => (quotientEquiv k S n).toLinearMap.comp (completionEval k S n))
    fun {m n} h => LinearMap.ext fun x => by
      change AdicCompletion.transitionMap (Ideal.span {(X : k⟦X⟧)}) S h
        (quotientEquiv k S n (x.1 n)) = quotientEquiv k S m (x.1 m)
      rw [transitionMap_quotientEquiv, completion_factor k S x h]

/-- The components of the comparison map. -/
theorem completionToAdicCompletion_apply (x : completion k S) (n : ℕ) :
    (completionToAdicCompletion k S x).1 n = quotientEquiv k S n (x.1 n) :=
  rfl

/-- The comparison map is bijective. -/
theorem completionToAdicCompletion_bijective :
    Function.Bijective (completionToAdicCompletion k S) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine completion_ext k S fun n => (quotientEquiv k S n).injective ?_
    rw [← completionToAdicCompletion_apply, hx]
    exact (map_zero _).symm
  · intro y
    refine ⟨⟨fun n => (quotientEquiv k S n).symm (y.1 n), fun m n h => ?_⟩,
      AdicCompletion.ext fun n => ?_⟩
    · apply (quotientEquiv k S m).injective
      rw [← transitionMap_quotientEquiv, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      exact y.2 h
    · exact (quotientEquiv k S n).apply_symm_apply (y.1 n)

/-- The underlying module of the completion of the algebra `S` is the adic completion of the
module `S` at the ideal `(X)`. -/
noncomputable def completionEquivAdicCompletion :
    completion k S ≃ₗ[k⟦X⟧] AdicCompletion (Ideal.span {(X : k⟦X⟧)}) S :=
  LinearEquiv.ofBijective (completionToAdicCompletion k S)
    (completionToAdicCompletion_bijective k S)

/-- The comparison with the adic completion commutes with the canonical maps from `S`. -/
theorem completionEquivAdicCompletion_toCompletion (s : S) :
    completionEquivAdicCompletion k S (toCompletion k S s) =
      AdicCompletion.of (Ideal.span {(X : k⟦X⟧)}) S s :=
  rfl

/-- The comparison with the adic completion commutes with the projections to the quotients
of `S`. -/
theorem eval_completionEquivAdicCompletion (x : completion k S) (n : ℕ) :
    AdicCompletion.eval (Ideal.span {(X : k⟦X⟧)}) S n (completionEquivAdicCompletion k S x) =
      quotientEquiv k S n (x.1 n) :=
  rfl

end Adic

section Tensor

open TensorProduct

variable (k : Type*) [CommRing k]

variable {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B] [Algebra k⟦X⟧ B]

/-- Pure tensors multiply componentwise. -/
theorem tmul_mul_tmul (a a' : A) (b b' : B) :
    tmul k a b * tmul k a' b' = tmul k (a * a') (b * b') := by
  rw [tmul, tmul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, tmul]

/-- The unit of the completed tensor product is `1 ⊗̂ 1`. -/
theorem tmul_one_one : tmul k (1 : A) (1 : B) = 1 := by
  rw [tmul, ← Algebra.TensorProduct.one_def, map_one]

/-- `⊗̂` is additive in the first argument. -/
theorem add_tmul (a a' : A) (b : B) : tmul k (a + a') b = tmul k a b + tmul k a' b := by
  rw [tmul, TensorProduct.add_tmul, map_add, tmul, tmul]

/-- `⊗̂` is additive in the second argument. -/
theorem tmul_add (a : A) (b b' : B) : tmul k a (b + b') = tmul k a b + tmul k a b' := by
  rw [tmul, TensorProduct.tmul_add, map_add, tmul, tmul]

/-- Scalars of `k⟦X⟧` move out of the first argument of `⊗̂`. -/
theorem smul_tmul (r : k⟦X⟧) (a : A) (b : B) : tmul k (r • a) b = r • tmul k a b := by
  rw [tmul, ← TensorProduct.smul_tmul', map_smul, tmul]

/-- Scalars of `k⟦X⟧` move out of the second argument of `⊗̂`. -/
theorem tmul_smul (r : k⟦X⟧) (a : A) (b : B) : tmul k a (r • b) = r • tmul k a b := by
  rw [tmul, TensorProduct.tmul_smul, map_smul, tmul]

/-- `0 ⊗̂ b = 0`. -/
theorem zero_tmul (b : B) : tmul k (0 : A) b = 0 := by
  rw [tmul, TensorProduct.zero_tmul, map_zero]

/-- `a ⊗̂ 0 = 0`. -/
theorem tmul_zero (a : A) : tmul k a (0 : B) = 0 := by
  rw [tmul, TensorProduct.tmul_zero, map_zero]

/-- The first inclusion sends `a` to `a ⊗̂ 1`. -/
theorem inl_apply (a : A) : inl k A B a = tmul k a 1 :=
  rfl

/-- The second inclusion sends `b` to `1 ⊗̂ b`. -/
theorem inr_apply (b : B) : inr k A B b = tmul k 1 b :=
  rfl

/-- `a ⊗̂ b` is the product of `a ⊗̂ 1` and `1 ⊗̂ b`. -/
theorem inl_mul_inr (a : A) (b : B) : inl k A B a * inr k A B b = tmul k a b := by
  rw [inl_apply, inr_apply, tmul_mul_tmul, mul_one, one_mul]

/-- The two inclusions commute. -/
theorem inr_mul_inl (a : A) (b : B) : inr k A B b * inl k A B a = tmul k a b := by
  rw [inl_apply, inr_apply, tmul_mul_tmul, mul_one, one_mul]

/-- The flip sends `a ⊗̂ b` to `b ⊗̂ a`. -/
theorem completedTensorComm_tmul (a : A) (b : B) :
    completedTensorComm k A B (tmul k a b) = tmul k b a :=
  rfl

variable {A' B' : Type*} [Ring A'] [Algebra k⟦X⟧ A'] [Ring B'] [Algebra k⟦X⟧ B']

/-- `f ⊗̂ g` sends `a ⊗̂ b` to `f a ⊗̂ g b`. -/
theorem completedTensorMap_tmul (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B') (a : A) (b : B) :
    completedTensorMap k f g (tmul k a b) = tmul k (f a) (g b) :=
  rfl

/-- Two linear maps from a completed tensor product to a separated module are equal when they
agree on the elements `a ⊗̂ b`. -/
theorem completedTensor_linearMap_ext {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) N] {g₁ g₂ : completedTensor k A B →ₗ[k⟦X⟧] N}
    (h : ∀ (a : A) (b : B), g₁ (tmul k a b) = g₂ (tmul k a b)) : g₁ = g₂ := by
  refine completion_linearMap_ext k fun s => ?_
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero]
  | tmul a b => exact h a b
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

/-- Two algebra maps from a completed tensor product to a separated algebra are equal when
they agree on the elements `a ⊗̂ 1` and `1 ⊗̂ b`. -/
theorem completedTensor_algHom_ext {D : Type*} [Ring D] [Algebra k⟦X⟧ D]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) D] {g₁ g₂ : completedTensor k A B →ₐ[k⟦X⟧] D}
    (hl : ∀ a : A, g₁ (inl k A B a) = g₂ (inl k A B a))
    (hr : ∀ b : B, g₁ (inr k A B b) = g₂ (inr k A B b)) : g₁ = g₂ := by
  have e : g₁.toLinearMap = g₂.toLinearMap := completedTensor_linearMap_ext k fun a b => by
    rw [← inl_mul_inr, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, map_mul, map_mul,
      hl, hr]
  exact AlgHom.ext fun x => LinearMap.congr_fun e x

/-- The flip of the completed tensor product is an involution. -/
theorem completedTensorComm_completedTensorComm (x : completedTensor k A B) :
    completedTensorComm k B A (completedTensorComm k A B x) = x := by
  have e : (completedTensorComm k B A).comp (completedTensorComm k A B) =
      AlgHom.id k⟦X⟧ (completedTensor k A B) :=
    completedTensor_algHom_ext k (fun _ => rfl) fun _ => rfl
  exact AlgHom.congr_fun e x

/-- `f ⊗̂ g` on the image of the algebraic tensor product is `f ⊗ g`. -/
theorem completedTensorMap_toCompletion (f : A →ₐ[k⟦X⟧] A') (g : B →ₐ[k⟦X⟧] B')
    (s : A ⊗[k⟦X⟧] B) :
    completedTensorMap k f g (toCompletion k (A ⊗[k⟦X⟧] B) s) =
      toCompletion k (A' ⊗[k⟦X⟧] B') (Algebra.TensorProduct.map f g s) :=
  rfl

/-- The flip on the image of the algebraic tensor product is the algebraic flip. -/
theorem completedTensorComm_toCompletion (s : A ⊗[k⟦X⟧] B) :
    completedTensorComm k A B (toCompletion k (A ⊗[k⟦X⟧] B) s) =
      toCompletion k (B ⊗[k⟦X⟧] A) (Algebra.TensorProduct.comm k⟦X⟧ A B s) :=
  rfl

section TensorLift

variable {D : Type*} [Ring D] [Algebra k⟦X⟧ D] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) D]

/-- The algebra map `A ⊗̂ B → D` into a separated and complete algebra defined by two algebra
maps with commuting images: it sends `a ⊗̂ b` to `f a * g b`. -/
noncomputable def completedTensorLift (f : A →ₐ[k⟦X⟧] D) (g : B →ₐ[k⟦X⟧] D)
    (hfg : ∀ a b, Commute (f a) (g b)) : completedTensor k A B →ₐ[k⟦X⟧] D :=
  completionLift k (Algebra.TensorProduct.lift f g hfg)

/-- On the image of the algebraic tensor product the map `completedTensorLift` is
`Algebra.TensorProduct.lift`. -/
theorem completedTensorLift_toCompletion (f : A →ₐ[k⟦X⟧] D) (g : B →ₐ[k⟦X⟧] D)
    (hfg : ∀ a b, Commute (f a) (g b)) (s : A ⊗[k⟦X⟧] B) :
    completedTensorLift k f g hfg (toCompletion k (A ⊗[k⟦X⟧] B) s) =
      Algebra.TensorProduct.lift f g hfg s :=
  completionLift_toCompletion k _ s

/-- `completedTensorLift` sends `a ⊗̂ b` to `f a * g b`. -/
theorem completedTensorLift_tmul (f : A →ₐ[k⟦X⟧] D) (g : B →ₐ[k⟦X⟧] D)
    (hfg : ∀ a b, Commute (f a) (g b)) (a : A) (b : B) :
    completedTensorLift k f g hfg (tmul k a b) = f a * g b := by
  rw [tmul, completedTensorLift_toCompletion, Algebra.TensorProduct.lift_tmul]

/-- `completedTensorLift` is the only algebra map with the values `f a` on `a ⊗̂ 1` and `g b`
on `1 ⊗̂ b`. -/
theorem completedTensorLift_unique (f : A →ₐ[k⟦X⟧] D) (g : B →ₐ[k⟦X⟧] D)
    (hfg : ∀ a b, Commute (f a) (g b)) (φ : completedTensor k A B →ₐ[k⟦X⟧] D)
    (hl : ∀ a : A, φ (inl k A B a) = f a) (hr : ∀ b : B, φ (inr k A B b) = g b) :
    φ = completedTensorLift k f g hfg :=
  completedTensor_algHom_ext k
    (fun a => by rw [hl, inl_apply, completedTensorLift_tmul, map_one, mul_one])
    fun b => by rw [hr, inr_apply, completedTensorLift_tmul, map_one, one_mul]

end TensorLift

section Characters

variable {C : Type*} [CommRing C] [Algebra k⟦X⟧ C] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) C]
  {A₁ A₂ A₃ : Type*} [Ring A₁] [Algebra k⟦X⟧ A₁] [Ring A₂] [Algebra k⟦X⟧ A₂] [Ring A₃]
  [Algebra k⟦X⟧ A₃]

/-- Three algebra maps `χᵢ : Aᵢ → C` into a complete commutative algebra define an algebra map
on `(A₁ ⊗̂ A₂) ⊗̂ A₃`. Its value on `(f ⊗̂ id)(s)`, for an algebraic two-tensor `s` and a map `f`
with values in `A₁ ⊗ A₂`, is computed in the algebraic tensor product. -/
theorem completedTensorLift_completedTensorMap_fst (χ₁ : A₁ →ₐ[k⟦X⟧] C) (χ₂ : A₂ →ₐ[k⟦X⟧] C)
    (χ₃ : A₃ →ₐ[k⟦X⟧] C) (f : A →ₐ[k⟦X⟧] A₁ ⊗[k⟦X⟧] A₂) (s : A ⊗[k⟦X⟧] A₃) :
    completedTensorLift k (completedTensorLift k χ₁ χ₂ fun _ _ => Commute.all _ _) χ₃
        (fun _ _ => Commute.all _ _)
        (completedTensorMap k ((toCompletion k (A₁ ⊗[k⟦X⟧] A₂)).comp f) (AlgHom.id k⟦X⟧ A₃)
          (toCompletion k (A ⊗[k⟦X⟧] A₃) s)) =
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.lift χ₁ χ₂ fun _ _ => Commute.all _ _).comp f) χ₃
        (fun _ _ => Commute.all _ _) s := by
  refine (completedTensorLift_toCompletion k
    (completedTensorLift k χ₁ χ₂ fun _ _ => Commute.all _ _) χ₃ (fun _ _ => Commute.all _ _)
    (Algebra.TensorProduct.map ((toCompletion k (A₁ ⊗[k⟦X⟧] A₂)).comp f) (AlgHom.id k⟦X⟧ A₃)
      s)).trans ?_
  have e : (Algebra.TensorProduct.lift
      (completedTensorLift k χ₁ χ₂ fun _ _ => Commute.all _ _) χ₃
        (fun _ _ => Commute.all _ _)).comp
      (Algebra.TensorProduct.map ((toCompletion k (A₁ ⊗[k⟦X⟧] A₂)).comp f)
        (AlgHom.id k⟦X⟧ A₃)) =
      Algebra.TensorProduct.lift
        ((Algebra.TensorProduct.lift χ₁ χ₂ fun _ _ => Commute.all _ _).comp f) χ₃
        (fun _ _ => Commute.all _ _) := by
    refine Algebra.TensorProduct.ext' fun a b => ?_
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul,
      Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
    exact congrArg (· * χ₃ b) (completedTensorLift_toCompletion k χ₁ χ₂ _ (f a))
  exact AlgHom.congr_fun e s

end Characters

end Tensor

end Hadic
