/-
Separated, complete and torsion free modules over a power series ring are modules of formal
series of vectors.
-/
import Canon.Lemmas.FormalHom.SeriesCompletedTensor
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Complete modules without torsion are modules of formal series

Let `N` be a module over `k⟦X⟧` that is separated and complete for the `X`-adic topology and on
which multiplication by `X` is injective.  If a family `e` of elements of `N` is a basis of `N`
modulo `X` over `k`, then `N` is isomorphic to the module `(k^(ι))[[ℏ]]` of formal series of
vectors of the free `k`-module on the index type of `e`, the constant series of the basis
vectors going to the members of `e`.  Over a field such a family always exists, so every
separated and complete module without `X`-torsion is a module of formal series of vectors.

## Main results

* `FormalHom.Series.ofFinsupp_bijective`: the completion of a free module over `k⟦X⟧` is the
  module of formal series of vectors of the free `k`-module on the same index type.
* `FormalHom.Series.exists_linearEquiv_of_span_of_indep`: the criterion.
* `FormalHom.Series.exists_linearEquiv_of_field`: the case of a field.
-/

open PowerSeries

namespace FormalHom

namespace Series

section Free

variable (k : Type*) [CommRing k] (ι : Type*)

/-- The linear map from the free module over `k⟦X⟧` on `ι` to the module of formal series of
vectors of the free `k`-module on `ι`: a finitely supported family of power series goes to the
series whose coefficient of `ℏⁿ` is the family of the coefficients of `Xⁿ`. -/
noncomputable def ofFinsupp : (ι →₀ k⟦X⟧) →ₗ[k⟦X⟧] Series (ι →₀ k) where
  toFun m := mk fun n => Finsupp.mapRange (PowerSeries.coeff n) (map_zero _) m
  map_add' m m' := Series.ext (funext fun n => Finsupp.ext fun i => by
    rw [coeff_mk, coeff_add, Pi.add_apply, coeff_mk, coeff_mk, Finsupp.mapRange_apply,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
      map_add])
  map_smul' c m := Series.ext (funext fun n => Finsupp.ext fun i => by
    rw [RingHom.id_apply, coeff_mk, coeff_smul_apply, Finsupp.finsetSum_apply,
      Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [coeff_mk, Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul])

variable {k ι}

/-- The coefficient of `ℏⁿ` of `ofFinsupp k ι m`, at the index `i`, is the coefficient of `Xⁿ` of
the power series `m i`. -/
theorem coeff_ofFinsupp (m : ι →₀ k⟦X⟧) (n : ℕ) (i : ι) :
    (ofFinsupp k ι m).coeff n i = PowerSeries.coeff n (m i) :=
  Finsupp.mapRange_apply (hf := map_zero _)

/-- A finitely supported family of constants goes to the constant series. -/
theorem ofFinsupp_mapRange_C (c : ι →₀ k) :
    ofFinsupp k ι (Finsupp.mapRange C (map_zero C) c) = mk (Pi.single 0 c) := by
  refine Series.ext (funext fun n => Finsupp.ext fun i => ?_)
  rw [coeff_ofFinsupp, Finsupp.mapRange_apply, coeff_mk, PowerSeries.coeff_C]
  rcases n with _ | n
  · simp
  · rw [if_neg (Nat.succ_ne_zero n), Pi.single_eq_of_ne (Nat.succ_ne_zero n)]
    rfl

/-- A finitely supported family of power series is the family of its constant terms plus `X`
times a finitely supported family. -/
theorem exists_eq_mapRange_C_add_X_smul (m : ι →₀ k⟦X⟧) :
    ∃ m' : ι →₀ k⟦X⟧, m = Finsupp.mapRange C (map_zero C)
      (Finsupp.mapRange constantCoeff (map_zero _) m) + (X : k⟦X⟧) • m' := by
  refine ⟨Finsupp.mapRange (fun φ : k⟦X⟧ => PowerSeries.mk fun p => PowerSeries.coeff (p + 1) φ)
    (by ext n; simp) m, Finsupp.ext fun i => ?_⟩
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
    Finsupp.mapRange_apply, smul_eq_mul, add_comm]
  exact eq_X_mul_shift_add_const (m i)

variable (k ι)

/-- The completion of the free module over `k⟦X⟧` on `ι` is the module of formal series of
vectors of the free `k`-module on `ι`. -/
theorem ofFinsupp_bijective :
    Function.Bijective (Hadic.moduleCompletionLift k (ofFinsupp k ι)) := by
  refine Hadic.moduleCompletionLift_bijective k (ofFinsupp k ι)
    (fun b hb => eq_zero_of_X_smul_eq_zero k hb) (fun b => ?_) fun m hm => ?_
  · obtain ⟨b', hb'⟩ := exists_eq_mk_single_add_X_smul k b
    exact ⟨Finsupp.mapRange C (map_zero C) (b.coeff 0), b', by
      rw [ofFinsupp_mapRange_C]; exact hb'⟩
  · obtain ⟨b, hb⟩ := hm
    obtain ⟨m', hm'⟩ := exists_eq_mapRange_C_add_X_smul m
    have h0 : Finsupp.mapRange constantCoeff (map_zero _) m = 0 := Finsupp.ext fun i => by
      have h1 := congrArg (fun v : Series (ι →₀ k) => v.coeff 0 i) hb
      simp only [coeff_ofFinsupp, coeff_X_smul, shift_zero] at h1
      rw [Finsupp.mapRange_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h1]
    rw [h0, Finsupp.mapRange_zero, zero_add] at hm'
    exact ⟨m', hm'⟩

end Free

section Criterion

variable {k : Type*} [CommRing k] {ι : Type*} {N : Type*} [AddCommGroup N] [Module k⟦X⟧ N]
  [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) N]

/-- A separated and complete module `N` over `k⟦X⟧` on which multiplication by `X` is injective
is a module of formal series of vectors as soon as a family `e` in it is a basis modulo `X`
over `k`: every element is a combination of `e` with constant coefficients up to a multiple of
`X`, and such a combination is a multiple of `X` only if its coefficients vanish.  The
isomorphism sends the constant series of the basis vectors of the free `k`-module to the
members of `e`. -/
theorem exists_linearEquiv_of_span_of_indep (hX : ∀ v : N, (X : k⟦X⟧) • v = 0 → v = 0)
    (e : ι → N)
    (hspan : ∀ x : N, ∃ (c : ι →₀ k) (y : N),
      x = Finsupp.linearCombination k⟦X⟧ e (Finsupp.mapRange C (map_zero C) c) +
        (X : k⟦X⟧) • y)
    (hindep : ∀ c : ι →₀ k,
      (∃ y : N, Finsupp.linearCombination k⟦X⟧ e (Finsupp.mapRange C (map_zero C) c) =
        (X : k⟦X⟧) • y) → c = 0) :
    ∃ f : Series (ι →₀ k) ≃ₗ[k⟦X⟧] N,
      ∀ i, f (mk (Pi.single 0 (Finsupp.single i 1))) = e i := by
  have h₁ : Function.Bijective
      (Hadic.moduleCompletionLift k (Finsupp.linearCombination k⟦X⟧ e)) := by
    refine Hadic.moduleCompletionLift_bijective k _ hX (fun x => ?_) fun m hm => ?_
    · obtain ⟨c, y, h⟩ := hspan x
      exact ⟨_, y, h⟩
    · obtain ⟨b, hb⟩ := hm
      obtain ⟨m', hm'⟩ := exists_eq_mapRange_C_add_X_smul m
      have h0 : Finsupp.mapRange constantCoeff (map_zero _) m = 0 :=
        hindep _ ⟨b - Finsupp.linearCombination k⟦X⟧ e m', by
          rw [smul_sub, ← hb, ← map_smul, ← map_sub]
          exact congrArg _ (eq_sub_of_add_eq hm'.symm)⟩
      rw [h0, Finsupp.mapRange_zero, zero_add] at hm'
      exact ⟨m', hm'⟩
  let e₁ := LinearEquiv.ofBijective _ h₁
  let e₂ := LinearEquiv.ofBijective _ (ofFinsupp_bijective k ι)
  refine ⟨e₂.symm.trans e₁, fun i => ?_⟩
  have h2 : e₂ (Hadic.toModuleCompletion k (ι →₀ k⟦X⟧) (Finsupp.single i 1)) =
      mk (Pi.single 0 (Finsupp.single i 1)) := by
    change Hadic.moduleCompletionLift k (ofFinsupp k ι) _ = _
    rw [Hadic.moduleCompletionLift_toModuleCompletion]
    have h3 := ofFinsupp_mapRange_C (k := k) (Finsupp.single i 1)
    rwa [Finsupp.mapRange_single, map_one] at h3
  rw [← h2, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  change Hadic.moduleCompletionLift k (Finsupp.linearCombination k⟦X⟧ e) _ = _
  rw [Hadic.moduleCompletionLift_toModuleCompletion, Finsupp.linearCombination_single, one_smul]

end Criterion

section Field

universe v

variable (K : Type*) [Field K] {N : Type v} [AddCommGroup N] [Module K⟦X⟧ N]
  [IsAdicComplete (Ideal.span {(X : K⟦X⟧)}) N]

/-- Over a field, a module over the power series ring that is separated and complete for the
`X`-adic topology and on which multiplication by `X` is injective is isomorphic to a module of
formal series of vectors of a vector space. -/
theorem exists_linearEquiv_of_field (hX : ∀ v : N, (X : K⟦X⟧) • v = 0 → v = 0) :
    ∃ ι : Type v, Nonempty (Series (ι →₀ K) ≃ₗ[K⟦X⟧] N) := by
  let P : Submodule K⟦X⟧ N := LinearMap.range (LinearMap.lsmul K⟦X⟧ N (X : K⟦X⟧))
  let _ : Module K (N ⧸ P) := Module.compHom (N ⧸ P) (C : K →+* K⟦X⟧)
  let b := Module.Basis.ofVectorSpace K (N ⧸ P)
  choose e he using fun i => Submodule.Quotient.mk_surjective P (b i)
  have hmk : ∀ c : Module.Basis.ofVectorSpaceIndex K (N ⧸ P) →₀ K,
      P.mkQ (Finsupp.linearCombination K⟦X⟧ e (Finsupp.mapRange C (map_zero C) c)) =
        Finsupp.linearCombination K b c := by
    intro c
    rw [Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (f := C) (h := fun i (a : K⟦X⟧) => a • e i)
        (fun i => zero_smul _ _),
      Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Submodule.mkQ_apply, he i]
    rfl
  obtain ⟨f, -⟩ := exists_linearEquiv_of_span_of_indep hX e
    (fun x => by
      have h1 : x - Finsupp.linearCombination K⟦X⟧ e
          (Finsupp.mapRange C (map_zero C) (b.repr (P.mkQ x))) ∈ P := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]
        exact ((hmk _).trans (b.linearCombination_repr _)).symm
      obtain ⟨y, hy⟩ := h1
      exact ⟨b.repr (P.mkQ x), y, (sub_eq_iff_eq_add'.1 hy.symm)⟩)
    (fun c hc => by
      obtain ⟨y, hy⟩ := hc
      have h1 : Finsupp.linearCombination K b c = 0 := by
        rw [← hmk, hy, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact ⟨y, rfl⟩
      exact linearIndependent_iff.1 b.linearIndependent c h1)
  exact ⟨_, ⟨f⟩⟩

end Field

end Series

end FormalHom
