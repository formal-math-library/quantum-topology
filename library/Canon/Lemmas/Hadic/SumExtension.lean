import Canon.Lemmas.Hadic.ExpSeries

/-!
# The sum of `0`-convergent families as a linear extension of the finite sum

In a separated and complete `k⟦X⟧`-module the `0`-convergent families form a module, in which the
families with finitely many members other than `0` are dense for the `h`-adic topology.  So the
finite sum has exactly one linear extension to the `0`-convergent families; it is `Hadic.tsum`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] {ι : Type*}

/-- An element `v` of a separated module has a quotient by `Xⁿ`, if it is divisible by `Xⁿ`, that
is divisible by all the powers of `X` that it can be. -/
theorem exists_quotient_X_pow [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V] (n : ℕ) (v : V) :
    ∃ w : V, ((∃ y : V, v = (X ^ n : k⟦X⟧) • y) → v = (X ^ n : k⟦X⟧) • w) ∧
      ∀ m : ℕ, (∃ y : V, v = (X ^ (m + n) : k⟦X⟧) • y) → ∃ y : V, w = (X ^ m : k⟦X⟧) • y := by
  classical
  by_cases hall : ∀ m : ℕ, ∃ y : V, v = (X ^ m : k⟦X⟧) • y
  · have hv : v = 0 := (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance v hall
    exact ⟨0, fun _ => by rw [hv, smul_zero], fun m _ => ⟨0, (smul_zero _).symm⟩⟩
  by_cases hn : ∃ y : V, v = (X ^ n : k⟦X⟧) • y
  · obtain ⟨M, hM⟩ := not_forall.1 hall
    have hle : ∀ m : ℕ, (∃ y : V, v = (X ^ m : k⟦X⟧) • y) → m ≤ M := fun m hm => by
      by_contra h
      exact hM (exists_eq_smul_of_le k (le_of_not_ge h) hm)
    set g := Nat.findGreatest (fun m => ∃ y : V, v = (X ^ m : k⟦X⟧) • y) M with hg
    obtain ⟨z, hz⟩ : ∃ y : V, v = (X ^ g : k⟦X⟧) • y :=
      Nat.findGreatest_spec (P := fun m => ∃ y : V, v = (X ^ m : k⟦X⟧) • y) (hle n hn) hn
    have hng : n ≤ g := Nat.le_findGreatest (hle n hn) hn
    refine ⟨(X ^ (g - n) : k⟦X⟧) • z, fun _ => ?_, fun m hm => ?_⟩
    · rw [smul_smul, ← pow_add, Nat.add_sub_cancel' hng, hz]
    · have hmg : m + n ≤ g := Nat.le_findGreatest (hle _ hm) hm
      refine ⟨(X ^ (g - n - m) : k⟦X⟧) • z, ?_⟩
      rw [smul_smul, ← pow_add]
      congr 2
      omega
  · exact ⟨0, fun h => absurd h hn, fun m _ => ⟨0, (smul_zero _).symm⟩⟩

/-- A `0`-convergent family in a separated module differs from a family with finitely many members
other than `0` by `Xⁿ` times a `0`-convergent family. -/
theorem IsZeroConvergent.exists_eq_add_X_pow_smul [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) V]
    {x : ι → V} (hx : IsZeroConvergent k x) (n : ℕ) :
    ∃ y z : ι → V, (Function.support y).Finite ∧ IsZeroConvergent k z ∧
      x = y + (X ^ n : k⟦X⟧) • z := by
  classical
  choose w hw hm using fun i => exists_quotient_X_pow k n (x i)
  refine ⟨fun i => x i - (X ^ n : k⟦X⟧) • w i, w, (hx n).subset fun i hi h => hi ?_,
    fun m => (hx (m + n)).subset fun i hi h => hi (hm i m h), ?_⟩
  · exact sub_eq_zero.2 (hw i h)
  · exact funext fun i => (sub_add_cancel _ _).symm

/-- `Hadic.tsum` is the linear extension of the finite sum: a function on the `0`-convergent
families of elements of a separated and complete module is `Hadic.tsum` exactly when it is linear
and is the finite sum on the families with finitely many members other than `0`. -/
theorem eq_tsum_iff_isLinearMap [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) V]
    (S : zeroConvergentSubmodule k ι V → V) :
    (∀ x, S x = tsum k x.1) ↔
      IsLinearMap k⟦X⟧ S ∧ ∀ x, (Function.support x.1).Finite → S x = ∑ᶠ i, x.1 i := by
  have hlin : IsLinearMap k⟦X⟧ fun x : zeroConvergentSubmodule k ι V => tsum k x.1 :=
    ⟨fun x y => ((x + y).2.hasSum_tsum k).unique k ((x.2.hasSum_tsum k).add k (y.2.hasSum_tsum k)),
      fun c x => ((c • x).2.hasSum_tsum k).unique k ((x.2.hasSum_tsum k).smul k c)⟩
  constructor
  · intro h
    obtain rfl : S = fun x => tsum k x.1 := funext h
    exact ⟨hlin, fun x hx => tsum_eq_finsum k hx⟩
  · rintro ⟨hS, hf⟩ x
    rw [← sub_eq_zero]
    refine (isHausdorff_span_iff (X : k⟦X⟧)).1 inferInstance _ fun n => ?_
    obtain ⟨y, z, hy, hz, hxyz⟩ := x.2.exists_eq_add_X_pow_smul k n
    have hy0 : IsZeroConvergent k y := fun m => hy.subset fun i hi h => hi ⟨0, by rw [h, smul_zero]⟩
    obtain rfl : x = ⟨y, hy0⟩ + (X ^ n : k⟦X⟧) • ⟨z, hz⟩ := Subtype.ext hxyz
    refine ⟨S ⟨z, hz⟩ - tsum k z, ?_⟩
    rw [hS.map_add, hS.map_smul, hlin.map_add, hlin.map_smul, hf ⟨y, hy0⟩ hy, tsum_eq_finsum k hy,
      smul_sub]
    abel

end Hadic
