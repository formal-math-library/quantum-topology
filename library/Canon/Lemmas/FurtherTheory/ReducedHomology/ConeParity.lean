/-
Parity arguments for the triply graded homology of a mapping cone and of its source.
-/
import Canon.Lemmas.Soergel.Symmetrizer.GrowthRule

/-!
# Parity arguments for mapping cones of complexes of bimodules

If the triply graded homologies of two of the three complexes of a mapping cone are free and lie
in homological degrees of suitable parities, then one map of the long exact sequence vanishes: the
homology of the third complex is free, lies in the degrees of one parity, and the ranks add up.

## Main results

* `FurtherTheory.isFreeOfParity_cone`: the cone, knowing the source and the target.
* `FurtherTheory.isFreeOfParity_source`: the source, knowing the cone and the target.
-/

noncomputable section

namespace FurtherTheory

open Soergel BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {C M N : BimoduleComplex k n} {p : ℤ}

/-- A linear map between homologies in degrees of different parities vanishes. -/
theorem map_eq_zero_of_parity {q : ℤ} (hM : HHH.IsFreeOfParity M p)
    (hN : HHH.IsFreeOfParity N q) {a j b b' : ℤ} (h : Odd (b + p + (b' + q)))
    (f : HHH M a j b →ₗ[k] HHH N a j b') (x : HHH M a j b) : f x = 0 := by
  rcases Int.even_or_odd (b + p) with hb | hb
  · have := (hN a j b').2.2 (Int.not_even_iff_odd.1 fun he =>
      Int.not_odd_iff_even.2 hb ((Int.odd_add.1 h).2 he))
    exact Subsingleton.elim _ _
  · have := (hM a j b).2.2 hb
    rw [Subsingleton.elim x 0, map_zero]

variable [Nontrivial k]

/-- **Parity, the cone unknown.** Let `C` be the mapping cone of a map from `M` to `N`.  If the
homology of `M` is free and lies in the degrees of the parity of `p`, and that of `N` in those of
the parity of `p + 1`, then that of `C` is free and lies in the latter, and its ranks are sums. -/
theorem isFreeOfParity_cone (h : IsCone C M N) (hM : HHH.IsFreeOfParity M p)
    (hN : HHH.IsFreeOfParity N (p + 1)) :
    HHH.IsFreeOfParity C (p + 1) ∧ ∀ a j b : ℤ, Module.finrank k (HHH C a j b) =
      Module.finrank k (HHH N a j b) + Module.finrank k (HHH M a j (b + 1)) := by
  obtain ⟨φ, e⟩ := h
  obtain ⟨hf, hd, hc⟩ := twist_eq_cone φ
  rw [hc] at e
  have eA : ∀ a j b : ℤ, Nonempty (HHH (M.shift 0 (-1)) a j b ≃ₗ[k] HHH M (a + 0) j (b + 1)) :=
    fun a j b => HHH.nonempty_linearEquiv_shift M 0 (-1) a j b _ _ (by ring) (by ring)
  have hA := hM.of_linearEquiv 0 1 eA
  have key : ∀ a j b : ℤ, Module.Free k (HHH C a j b) ∧ Module.Finite k (HHH C a j b) ∧
      Module.finrank k (HHH C a j b) =
        Module.finrank k (HHH N a j b) + Module.finrank k (HHH M a j (b + 1)) := fun a j b => by
    obtain ⟨α, β, δ, h1, h2, h3⟩ := HHH.exists_cone_exact (M.shift 0 (-1)) N φ.toFun hf hd a j
    have hδ : ∀ (b : ℤ) x, δ b x = 0 := fun b x => map_eq_zero_of_parity hA hN
      ⟨b + p + 1, by ring⟩ (δ b) x
    have hβ : Function.Surjective (β b) := fun z => (h2 b z).1 (hδ b z)
    have hα : Function.Injective (α b) := by
      obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨z, rfl⟩ := (h3 b' x).1 hx
      exact hδ b' z
    have i1 := (hN a j b).1
    have i2 := (hN a j b).2.1
    have i3 := (hA a j b).1
    have i4 := (hA a j b).2.1
    obtain ⟨f1, f2, f3⟩ := free_finite_finrank_of_shortExact hα hβ (h1 b)
    obtain ⟨e₁⟩ := e.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    obtain ⟨e₂⟩ := eA a j b
    exact ⟨Module.Free.of_equiv e₁.symm, Module.Finite.equiv e₁.symm, by
      rw [e₁.finrank_eq, f3, e₂.finrank_eq, add_zero]⟩
  refine ⟨fun a j b => ⟨(key a j b).1, (key a j b).2.1, fun hb => ?_⟩, fun a j b => (key a j b).2.2⟩
  have h1 := (hN a j b).2.2 hb
  have h2 := (hM a j (b + 1)).2.2 (by convert hb using 1; ring)
  have := (key a j b).1
  have := (key a j b).2.1
  refine (Module.finrank_eq_zero_iff_of_free k _).1 ((key a j b).2.2.trans ?_)
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

/-- **Parity, the first term unknown.** Let `C` be the mapping cone of a map from `M` to `N`.  If
the homology of `N` is free and lies in the degrees of the parity of `p`, and that of `C` in those
of the parity of `p + 1`, then that of `M` is free and lies in the former, and its ranks are
sums. -/
theorem isFreeOfParity_source (h : IsCone C M N) (hC : HHH.IsFreeOfParity C (p + 1))
    (hN : HHH.IsFreeOfParity N p) :
    HHH.IsFreeOfParity M p ∧ ∀ a j b : ℤ, Module.finrank k (HHH M a j b) =
      Module.finrank k (HHH C a j (b - 1)) + Module.finrank k (HHH N a j b) := by
  obtain ⟨φ, e⟩ := h
  obtain ⟨hf, hd, hc⟩ := twist_eq_cone φ
  rw [hc] at e
  have eA : ∀ a j b : ℤ, Nonempty (HHH M a j b ≃ₗ[k] HHH (M.shift 0 (-1)) a j (b - 1)) :=
    fun a j b => (HHH.nonempty_linearEquiv_shift M 0 (-1) a j (b - 1) _ _ (by ring)
      (by ring)).map LinearEquiv.symm
  have eC : ∀ a j b : ℤ, Nonempty (HHH (cone (M.shift 0 (-1)) N φ.toFun hf hd) a j b ≃ₗ[k]
      HHH C a j b) := fun a j b =>
    (e.homotopyEquivalent.nonempty_linearEquiv_HHH a j b).map LinearEquiv.symm
  have hC' := hC.of_linearEquiv' eC
  have key : ∀ a j b : ℤ, Module.Free k (HHH M a j b) ∧ Module.Finite k (HHH M a j b) ∧
      Module.finrank k (HHH M a j b) =
        Module.finrank k (HHH C a j (b - 1)) + Module.finrank k (HHH N a j b) := fun a j b => by
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by ring⟩
    obtain ⟨α, β, δ, h1, h2, h3⟩ := HHH.exists_cone_exact (M.shift 0 (-1)) N φ.toFun hf hd a j
    have hα : ∀ (b : ℤ) x, α b x = 0 := fun b x => map_eq_zero_of_parity hN hC'
      ⟨b + p, by ring⟩ (α b) x
    have hδ : Function.Surjective (δ b') := fun z => (h3 b' z).1 (hα (b' + 1) z)
    have hβ : Function.Injective (β b') := by
      refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
      obtain ⟨z, rfl⟩ := (h1 b' x).1 hx
      exact hα b' z
    have i1 := (hN a j (b' + 1)).1
    have i2 := (hN a j (b' + 1)).2.1
    have i3 := (hC' a j b').1
    have i4 := (hC' a j b').2.1
    obtain ⟨f1, f2, f3⟩ := free_finite_finrank_of_shortExact hβ hδ (h2 b')
    obtain ⟨e₁⟩ := eC a j b'
    obtain ⟨e₂⟩ := eA a j (b' + 1)
    rw [add_sub_cancel_right] at e₂ ⊢
    exact ⟨Module.Free.of_equiv e₂.symm, Module.Finite.equiv e₂.symm, by
      rw [e₂.finrank_eq, f3, e₁.finrank_eq]⟩
  refine ⟨fun a j b => ⟨(key a j b).1, (key a j b).2.1, fun hb => ?_⟩, fun a j b => (key a j b).2.2⟩
  have h1 := (hN a j b).2.2 hb
  have h2 := (hC a j (b - 1)).2.2 (by convert hb using 1; ring)
  have := (key a j b).1
  have := (key a j b).2.1
  refine (Module.finrank_eq_zero_iff_of_free k _).1 ((key a j b).2.2.trans ?_)
  rw [Module.finrank_zero_of_subsingleton, Module.finrank_zero_of_subsingleton]

end FurtherTheory
