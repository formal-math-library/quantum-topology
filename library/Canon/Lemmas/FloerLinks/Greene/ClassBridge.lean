/-
The class of a linear changemaker lattice is on the Berge list.
-/
import Canon.Lemmas.FloerLinks.Greene.ChainClass
import Canon.Lemmas.Greene.EmbeddingEquality
import Canon.Lemmas.Greene.LinearChangemaker

/-!
# The class of a linear changemaker lattice

If a chain `w` with norms `l` spans the lattice orthogonal to a changemaker, its class `k`, read
at an entry `1`, is congruent modulo `p = num l` to a Berge parameter up to sign and inversion.
This sharpens `Greene.IsChangemaker.exists_isBergeParameter_of_isometry`, which gives some `k`
with `q k² ≡ -1` and so determines `k` only up to the square roots of one.  The same holds for any
vector that an orthogonal map of `ℤ^(n+1)` takes to a changemaker; permutations with signs are
such maps.

## Main results

* `FloerLinks.Greene.exists_isBergeParameter_of_chain`.
* `FloerLinks.Greene.exists_isBergeParameter_of_chain_map`.
* `FloerLinks.Greene.exists_dotProduct_equiv_isChangemaker`: the signed permutation.
-/

namespace FloerLinks.Greene

open Finset Matrix _root_.Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {l : List ℤ}

/-- **The class of a linear changemaker lattice.** The class `k` of a chain spanning the lattice
orthogonal to a changemaker is congruent modulo the numerator to `± k'` or `± 1 / k'` for a pair
`(num l, k')` on the Berge list. -/
theorem exists_isBergeParameter_of_chain (h : IsChangemaker σ) (hl : ∀ a ∈ l, (2 : ℤ) ≤ a)
    (w : Fin l.length → perp σ) (hspan : Submodule.span ℤ (Set.range w) = ⊤)
    (hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j) :
    ∃ k' : ℤ, IsBergeParameter (num l) k' ∧
      (num l ∣ k' - homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) 0 ∨
        num l ∣ k' + homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) 0 ∨
        num l ∣ k' * homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) 0 - 1 ∨
        num l ∣ k' * homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) 0 + 1) := by
  obtain ⟨f, hf, -⟩ := LinearLatticeData.exists_isometry_of_chain hl w hspan hw
  obtain ⟨xs, hb, hk⟩ := LinearModel.hasBergeBasis ⟨_, f, hf⟩ h fun p hp hpl hg => by
    simp only [LinearLatticeData.ofString] at hpl hg
    omega
  obtain ⟨hnum, c, hc, t, ht⟩ := homologyClass_congr_of_chains hl hb.two_le w hspan hw hb.vec
    (hb.span_vec h) hb.perpForm_vec 0
  obtain ⟨r, hr⟩ := hb.dvd_den_mul_weightSum_sq_add_one h
  have hd : (decoration xs).length = (norms xs).length := by simp [decoration, norms]
  have hkx : homologyClass (norms xs).get (fun i => (hb.vec i : Fin (n + 1) → ℤ)) 0 =
      weightSum [] (decoration xs) := by
    rw [weightSum_eq_sum, homologyClass, weightedVertexSum, Finset.sum_apply,
      ← Equiv.sum_comp (finCongr hd)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, List.ofFn_get, map_fst_decoration, List.nil_append,
      finCongr_apply, Fin.val_cast, Fin.getElem_fin, IsVertexBasis.vec]
    congr 1
    simp only [decoration, List.getElem_map]
    rw [dotProduct_unit _ (Nat.zero_le n)]
    rfl
  rw [hkx] at ht
  rw [hnum] at hr
  set k := homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) 0
  set k₀ := weightSum [] (decoration xs)
  rcases hk with hk | hk <;> rw [hnum] at hk <;> refine ⟨_, hk, ?_⟩ <;>
    rcases hc with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨-t, by linear_combination -ht⟩
  · exact Or.inr (Or.inl ⟨t, by linear_combination ht⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨k₀ * t + r, by linear_combination k₀ * ht + hr⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨k₀ * t - r, by linear_combination k₀ * ht - hr⟩))
  · exact Or.inr (Or.inl ⟨t, by linear_combination ht⟩)
  · exact Or.inl ⟨-t, by linear_combination -ht⟩
  · exact Or.inr (Or.inr (Or.inl ⟨-(k₀ * t) - r, by linear_combination -k₀ * ht - hr⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨r - k₀ * t, by linear_combination hr - k₀ * ht⟩))

/-- **The class after an orthogonal map.** The same for a vector that an orthogonal map of
`ℤ^(n+1)` takes to a changemaker, with `k` read at an entry `±1` of the vector. -/
theorem exists_isBergeParameter_of_chain_map (f : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ))
    (hf : ∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) (h : IsChangemaker (f σ)) (hl : ∀ a ∈ l, (2 : ℤ) ≤ a)
    (w : Fin l.length → perp σ) (hspan : Submodule.span ℤ (Set.range w) = ⊤)
    (hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j)
    {i₀ : Fin (n + 1)} (h₀ : σ i₀ = 1 ∨ σ i₀ = -1) :
    ∃ k' : ℤ, IsBergeParameter (num l) k' ∧
      (num l ∣ k' - homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ ∨
        num l ∣ k' + homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ ∨
        num l ∣ k' * homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ - 1 ∨
        num l ∣ k' * homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ + 1) := by
  have hmap : (perp σ).map (f : (Fin (n + 1) → ℤ) →ₗ[ℤ] (Fin (n + 1) → ℤ)) = perp (f σ) := by
    ext z
    rw [Submodule.mem_map_equiv, mem_perp, mem_perp, ← hf (f.symm z), f.apply_symm_apply]
  set e : perp σ ≃ₗ[ℤ] perp (f σ) := LinearEquiv.ofSubmodules f _ _ hmap
  have hspan' : Submodule.span ℤ (Set.range (e ∘ w)) = ⊤ := by
    rw [Set.range_comp]
    change Submodule.span ℤ ((e : perp σ →ₗ[ℤ] perp (f σ)) '' Set.range w) = ⊤
    rw [Submodule.span_image, hspan, Submodule.map_top, LinearEquiv.range]
  have hw' : ∀ i j, perpForm (f σ) (e (w i)) (e (w j)) = chainMatrix l i j := fun i j => by
    rw [← hw, perpForm_apply, perpForm_apply]
    exact hf _ _
  -- the weighted sum is `± k σ` modulo the numerator, and so is its image
  have hdvd := dvd_weightedVertexSum_sub hl w hspan hw h₀
  choose y hy using hdvd
  set k := homologyClass l.get (fun i => (w i : Fin (n + 1) → ℤ)) i₀ with hk
  have hX : weightedVertexSum l.get (fun i => (w i : Fin (n + 1) → ℤ)) =
      (σ i₀ * k) • σ + num l • y :=
    funext fun j => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination hy j
  have hk' : homologyClass l.get (fun i => ((e (w i) : perp (f σ)) : Fin (n + 1) → ℤ)) 0 =
      σ i₀ * k + num l * f y 0 := by
    have := congrArg (fun v => f v 0) hX
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h.zero_eq,
      mul_one] at this
    rw [← this, homologyClass, weightedVertexSum, weightedVertexSum, map_sum]
    simp only [map_smul]
    rfl
  obtain ⟨k', hk'p, hcase⟩ :=
    exists_isBergeParameter_of_chain h hl (e ∘ w) hspan' hw'
  simp only [Function.comp_apply, hk'] at hcase
  refine ⟨k', hk'p, ?_⟩
  rcases h₀ with hs | hs <;> rw [hs] at hcase <;>
    rcases hcase with ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩ | ⟨t, ht⟩
  · exact Or.inl ⟨t + f y 0, by linear_combination ht⟩
  · exact Or.inr (Or.inl ⟨t - f y 0, by linear_combination ht⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t - k' * f y 0, by linear_combination ht⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨t - k' * f y 0, by linear_combination ht⟩))
  · exact Or.inr (Or.inl ⟨t + f y 0, by linear_combination ht⟩)
  · exact Or.inl ⟨t - f y 0, by linear_combination ht⟩
  · exact Or.inr (Or.inr (Or.inr ⟨-t + k' * f y 0, by linear_combination -ht⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨-t + k' * f y 0, by linear_combination -ht⟩))

/-- A vector without zero entries whose absolute values make change is taken to a changemaker by
an orthogonal map, the signed permutation that sorts the absolute values. -/
theorem exists_dotProduct_equiv_isChangemaker (hne : ∀ i, σ i ≠ 0)
    (hchange : ∀ k : ℕ, k ≤ ∑ i, (σ i).natAbs →
      ∃ A : Finset (Fin (n + 1)), ∑ i ∈ A, (σ i).natAbs = k) :
    ∃ f : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ),
      (∀ x y, f x ⬝ᵥ f y = x ⬝ᵥ y) ∧ IsChangemaker (f σ) ∧ ∑ i, f σ i = ∑ i, |σ i| := by
  set π := Tuple.sort fun i => |σ i|
  let s : Fin (n + 1) → ℤ := fun i => Int.sign (σ (π i))
  have hs : ∀ i, s i * s i = 1 := fun i => by
    rcases lt_or_gt_of_ne (hne (π i)) with h | h <;>
      simp [s, Int.sign_eq_one_of_pos, Int.sign_eq_neg_one_of_neg, h]
  let f : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ) :=
    { toFun := fun z i => s i * z (π i)
      map_add' := fun x y => funext fun i => mul_add _ _ _
      map_smul' := fun c x => funext fun i => by simp [mul_left_comm]
      invFun := fun z i => s (π.symm i) * z (π.symm i)
      left_inv := fun z => funext fun i => by simp [← mul_assoc, hs]
      right_inv := fun z => funext fun i => by simp [← mul_assoc, hs] }
  have hfσ : f σ = fun i => |σ (π i)| := funext fun i => Int.sign_mul_self_eq_abs _
  refine ⟨f, fun x y => ?_, hfσ ▸ isChangemaker_abs_sort hne hchange, ?_⟩
  · rw [dotProduct, dotProduct, ← Equiv.sum_comp π fun i => x i * y i]
    exact Finset.sum_congr rfl fun i _ => by
      change s i * x (π i) * (s i * y (π i)) = x (π i) * y (π i)
      rw [show s i * x (π i) * (s i * y (π i)) = s i * s i * (x (π i) * y (π i)) by ring, hs,
        one_mul]
  · rw [hfσ]
    exact Equiv.sum_comp π fun i => |σ i|

end FloerLinks.Greene
