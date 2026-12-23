/-
Lemmas only: the class of a linear changemaker lattice, from light vertex bases.
-/
import Canon.Lemmas.FloerLinks.Greene.ChainClass
import Canon.Lemmas.FloerLinks.Greene.GluedLattice
import Canon.Lemmas.Greene.EmbeddingEquality
import Canon.Lemmas.FurtherProofs.VertexBasis.LinearChangemaker

/-!
# The Berge parameter of torsion coefficients

A chain that spans the lattice orthogonal to a changemaker has its class, up to sign and inversion,
on the Berge list.  If the torsion coefficients of a linear lattice are not negative, one of them
vanishes, and if they fall like those of a knot, the glue of the lattice has its class on the list.
The vertex bases are those of `FurtherProofs.VertexBasis`.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_latticeTorsion_eq_zero`
* `FurtherProofs.LensSpaceIntegral.exists_isBergeParameter_of_latticeTorsion`
-/

namespace FurtherProofs.LensSpaceIntegral

open Matrix FloerLinks.Greene _root_.Greene

section Chain

open Finset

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
  obtain ⟨xs, hb, hk⟩ := VertexBasis.hasBergeBasis ⟨_, f, hf⟩ h fun p hp hpl hg => by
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

end Chain

variable {l : List ℤ} {p : ℕ} {m t a u : ℤ} (hl : ∀ x ∈ l, (2 : ℤ) ≤ x) (hp : num l = p)
  (hp2 : 2 ≤ p) (hm : m ^ 2 + den l = p * t) (ha : m * a - 1 = p * u)
  (hT : ∀ i, 0 ≤ latticeTorsion l p m t i)

include hl hp hp2 hm ha hT in
/-- **A vanishing torsion coefficient.** -/
theorem exists_latticeTorsion_eq_zero : ∃ i, latticeTorsion l p m t i = 0 := by
  obtain ⟨σ, w, hσ, hgram, -, hg⟩ := exists_perp_embedding hl hp hm ha hp2 hT
  set c : Fin (l.length + 1) → ℤ := fun _ => 1
  -- the class of the vector of ones
  set s := c ⬝ᵥ σ
  have hev : Even (s + p) := by
    rw [← hσ, show s + σ ⬝ᵥ σ = ∑ j, (σ j + σ j * σ j) by
      simp [s, c, dotProduct, Finset.sum_add_distrib]]
    exact Finset.even_sum _ fun j _ => by
      simpa [mul_add, add_comm] using Int.even_mul_succ_self (σ j)
  obtain ⟨i, hi⟩ : ∃ i, s = p + 2 * i :=
    ⟨(s - p) / 2, by rw [Int.even_iff] at hev; omega⟩
  refine ⟨i, le_antisymm ?_ (hT i)⟩
  have hle := (hg i).2 ⟨c, fun _ => odd_one, by rw [← hi], rfl⟩
  have hdet : (Matrix.of fun j k => perpForm σ (w j) (w k)).det = σ ⬝ᵥ σ := by
    rw [hgram, det_chainMatrix, hσ, hp]
  rw [dotProduct_gram_inv_mulVec hdet (by rw [hσ]; omega) c, hσ] at hle
  rw [show c ⬝ᵥ c = (l.length : ℤ) + 1 by simp [c, dotProduct]] at hle
  rw [latticeTorsion, slopeShift]
  set r := i % (p : ℤ) with hr
  have h0 := Int.emod_nonneg i (show (p : ℤ) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos i (show (0 : ℤ) < p by omega)
  have hrs : (2 * r - (p : ℤ)) ^ 2 ≤ s ^ 2 := by
    set k := i / (p : ℤ) + 1 with hk
    have hsr : s = 2 * r - p + 2 * p * k := by
      have := Int.emod_add_mul_ediv i (p : ℤ)
      linear_combination hi - 2 * this
    refine sq_le_sq.2 ?_
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      rw [abs_of_neg (by nlinarith : s < 0), abs_le]
      constructor <;> nlinarith
    · simp [hsr, hk0]
    · have : (p : ℤ) ≤ p * k := by nlinarith
      rw [abs_of_nonneg (by nlinarith : 0 ≤ s), abs_le]
      constructor <;> nlinarith
  have hrs' : (2 * (r : ℚ) - p) ^ 2 / p ≤ (s : ℚ) ^ 2 / p :=
    div_le_div_of_nonneg_right (by exact_mod_cast hrs) (Nat.cast_nonneg p)
  push_cast at hle
  linarith

include hl hp hp2 hm ha hT in
/-- **The class is on the list.**  If the torsion coefficients are `V` on `[0, p/2]` for a
decreasing `V`, the class of the glue is a Berge parameter up to sign and inversion. -/
theorem exists_isBergeParameter_of_latticeTorsion {V : ℕ → ℕ} {g : ℕ} (hV : Antitone V)
    (hg : IsLeast {i | V i = 0} g)
    (hVT : ∀ i : ℕ, 2 * i ≤ p → latticeTorsion l p m t i = V i) :
    ∃ k : ℤ, IsBergeParameter p k ∧
      ((p : ℤ) ∣ k - a ∨ (p : ℤ) ∣ k + a ∨ (p : ℤ) ∣ k * a - 1 ∨ (p : ℤ) ∣ k * a + 1) := by
  classical
  obtain ⟨σ, w, hσ, hgram, hdvd, hgr⟩ := exists_perp_embedding hl hp hm ha hp2 hT
  have hdet : (Matrix.of fun i j => perpForm σ (w i) (w j)).det = σ ⬝ᵥ σ := by
    rw [hgram, det_chainMatrix, hσ, hp]
  have hw : ∀ i j, perpForm σ (w i) (w j) = chainMatrix l i j := fun i j => by
    rw [← hgram]; rfl
  have hd : ∀ i : ℕ, 2 * i ≤ p → IsGreatest {r : ℚ | ∃ c : Fin (l.length + 1) → ℤ,
      (∀ j, Odd (c j)) ∧ c ⬝ᵥ σ ≡ (p : ℤ) + 2 * i [ZMOD 2 * p] ∧
      r = ((l.length : ℚ) - restrictedSquare w c) / 4}
      (((2 * (i : ℚ) - p) ^ 2 / p - 1) / 4 - 2 * V i) := fun i hi => by
    convert hgr i using 1
    have h := hVT i hi
    rw [latticeTorsion, slopeShift_eq (by omega) (by omega)] at h
    push_cast at h
    linarith
  have hnorm : ∑ i, σ i ^ 2 = (p : ℤ) := hσ ▸ Finset.sum_congr rfl fun i _ => sq (σ i)
  have hshort : ∀ i : ℕ, 2 * i ≤ p →
      ((∃ c : Fin (l.length + 1) → ℤ, (∀ j, c j = 1 ∨ c j = -1) ∧
        ∑ j, c j * σ j ≡ (p : ℤ) + 2 * i [ZMOD 2 * p]) ↔ g ≤ i) := fun i hi =>
    (exists_short_iff_of_isLeast
      (isLeast_norm_of_isGreatest_shift hdet hσ (by omega) hi (hd i hi))).trans
      ⟨fun h => hg.2 h, fun h => Nat.le_zero.1 ((hV h).trans hg.1.le)⟩
  have hone : ∀ x ∈ Submodule.span ℤ (Set.range w), perpForm σ x x ≠ 1 := by
    set S := Submodule.span ℤ (Set.range w) with hS
    let v : Fin l.length → S := fun i => ⟨w i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hv : Submodule.span ℤ (Set.range v) = ⊤ := by
      refine Submodule.map_injective_of_injective S.injective_subtype ?_
      rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
      exact hS.symm
    obtain ⟨e, he, -⟩ := LinearLatticeData.exists_isometry_of_chain
      (B := (perpForm σ).compl₁₂ S.subtype S.subtype) hl v hv fun i j => hw i j
    intro x hx h
    have h2 : (LinearLatticeData.ofString l).form (e ⟨x, hx⟩) (e ⟨x, hx⟩) = 1 := by
      rw [he]; exact h
    have hne : e ⟨x, hx⟩ ≠ 0 := fun h0 => by simp [h0] at h2
    have := LinearLatticeData.two_le_form_self hne
    omega
  have hchange : ∀ k : ℕ, k ≤ ∑ i, (σ i).natAbs →
      ∃ A : Finset (Fin (l.length + 1)), ∑ i ∈ A, (σ i).natAbs = k :=
    fun k hk => exists_subset_sum_natAbs_eq hnorm hshort hk
  obtain ⟨htop, -⟩ := exists_isChangemaker_of_correctionTerms hdet hone hσ (by omega) hV hg hd
  have hne := ne_zero_of_forall_ne_one (σ := σ) fun x => hone x (htop ▸ Submodule.mem_top)
  obtain ⟨f, hf, hcm, -⟩ := exists_dotProduct_equiv_isChangemaker hne hchange
  obtain ⟨A, hA⟩ := hchange 1 ((Nat.one_le_iff_ne_zero.2 (by simpa using hne 0)).trans
    (Finset.single_le_sum (f := fun i => (σ i).natAbs) (fun i _ => Nat.zero_le _)
      (Finset.mem_univ 0)))
  obtain ⟨i₀, hi₀, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show ∑ i ∈ A, (σ i).natAbs ≠ 0 by omega)
  have h₀ : σ i₀ = 1 ∨ σ i₀ = -1 := by
    have := hA ▸ Finset.single_le_sum (f := fun i => (σ i).natAbs) (fun i _ => Nat.zero_le _) hi₀
    have := hne i₀
    omega
  obtain ⟨k, hk, hcase⟩ := exists_isBergeParameter_of_chain_map f hf hcm hl w htop hw h₀
  rw [hp] at hk hcase
  refine ⟨k, hk, ?_⟩
  obtain ⟨c, hc⟩ := hdvd i₀
  rw [← homologyClass] at hc
  set X := homologyClass l.get (fun i => (w i : Fin (l.length + 1) → ℤ)) i₀
  have hν := mul_gluedNorm (l := l) hm ha
  -- the class read in the lattice is the class of the glue up to sign
  obtain ⟨d, hd'⟩ : (p : ℤ) ∣ X + σ i₀ * a :=
    ⟨gluedNorm p t a u * X + a * c, by linear_combination a * hc - X * hν⟩
  rcases h₀ with hs | hs <;> rw [hs] at hd' <;>
    rcases hcase with ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩ | ⟨e, he⟩
  · exact Or.inr (Or.inl ⟨e + d, by linear_combination he + hd'⟩)
  · exact Or.inl ⟨e - d, by linear_combination he - hd'⟩
  · exact Or.inr (Or.inr (Or.inr ⟨k * d - e, by linear_combination k * hd' - he⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨k * d - e, by linear_combination k * hd' - he⟩))
  · exact Or.inl ⟨e + d, by linear_combination he + hd'⟩
  · exact Or.inr (Or.inl ⟨e - d, by linear_combination he - hd'⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨e - k * d, by linear_combination he - k * hd'⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨e - k * d, by linear_combination he - k * hd'⟩))

end FurtherProofs.LensSpaceIntegral
