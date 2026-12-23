/-
A chain map given by coefficients between blocks of generators, on the infinity complexes.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.SpinBlocks
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws

/-!
# Entries of chain maps between blocks

Let coefficients between two sets of generators be an identity of convolutions with the
differentials and let the differentials keep two subsets, as they keep the generators of one
`Spin^c` structure.  Then the entries between the subsets commute with the differentials on the
infinity complexes, as soon as between two of their generators finitely many multiplicities count.

## Main results

* `FloerTheory.NegativeDefinite.levelMap_infinity_block_comm`: the entries are chain maps.
-/

open HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {R : Type*} [CommRing R] {G G' G'' : Type*}

/-- A convolution is restricted to blocks when one of the factors does not leave the middle
block. -/
theorem convolve_subtype [Finite G'] {a : G → G' → ℤ → R} {b : G' → G'' → ℤ → R} {A : Set G}
    {B : Set G'} {C : Set G''}
    (h : ∀ x ∈ A, ∀ y, ∀ z ∈ C, y ∉ B → (∀ k, a x y k = 0) ∨ ∀ k, b y z k = 0) (x : A) (z : C)
    (n : ℤ) :
    convolve (fun (x : A) (y : B) => a x y) (fun (y : B) (z : C) => b y z) x z n =
      convolve a b x z n := by
  classical
  have := Fintype.ofFinite G'
  simp only [convolve, finsum_eq_sum_of_fintype]
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ B)) (by simp)
    fun y => ∑ k ∈ Finset.Icc 0 n, a x y k * b y z (n - k)]
  refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => Finset.sum_eq_zero fun k _ => ?_
  rcases h x x.2 y z z.2 (by simpa using hy) with h' | h' <;> simp [h']

/-- Finitely many multiplicities count in a convolution when they do in its factors. -/
theorem finite_convolve [Finite G'] {a : G → G' → ℤ → R} {b : G' → G'' → ℤ → R} (x : G) (z : G'')
    (ha : ∀ y, {n | a x y n ≠ 0}.Finite) (hb : ∀ y, {n | b y z n ≠ 0}.Finite) :
    {n | convolve a b x z n ≠ 0}.Finite := by
  refine (Set.finite_iUnion fun y => (ha y).image2 (· + ·) (hb y)).subset fun n hn => ?_
  obtain ⟨y, hy⟩ : ∃ y, ∑ k ∈ Finset.Icc 0 n, a x y k * b y z (n - k) ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hn (finsum_eq_zero_of_forall_eq_zero hno)
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hy
  exact Set.mem_iUnion.2 ⟨y, k, left_ne_zero_of_mul hk, n - k, right_ne_zero_of_mul hk,
    add_sub_cancel k n⟩

/-- **The entries between blocks are chain maps of the infinity complexes.** -/
theorem levelMap_infinity_block_comm [Finite G] [Finite G'] {c : G → G → ℤ → R}
    {c' : G' → G' → ℤ → R} {ψ : G → G' → ℤ → R} {A : Set G} {B : Set G'}
    (hc : ∀ x y n, n < 0 → c x y n = 0) (hc' : ∀ x y n, n < 0 → c' x y n = 0)
    (hψ : ∀ x y n, n < 0 → ψ x y n = 0)
    (hA : ∀ x y n, c x y n ≠ 0 → x ∈ A → y ∈ A) (hB : ∀ x y n, c' x y n ≠ 0 → y ∈ B → x ∈ B)
    (hcf : ∀ x ∈ A, ∀ y ∈ A, {n | c x y n ≠ 0}.Finite)
    (hc'f : ∀ x ∈ B, ∀ y ∈ B, {n | c' x y n ≠ 0}.Finite)
    (hψf : ∀ x ∈ A, ∀ y ∈ B, {n | ψ x y n ≠ 0}.Finite)
    (hcomm : convolve c ψ = convolve ψ c') (v : A × Flavour.infinity.levels →₀ R) :
    levelDifferential (fun x y : B => c' x y) Flavour.infinity.levels
        (levelMap (fun (x : A) (y : B) => ψ x y) Flavour.infinity.levels v) =
      levelMap (fun (x : A) (y : B) => ψ x y) Flavour.infinity.levels
        (levelDifferential (fun x y : A => c x y) Flavour.infinity.levels v) := by
  have := ordConnected_levels Flavour.infinity
  have f₁ : ∀ (x : A) (y : A), {n | c x y n ≠ 0}.Finite := fun x y => hcf x x.2 y y.2
  have f₂ : ∀ (x : B) (y : B), {n | c' x y n ≠ 0}.Finite := fun x y => hc'f x x.2 y y.2
  have f₃ : ∀ (x : A) (y : B), {n | ψ x y n ≠ 0}.Finite := fun x y => hψf x x.2 y y.2
  have e : convolve (fun (x : A) (y : B) => ψ x y) (fun x y : B => c' x y) =
      convolve (fun x y : A => c x y) (fun (x : A) (y : B) => ψ x y) := by
    funext x z n
    refine (convolve_subtype (fun _ _ y z hz hy => Or.inr fun k => ?_) x z n).trans
      ((congrFun (congrFun (congrFun hcomm.symm x.1) z.1) n).trans
        (convolve_subtype (fun x hx y _ _ hy => Or.inl fun k => ?_) x z n).symm)
    · exact not_not.1 fun h => hy (hB y z k h hz)
    · exact not_not.1 fun h => hy (hA x y k h hx)
  have s₁ := isSummable_of_finite f₁ Flavour.infinity.levels
  have s₂ := isSummable_of_finite f₂ Flavour.infinity.levels
  have s₃ := isSummable_of_finite f₃ Flavour.infinity.levels
  have h₁ := levelMap_comp (fun (x : A) (y : B) n hn => hψ x y n hn)
    (fun (x y : B) n hn => hc' x y n hn) s₃ s₂
    (isSummable_of_finite (fun x z => finite_convolve x z (f₃ x) fun y => f₂ y z) _)
  have h₂ := levelMap_comp (fun (x y : A) n hn => hc x y n hn)
    (fun (x : A) (y : B) n hn => hψ x y n hn) s₁ s₃
    (isSummable_of_finite (fun x z => finite_convolve x z (f₁ x) fun y => f₃ y z) _)
  exact LinearMap.congr_fun (h₁.trans ((congrArg (fun k => levelMap k _) e).trans h₂.symm)) v

end FloerTheory.NegativeDefinite

end
