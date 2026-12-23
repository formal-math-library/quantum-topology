/-
The modified knot Floer complex over a ring of series in one variable.
-/
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.FurtherNotions.Upsilon.LevelClass
import Canon.FurtherNotions.Agreement.ModifiedComplex

/-!
# The modified knot Floer complex

The `t`-modified complex counts the disks with `v ^ ((2 - t) n_w(φ) + t n_z(φ))` in a ring of series
in `v`.  The gradings determine both multiplicities of a disk that counts, so its entries are those
of `CF⁻` at `U = 1` with powers of `v` given by the gradings `M - t A`.

## Main definitions

* `FurtherNotions.Upsilon.PathLaws a b w z J M A`: the laws of the complex of a generic path.

## Main results

* `FurtherNotions.Upsilon.PathLaws.substitute_single_apply`: the entries of the differential over a
  ring of series.
* `FurtherNotions.Upsilon.PathLaws.substitute_comp_self`: its square is zero.
* `FurtherNotions.Upsilon.PathLaws.isLeast_hasClassBelow_iff_isGreatest`: the least level with a class
  and the greatest degree of a class that no power of `v` kills.
-/

open HeegaardFloer KnotFloer MvPolynomial FurtherNotions.IsUpsilonOfComplex
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.Upsilon

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {R : Type*} [CommRing R] [Algebra (ZMod 2) R] {a b : Fin d → Set S} {w z : S}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The count of disks depends only on the truth of the predicate at the classes of index one that
have a disk. -/
theorem diskCount_congr {x y : SymmetricProductSpace S d}
    {P P' : WhitneyClass (torus a) (torus b) x y → Prop}
    (h : ∀ φ, IsMaslovIndex a b φ 1 →
      (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty → (P φ ↔ P' φ)) :
    diskCount SymmetricProductSpace.mk a b J x y P =
      diskCount SymmetricProductSpace.mk a b J x y P' := by
  classical
  refine finsum_congr fun φ => ?_
  by_cases hφ : HasClassMaslovIndex SymmetricProductSpace.mk a b φ 1
  · rcases (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).eq_empty_or_nonempty
      with h0 | h0
    · have : (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus.model SymmetricProductSpace.mk a)
        (torus.model SymmetricProductSpace.mk b) x y φ).ncard = 0 := by
        rw [← Set.ncard_empty]; exact congrArg Set.ncard h0
      simp [this]
    · exact if_congr (and_congr_right fun _ => h φ hφ h0) rfl rfl
  · rw [if_neg fun h => hφ h.1, if_neg fun h => hφ h.1]

variable {M : ↥(torus a ∩ torus b) → ℤ} {A : ↥(torus a ∩ torus b) → Fin 1 → ℚ}

variable (a b w z J M A) in
/-- What holds for the complex of a generic path with its normalised gradings `M` and `A`. -/
structure PathLaws : Prop where
  /-- There are finitely many generators. -/
  finite : Finite ↥(torus a ∩ torus b)
  /-- The gradings are normalised. -/
  isGrading : IsGrading a b (fun _ : Fin 1 => w) (fun _ : Fin 1 => z) J id M A
  /-- A class with a holomorphic disk has one multiplicity at `z`, and it is not negative. -/
  multiplicity : ∀ (x y : SymmetricProductSpace S d) (φ : WhitneyClass (torus a) (torus b) x y),
    (unparametrizedModuli 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x y φ).Nonempty →
      ∃ n : ℕ, ∀ m, HasClassMultiplicity SymmetricProductSpace.mk a b z φ m ↔ m = n
  /-- The square of the differential is zero. -/
  comp_self : minusDifferential a b (fun _ : Fin 1 => w) J ∘ₗ
    minusDifferential a b (fun _ : Fin 1 => w) J = 0
  /-- At `U = 0` the complex has the homology of the sphere. -/
  isSphereHomology : IsKnotFilteredComplex.IsSphereHomology
    (FloerAnalysis.constantPart (minusDifferential a b (fun _ : Fin 1 => w) J)) M
  /-- The Alexander gradings differ by integers. -/
  exists_int : ∀ x y, ∃ n : ℤ, A x 0 - A y 0 = n

namespace PathLaws

variable (hp : PathLaws a b w z J M A)

include hp in
/-- **The entries of the two differentials** are monomials with one coefficient, and the gradings
give the exponents. -/
theorem exists_monomial (x y : ↥(torus a ∩ torus b)) : ∃ (c : ZMod 2) (k : Fin 2 →₀ ℕ),
    minusDifferential a b ![w, z] J (Finsupp.single x 1) y = monomial k c ∧
    minusDifferential a b (fun _ : Fin 1 => w) J (Finsupp.single x 1) y =
      monomial (Finsupp.single 0 (k 0)) c ∧
    (c ≠ 0 → M y - M x + 1 = 2 * k 0 ∧ A x 0 - A y 0 = k 1 - k 0) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk a ∩
      torus.model SymmetricProductSpace.mk b) := hp.finite
  obtain ⟨hM, hA, -⟩ := hp.isGrading
  set c₂ : (Fin 2 →₀ ℕ) → ZMod 2 := fun k =>
    diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
        ∀ i n, HasClassMultiplicity SymmetricProductSpace.mk a b (![w, z] i) φ n ↔ n = k i with hc₂
  set c₁ : (Fin 1 →₀ ℕ) → ZMod 2 := fun k =>
    diskCount SymmetricProductSpace.mk a b J (x : SymmetricProductSpace S d) y fun φ =>
      (∀ μ, HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 1) ∧
        ∀ (i : Fin 1) n, HasClassMultiplicity SymmetricProductSpace.mk a b
          ((fun _ : Fin 1 => w) i) φ n ↔ n = k i with hc₁
  have h2 : minusDifferential a b ![w, z] J (Finsupp.single x 1) y =
      ∑ᶠ k, monomial k (c₂ k) := FloerAnalysis.MinusDifferential.single_apply x y
  have h1 : minusDifferential a b (fun _ : Fin 1 => w) J (Finsupp.single x 1) y =
      ∑ᶠ k, monomial k (c₁ k) := FloerAnalysis.MinusDifferential.single_apply x y
  rw [h1, h2]
  -- the drops of the gradings along a class of index one
  have hgr : ∀ (φ : WhitneyClass (torus a) (torus b) (x : SymmetricProductSpace S d) y) (n l : ℤ),
      IsMaslovIndex a b φ 1 → HasClassMultiplicity SymmetricProductSpace.mk a b w φ n →
      HasClassMultiplicity SymmetricProductSpace.mk a b z φ l →
        M y - M x + 1 = 2 * n ∧ A x 0 - A y 0 = l - n := fun φ n l hφ hn hl => by
    have h3 := hM x y φ 1 (fun _ => n) hφ fun _ => hn
    have h4 := hA x y φ 0 (fun _ => n) (fun _ => l) (fun _ _ => hn) fun _ _ => hl
    simp only [maslovDifference, Fin.sum_univ_one] at h3
    simp only [alexanderDifference, id, Subsingleton.elim _ (0 : Fin 1), Finset.filter_true,
      Fin.sum_univ_one] at h4
    exact ⟨by omega, h4⟩
  have hc₂k : ∀ k, c₂ k ≠ 0 → M y - M x + 1 = 2 * k 0 ∧ A x 0 - A y 0 = k 1 - k 0 := fun k hk => by
    obtain ⟨φ, hφ, ⟨-, hk⟩, -⟩ := FloerAnalysis.HatDifferential.exists_class_of_diskCount_ne_zero hk
    exact_mod_cast hgr φ (k 0) (k 1) hφ ((hk 0 _).2 rfl) ((hk 1 _).2 rfl)
  have heq : ∀ k : Fin 2 →₀ ℕ, M y - M x + 1 = 2 * k 0 → A x 0 - A y 0 = k 1 - k 0 →
      c₁ (Finsupp.single 0 (k 0)) = c₂ k := fun k hk0 hk1 => by
    refine diskCount_congr fun φ hφ hne => and_congr_right fun _ => ⟨fun h => ?_, fun h i n => ?_⟩
    · obtain ⟨l, hl⟩ := hp.multiplicity _ _ φ hne
      have hw : ∀ n, HasClassMultiplicity SymmetricProductSpace.mk a b w φ n ↔ n = k 0 :=
        fun n => by simpa using h 0 n
      have hlk : (l : ℤ) = k 1 := by
        have := (hgr φ (k 0) l hφ ((hw _).2 rfl) ((hl _).2 rfl)).2
        rw [hk1] at this
        exact_mod_cast (sub_left_inj.1 this).symm
      refine Fin.forall_fin_two.2 ⟨hw, fun n => ?_⟩
      rw [← hlk]
      exact hl n
    · simpa [Subsingleton.elim i 0] using h 0 n
  have hex : ∀ m, c₁ m ≠ 0 → ∃ k : Fin 2 →₀ ℕ, c₂ k ≠ 0 ∧ m = Finsupp.single 0 (k 0) :=
    fun m hm => by
      obtain ⟨φ, hφ, ⟨-, hk⟩, hne⟩ :=
        FloerAnalysis.HatDifferential.exists_class_of_diskCount_ne_zero hm
      obtain ⟨l, hl⟩ := hp.multiplicity _ _ φ hne
      obtain ⟨h3, h4⟩ := hgr φ (m 0) l hφ ((hk 0 _).2 rfl) ((hl _).2 rfl)
      have hm0 : m = Finsupp.single 0 (m 0) := Finsupp.unique_ext (by simp)
      refine ⟨Finsupp.equivFunOnFinite.symm ![m 0, l], ?_, hm0⟩
      rw [← heq _ (by exact_mod_cast h3) (by exact_mod_cast h4)]
      exact hm0 ▸ hm
  by_cases h : ∃ k, c₂ k ≠ 0
  · obtain ⟨k, hk⟩ := h
    obtain ⟨h3, h4⟩ := hc₂k k hk
    have huniq : ∀ k', c₂ k' ≠ 0 → k' = k := fun k' hk' => by
      obtain ⟨h5, h6⟩ := hc₂k k' hk'
      have h7 : k' 0 = k 0 := by omega
      rw [h4, h7, sub_left_inj] at h6
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h7, by exact_mod_cast h6.symm⟩)
    refine ⟨c₂ k, k, finsum_eq_single _ k fun k' hk' => ?_, ?_, fun _ => ⟨h3, h4⟩⟩
    · rw [of_not_not fun h => hk' (huniq k' h), map_zero]
    · rw [← heq k h3 h4]
      refine finsum_eq_single _ _ fun m hm => ?_
      have h0 : c₁ m = 0 := of_not_not fun h => by
        obtain ⟨k', hk', rfl⟩ := hex m h
        exact hm (by rw [huniq k' hk'])
      rw [h0, map_zero]
  · push Not at h
    have h' : ∀ m, c₁ m = 0 := fun m => of_not_not fun hm => by
      obtain ⟨k, hk, -⟩ := hex m hm
      exact hk (h k)
    exact ⟨0, 0, by simp [h], by simp [h'], fun h => absurd rfl h⟩

variable {T : SeriesRing R} {t : ℝ}

include hp in
/-- **The entries of the modified differential** over a ring of series in `v`. -/
theorem substitute_single_apply (ht : t ∈ T.exponents) (ht2 : 2 - t ∈ T.exponents)
    (x y : ↥(torus a ∩ torus b)) :
    substitute (minusDifferential a b ![w, z] J) (T.v (2 - t)) (T.v t) (Finsupp.single x 1) y =
        atOne (minusDifferential a b (fun _ : Fin 1 => w) J) (Finsupp.single x 1) y •
          T.v ((M y - t * A y 0) - (M x - t * A x 0) + 1) ∧
      (atOne (minusDifferential a b (fun _ : Fin 1 => w) J) (Finsupp.single x 1) y ≠ 0 →
        (M y - t * A y 0) - (M x - t * A x 0) + 1 ∈ T.exponents) := by
  obtain ⟨c, k, h2, h1, hk⟩ := hp.exists_monomial x y
  rw [substitute, Finsupp.linearCombination_single, one_smul, Finsupp.mapRange_apply, h2,
    atOne_single_apply, h1, aeval_monomial, eval_monomial]
  by_cases hc : c = 0
  · simp [hc]
  · obtain ⟨h3, h4⟩ := hk hc
    have h5 : (M y : ℝ) - M x + 1 = 2 * k 0 := by exact_mod_cast h3
    have h6 : (A x 0 : ℝ) - A y 0 = k 1 - k 0 := by exact_mod_cast h4
    have h7 : ∀ {α : ℝ} (_ : α ∈ T.exponents) (i : ℕ), i * α ∈ T.exponents := fun hα i => by
      simpa using nsmul_mem hα i
    have h8 : (M y - t * A y 0) - (M x - t * A x 0) + 1 = k 0 * (2 - t) + k 1 * t := by
      linear_combination h5 + t * h6
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two, Algebra.smul_def, h8]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, Finsupp.prod_fun_one, mul_one]
    rw [T.v_pow ht2, T.v_pow ht, T.v_mul_v (h7 ht2 _) (h7 ht _)]
    exact ⟨rfl, fun _ => add_mem (h7 ht2 _) (h7 ht _)⟩

include hp in
/-- The square of the modified differential is zero. -/
theorem substitute_comp_self (ht : t ∈ T.exponents) (ht2 : 2 - t ∈ T.exponents) :
    substitute (minusDifferential a b ![w, z] J) (T.v (2 - t)) (T.v t) ∘ₗ
      substitute (minusDifferential a b ![w, z] J) (T.v (2 - t)) (T.v t) = 0 :=
  comp_self_eq_zero (fun x y => (hp.substitute_single_apply ht ht2 x y).1)
    (fun x y => (hp.substitute_single_apply ht ht2 x y).2) (atOne_comp_self hp.comp_self)

include hp in
/-- **The least level and the greatest degree** for the complex of a path: the least level of `t`
with a class of grading zero is minus half the greatest degree, in the grading `M - t A`, of a cycle
of the `t`-modified complex whose class no power of `v` kills. -/
theorem isLeast_hasClassBelow_iff_isGreatest (ht : 0 ≤ t) (ht2 : t ≤ 2)
    (hT : ∀ i j : ℤ, 0 ≤ i + j * t → i + j * t ∈ T.exponents) (f : ℝ) :
    IsLeast {s | IsUpsilon.HasClassBelow (minusDifferential a b (fun _ : Fin 1 => w) J) M A t s}
        (-f / 2) ↔
      IsGreatest {g | ∃ c, IsHomogeneous T (fun x => M x - t * A x 0) g c ∧
        substitute (minusDifferential a b ![w, z] J) (T.v (2 - t)) (T.v t) c = 0 ∧
        ∀ n : ℕ, T.v n • c ∉ LinearMap.range
          (substitute (minusDifferential a b ![w, z] J) (T.v (2 - t)) (T.v t))} f := by
  have := hp.finite
  have h1 : t ∈ T.exponents := by simpa using hT 0 1 (by simpa using ht)
  have h2 : 2 - t ∈ T.exponents := by
    simpa [sub_eq_add_neg] using hT 2 (-1) (by push_cast; linarith)
  refine isLeast_hasClassBelow_iff (fun x y k hk => ?_) hp.comp_self hp.isSphereHomology
    (fun _ => rfl) (fun x y n h => ?_) (fun x y => (hp.substitute_single_apply h1 h2 x y).1)
    fun x y hxy => T.nonneg _ ((hp.substitute_single_apply h1 h2 x y).2 hxy)
  · exact IsUpsilon.mem_maslovPiece_iff.1
      (FloerAnalysis.Grid.minusDifferential_single_mem hp.isGrading.1 x) y k hk
  · obtain ⟨l, hl⟩ := hp.exists_int x y
    have h3 : (A x 0 : ℝ) - A y 0 = l := by exact_mod_cast hl
    have h4 : (M x - t * A x 0) - (M y - t * A y 0) + n =
        ((M x - M y + n : ℤ) : ℝ) + (-l : ℤ) * t := by
      push_cast
      linear_combination -t * h3
    rw [h4] at h ⊢
    exact hT _ _ h

end PathLaws

end FurtherNotions.Upsilon
