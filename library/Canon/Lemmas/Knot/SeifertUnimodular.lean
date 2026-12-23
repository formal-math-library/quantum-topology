import Canon.Lemmas.Knot.SeifertSymplecticSystem
import Canon.Lemmas.Knot.SeifertJump
import Canon.Lemmas.Knot.SeifertForm
import Canon.Lemmas.Surface.TypeCompact
import Canon.Lemmas.Algebra.SymplecticGenerators
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# The Seifert form of a surface with one boundary circle is unimodular

Let `F` be a compact connected smooth surface in `ℝ³` of genus `g` with one boundary circle, and
`ν` a smooth field of unit vectors normal to `F`. Let `S` be the matrix of the linking numbers
`lk (a i, a j⁺)` of closed curves `a i` of `F`, whose classes form a basis of the first homology
of `F`, with their push-offs along `ν`. Then the basis has `2 g` elements and
`det (S - Sᵀ) = 1`: the antisymmetrised Seifert form is the intersection form of the surface.

The proof takes `2 g` smooth closed curves `α k`, `β k` of `F` that generate the first homology,
where `α k` and `β k` cross once, transversally, and all other pairs are disjoint. Exchanging
two disjoint curves does not change the linking number with the push-off, and exchanging two
curves that cross once changes it by `±1`. So in terms of these curves `S - Sᵀ` becomes a
standard symplectic matrix, up to signs, and the statement follows by linear algebra over the
integers.

## Main results

* `Knot.exists_eventually_pushOff_sub_eq_fromBlocks`: the antisymmetrised linking form of a
  family of curves crossing in pairs is a standard symplectic matrix, up to signs.
* `Knot.det_seifertMatrix_sub_transpose_of_curves`: `r = 2 g` and `det (S - Sᵀ) = 1` for a
  surface that carries `2 g` such curves generating its first homology.
* `Knot.det_seifertMatrix_sub_transpose`: `r = 2 g` and `det (S - Sᵀ) = 1`.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- If the classes of a finite family of elements generate the abelianisation of a group, every
element of the abelianisation, written additively, is an integer combination of them. -/
theorem exists_sum_zsmul_eq_of_closure_eq_top {G κ : Type*} [Group G] [Fintype κ]
    [DecidableEq κ] (γ : κ → G)
    (h : Subgroup.closure (Set.range fun x => Abelianization.of (γ x)) = ⊤)
    (m : Additive (Abelianization G)) :
    ∃ v : κ → ℤ, ∑ x, v x • Additive.ofMul (Abelianization.of (γ x)) = m := by
  have hm : Additive.toMul m ∈ Subgroup.closure (Set.range fun x => Abelianization.of (γ x)) := by
    rw [h]
    trivial
  suffices H : ∀ m' : Abelianization G,
      m' ∈ Subgroup.closure (Set.range fun x => Abelianization.of (γ x)) →
        ∃ v : κ → ℤ, ∑ x, v x • Additive.ofMul (Abelianization.of (γ x)) = Additive.ofMul m' from
    H _ hm
  intro m' hm'
  induction hm' using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨x, rfl⟩ := hy
    refine ⟨Pi.single x 1, ?_⟩
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [Pi.single_eq_of_ne hy]
    · intro hx
      exact absurd (Finset.mem_univ x) hx
  | one => exact ⟨0, by simp⟩
  | mul y z _ _ ihy ihz =>
    obtain ⟨v, hv⟩ := ihy
    obtain ⟨w, hw⟩ := ihz
    refine ⟨v + w, ?_⟩
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hv, hw]
    rfl
  | inv y _ ihy =>
    obtain ⟨v, hv⟩ := ihy
    refine ⟨-v, ?_⟩
    simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, hv]
    rfl

/-- **The antisymmetrised linking form of curves crossing in pairs.**  Let `α k`, `β k` be smooth
closed curves of a compact smooth surface `F` in `ℝ³` with a smooth field `ν` of unit normal
vectors, such that `α k` and `β k` meet for exactly one pair of parameters modulo `2π`, with
linearly independent velocities, and curves with different indices are disjoint.  Then there are
signs `σ k` such that for every small `ε > 0` the linking number of a curve of the family with
the push-off of another by `ε` along `ν`, minus the same with the two curves exchanged, is the
entry of the block matrix `(0, σ; -σ, 0)`. -/
theorem exists_eventually_pushOff_sub_eq_fromBlocks (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} {α β : Fin g → C(Circle, F)}
    (hαsm : ∀ k, ContDiff ℝ ∞ fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hβsm : ∀ k, ContDiff ℝ ∞ fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hcross : ∀ k, ∃ s₀ t₀ : ℝ,
      (α k (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t₀) ∧
      (∀ s t : ℝ, (α k (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t) →
        (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
      LinearIndependent ℝ
        ![deriv (fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
          deriv (fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀])
    (hdisj : ∀ k l, k ≠ l → ∀ z w,
      (α k z : EuclideanSpace ℝ (Fin 3)) ≠ α l w ∧ (α k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w ∧
        (β k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w) :
    ∃ σ : Fin g → ℤ, (∀ k, σ k = 1 ∨ σ k = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y,
      curveLinkingNumber (fun t => (Sum.elim α β x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (Sum.elim α β y (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) -
        curveLinkingNumber (fun t => (Sum.elim α β y (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          (IsSeifertMatrix.pushOff ν ε
            fun t => (Sum.elim α β x (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
          Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y := by
  classical
  set a' : Fin g ⊕ Fin g → C(Circle, F) := Sum.elim α β with ha'
  have hsm' : ∀ x, ContDiff ℝ ∞ fun t : ℝ => (a' x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    rintro (k | k)
    · exact hαsm k
    · exact hβsm k
  have hper : ∀ c : C(Circle, F), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := by
    intro c t
    show (c (Circle.exp (t + 2 * Real.pi)) : EuclideanSpace ℝ (Fin 3)) = c (Circle.exp t)
    rw [Circle.periodic_exp t]
  set lk : ℝ → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ := fun ε x y =>
    curveLinkingNumber (fun t => (a' x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (IsSeifertMatrix.pushOff ν ε fun t => (a' y (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    with hlkdef
  have hjump : ∀ k, ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      lk ε (Sum.inl k) (Sum.inr k) - lk ε (Sum.inr k) (Sum.inl k) = σ := by
    intro k
    obtain ⟨s₀, t₀, h0, honly, hli⟩ := hcross k
    exact eventually_curveLinkingNumber_pushOff_sub hF hint hedge hν hunit ho (hαsm k) (hβsm k)
      (hper _) (hper _) (fun t => (α k _).2) (fun t => (β k _).2) h0 honly hli
  choose σ hσ1 hσ2 using hjump
  have hcomm : ∀ x y, (∀ z w, (a' x z : EuclideanSpace ℝ (Fin 3)) ≠ a' y w) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), lk ε x y = lk ε y x := fun x y hxy =>
    eventually_curveLinkingNumber_pushOff_comm hF hint hedge hν hunit ho (hsm' x) (hsm' y)
      (hper _) (hper _) (fun t => (a' x _).2) (fun t => (a' y _).2) (fun s t => hxy _ _)
  refine ⟨σ, hσ1, Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun y => ?_⟩
  show ∀ᶠ ε in 𝓝[>] (0 : ℝ), lk ε x y - lk ε y x = _
  rcases x with k | k <;> rcases y with l | l
  · by_cases hkl : k = l
    · subst hkl
      exact Filter.Eventually.of_forall fun ε => by simp
    · filter_upwards [hcomm (Sum.inl k) (Sum.inl l) fun z w => (hdisj k l hkl z w).1] with ε hε
      simp [hε]
  · by_cases hkl : k = l
    · subst hkl
      filter_upwards [hσ2 k] with ε hε
      simpa using hε
    · filter_upwards [hcomm (Sum.inl k) (Sum.inr l) fun z w => (hdisj k l hkl z w).2.1]
        with ε hε
      simp [hε, Matrix.diagonal_apply_ne _ hkl]
  · by_cases hkl : k = l
    · subst hkl
      filter_upwards [hσ2 k] with ε hε
      simp [← hε]
    · filter_upwards [hcomm (Sum.inr k) (Sum.inl l)
        fun z w => ((hdisj l k (Ne.symm hkl) w z).2.1).symm] with ε hε
      simp [hε, Matrix.diagonal_apply_ne _ hkl]
  · by_cases hkl : k = l
    · subst hkl
      exact Filter.Eventually.of_forall fun ε => by simp
    · filter_upwards [hcomm (Sum.inr k) (Sum.inr l) fun z w => (hdisj k l hkl z w).2.2]
        with ε hε
      simp [hε]

/-- **The antisymmetrised Seifert form, from curves crossing in pairs.**  Let `F` be a compact
path-connected smooth surface in `ℝ³`, with boundary curve `C`, and `ν` a smooth field of unit
vectors normal to `F`.  Let `α k`, `β k`, `k < g`, be smooth closed curves of `F` such that `α k`
and `β k` meet for exactly one pair of parameters modulo `2π`, with linearly independent
velocities, curves with different indices are disjoint, and the classes of the curves generate
the abelianised fundamental group of `F`.  Let `a i` be smooth closed curves of `F` whose classes
form a basis of the abelianised fundamental group, and `S i j` the linking number of `a i` with
the push-off of `a j` by `ε` along `ν`, for small `ε > 0`.  Then the basis has `2 g` elements and
`S - Sᵀ` has determinant `1`. -/
theorem det_seifertMatrix_sub_transpose_of_curves [PathConnectedSpace F] (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} {α β : Fin g → C(Circle, F)}
    (hαsm : ∀ k, ContDiff ℝ ∞ fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hβsm : ∀ k, ContDiff ℝ ∞ fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hcross : ∀ k, ∃ s₀ t₀ : ℝ,
      (α k (Circle.exp s₀) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t₀) ∧
      (∀ s t : ℝ, (α k (Circle.exp s) : EuclideanSpace ℝ (Fin 3)) = β k (Circle.exp t) →
        (∃ m : ℤ, s = s₀ + m * (2 * Real.pi)) ∧ ∃ n : ℤ, t = t₀ + n * (2 * Real.pi)) ∧
      LinearIndependent ℝ
        ![deriv (fun t : ℝ => (α k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) s₀,
          deriv (fun t : ℝ => (β k (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) t₀])
    (hdisj : ∀ k l, k ≠ l → ∀ z w,
      (α k z : EuclideanSpace ℝ (Fin 3)) ≠ α l w ∧ (α k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w ∧
        (β k z : EuclideanSpace ℝ (Fin 3)) ≠ β l w)
    {x₀ : F}
    (hgen : ∀ γα γβ : Fin g → FundamentalGroup F x₀,
      (∀ k, FundamentalGroup.RepresentsLoop (γα k) (α k)) →
      (∀ k, FundamentalGroup.RepresentsLoop (γβ k) (β k)) →
        Subgroup.closure (Set.range (fun k => Abelianization.of (γα k)) ∪
          Set.range (fun k => Abelianization.of (γβ k))) = ⊤)
    {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    r = 2 * g ∧ (S - S.transpose).det = 1 := by
  classical
  choose γ hγ hbγ using hb
  choose γα hγα using fun k => FundamentalGroup.exists_representsLoop x₀ (α k)
  choose γβ hγβ using fun k => FundamentalGroup.exists_representsLoop x₀ (β k)
  -- the curves, their representatives and their classes, indexed by `Fin g ⊕ Fin g`
  set a' : Fin g ⊕ Fin g → C(Circle, F) := Sum.elim α β with ha'
  set g' : Fin g ⊕ Fin g → FundamentalGroup F x₀ := Sum.elim γα γβ with hg'
  have hrep' : ∀ x, FundamentalGroup.RepresentsLoop (g' x) (a' x) := by
    rintro (k | k)
    · exact hγα k
    · exact hγβ k
  have hsm' : ∀ x, ContDiff ℝ ∞ fun t : ℝ => (a' x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    rintro (k | k)
    · exact hαsm k
    · exact hβsm k
  set P : Matrix (Fin r) (Fin g ⊕ Fin g) ℤ :=
    fun j x => b.repr (Additive.ofMul (Abelianization.of (g' x))) j with hPdef
  -- the matrix of the family is `Pᵀ S P`
  have key := eventually_curveLinkingNumber_eq_sum hF hint hedge hν hunit ho a γ hγ hsm
    (fun i => a' (finSumFinEquiv.symm i)) (fun i => g' (finSumFinEquiv.symm i))
    (fun i => hrep' _) (fun i => hsm' _) (P.submatrix id finSumFinEquiv.symm) (fun i => by
      simp only [hPdef, ← hbγ]
      exact (b.sum_repr _).symm)
  -- the pairing of two curves of the family, and its antisymmetrisation
  set lk : ℝ → Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℤ := fun ε x y =>
    curveLinkingNumber (fun t => (a' x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
      (IsSeifertMatrix.pushOff ν ε fun t => (a' y (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    with hlkdef
  obtain ⟨σ, hσ1, hσ2⟩ :=
    exists_eventually_pushOff_sub_eq_fromBlocks hF hint hedge hν hunit ho hαsm hβsm hcross hdisj
  have hanti : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x y, lk ε x y - lk ε y x =
      (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ) x y := hσ2
  obtain ⟨ε, hSε, hkeyε, hantiε⟩ := (hS.and (key.and hanti)).exists
  have hlk : ∀ x y, lk ε x y = ∑ j, ∑ l, P j x * S j l * P l y := by
    intro x y
    have h := hkeyε (finSumFinEquiv x) (finSumFinEquiv y)
    simp only [Equiv.symm_apply_apply, Matrix.submatrix_apply, id] at h
    rw [hlkdef]
    refine h.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_)
    rw [hSε j l]
    rfl
  have hJ : P.transpose * (S - S.transpose) * P =
      Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 := by
    ext x y
    rw [← hantiε x y, hlk x y, hlk y x]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply, Finset.sum_mul,
      mul_sub, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · exact Finset.sum_comm
    · exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by ring
  have hsurj : Function.Surjective P.mulVec := by
    intro w
    have hgen' : Subgroup.closure (Set.range fun x => Abelianization.of (g' x)) = ⊤ := by
      rw [← hgen γα γβ hγα hγβ, ← Set.Sum.elim_range]
      congr 2
      ext (k | k) <;> rfl
    obtain ⟨v, hv⟩ := exists_sum_zsmul_eq_of_closure_eq_top g' hgen' (∑ j, w j • b j)
    refine ⟨v, ?_⟩
    ext j
    have h := congrArg (fun m => b.repr m j) hv
    simp only [map_sum, map_zsmul, Module.Basis.repr_self, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
    rw [← h, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun x _ => mul_comm _ _
  exact Matrix.det_sub_transpose_eq_one_of_symplectic S P hsurj σ hσ1 hJ

/-- **The antisymmetrised Seifert form is unimodular.** Let `F` be a compact smooth surface in
`ℝ³` of genus `g` with one boundary circle `C`, and `ν` a smooth field of unit vectors normal to
`F`. Let `a i` be smooth closed curves of `F` whose classes form a basis of the abelianised
fundamental group of `F`, and `S i j` the linking number of `a i` with the push-off of `a j` by
`ε` along `ν`, for small `ε > 0`. Then the basis has `2 g` elements and `S - Sᵀ` has
determinant `1`. -/
theorem det_seifertMatrix_sub_transpose (hC : IsClosed C) (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} (hType : Surface.IsOfType F g 1 0)
    (hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ C)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F))
    (hsm : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (b : Module.Basis (Fin r) ℤ (Additive (Abelianization (FundamentalGroup F x₀))))
    (hb : ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
      b i = Additive.ofMul (Abelianization.of γ))
    (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i j,
      S i j = curveLinkingNumber (fun t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (IsSeifertMatrix.pushOff ν ε fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))) :
    r = 2 * g ∧ (S - S.transpose).det = 1 := by
  have hconn : ConnectedSpace F := hType.connectedSpace
  have hpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨α, β, hαsm, hβsm, hcross, hdisj, hgen⟩ :=
    exists_symplectic_curves hC hint hedge hType hplanar
  exact det_seifertMatrix_sub_transpose_of_curves hF hint hedge hν hunit ho hαsm hβsm hcross
    hdisj (hgen x₀) a hsm b hb S hS

end Knot
