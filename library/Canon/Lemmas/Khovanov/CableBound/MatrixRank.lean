/-
The ranks of the homology of a square-zero matrix, degree by degree.
-/
import Canon.Lemmas.Homology.GradedCancellation
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Ranks of the homology of a graded matrix

A square matrix `A` on a finite set `G` of generators, each with a degree in `ℤ × ℤ`, acts on the
functions on `G`.  When it squares to zero and raises the first degree by two its homology in
each degree has a rank, `KhovanovB.MatrixRank.rank`.

## Main results

* `KhovanovB.MatrixRank.rank_eq_of_matching`: cancellation along a matching keeps the ranks.
* `KhovanovB.MatrixRank.rank_eq_of_equiv`: so do renamings and shifts of the degrees.
* `KhovanovB.MatrixRank.rank_le_add`: a complex with a subcomplex has at most the sum of the
  ranks of the subcomplex and of the quotient.
* `KhovanovB.MatrixRank.rank_eq_zero`: it is zero where there are no generators.
-/

namespace KhovanovB

namespace MatrixRank

open Matrix LinearMap Submodule Module

variable {K : Type*} [Field K] {G G' G₀ G₁ : Type*}

/-- The functions supported in one degree. -/
def piece (K : Type*) [Field K] (deg : G → ℤ × ℤ) (γ : ℤ × ℤ) : Submodule K (G → K) where
  carrier := {x | ∀ g, x g ≠ 0 → deg g = γ}
  add_mem' {x y} hx hy g hg := by
    by_contra h
    exact hg (by rw [Pi.add_apply, of_not_not fun h' => h (hx g h'),
      of_not_not fun h' => h (hy g h'), add_zero])
  zero_mem' g hg := absurd rfl hg
  smul_mem' a x hx g hg := hx g (right_ne_zero_of_mul hg)

theorem mem_piece {deg : G → ℤ × ℤ} {γ : ℤ × ℤ} {x : G → K} :
    x ∈ piece K deg γ ↔ ∀ g, x g ≠ 0 → deg g = γ :=
  Iff.rfl

variable [Fintype G] [Fintype G'] [Fintype G₀] [Fintype G₁]

/-- The matrix raises the first degree by two and keeps the second. -/
def Raises (A : Matrix G G K) (deg : G → ℤ × ℤ) : Prop :=
  ∀ x y, A x y ≠ 0 → deg y = ((deg x).1 + 2, (deg x).2)

/-- The rank of the homology of `A` in the degree `(i, j)`. -/
noncomputable def rank (A : Matrix G G K) (deg : G → ℤ × ℤ) (i j : ℤ) : ℕ :=
  finrank K (↥(ker A.vecMulLinear ⊓ piece K deg (i, j)) ⧸
    (Submodule.map A.vecMulLinear (piece K deg (i - 2, j))).comap
      (ker A.vecMulLinear ⊓ piece K deg (i, j)).subtype)

/-- **Cancellation along a matching keeps the ranks.** -/
theorem rank_eq_of_matching [DecidableEq G] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix G G K) (hA : A * A = 0) (deg : G → ℤ × ℤ) (hdeg : Raises A deg)
    (e : ι ⊕ ι ⊕ G' ≃ G) (ε : ι → Kˣ)
    (hε : ∀ k k', A (e (Sum.inl k)) (e (Sum.inr (Sum.inl k'))) =
      if k = k' then (ε k : K) else 0)
    (B : Matrix G' G' K) (hB : ∀ w w', B w w' =
      A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inr w'))) -
        ∑ k, A (e (Sum.inr (Sum.inr w))) (e (Sum.inr (Sum.inl k))) * ((ε k)⁻¹ : Kˣ) *
          A (e (Sum.inl k)) (e (Sum.inr (Sum.inr w'))))
    (i j : ℤ) :
    rank A deg i j = rank B (fun w => deg (e (Sum.inr (Sum.inr w)))) i j :=
  LinearEquiv.finrank_eq (Cancellation.matchingPieceHomologyEquiv A hA e ε hε B hB deg
    (fun γ => (γ.1 + 2, γ.2))
    (fun a b h => by
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext (by simpa using h1) (by simpa using h2))
    hdeg (fun k => hdeg _ _ (by rw [hε, if_pos rfl]; exact (ε k).ne_zero))
    (i - 2, j) (i, j) (by simp) _ _ _ _
    (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl))

/-- **Renaming the generators and shifting their degrees.** -/
theorem rank_eq_of_equiv (A : Matrix G G K) (deg : G → ℤ × ℤ) (B : Matrix G' G' K)
    (deg' : G' → ℤ × ℤ) (e : G' ≃ G) (hAB : ∀ x y, B x y = A (e x) (e y)) (a b : ℤ)
    (hdeg : ∀ x, deg (e x) = ((deg' x).1 + a, (deg' x).2 + b)) (i j : ℤ) :
    rank A deg i j = rank B deg' (i - a) (j - b) := by
  refine LinearEquiv.finrank_eq (PartialContraction.subquotientEquiv A.vecMulLinear
    B.vecMulLinear _ _ _ _ (LinearEquiv.funCongrLeft K K e).toLinearMap
    (LinearEquiv.funCongrLeft K K e).symm.toLinearMap ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · intro f
    funext y
    show (Matrix.vecMul f A) (e y) = Matrix.vecMul (fun x => f (e x)) B y
    simp only [Matrix.vecMul, dotProduct]
    rw [← e.sum_comp]
    simp [hAB]
  · intro f
    funext y
    show (Matrix.vecMul f B) (e.symm y) = Matrix.vecMul (fun x => f (e.symm x)) A y
    simp only [Matrix.vecMul, dotProduct]
    rw [← e.sum_comp (fun x => f (e.symm x) * A x y)]
    simp [hAB]
  · intro f hf x hx
    have h := hf (e x) hx
    rw [hdeg] at h
    exact Prod.ext (by have := congrArg Prod.fst h; simp at this ⊢; omega)
      (by have := congrArg Prod.snd h; simp at this ⊢; omega)
  · intro f hf x hx
    have h := hf (e x) hx
    rw [hdeg] at h
    exact Prod.ext (by have := congrArg Prod.fst h; simp at this ⊢; omega)
      (by have := congrArg Prod.snd h; simp at this ⊢; omega)
  · intro f hf x hx
    have h := hf (e.symm x) hx
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply] at h
    rw [hdeg, h]
    simp
  · intro f hf x hx
    have h := hf (e.symm x) hx
    obtain ⟨y, rfl⟩ := e.surjective x
    rw [e.symm_apply_apply] at h
    rw [hdeg, h]
    exact Prod.ext (by simp; omega) (by simp)
  · intro f _ _
    exact ⟨0, by simp, by funext g; simp [LinearMap.funLeft_apply]⟩
  · intro f _ _
    exact ⟨0, by simp, by funext g; simp [LinearMap.funLeft_apply]⟩

/-- **Where there are no generators the rank is zero.** -/
theorem rank_eq_zero (A : Matrix G G K) {deg : G → ℤ × ℤ} {i j : ℤ}
    (h : ∀ g, deg g ≠ (i, j)) : rank A deg i j = 0 := by
  have hbot : ker A.vecMulLinear ⊓ piece K deg (i, j) = ⊥ := by
    refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot K).2 (funext fun g => ?_)
    by_contra hg
    exact h g (hx.2 g hg)
  have : Subsingleton ↥(ker A.vecMulLinear ⊓ piece K deg (i, j)) := by
    rw [hbot]; infer_instance
  exact finrank_zero_of_subsingleton

/-- **A complex with a subcomplex.**  When no entry leads from the generators `G₁` to the
generators `G₀`, the rank is at most the sum of those of the two diagonal blocks. -/
theorem rank_le_add (A : Matrix G G K) (hA : A * A = 0) (deg : G → ℤ × ℤ)
    (hdeg : Raises A deg) (e : G₀ ⊕ G₁ ≃ G) (A₀ : Matrix G₀ G₀ K) (A₁ : Matrix G₁ G₁ K)
    (h₀ : ∀ x y, A₀ x y = A (e (Sum.inl x)) (e (Sum.inl y)))
    (h₁ : ∀ x y, A₁ x y = A (e (Sum.inr x)) (e (Sum.inr y)))
    (h₁₀ : ∀ x y, A (e (Sum.inr x)) (e (Sum.inl y)) = 0) (i j : ℤ) :
    rank A deg i j ≤ rank A₀ (fun x => deg (e (Sum.inl x))) i j +
      rank A₁ (fun x => deg (e (Sum.inr x))) i j := by
  classical
  set D := A.vecMulLinear
  set P := piece K deg (i, j)
  set P' := piece K deg (i - 2, j)
  set deg₀ := fun x => deg (e (Sum.inl x))
  set deg₁ := fun x => deg (e (Sum.inr x))
  let r₀ : (G → K) →ₗ[K] (G₀ → K) := LinearMap.funLeft K K (e ∘ Sum.inl)
  let r₁ : (G → K) →ₗ[K] (G₁ → K) := LinearMap.funLeft K K (e ∘ Sum.inr)
  let glue : (G₀ → K) × (G₁ → K) →ₗ[K] (G → K) :=
    { toFun := fun p g => Sum.elim p.1 p.2 (e.symm g)
      map_add' := fun p q => funext fun g => by
        rcases h : e.symm g with x | x <;> simp [h]
      map_smul' := fun a p => funext fun g => by
        rcases h : e.symm g with x | x <;> simp [h] }
  have gl0 : ∀ p x, glue p (e (Sum.inl x)) = p.1 x := fun p x => by simp [glue]
  have gl1 : ∀ p x, glue p (e (Sum.inr x)) = p.2 x := fun p x => by simp [glue]
  have hsum : ∀ (f : G → K) y, D f y =
      (∑ x, f (e (Sum.inl x)) * A (e (Sum.inl x)) y) +
        ∑ x, f (e (Sum.inr x)) * A (e (Sum.inr x)) y := by
    intro f y
    show ∑ g, f g * A g y = _
    rw [← e.sum_comp, Fintype.sum_sum_type]
  have hr₀ : ∀ f, r₀ (D f) = A₀.vecMulLinear (r₀ f) := by
    intro f; funext y
    show D f (e (Sum.inl y)) = ∑ x, f (e (Sum.inl x)) * A₀ x y
    rw [hsum]; simp [h₁₀, h₀]
  have hglue : ∀ b : G₁ → K, D (glue (0, b)) = glue (0, A₁.vecMulLinear b) := by
    intro b; funext g
    obtain ⟨y, rfl⟩ := e.surjective g
    rw [hsum]
    simp only [gl0, gl1, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rcases y with y | y
    · rw [gl0]; simp [h₁₀]
    · rw [gl1]; simp [Matrix.vecMul, dotProduct, h₁]
  set Z := ker D ⊓ P
  set B := (Submodule.map D P').comap Z.subtype
  set Z₀ := ker A₀.vecMulLinear ⊓ piece K deg₀ (i, j)
  set B₀ := (Submodule.map A₀.vecMulLinear (piece K deg₀ (i - 2, j))).comap Z₀.subtype
  set Z₁ := ker A₁.vecMulLinear ⊓ piece K deg₁ (i, j)
  set B₁ := (Submodule.map A₁.vecMulLinear (piece K deg₁ (i - 2, j))).comap Z₁.subtype
  let φ : Z →ₗ[K] Z₀ ⧸ B₀ :=
    B₀.mkQ ∘ₗ (r₀ ∘ₗ Z.subtype).codRestrict Z₀ fun z => ⟨by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      show A₀.vecMulLinear (r₀ z.1) = 0
      rw [← hr₀, LinearMap.mem_ker.1 z.2.1, map_zero], fun x hx => z.2.2 _ hx⟩
  let ι₁ : Z₁ →ₗ[K] Z :=
    (glue ∘ₗ LinearMap.inr K (G₀ → K) (G₁ → K) ∘ₗ Z₁.subtype).codRestrict Z fun b => ⟨by
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      show D (glue (0, b.1)) = 0
      rw [hglue, LinearMap.mem_ker.1 b.2.1]
      exact glue.map_zero, fun g hg => by
        obtain ⟨y, rfl⟩ := e.surjective g
        rcases y with y | y
        · exact absurd (gl0 (0, b.1) y) hg
        · exact b.2.2 y fun h => hg ((gl1 (0, b.1) y).trans h)⟩
  let ψ : Z₁ ⧸ B₁ →ₗ[K] Z ⧸ B := B₁.mapQ B ι₁ fun b hb => by
    obtain ⟨w, hw, hwb⟩ := hb
    refine ⟨glue (0, w), fun g hg => ?_, ?_⟩
    · obtain ⟨y, rfl⟩ := e.surjective g
      rcases y with y | y
      · exact absurd (gl0 (0, w) y) hg
      · exact hw y fun h => hg ((gl1 (0, w) y).trans h)
    · rw [hglue, hwb]
      rfl
  have hB : B ≤ LinearMap.ker φ := by
    rintro z ⟨w, hw, hwz⟩
    refine (Submodule.Quotient.mk_eq_zero B₀).2 ⟨r₀ w, fun x hx => hw _ hx, ?_⟩
    show A₀.vecMulLinear (r₀ w) = r₀ z.1
    rw [← hr₀, hwz]
    rfl
  let φbar : Z ⧸ B →ₗ[K] Z₀ ⧸ B₀ := B.liftQ φ hB
  have hker : LinearMap.ker φbar ≤ LinearMap.range ψ := by
    intro q hq
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective B q
    have hz : φ z = 0 := hq
    obtain ⟨w, hw, hwz⟩ := (Submodule.Quotient.mk_eq_zero B₀).1 hz
    have hwz' : A₀.vecMulLinear w = r₀ z.1 := hwz
    set w' := glue (w, 0)
    have hw' : w' ∈ P' := fun g hg => by
      obtain ⟨y, rfl⟩ := e.surjective g
      rcases y with y | y
      · exact hw y fun h => hg ((gl0 (w, 0) y).trans h)
      · exact absurd (gl1 (w, 0) y) hg
    have hDw' : D w' ∈ P := fun g hg => by
      obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ)
        (f := fun x => w' x * A x g) hg
      rw [hdeg x g (right_ne_zero_of_mul hx), hw' x (left_ne_zero_of_mul hx)]
      simp
    have hDD : D z.1 = 0 := LinearMap.mem_ker.1 z.2.1
    set u := z.1 - D w' with hu
    have hu0 : ∀ y, u (e (Sum.inl y)) = 0 := fun y => by
      have h1 : r₀ (D w') = r₀ z.1 := by
        rw [hr₀, ← hwz']
        congr 1
        funext x
        exact gl0 (w, 0) x
      have := congrFun h1 y
      show z.1 (e (Sum.inl y)) - D w' (e (Sum.inl y)) = 0
      rw [sub_eq_zero]
      exact this.symm
    have huP : u ∈ P := P.sub_mem z.2.2 hDw'
    refine ⟨Submodule.Quotient.mk ⟨r₁ u, ?_, fun x hx => huP _ hx⟩, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker]
      funext y
      have h1 : D u (e (Sum.inr y)) = 0 := by
        rw [hu, map_sub, hDD, zero_sub]
        simp only [Pi.neg_apply, neg_eq_zero]
        show Matrix.vecMul (Matrix.vecMul w' A) A _ = 0
        rw [Matrix.vecMul_vecMul, hA]
        simp
      rw [hsum] at h1
      simp only [hu0, zero_mul, Finset.sum_const_zero, zero_add] at h1
      simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, h₁, r₁] using h1
    · rw [Submodule.mapQ_apply]
      refine (Submodule.Quotient.eq B).2 ⟨-w', P'.neg_mem hw', ?_⟩
      funext g
      obtain ⟨y, rfl⟩ := e.surjective g
      show D (-w') (e y) = glue (0, r₁ u) (e y) - z.1 (e y)
      rw [map_neg, Pi.neg_apply]
      rcases y with y | y
      · rw [gl0]
        have := hu0 y
        simp only [hu, Pi.sub_apply] at this
        simp only [Pi.zero_apply]
        rw [zero_sub, neg_inj, ← sub_eq_zero]
        rw [← neg_sub, this, neg_zero]
      · rw [gl1]
        simp [r₁, hu, LinearMap.funLeft]
  calc rank A deg i j = finrank K (LinearMap.range φbar) + finrank K (LinearMap.ker φbar) :=
        (LinearMap.finrank_range_add_finrank_ker φbar).symm
    _ ≤ finrank K (Z₀ ⧸ B₀) + finrank K (Z₁ ⧸ B₁) :=
        add_le_add (Submodule.finrank_le _)
          ((Submodule.finrank_mono hker).trans (LinearMap.finrank_range_le ψ))
    _ = _ := rfl

end MatrixRank

end KhovanovB
