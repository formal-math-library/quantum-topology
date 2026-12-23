/-
A basis of the first homology of a Seifert surface by smooth closed curves.
-/
import Canon.Lemmas.Knot.SeifertUnimodular

/-!
# A basis of the first homology of a Seifert surface by smooth closed curves

Let `F` be a compact connected smooth surface in `ℝ³` of genus `g` with one boundary circle and
a smooth field of unit normal vectors.  The `2 g` smooth closed curves `α k`, `β k` of
`Knot.exists_symplectic_curves`, which cross in pairs, generate the abelianised fundamental group
of `F`.  They are also independent: the linking numbers with the push-offs define a bilinear
form on the classes whose antisymmetrisation takes on these curves the values of a standard
symplectic form, up to signs, which is nondegenerate.  So their classes form a basis.

## Main results

* `Knot.eventually_sum_mul_curveLinkingNumber_eq_zero`: a relation between the classes of
  closed curves of the surface lies in both radicals of the linking form.
* `Knot.exists_basis_smooth_loops`: a basis of the abelianised fundamental group of the surface
  by the classes of `2 g` smooth closed curves.
-/

open scoped Manifold ContDiff Topology
open Metric Set

namespace Knot

variable {F C : Set (EuclideanSpace ℝ (Fin 3))}
  {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **A relation between the classes lies in both radicals of the linking form.**  Let `a j`
be smooth closed curves of a compact smooth surface `F` in `ℝ³` with a smooth field `ν` of unit
normal vectors, represented by the elements `γ j` of the fundamental group.  If the integer
combination of the classes of the `γ j` with the coefficients `v j` vanishes in the abelianised
fundamental group, then for every small `ε > 0` the same combinations of the rows and of the
columns of the matrix of the linking numbers of the `a j` with their push-offs by `ε` along `ν`
vanish. -/
theorem eventually_sum_mul_curveLinkingNumber_eq_zero (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {x₀ : F} {r : ℕ} (a : Fin r → C(Circle, F)) (γ : Fin r → FundamentalGroup F x₀)
    (hrep : ∀ j, FundamentalGroup.RepresentsLoop (γ j) (a j))
    (hsm : ∀ j, ContDiff ℝ ∞ fun t : ℝ => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (v : Fin r → ℤ) (hv : ∑ j, v j • Additive.ofMul (Abelianization.of (γ j)) = 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y,
      ∑ j, v j * curveLinkingNumber (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a y (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (a y (Circle.exp t))) = 0 ∧
      ∑ l, curveLinkingNumber (fun t => (a y (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
        (fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
          ε • ν (a l (Circle.exp t))) * v l = 0 := by
  classical
  -- the family with a constant loop added
  let a₂ : Fin (r + 1) → C(Circle, F) :=
    Fin.snoc (α := fun _ => C(Circle, F)) a (ContinuousMap.const Circle x₀)
  let γ₂ : Fin (r + 1) → FundamentalGroup F x₀ :=
    Fin.snoc (α := fun _ => FundamentalGroup F x₀) γ 1
  have hrep₂ : ∀ i, FundamentalGroup.RepresentsLoop (γ₂ i) (a₂ i) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [a₂, γ₂, Fin.snoc_last]
      exact (FundamentalGroup.representsLoop_const_iff x₀).2 ⟨Joined.refl x₀, rfl⟩
    | cast i =>
      simp only [a₂, γ₂, Fin.snoc_castSucc]
      exact hrep i
  have hsm₂ : ∀ i, ContDiff ℝ ∞
      fun t : ℝ => (a₂ i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    intro i
    induction i using Fin.lastCases with
    | last =>
      simp only [a₂, Fin.snoc_last]
      exact (contDiff_const : ContDiff ℝ ∞ fun _ : ℝ => (x₀ : EuclideanSpace ℝ (Fin 3)))
    | cast i =>
      simp only [a₂, Fin.snoc_castSucc]
      exact hsm i
  -- the constant loop is the combination with the coefficients `w`, for `w = v` and `w = 0`
  have key : ∀ w : Fin r → ℤ, ∑ j, w j • Additive.ofMul (Abelianization.of (γ j)) = 0 →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ y,
        curveLinkingNumber
            (fun t => (a₂ (Fin.last _) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t => (a₂ (Fin.castSucc y) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν (a₂ (Fin.castSucc y) (Circle.exp t))) =
          ∑ j, w j * curveLinkingNumber
            (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t => (a y (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν (a y (Circle.exp t))) ∧
        curveLinkingNumber
            (fun t => (a₂ (Fin.castSucc y) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t => (a₂ (Fin.last _) (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν (a₂ (Fin.last _) (Circle.exp t))) =
          ∑ l, curveLinkingNumber
            (fun t => (a y (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
            (fun t => (a l (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) +
              ε • ν (a l (Circle.exp t))) * w l := by
    intro w hw
    have h := eventually_curveLinkingNumber_eq_sum hF hint hedge hν hunit ho a γ hrep hsm
      a₂ γ₂ hrep₂ hsm₂
      (fun j i => Fin.lastCases (w j) (fun i' => if j = i' then (1 : ℤ) else 0) i) (fun i => by
        induction i using Fin.lastCases with
        | last =>
          simp only [γ₂, Fin.snoc_last, Fin.lastCases_last]
          rw [hw]
          rfl
        | cast i =>
          simp only [γ₂, Fin.snoc_castSucc, Fin.lastCases_castSucc]
          simp)
    filter_upwards [h] with ε hε y
    constructor
    · rw [hε (Fin.last _) (Fin.castSucc y)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single y]
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, if_true, mul_one]
      · intro l _ hl
        simp [hl]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
    · rw [hε (Fin.castSucc y) (Fin.last _), Finset.sum_eq_single y]
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc, if_true, one_mul]
      · intro j _ hj
        simp [hj]
      · intro hy
        exact absurd (Finset.mem_univ y) hy
  filter_upwards [key v hv, key 0 (by simp)] with ε h1 h2 y
  obtain ⟨h3, h4⟩ := h1 y
  obtain ⟨h5, h6⟩ := h2 y
  rw [h3] at h5
  rw [h4] at h6
  exact ⟨by simpa using h5, by simpa using h6⟩

/-- **A basis of the first homology of a Seifert surface by smooth closed curves.**  Let `F` be
a compact smooth surface in `ℝ³` of genus `g` with one boundary circle `C`, and `ν` a smooth
field of unit vectors normal to `F`.  Then there are a base point `x₀` of `F` and `2 g` closed
curves of `F`, smooth as periodic curves of `ℝ³`, whose classes form a basis of the abelianised
fundamental group of `F` at `x₀`. -/
theorem exists_basis_smooth_loops (hC : IsClosed C) (hF : IsCompact F)
    (hint : ∀ p ∈ F \ C, IsSurfaceAt F p) (hedge : ∀ p ∈ C, IsSurfaceWithEdgeAt F C p)
    (hν : ContDiff ℝ ∞ ν) (hunit : ∀ p ∈ F, ‖ν p‖ = 1)
    (ho : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
      (∀ s, 0 ≤ s → γ s ∈ F) → HasDerivWithinAt γ w (Set.Ici 0) 0 → inner ℝ (ν (γ 0)) w = 0)
    {g : ℕ} (hType : Surface.IsOfType F g 1 0)
    (hplanar : ∀ p : F, Surface.IsPlanarAt p ↔ (p : EuclideanSpace ℝ (Fin 3)) ∉ C) :
    ∃ (x₀ : F) (a : Fin (2 * g) → C(Circle, F))
      (b : Module.Basis (Fin (2 * g)) ℤ (Additive (Abelianization (FundamentalGroup F x₀)))),
      (∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ∧
      ∀ i, ∃ γ : FundamentalGroup F x₀, FundamentalGroup.RepresentsLoop γ (a i) ∧
        b i = Additive.ofMul (Abelianization.of γ) := by
  classical
  have hconn : ConnectedSpace F := hType.connectedSpace
  have hpc : PathConnectedSpace F := pathConnectedSpace_of_surface hint hedge
  obtain ⟨x₀⟩ := hType.nonempty
  obtain ⟨α, β, hαsm, hβsm, hcross, hdisj, hgen⟩ :=
    exists_symplectic_curves hC hint hedge hType hplanar
  choose γα hγα using fun k => FundamentalGroup.exists_representsLoop x₀ (α k)
  choose γβ hγβ using fun k => FundamentalGroup.exists_representsLoop x₀ (β k)
  obtain ⟨σ, hσ1, hanti⟩ :=
    exists_eventually_pushOff_sub_eq_fromBlocks hF hint hedge hν hunit ho hαsm hβsm hcross hdisj
  -- the representatives of the curves `Sum.elim α β`
  have hrep' : ∀ x, FundamentalGroup.RepresentsLoop (Sum.elim γα γβ x) (Sum.elim α β x) := by
    rintro (k | k)
    · exact hγα k
    · exact hγβ k
  have hsm' : ∀ x, ContDiff ℝ ∞
      fun t : ℝ => (Sum.elim α β x (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) := by
    rintro (k | k)
    · exact hαsm k
    · exact hβsm k
  -- the classes generate
  have hgen' : Subgroup.closure
      (Set.range fun x => Abelianization.of (Sum.elim γα γβ x)) = ⊤ := by
    rw [← hgen x₀ γα γβ hγα hγβ, ← Set.Sum.elim_range]
    congr 2
    ext (k | k) <;> rfl
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range fun x : Fin g ⊕ Fin g =>
      Additive.ofMul (Abelianization.of (Sum.elim γα γβ x))) := by
    intro m _
    obtain ⟨v, hv⟩ := exists_sum_zsmul_eq_of_closure_eq_top (Sum.elim γα γβ) hgen' m
    rw [← hv]
    exact Submodule.sum_mem _ fun x _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  -- the classes are independent: a relation lies in the radical of a nondegenerate form
  have hli : LinearIndependent ℤ fun x : Fin g ⊕ Fin g =>
      Additive.ofMul (Abelianization.of (Sum.elim γα γβ x)) := by
    rw [Fintype.linearIndependent_iff]
    intro n hn
    have hv : ∑ j : Fin (g + g), n (finSumFinEquiv.symm j) •
        Additive.ofMul (Abelianization.of (Sum.elim γα γβ (finSumFinEquiv.symm j))) = 0 := by
      rw [← hn]
      exact Equiv.sum_comp finSumFinEquiv.symm fun x =>
        n x • Additive.ofMul (Abelianization.of (Sum.elim γα γβ x))
    have hrad := eventually_sum_mul_curveLinkingNumber_eq_zero hF hint hedge hν hunit ho
      (fun j : Fin (g + g) => Sum.elim α β (finSumFinEquiv.symm j))
      (fun j => Sum.elim γα γβ (finSumFinEquiv.symm j)) (fun j => hrep' _) (fun j => hsm' _)
      (fun j => n (finSumFinEquiv.symm j)) hv
    obtain ⟨ε, hrε, hantiε⟩ := (hrad.and hanti).exists
    have hzero : (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).mulVec n = 0 := by
      funext x
      obtain ⟨h1, h2⟩ := hrε (finSumFinEquiv x)
      simp only [Equiv.symm_apply_apply] at h1 h2
      rw [← Equiv.sum_comp finSumFinEquiv] at h1 h2
      simp only [Equiv.symm_apply_apply] at h1 h2
      show ∑ y, _ * n y = 0
      rw [← sub_self (0 : ℤ)]
      nth_rewrite 1 [← h2]
      rw [← h1, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← hantiε x y, sub_mul, mul_comm (n y)]
      rfl
    have hdet : (Matrix.fromBlocks 0 (Matrix.diagonal σ) (-Matrix.diagonal σ) 0 :
        Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ).det ≠ 0 := by
      rw [Matrix.det_fromBlocks_zero_diagonal_neg_diagonal_zero σ fun k => by
        rcases hσ1 k with h | h <;> simp [h]]
      exact one_ne_zero
    exact fun x => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hzero) x
  -- the basis, reindexed by `Fin (2 * g)`
  refine ⟨x₀, fun i => Sum.elim α β ((finSumFinEquiv.trans (finCongr (two_mul g).symm)).symm i),
    (Module.Basis.mk hli hspan).reindex (finSumFinEquiv.trans (finCongr (two_mul g).symm)),
    fun i => hsm' _, fun i => ⟨_, hrep' _, ?_⟩⟩
  rw [Module.Basis.reindex_apply, Module.Basis.mk_apply]

end Knot
