/-
The Lie algebra of a Zariski closed subgroup of the group of invertible complex matrices: the
matrices whose one-parameter group lies in the subgroup form a complex Lie algebra.
-/
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.Lemmas.JonesRep.LieClosure
import Canon.Lemmas.LinearAlgebraicGroup.Basic
import Canon.LinearAlgebraicGroup.LieAlgebra

/-!
# The Lie algebra of a Zariski closed subgroup of `GL n ℂ`

Let `G` be a subgroup of `GL n ℂ` that is closed in the Zariski topology.  The matrices `X` whose
one-parameter group `t ↦ exp (t X)` lies in `G` are closed under addition and under the
commutator, by the Lie product formula, because `G` is closed for the usual topology; and they
are closed under multiplication by complex numbers, because a regular function that vanishes on
`exp (t X)` for all real `t` vanishes on `exp (z X)` for all complex `z`.  So these matrices are
exactly the elements of the Lie algebra of `G`.

* `LinearAlgebraicGroup.exists_differentiableAt_isUnit_of_mem_regularFunctions`: a regular function is
  the restriction of a function that is complex differentiable at every invertible matrix.
* `LinearAlgebraicGroup.exists_exp_complex_smul_of_isClosed_zariski`: a real one-parameter group
  in `G` extends to the complex one.
* `LinearAlgebraicGroup.mem_lieAlgebra_iff_of_isClosed_zariski`: the Lie algebra of `G` consists
  of the matrices whose one-parameter group lies in `G`.
-/

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- A matrix entry is a complex differentiable function of the matrix. -/
theorem differentiable_entry (i j : n) :
    Differentiable ℂ fun M : Matrix n n ℂ => M i j :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiable

/-- The determinant is a complex differentiable function of the matrix. -/
theorem differentiable_det : Differentiable ℂ fun M : Matrix n n ℂ => M.det := by
  have h : (fun M : Matrix n n ℂ => M.det) = fun M : Matrix n n ℂ =>
      ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, M (σ i) i := by
    funext M
    exact Matrix.det_apply' M
  rw [h]
  refine Differentiable.fun_sum fun σ _ => (differentiable_const _).mul fun M => ?_
  exact (HasFDerivAt.finsetProd (u := Finset.univ) (g := fun (i : n) (M : Matrix n n ℂ) => M (σ i) i)
    fun i _ => (differentiable_entry (σ i) i M).hasFDerivAt).differentiableAt

/-- A regular function on `GL n ℂ` is the restriction of a function on all matrices that is
complex differentiable at every invertible matrix. -/
theorem exists_differentiableAt_isUnit_of_mem_regularFunctions {f : GL n ℂ → ℂ}
    (hf : f ∈ regularFunctions n ℂ) :
    ∃ F : Matrix n n ℂ → ℂ, (∀ M : Matrix n n ℂ, IsUnit M → DifferentiableAt ℂ F M) ∧
      ∀ g : GL n ℂ, f g = F g := by
  refine Algebra.adjoin_induction (p := fun f _ => ∃ F : Matrix n n ℂ → ℂ,
    (∀ M : Matrix n n ℂ, IsUnit M → DifferentiableAt ℂ F M) ∧ ∀ g : GL n ℂ, f g = F g)
    ?_ ?_ ?_ ?_ hf
  · rintro f (⟨p, rfl⟩ | rfl)
    · exact ⟨fun M => M p.1 p.2, fun M _ => (differentiable_entry p.1 p.2).differentiableAt,
        fun g => rfl⟩
    · exact ⟨fun M => (M.det)⁻¹, fun M hM => (differentiable_det.differentiableAt).inv
        ((Matrix.isUnit_iff_isUnit_det M).mp hM).ne_zero, fun g => rfl⟩
  · intro c
    exact ⟨fun _ => c, fun M _ => differentiableAt_const c, fun g => rfl⟩
  · rintro f g _ _ ⟨F, hF, hf⟩ ⟨F', hF', hg⟩
    exact ⟨F + F', fun M hM => (hF M hM).add (hF' M hM), fun u => by
      rw [Pi.add_apply, Pi.add_apply, hf, hg]⟩
  · rintro f g _ _ ⟨F, hF, hf⟩ ⟨F', hF', hg⟩
    exact ⟨F * F', fun M hM => (hF M hM).mul (hF' M hM), fun u => by
      rw [Pi.mul_apply, Pi.mul_apply, hf, hg]⟩

/-- If the one-parameter group `t ↦ exp (t X)`, for real `t`, lies in a Zariski closed subgroup
`G` of `GL n ℂ`, then `exp (z X)` lies in `G` for every complex number `z`: a regular function
that vanishes on `G` gives an entire function `z ↦ f (exp (z X))` that vanishes on the real line,
hence everywhere. -/
theorem exists_exp_complex_smul_of_isClosed_zariski {G : Subgroup (GL n ℂ)}
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) {X : Matrix n n ℂ}
    (hX : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)) (z : ℂ) :
    ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (z • X) := by
  obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) (G : Set (GL n ℂ))).mp hG
  refine ⟨(Matrix.isUnit_exp (z • X)).unit, ?_, rfl⟩
  have hmem : (Matrix.isUnit_exp (z • X)).unit ∈ (G : Set (GL n ℂ)) := by
    rw [hS]
    intro f hfS
    obtain ⟨F, hF, hfF⟩ := exists_differentiableAt_isUnit_of_mem_regularFunctions f.2
    rw [hfF]
    change F (NormedSpace.exp (z • X)) = 0
    have hd : Differentiable ℂ fun w : ℂ => F (NormedSpace.exp (w • X)) := fun w =>
      (hF _ (Matrix.isUnit_exp (w • X))).comp w
        (hasDerivAt_exp_smul_const (𝕂 := ℂ) X w).differentiableAt
    have han : AnalyticOnNhd ℂ (fun w : ℂ => F (NormedSpace.exp (w • X))) Set.univ :=
      hd.differentiableOn.analyticOnNhd isOpen_univ
    have hreal : ∀ t : ℝ, F (NormedSpace.exp ((t : ℂ) • X)) = 0 := by
      intro t
      obtain ⟨g, hg, hgt⟩ := hX t
      have hg' : g ∈ (G : Set (GL n ℂ)) := hg
      rw [hS] at hg'
      have h0 := hg' f hfS
      rw [hfF, hgt] at h0
      rw [Complex.coe_smul]
      exact h0
    have hfreq : ∃ᶠ w in nhdsWithin (0 : ℂ) {0}ᶜ, F (NormedSpace.exp (w • X)) = 0 := by
      have hlim : Filter.Tendsto (fun k : ℕ => (((k : ℝ)⁻¹ : ℝ) : ℂ)) Filter.atTop
          (nhdsWithin (0 : ℂ) {0}ᶜ) := by
        have h1 : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhdsWithin (0 : ℝ) {0}ᶜ)
            (nhdsWithin (0 : ℂ) {0}ᶜ) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h2 : Filter.Tendsto (fun x : ℝ => (x : ℂ)) (nhds (0 : ℝ)) (nhds ((0 : ℝ) : ℂ)) :=
              Complex.continuous_ofReal.tendsto 0
            rw [Complex.ofReal_zero] at h2
            exact h2.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with x hx
            simpa using hx
        exact h1.comp JonesRep.tendsto_inv_nat_nhdsNE_zero
      exact hlim.frequently (Filter.Frequently.of_forall fun k => hreal _)
    exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ 0) hfreq (Set.mem_univ z)
  exact hmem

/-- For a subgroup `G` of `GL n ℂ` that is closed for the usual topology, the set of the matrices
that belong to `G` or are not invertible is closed in the space of all matrices. -/
theorem isClosed_matrices_union_not_isUnit {G : Subgroup (GL n ℂ)}
    (hG : IsClosed (G : Set (GL n ℂ))) :
    IsClosed {M : Matrix n n ℂ | M ∈ matrices G ∨ ¬ IsUnit M} := by
  have h : {M : Matrix n n ℂ | M ∈ matrices G ∨ ¬ IsUnit M} =
      (Units.val '' ((G : Set (GL n ℂ))ᶜ))ᶜ := by
    ext M
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    constructor
    · rintro (⟨g, hg, rfl⟩ | hM) u hu huM
      · exact hu (by rw [Units.ext huM]; exact hg)
      · exact hM ⟨u, huM⟩
    · intro h
      by_cases hM : IsUnit M
      · obtain ⟨u, rfl⟩ := hM
        left
        refine ⟨u, ?_, rfl⟩
        by_contra hu
        exact h u hu rfl
      · exact Or.inr hM
  rw [h]
  exact (Units.isOpenEmbedding_val.isOpenMap _ hG.isOpen_compl).isClosed_compl

/-- The set of the matrices that belong to a subgroup or are not invertible is stable under
multiplication. -/
theorem mul_mem_matrices_union_not_isUnit (G : Subgroup (GL n ℂ)) :
    ∀ A ∈ {M : Matrix n n ℂ | M ∈ matrices G ∨ ¬ IsUnit M},
      ∀ B ∈ {M : Matrix n n ℂ | M ∈ matrices G ∨ ¬ IsUnit M},
        A * B ∈ {M : Matrix n n ℂ | M ∈ matrices G ∨ ¬ IsUnit M} := by
  intro A hA B hB
  rcases hA with hA | hA
  · rcases hB with hB | hB
    · exact Or.inl (mul_mem hA hB)
    · exact Or.inr fun h => hB (isUnit_of_mul_isUnit_right h)
  · exact Or.inr fun h => hA (isUnit_of_mul_isUnit_left h)

/-- The one-parameter group of `X` lies in `G` exactly when `X` is in the set `JonesRep.lieSet`
of the matrices that belong to `G` or are not invertible, since exponentials are invertible. -/
theorem mem_lieSet_iff (G : Subgroup (GL n ℂ)) (X : Matrix n n ℂ) :
    X ∈ JonesRep.lieSet {M : Matrix n n ℂ | M ∈ matrices G ∨ ¬ IsUnit M} ↔
      ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X) := by
  constructor
  · intro h t
    rcases h t with ht | ht
    · exact ht
    · exact absurd (Matrix.isUnit_exp (t • X)) ht
  · intro h t
    exact Or.inl (h t)

/-- The Lie algebra of a Zariski closed subgroup `G` of `GL n ℂ` consists exactly of the matrices
`X` whose one-parameter group `t ↦ exp (t X)` lies in `G`: these matrices are closed under
addition, under multiplication by complex numbers and under the commutator. -/
theorem mem_lieAlgebra_iff_of_isClosed_zariski {G : Subgroup (GL n ℂ)}
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) (X : Matrix n n ℂ) :
    X ∈ lieAlgebra G ↔ ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X) := by
  have hcl := isClosed_matrices_union_not_isUnit (isClosed_of_isClosed_zariskiTopology hG)
  have hmul := mul_mem_matrices_union_not_isUnit G
  let K : LieSubalgebra ℂ (Matrix n n ℂ) :=
    { carrier := {X | ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)}
      add_mem' := fun {A B} hA hB => (mem_lieSet_iff G _).1
        (JonesRep.lieSet_add_mem hcl hmul ((mem_lieSet_iff G A).2 hA) ((mem_lieSet_iff G B).2 hB))
      zero_mem' := fun t => ⟨1, one_mem G, by simp⟩
      smul_mem' := fun c {A} hA t => by
        obtain ⟨g, hg, hgt⟩ := exists_exp_complex_smul_of_isClosed_zariski hG hA ((t : ℂ) * c)
        refine ⟨g, hg, ?_⟩
        rw [hgt, mul_smul, Complex.coe_smul]
      lie_mem' := fun {A B} hA hB => (mem_lieSet_iff G _).1
        (JonesRep.lieSet_bracket_mem hcl hmul ((mem_lieSet_iff G A).2 hA)
          ((mem_lieSet_iff G B).2 hB)) }
  constructor
  · intro hX
    have hle : lieAlgebra G ≤ K := LieSubalgebra.lieSpan_le.2 fun Y hY => hY
    exact hle hX
  · intro hX
    exact LieSubalgebra.subset_lieSpan hX

/-- Every matrix of the Lie algebra of a Zariski closed subgroup `G` of `GL n ℂ` has its
one-parameter group in `G`, given as a map from the real numbers to `G`. -/
theorem exists_oneParameter_of_isClosed_zariski {G : Subgroup (GL n ℂ)}
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) (A : lieAlgebra G) :
    ∃ γ : ℝ → G, ∀ t : ℝ,
      ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ)) := by
  choose g hg hexp using (mem_lieAlgebra_iff_of_isClosed_zariski hG (A : Matrix n n ℂ)).1 A.2
  exact ⟨fun t => ⟨g t, hg t⟩, hexp⟩

end LinearAlgebraicGroup
