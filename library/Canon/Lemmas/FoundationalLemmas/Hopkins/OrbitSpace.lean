import Canon.AlgebraicTopology.Spectrum.LEC
import Canon.AlgebraicTopology.Spectrum.LSpectrum.LSpace
import Canon.Lemmas.FoundationalLemmas.Hopkins.PowerEquiv

/-!
# Isometries and orthonormal sequences in a universe

A universe has a countable orthonormal basis, and infinitely many infinite-dimensional subspaces
of it contain pairwise orthogonal orthonormal sequences.
-/

universe u

open CategoryTheory CoordinateFree WithLp

noncomputable section

namespace FoundationalLemmas.Hopkins

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `ℒ(n) = J(Uⁿ, U)`, the `n`-th space of the linear isometries operad. -/
abbrev Ops (U : Type u) [NormedAddCommGroup U] [InnerProductSpace ℝ U] (n : ℕ) : Type u :=
  LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U

/-- Linear isometries with the same values are equal. -/
theorem linearIsometrySpace_ext {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {f g : LinearIsometrySpace E F}
    (h : ∀ x, f x = g x) : f = g := by
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  exact congrArg _ (LinearIsometry.ext h)

/-- The isometry `U → U` that carries an orthonormal basis to an orthonormal sequence. -/
def isometryOfSeq {b : Module.Basis ℕ ℝ U} (hb : Orthonormal ℝ b) {v : ℕ → U}
    (hv : Orthonormal ℝ v) : LinearIsometrySpace U U :=
  ⟨(b.constr ℝ v).isometryOfOrthonormal hb (by
    simpa [Function.comp_def] using hv)⟩

/-- The isometry of an orthonormal sequence sends each basis vector to the term of the sequence. -/
theorem isometryOfSeq_basis {b : Module.Basis ℕ ℝ U} (hb : Orthonormal ℝ b) {v : ℕ → U}
    (hv : Orthonormal ℝ v) (n : ℕ) : isometryOfSeq hb hv (b n) = v n := by
  unfold isometryOfSeq
  simp only [LinearMap.coe_isometryOfOrthonormal, Module.Basis.constr_basis]

/-- An infinite-dimensional subspace has a unit vector orthogonal to any given finite set. -/
theorem exists_unit_orthogonal (X : Submodule ℝ U) (hX : ¬FiniteDimensional ℝ X) (S : Finset U) :
    ∃ x ∈ X, ‖x‖ = 1 ∧ ∀ s ∈ S, inner ℝ s x = 0 := by
  classical
  let T : X →ₗ[ℝ] S → ℝ := LinearMap.pi fun s => (innerₗ U (s : U)).comp X.subtype
  have hT : ¬Function.Injective T := fun h => hX (FiniteDimensional.of_injective T h)
  obtain ⟨x, hx, hx0⟩ : ∃ x, T x = 0 ∧ x ≠ 0 := by
    by_contra h
    push Not at h
    exact hT ((injective_iff_map_eq_zero T).2 h)
  have hn : ‖(x : U)‖ ≠ 0 := fun h => hx0 (Subtype.ext (norm_eq_zero.1 h))
  refine ⟨‖(x : U)‖⁻¹ • (x : U), X.smul_mem _ x.2, ?_, fun s hs => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
  · have : inner ℝ s (x : U) = 0 := congrFun hx ⟨s, hs⟩
    rw [inner_smul_right, this, mul_zero]

/-- Given finitely many infinite-dimensional subspaces and a finite set, there are mutually
orthogonal unit vectors, one in each subspace, orthogonal to the set. -/
theorem exists_orthogonal_tuple {m : ℕ} (X : Fin m → Submodule ℝ U)
    (hX : ∀ i, ¬FiniteDimensional ℝ (X i)) (S : Finset U) :
    ∃ t : Fin m → U, (∀ i, t i ∈ X i) ∧ Orthonormal ℝ t ∧ ∀ i, ∀ s ∈ S, inner ℝ s (t i) = 0 := by
  classical
  induction m generalizing S with
  | zero =>
    exact ⟨Fin.elim0, fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ m ih =>
    obtain ⟨x, hx, hx1, hxS⟩ := exists_unit_orthogonal (X 0) (hX 0) S
    obtain ⟨t, ht, hto, htS⟩ := ih (fun i => X i.succ) (fun i => hX i.succ) (insert x S)
    refine ⟨Fin.cons x t, Fin.cases hx ht, ⟨Fin.cases hx1 hto.1, ?_⟩,
      Fin.cases hxS fun i s hs => htS i s (Finset.mem_insert_of_mem hs)⟩
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using htS j x (Finset.mem_insert_self x S)
    | succ i =>
      induction j using Fin.cases with
      | zero =>
        rw [Fin.cons_zero, Fin.cons_succ, real_inner_comm]
        exact htS i x (Finset.mem_insert_self x S)
      | succ j => simpa using hto.2 (fun h => hij (congrArg Fin.succ h))

/-- Finitely many infinite-dimensional subspaces contain orthonormal sequences which together
form one orthonormal family. -/
theorem exists_orthonormal_sequences {m : ℕ} (X : Fin m → Submodule ℝ U)
    (hX : ∀ i, ¬FiniteDimensional ℝ (X i)) :
    ∃ e : Fin m × ℕ → U, Orthonormal ℝ e ∧ ∀ i n, e (i, n) ∈ X i := by
  classical
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists
    (fun t : Fin m → U => (∀ i, t i ∈ X i) ∧ Orthonormal ℝ t)
    (fun t t' : Fin m → U => ∀ i j, inner ℝ (t i) (t' j) = 0) (fun s _ => by
      obtain ⟨t, ht, hto, htS⟩ := exists_orthogonal_tuple X hX
        (s.biUnion fun t => Finset.univ.image t)
      exact ⟨t, ⟨ht, hto⟩, fun t' ht' i j => htS j _
        (Finset.mem_biUnion.2 ⟨t', ht', Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩⟩)⟩)
  refine ⟨fun p => f p.2 p.1, ⟨fun p => (hf p.2).2.1 p.1, ?_⟩, fun i n => (hf n).1 i⟩
  rintro ⟨i, k⟩ ⟨j, l⟩ hne
  rcases lt_trichotomy k l with h | rfl | h
  · exact hr k l h i j
  · exact (hf k).2.2 fun h : i = j => hne (by rw [h])
  · rw [real_inner_comm]
    exact hr l k h j i

/-- The summand inclusion `U → U ⊕ U`. -/
def summand (i : Fin 2) : U →ₗᵢ[ℝ] PiLp 2 (fun _ : Fin 2 => U) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (Fin 2 → U)).symm.toLinearMap ∘ₗ
    LinearMap.single ℝ (fun _ : Fin 2 => U) i
  norm_map' x := PiLp.norm_single 2 (fun _ : Fin 2 => U) i x

/-- The value of the inclusion of a summand. -/
theorem summand_apply (i : Fin 2) (x : U) : summand i x = toLp 2 (Pi.single i x) := rfl

/-- A vector of the sum is the sum of its summands. -/
theorem eq_sum_summand (y : PiLp 2 fun _ : Fin 2 => U) : y = ∑ i, summand i (y i) := by
  refine PiLp.ext fun j => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp [summand_apply]

/-- Two isometries out of the sum that agree on the basis vectors of both summands are equal. -/
theorem ext_summand {b : Module.Basis ℕ ℝ U} {f g : (Ops U 2)}
    (h : ∀ i n, f (summand i (b n)) = g (summand i (b n))) : f = g := by
  have hi : ∀ i, f.toLinearIsometry.toLinearMap ∘ₗ (summand i).toLinearMap =
      g.toLinearIsometry.toLinearMap ∘ₗ (summand i).toLinearMap :=
    fun i => b.ext fun n => h i n
  refine linearIsometrySpace_ext fun y => ?_
  rw [eq_sum_summand y, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => LinearMap.congr_fun (hi i) (y i)

/-- The image of the `i`-th summand under `g ∈ ℒ(2)`. -/
def summandRange (g : (Ops U 2)) (i : Fin 2) : Submodule ℝ U :=
  LinearMap.range (g.toLinearIsometry.comp (summand i)).toLinearMap

/-- The image of a summand under an isometry out of the sum is infinite dimensional. -/
theorem not_finiteDimensional_summandRange [IsUniverse U] (g : (Ops U 2)) (i : Fin 2) :
    ¬FiniteDimensional ℝ (summandRange g i) := fun h => by
  have : FiniteDimensional ℝ (LinearMap.range (g.toLinearIsometry.comp (summand i)).toLinearMap) :=
      h
  have : FiniteDimensional ℝ U := FiniteDimensional.of_injective
    (g.toLinearIsometry.comp (summand i)).toLinearMap.rangeRestrict fun x y h' =>
      (g.toLinearIsometry.comp (summand i)).injective (congrArg Subtype.val h')
  exact (Module.rank_lt_aleph0 ℝ U).ne IsUniverse.rank_eq_aleph0

end FoundationalLemmas.Hopkins
