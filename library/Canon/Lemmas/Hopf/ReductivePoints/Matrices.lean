/-
The points of an affine complex algebraic group as a closed group of matrices.
-/
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Canon.Lemmas.InvariantTheory.Comodule.Points
import Canon.Lemmas.LinearAlgebraicGroup.Diagonal

/-!
# Point matrices

A finite-dimensional stable submodule that generates the coordinate ring `H` of an affine complex
algebraic group gives a square matrix `c` of functions whose values at the points multiply as
matrices and that generates `H`.  Evaluation of `c` identifies the points with a Zariski closed
subgroup of `GL ι ℂ`, whose regular functions are the elements of `H`.

## Main results

* `HopfPoint.exists_isPointMatrix`: such a matrix exists.
* `HopfPoint.IsPointMatrix.pointGroup`: the closed subgroup.
* `HopfPoint.IsPointMatrix.exists_regular`: an element of `H` is a regular function on it.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

open scoped Topology

namespace HopfPoint

variable {H : Type*} [CommRing H] [HopfAlgebra ℂ H]

/-- The value at a point `f` of the translate of `b` by the point `g` is the value at `f * g`. -/
theorem apply_reynolds_self (f g : WithConv (H →ₐ[ℂ] ℂ)) (b : H) :
    f.ofConv ((RightComodule.self ℂ H).reynolds g.ofConv.toLinearMap b) = (f * g).ofConv b := by
  rw [RightComodule.reynolds_apply, AlgHom.convMul_apply]
  change f.ofConv (TensorProduct.rid ℂ H (g.ofConv.toLinearMap.lTensor H (comul b))) = _
  induction comul (R := ℂ) b using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A square matrix of functions whose values at the points multiply as matrices and that
generates the algebra of functions. -/
structure IsPointMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (c : Matrix ι ι H) : Prop where
  /-- The unit point goes to the identity matrix. -/
  map_point_one : c.map (1 : WithConv (H →ₐ[ℂ] ℂ)).ofConv = 1
  /-- Products of points go to products of matrices. -/
  map_point_mul : ∀ f g : WithConv (H →ₐ[ℂ] ℂ),
    c.map (f * g).ofConv = c.map f.ofConv * c.map g.ofConv
  /-- The entries generate. -/
  adjoin_eq_top : Algebra.adjoin ℂ (Set.range fun p : ι × ι => c p.1 p.2) = ⊤

/-- An affine complex algebraic group has a point matrix, made from a stable submodule that
generates its functions. -/
theorem exists_isPointMatrix [Algebra.Smooth ℂ H] :
    ∃ (m : ℕ) (c : Matrix (Fin m) (Fin m) H), IsPointMatrix c := by
  classical
  obtain ⟨s, hs⟩ := (inferInstance : Algebra.FiniteType ℂ H).out
  obtain ⟨W, hsW, hfin, hW⟩ : ∃ W : Submodule ℂ H, (∀ x ∈ s, x ∈ W) ∧ Module.Finite ℂ W ∧
      (RightComodule.self ℂ H).IsStable W := by
    clear hs
    induction s using Finset.induction_on with
    | empty => exact ⟨⊥, by simp, inferInstance, fun x hx => by
        rw [(Submodule.mem_bot ℂ).1 hx, map_zero]; exact zero_mem _⟩
    | insert x t _ ih =>
      obtain ⟨W, hW1, hW2, hW3⟩ := ih
      obtain ⟨U, hU1, hU2, hU3⟩ := (RightComodule.self ℂ H).exists_finite_stable x
      refine ⟨U ⊔ W, fun y hy => ?_, inferInstance, hU3.sup hW3⟩
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact Submodule.mem_sup_left hU1
      · exact Submodule.mem_sup_right (hW1 y hy)
  let b := Module.finBasis ℂ W
  have hpre : ∀ j, ∃ z : W ⊗[ℂ] H, W.subtype.rTensor H z = comul (R := ℂ) (b j : H) :=
    fun j => hW _ (b j).2
  choose z hz using hpre
  let c : Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) H := fun i j =>
    TensorProduct.lid ℂ H ((b.coord i).rTensor H (z j))
  -- the translation by a point in the basis
  let T : WithConv (H →ₐ[ℂ] ℂ) → W →ₗ[ℂ] W := fun g =>
    b.constr ℂ fun j => TensorProduct.rid ℂ W (g.ofConv.toLinearMap.lTensor W (z j))
  have hT : ∀ g (w : W), (T g w : H) =
      (RightComodule.self ℂ H).reynolds g.ofConv.toLinearMap (w : H) := by
    intro g
    have h : W.subtype ∘ₗ T g =
        (RightComodule.self ℂ H).reynolds g.ofConv.toLinearMap ∘ₗ W.subtype := b.ext fun j => by
      simp only [LinearMap.comp_apply, T, Module.Basis.constr_basis]
      rw [← RightComodule.rid_lTensor_rTensor, hz, RightComodule.reynolds_apply]
      rfl
    exact fun w => LinearMap.congr_fun h w
  have hTc : ∀ g, LinearMap.toMatrix b b (T g) = c.map g.ofConv := by
    intro g
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.map_apply]
    simp only [T, Module.Basis.constr_basis, c]
    induction z j using TensorProduct.induction_on with
    | zero => simp
    | tmul w y => simp [mul_comm]
    | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
  have hmul : ∀ f g, T (f * g) = T f ∘ₗ T g := by
    intro f g
    refine LinearMap.ext fun w => Subtype.ext (sub_eq_zero.1 ?_)
    refine HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => ?_
    rw [map_sub, LinearMap.comp_apply, hT, hT, hT]
    rw [show e = (toConv e).ofConv from rfl, apply_reynolds_self, apply_reynolds_self,
      apply_reynolds_self, mul_assoc, sub_self]
  have hone : T 1 = LinearMap.id := by
    refine LinearMap.ext fun w => Subtype.ext (sub_eq_zero.1 ?_)
    refine HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ) fun e => ?_
    rw [map_sub, LinearMap.id_apply, hT, show e = (toConv e).ofConv from rfl,
      apply_reynolds_self, mul_one, sub_self]
  refine ⟨_, c, by rw [← hTc, hone, LinearMap.toMatrix_id],
    fun f g => by rw [← hTc, ← hTc, ← hTc, hmul, LinearMap.toMatrix_comp b b b], ?_⟩
  rw [eq_top_iff, ← hs, Algebra.adjoin_le_iff]
  intro x hx
  -- a member of `W` is a combination of the entries, by the counit
  have hb : ∀ j, (b j : H) ∈ Algebra.adjoin ℂ (Set.range fun p : Fin _ × Fin _ => c p.1 p.2) := by
    intro j
    have e : (b j : H) = ∑ i, counit (R := ℂ) (b i : H) • c i j := by
      refine sub_eq_zero.1 (HopfPoint.eq_zero_of_forall_algHom_eq_zero_of_smooth (K := ℂ)
        fun g => ?_)
      rw [map_sub, map_sum]
      have h1 : g (b j : H) = (1 * toConv g).ofConv (b j : H) := by rw [one_mul]
      rw [h1, ← apply_reynolds_self, ← hT, ← b.sum_repr (T (toConv g) (b j)),
        AddSubmonoidClass.coe_finsetSum, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← LinearMap.toMatrix_apply b b, hTc, Matrix.map_apply, SetLike.val_smul, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
      rfl
    rw [e]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (i, j))) _
  have hle : Submodule.span ℂ (Set.range b) ≤ Submodule.comap W.subtype
      (Algebra.adjoin ℂ (Set.range fun p : Fin _ × Fin _ => c p.1 p.2)).toSubmodule :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hb)
  exact hle (b.mem_span ⟨x, hsW x hx⟩)

namespace IsPointMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : Matrix ι ι H}

/-- Evaluation of the matrix at the points. -/
def pointHom (hc : IsPointMatrix c) : WithConv (H →ₐ[ℂ] ℂ) →* GL ι ℂ :=
  MonoidHom.toHomUnits
    { toFun := fun g => c.map g.ofConv
      map_one' := hc.map_point_one
      map_mul' := hc.map_point_mul }

/-- The entries of the matrix of a point. -/
@[simp]
theorem pointHom_apply (hc : IsPointMatrix c) (g : WithConv (H →ₐ[ℂ] ℂ)) (i j : ι) :
    (hc.pointHom g : Matrix ι ι ℂ) i j = g.ofConv (c i j) :=
  rfl

/-- A point is determined by its matrix. -/
theorem pointHom_injective (hc : IsPointMatrix c) : Function.Injective hc.pointHom := by
  intro f g h
  refine WithConv.ofConv_injective (AlgHom.ext_of_adjoin_eq_top hc.adjoin_eq_top ?_)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  rw [← hc.pointHom_apply, ← hc.pointHom_apply, h]

/-- The group of the matrices of the points. -/
def pointGroup (hc : IsPointMatrix c) : Subgroup (GL ι ℂ) :=
  hc.pointHom.range

/-- The matrix of a point lies in the group. -/
theorem pointHom_mem (hc : IsPointMatrix c) (g : WithConv (H →ₐ[ℂ] ℂ)) :
    hc.pointHom g ∈ hc.pointGroup :=
  ⟨g, rfl⟩

/-- A polynomial in the entries is a regular function. -/
theorem aeval_entries_mem_regularFunctions (p : MvPolynomial (ι × ι) ℂ) :
    (fun g : GL ι ℂ => MvPolynomial.eval (fun q => (g : Matrix ι ι ℂ) q.1 q.2) p) ∈
      LinearAlgebraicGroup.regularFunctions ι ℂ := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using LinearAlgebraicGroup.const_mem_regularFunctions ℂ a
  | add p q hp hq => simpa [Pi.add_def] using Subalgebra.add_mem _ hp hq
  | mul_X p q hp =>
    simpa [Pi.mul_def] using
      Subalgebra.mul_mem _ hp (LinearAlgebraicGroup.entry_mem_regularFunctions ℂ q.1 q.2)

/-- The group of the matrices is Zariski closed. -/
theorem isClosed_pointGroup (hc : IsPointMatrix c) :
    IsClosed[LinearAlgebraicGroup.zariskiTopology ι ℂ] (hc.pointGroup : Set (GL ι ℂ)) := by
  let π : MvPolynomial (ι × ι) ℂ →ₐ[ℂ] H := MvPolynomial.aeval fun q => c q.1 q.2
  have hπ : Function.Surjective π := by
    rw [← AlgHom.range_eq_top, ← hc.adjoin_eq_top, Algebra.adjoin_range_eq_range_aeval]
  have hval : ∀ (g : WithConv (H →ₐ[ℂ] ℂ)) p,
      g.ofConv (π p) = MvPolynomial.eval (fun q => g.ofConv (c q.1 q.2)) p := fun g p => by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have e : (hc.pointGroup : Set (GL ι ℂ)) = {g : GL ι ℂ | ∀ p : RingHom.ker π,
      MvPolynomial.eval (fun q => (g : Matrix ι ι ℂ) q.1 q.2) (p : MvPolynomial (ι × ι) ℂ) = 0} :=
    by
    ext g
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨f, rfl⟩ ⟨p, hp⟩
      simp only [pointHom_apply, ← hval f, (RingHom.mem_ker).1 hp, map_zero]
    · let v : MvPolynomial (ι × ι) ℂ →ₐ[ℂ] ℂ :=
        MvPolynomial.aeval fun q => (g : Matrix ι ι ℂ) q.1 q.2
      have hker : RingHom.ker π ≤ RingHom.ker v := fun p hp => h ⟨p, hp⟩
      refine ⟨toConv (AlgHom.liftOfSurjective π hπ v hker), Units.ext (Matrix.ext fun i j => ?_)⟩
      rw [pointHom_apply, WithConv.ofConv_toConv,
        show c i j = π (MvPolynomial.X (i, j)) from
          (MvPolynomial.aeval_X (fun q : ι × ι => c q.1 q.2) (i, j)).symm]
      exact (AlgHom.liftOfSurjective_apply π hπ v hker _).trans (MvPolynomial.aeval_X _ (i, j))
  rw [e]
  exact LinearAlgebraicGroup.isClosed_zariski_setOf_forall_eq_zero _
    fun p => aeval_entries_mem_regularFunctions _

/-- Every function is a regular function of the matrix of a point. -/
theorem exists_regular (hc : IsPointMatrix c) (a : H) :
    ∃ f ∈ LinearAlgebraicGroup.regularFunctions ι ℂ,
      ∀ g : WithConv (H →ₐ[ℂ] ℂ), g.ofConv a = f (hc.pointHom g) := by
  have ha : a ∈ Algebra.adjoin ℂ (Set.range fun p : ι × ι => c p.1 p.2) :=
    hc.adjoin_eq_top ▸ Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    exact ⟨_, LinearAlgebraicGroup.entry_mem_regularFunctions ℂ i j, fun g => rfl⟩
  | algebraMap r =>
    exact ⟨_, LinearAlgebraicGroup.const_mem_regularFunctions ℂ r, fun g => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨f, hf, hfx⟩ := hx
    obtain ⟨f', hf', hfy⟩ := hy
    exact ⟨f + f', add_mem hf hf', fun g => by simp [hfx g, hfy g]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨f, hf, hfx⟩ := hx
    obtain ⟨f', hf', hfy⟩ := hy
    exact ⟨f * f', mul_mem hf hf', fun g => by simp [hfx g, hfy g]⟩

end IsPointMatrix

end HopfPoint

end
