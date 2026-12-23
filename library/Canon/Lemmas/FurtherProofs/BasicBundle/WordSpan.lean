/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.ConjugateVectors
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopScalars

/-!
# The vectors of words span the vacuum module

The vectors of the words that end in a given word, with coefficients in the functions on a punctured
curve, span the vacuum module.  So a linear form that is not zero has a value that is not zero at one
of these words.

## Main results

* `HopfAlgebra.CellDatum.seriesAction_mem_of_root`: subspaces stable under the root loops.
* `HopfAlgebra.CellDatum.VacuumModule.span_vector_eq_top`: **the vectors span.**
* `HopfAlgebra.CellDatum.exists_value_append_ne_zero`: **values that are not zero.**
-/

noncomputable section

open HopfAlgebra LieAlgebra.AffineLaurent TensorProduct WithConv
open ClassicalLanglands.Picard (TwoChartCurve)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A subspace that contains the values of a polynomial contains its coefficients. -/
theorem Submodule.mem_of_forall_sum_pow_smul_mem {k M : Type*} [Field k] [Infinite k]
    [AddCommGroup M] [Module k M] (S : Submodule k M) (q : ℕ → M) {N : ℕ}
    (h : ∀ s : k, ∑ n ∈ Finset.range N, s ^ n • q n ∈ S) {n : ℕ} (hn : n < N) : q n ∈ S := by
  refine (Submodule.Quotient.mk_eq_zero S).1
    ((Module.forall_dual_apply_eq_zero_iff k _).1 fun μ => ?_)
  have h0 : ∑ n ∈ Finset.range N, Polynomial.monomial n (μ (S.mkQ (q n))) = 0 :=
    Polynomial.funext fun s => by
      have h1 := congrArg μ ((Submodule.Quotient.mk_eq_zero S).2 (h s))
      rw [← Submodule.mkQ_apply, map_sum, map_sum, map_zero] at h1
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h1]
      exact Finset.sum_congr rfl fun n _ => by
        rw [Polynomial.eval_monomial, map_smul, map_smul, smul_eq_mul, mul_comm]
  have h1 := congrArg (Polynomial.coeff · n) h0
  simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn] using h1

/-- A subspace that contains `exp (s a) u` for all numbers `s` contains `a u`. -/
theorem LieAlgebra.apply_mem_of_forall_expSum_mem {M : Type*} [AddCommGroup M] [Module ℂ M]
    (S : Submodule ℂ M) {a : Module.End ℂ M} {u : M} (ha : ∃ k, (a ^ k) u = 0)
    (h : ∀ s : ℂ, LieAlgebra.expSum (k := ℂ) (s • a) u ∈ S) : a u ∈ S := by
  obtain ⟨k, hk⟩ := ha
  have h1 := S.mem_of_forall_sum_pow_smul_mem (fun n => ((n.factorial : ℂ))⁻¹ • (a ^ n) u)
    (N := k + 2) (fun s => ?_) (n := 1) (by omega)
  · simpa using h1
  · have h2 := h s
    rw [LieAlgebra.expSum_eq_sum (N := k + 2) (by
      rw [smul_pow, LinearMap.smul_apply, Module.End.pow_map_zero_of_le (by omega) hk,
        smul_zero])] at h2
    simpa only [smul_pow, LinearMap.smul_apply, smul_comm (s ^ _)] using h2

/-- A subspace that is stable under `a` is stable under its exponential. -/
theorem LieAlgebra.expSum_mem {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M}
    {a : Module.End ℂ M} (ha : ∀ u ∈ S, a u ∈ S) {u : M} (hu : u ∈ S) :
    LieAlgebra.expSum (k := ℂ) a u ∈ S := by
  refine finsum_induction (· ∈ S) S.zero_mem (fun _ _ => S.add_mem) fun n => S.smul_mem _ ?_
  induction n with
  | zero => exact hu
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact ha _ ih

namespace HopfAlgebra

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Conjugates of the values of loops by constant points. -/
theorem toConv_loopForm_tmul_mul {ξ η : PointDerivation ℂ H} {g : Points ℂ H ℂ}
    (h : toConv (PointDerivation.toForm ℂ H η) * g.toConvForm =
      g.toConvForm * toConv (PointDerivation.toForm ℂ H ξ)) (f : LaurentSeries R) :
    toConv (loopForm (f ⊗ₜ η)) * (pointsMap ℂ H (Algebra.ofId ℂ (LaurentSeries R)) g).toConvForm =
      (pointsMap ℂ H (Algebra.ofId ℂ (LaurentSeries R)) g).toConvForm *
        toConv (loopForm (f ⊗ₜ ξ)) := by
  set g' := pointsMap ℂ H (Algebra.ofId ℂ (LaurentSeries R)) g with hg
  have hg' : ∀ a, g'.toConvForm.ofConv a = algebraMap ℂ (LaurentSeries R) (g.toAlgHom a) :=
    fun a => by
      change g'.toAlgHom a = _
      rw [hg, Points.toAlgHom_pointsMap]
      rfl
  have h1 : ∀ ζ : PointDerivation ℂ H, toConv (loopForm (f ⊗ₜ ζ)) * g'.toConvForm =
      toConv ((toConv (PointDerivation.toForm ℂ H ζ) * g.toConvForm).ofConv.smulRight f) :=
    fun ζ => WithConv.ofConv_injective (LinearMap.ext fun a => by
      rw [LinearMap.convMul_apply, LinearMap.smulRight_apply, LinearMap.convMul_apply]
      induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_smul, hx, hy]
      | tmul b c =>
        change (PointDerivation.toForm ℂ H ζ b • f) * g'.toConvForm.ofConv c =
          (PointDerivation.toForm ℂ H ζ b * g.toAlgHom c) • f
        rw [hg', smul_mul_assoc, mul_comm f, ← Algebra.smul_def, smul_smul])
  have h2 : ∀ ζ : PointDerivation ℂ H, g'.toConvForm * toConv (loopForm (f ⊗ₜ ζ)) =
      toConv ((g.toConvForm * toConv (PointDerivation.toForm ℂ H ζ)).ofConv.smulRight f) :=
    fun ζ => WithConv.ofConv_injective (LinearMap.ext fun a => by
      rw [LinearMap.convMul_apply, LinearMap.smulRight_apply, LinearMap.convMul_apply]
      induction Coalgebra.comul (R := ℂ) a using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, add_smul, hx, hy]
      | tmul b c =>
        change g'.toConvForm.ofConv b * (PointDerivation.toForm ℂ H ζ c • f) =
          (g.toAlgHom b * PointDerivation.toForm ℂ H ζ c) • f
        rw [hg', ← Algebra.smul_def, smul_smul])
  rw [h1, h2, h]

end HopfAlgebra

namespace HopfAlgebra.CellDatum

section Stable

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y) {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)
  (hn : ∀ (i : ι) (m : ℤ) (v : V), ∃ k, (modeMap ρ m (D.rootVector i) ^ k) v = 0)

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {S : Submodule ℂ (ℂ ⊗[ℂ] V)}

include hn hD in
/-- A subspace that is stable under the root loops with coefficients in a set of series that contains
the constants is stable under all loops with these coefficients. -/
theorem seriesAction_mem_of_root {F : Set (LaurentSeries ℂ)}
    (hF : ∀ c : ℂ, Algebra.ofId ℂ (LaurentSeries ℂ) c ∈ F)
    (hS : ∀ i, ∀ f ∈ F, ∀ u ∈ S, seriesAction hρ ℂ (f ⊗ₜ D.rootVector i) u ∈ S)
    {f : LaurentSeries ℂ} (hf : f ∈ F) (x : PointDerivation ℂ H) {u : ℂ ⊗[ℂ] V} (hu : u ∈ S) :
    seriesAction hρ ℂ (f ⊗ₜ x) u ∈ S := by
  obtain ⟨m, c, i, b, hb, hc⟩ := D.exists_span_conjugates hD
  have hx : x ∈ Submodule.span ℂ (Set.range b) := hb ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    exact S.add_mem hx hy
  | smul r x _ hx =>
    rw [TensorProduct.tmul_smul, map_smul, LinearMap.smul_apply]
    exact S.smul_mem r hx
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    set w : List (ι × LaurentSeries ℂ) :=
      (c j).map (Prod.map id (Algebra.ofId ℂ (LaurentSeries ℂ)))
    have hw : D.wordLoop w = pointsMap ℂ H (Algebra.ofId ℂ (LaurentSeries ℂ)) (D.word (c j)) := by
      rw [wordLoop, word, map_list_prod, List.map_map, List.map_map]
      congr 1
      exact List.map_congr_left fun p _ => (D.map_x _ p.1 p.2).symm
    obtain ⟨r, hr⟩ := D.covers_wordOperator hρ hn w (f ⊗ₜ D.rootVector (i j)) (f ⊗ₜ b j) (by
      rw [hw]
      exact toConv_loopForm_tmul_mul (hc j) f)
    have hT : ∀ (w : List (ι × LaurentSeries ℂ)), (∀ p ∈ w, p.2 ∈ F) → ∀ u ∈ S,
        D.wordOperator hρ hn w u ∈ S ∧ (D.wordOperator hρ hn w).symm u ∈ S := fun w => by
      induction w with
      | nil => exact fun _ u hu => ⟨hu, hu⟩
      | cons p w ih =>
        intro hw u hu
        have hp := hS p.1 p.2 (hw p List.mem_cons_self)
        have ih' := ih fun q hq => hw q (List.mem_cons_of_mem p hq)
        exact ⟨LieAlgebra.expSum_mem hp (ih' u hu).1,
          (ih' _ (LieAlgebra.expSum_mem (a := -(seriesAction hρ ℂ (p.2 ⊗ₜ D.rootVector p.1)))
            (fun u hu => S.neg_mem (hp u hu)) hu)).2⟩
    have hwF : ∀ p ∈ w, p.2 ∈ F := fun p hp => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      exact hF q.2
    have h1 := LinearMap.congr_fun hr ((D.wordOperator hρ hn w).symm u)
    simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1
    rw [eq_sub_of_add_eq h1.symm]
    exact S.sub_mem (hT w hwF _ (hS _ f hf _ (hT w hwF u hu).2)).1 (S.smul_mem r hu)

end Stable

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℕ}
  (N : D.VacuumModule hκ hκs ℓ) {C : TwoChartCurve ℂ} (E : C.Disc)

/-- The vector of a word on the curve. -/
def VacuumModule.vector {R : Type} [CommRing R] [Algebra ℂ R] (w : List (ι × R ⊗[ℂ] C.A)) :
    R ⊗[ℂ] N.V :=
  D.wordVector N.isSmooth N.v₀ (w.map fun p => (p.1, LaurentSeries.expand E.exp R p.2))

/-- The value of a linear form at a word is its value at the vector. -/
theorem VacuumModule.value_eq {R : Type} [CommRing R] [Algebra ℂ R] (φ : Module.Dual ℂ N.V)
    (w : List (ι × R ⊗[ℂ] C.A)) : N.value E φ w = evalForm R φ (N.vector E w) :=
  rfl

/-- Expansions are linear. -/
theorem expand_smul {R : Type} [CommRing R] [Algebra ℂ R] (c : ℂ) (a : R ⊗[ℂ] C.A) :
    LaurentSeries.expand E.exp R (c • a) = c • LaurentSeries.expand E.exp R a := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  | tmul r a =>
    ext n
    rw [TensorProduct.smul_tmul', LaurentSeries.expand_tmul, LaurentSeries.expand_tmul,
      HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      HahnSeries.coeff_smul, HahnSeries.coeff_smul, smul_assoc]

variable [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]
  (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤)

include hD

/-- **The vectors of the words that end in a given word span the vacuum module.** -/
theorem VacuumModule.span_vector_eq_top (w : List (ι × ℂ ⊗[ℂ] C.A)) :
    Submodule.span ℂ (Set.range fun v => N.vector E (v ++ w)) = ⊤ := by
  set S := Submodule.span ℂ (Set.range fun v => N.vector E (v ++ w)) with hS
  have hn := N.isVacuumModule.exists_pow_apply_eq_zero
  have h1 : ∀ i (a : ℂ ⊗[ℂ] C.A), ∀ u ∈ S, LieAlgebra.expSum (k := ℂ)
      (seriesAction N.isSmooth ℂ (LaurentSeries.expand E.exp ℂ a ⊗ₜ D.rootVector i)) u ∈ S :=
    fun i a => by
      let L := loopExp (e := D.rootVector i) N.isSmooth (D.form_rootVector_self i hκ) (hn i)
        (LaurentSeries.expand E.exp ℂ a)
      have h2 : S ≤ S.comap L.toLinearMap := Submodule.span_le.2 (by
        rintro _ ⟨v, rfl⟩
        exact Submodule.subset_span ⟨(i, a) :: v, rfl⟩)
      exact fun u hu => h2 hu
  have h2 : ∀ i (a : ℂ ⊗[ℂ] C.A), ∀ u ∈ S,
      seriesAction N.isSmooth ℂ (LaurentSeries.expand E.exp ℂ a ⊗ₜ D.rootVector i) u ∈ S :=
    fun i a u hu => LieAlgebra.apply_mem_of_forall_expSum_mem S
      (exists_pow_restrictScalars_apply_eq_zero N.isSmooth (D.form_rootVector_self i hκ) (hn i) _ u)
      fun c => by
        have h3 := h1 i (c • a) u hu
        rw [expand_smul, ← TensorProduct.smul_tmul', map_smul] at h3
        exact h3
  have h3 : ∀ i (f : LaurentSeries ℂ), ∀ u ∈ S,
      seriesAction N.isSmooth ℂ (f ⊗ₜ D.rootVector i) u ∈ S := fun i f u hu => by
    obtain ⟨n, hn⟩ := exists_forall_seriesAction_apply_eq_zero N.isSmooth u
    obtain ⟨a, ha⟩ := E.exists_sub_mem f n
    have h4 : LaurentSeries.expand E.exp ℂ (1 ⊗ₜ a) = E.exp a := by
      rw [LaurentSeries.expand_tmul, map_one, one_mul]
      ext n
      simp
    have h5 := hn _ (D.rootVector i) ha
    rw [TensorProduct.sub_tmul, map_sub, LinearMap.sub_apply, sub_eq_zero] at h5
    rw [← h5, ← h4]
    exact h2 i _ u hu
  let S' : Submodule ℂ N.V := S.comap (TensorProduct.mk ℂ ℂ N.V 1)
  have h4 : ∀ u, ∀ v ∈ S', N.ρ.toLieHom u v ∈ S' := fun u v hv =>
    apply_mem_of_loop_apply_mem N.ρ (fun f x v hv => by
      obtain ⟨n, hn'⟩ := N.isSmooth v
      rw [loop_apply_eq_sum N.ρ (fun d hd => hn' d x hd) (lo := f.order) (hi := n)
        (fun k hk => HahnSeries.coeff_eq_zero_of_lt_order hk) (by omega)]
      refine sum_mem fun k _ => S'.smul_mem _ ?_
      have h5 := D.seriesAction_mem_of_root N.isSmooth hn hD (F := Set.univ) (fun _ => trivial)
        (fun i f _ => h3 i f) (f := HahnSeries.single k 1) trivial x hv
      rwa [TensorProduct.mk_apply, seriesAction_single_tmul, mul_one] at h5) u hv
  have h5 : ∀ z : ℂ ⊗[ℂ] N.V, z = 1 ⊗ₜ TensorProduct.lid ℂ N.V z := fun z =>
    ((TensorProduct.lid ℂ N.V).symm_apply_apply z).symm
  rcases N.eq_bot_or_top S' h4 with h | h
  · have h6 : TensorProduct.lid ℂ N.V (N.vector E w) ∈ S' := by
      change (1 : ℂ) ⊗ₜ _ ∈ S
      rw [← h5]
      exact Submodule.subset_span ⟨[], rfl⟩
    rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff, VacuumModule.vector,
      ← D.wordOperator_vacuum N.isSmooth hn, LinearEquiv.map_eq_zero_iff] at h6
    exact absurd (by simpa using congrArg (TensorProduct.lid ℂ N.V) h6) N.isVacuumModule.ne_zero
  · exact eq_top_iff.2 fun z _ => by
      rw [h5 z]
      exact (h ▸ Submodule.mem_top : TensorProduct.lid ℂ N.V z ∈ S')

/-- A linear form that is not zero has a value that is not zero at a word that ends in a given
word. -/
theorem exists_value_append_ne_zero {φ : Module.Dual ℂ N.V} (hφ : φ ≠ 0)
    (w : List (ι × ℂ ⊗[ℂ] C.A)) : ∃ v, N.value E φ (v ++ w) ≠ 0 := by
  by_contra! h
  refine hφ (LinearMap.ext fun v => ?_)
  have h1 : (1 : ℂ) ⊗ₜ v ∈ Submodule.span ℂ (Set.range fun v => N.vector E (v ++ w)) :=
    N.span_vector_eq_top E hD w ▸ Submodule.mem_top
  have h2 : Submodule.span ℂ (Set.range fun v => N.vector E (v ++ w)) ≤
      LinearMap.ker (evalForm ℂ φ) := Submodule.span_le.2 (by
    rintro _ ⟨v, rfl⟩
    exact h v)
  simpa [evalForm] using h2 h1

end HopfAlgebra.CellDatum
