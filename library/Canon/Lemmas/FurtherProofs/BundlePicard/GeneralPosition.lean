/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopBaseChange
import Canon.Lemmas.FurtherProofs.BasicBundle.WordLevel
import Canon.Lemmas.FurtherProofs.BasicBundle.WordSpan
import Canon.Lemmas.FurtherProofs.BundlePicard.VacuumGrading

/-!
# General position in the vacuum module

The words of root loops without pole move finitely many vectors of the vacuum module, none of them
zero, to vectors whose component along the vacuum is not zero.

## Main results

* `HopfAlgebra.CellDatum.VacuumModule.exists_apply_wordApply_ne_zero_of_ne_zero`: one vector.
* `HopfAlgebra.CellDatum.VacuumModule.exists_apply_wordApply_ne_zero`: **general position.**
-/

noncomputable section

open HopfAlgebra TensorProduct LieAlgebra.AffineLaurent
open LaurentSeries (degreeGE)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.CellDatum.VacuumModule

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  {D : CellDatum ℂ H ι X Y} {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} [Algebra.FiniteType ℂ H]
  [Module.Finite ℤ X] (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) {ℓ : ℕ}
  (N : D.VacuumModule hκ hκs ℓ)

include hD

/-- A word without pole moves a vector that is not zero to one on which a linear form that kills the
loops in `t⁻¹` but not the vacuum is not zero. -/
theorem exists_apply_wordApply_ne_zero_of_ne_zero {χ : Module.Dual ℂ N.V} (h0 : χ N.v₀ ≠ 0)
    (hχ : ∀ (n : ℕ) (x : PointDerivation ℂ H) (v : N.V), χ (modeMap N.ρ (-n) x v) = 0) {u : N.V}
    (hu : u ≠ 0) : ∃ w : List (ι × LaurentSeries ℂ), (∀ q ∈ w, q.2 ∈ degreeGE 0) ∧
      χ (D.wordApply N.ρ w u) ≠ 0 := by
  have hn : ∀ (i : ι) (m : ℤ) (v : N.V), ∃ k, (modeMap N.ρ m (D.rootVector i) ^ k) v = 0 :=
    N.isVacuumModule.exists_pow_apply_eq_zero
  let W : Set (List (ι × LaurentSeries ℂ)) := {w | ∀ q ∈ w, q.2 ∈ degreeGE 0}
  let S : Submodule ℂ (ℂ ⊗[ℂ] N.V) :=
    ⨅ w ∈ W, LinearMap.ker (evalForm ℂ χ ∘ₗ (D.wordOperator N.isSmooth hn w).toLinearMap)
  have hS : ∀ v, v ∈ S ↔ ∀ w ∈ W, evalForm ℂ χ (D.wordOperator N.isSmooth hn w v) = 0 :=
    fun v => by simp [S]
  have hroot : ∀ i, ∀ f ∈ (degreeGE 0 : AddSubgroup (LaurentSeries ℂ)), ∀ v ∈ S,
      seriesAction N.isSmooth ℂ (f ⊗ₜ D.rootVector i) v ∈ S := fun i f hf v hv =>
    LieAlgebra.apply_mem_of_forall_expSum_mem S
      (exists_pow_restrictScalars_apply_eq_zero N.isSmooth (D.form_rootVector_self i hκ) (hn i) _ v)
      fun c => (hS _).2 fun w hw => by
        have h1 := (hS v).1 hv (w ++ [(i, c • f)]) fun q hq => by
          rcases List.mem_append.1 hq with hq | hq
          · exact hw q hq
          · rw [List.mem_singleton.1 hq]
            exact fun n hn => (congrArg (c * ·) (hf n hn)).trans (mul_zero c)
        rw [D.wordOperator_append] at h1
        rw [← map_smul, TensorProduct.smul_tmul']
        exact h1
  let T : Submodule ℂ N.V := S.comap (TensorProduct.mk ℂ ℂ N.V 1)
  have hT : ∀ v, v ∈ T ↔ ∀ w ∈ W, χ (D.wordApply N.ρ w v) = 0 := fun v => by
    refine (hS _).trans (forall₂_congr fun w _ => ?_)
    rw [TensorProduct.mk_apply, D.wordOperator_vacuum, D.wordVector_eq_tmul]
    simp [evalForm]
  obtain ⟨P, hTP, hP, hPχ⟩ := N.exists_stable (S := T) fun f hf x v hv => by
    change (1 : ℂ) ⊗ₜ _ ∈ S
    rw [← seriesAction_one_tmul N.isSmooth]
    exact D.seriesAction_mem_of_root N.isSmooth hn hD
      (F := (degreeGE 0 : AddSubgroup (LaurentSeries ℂ)))
      (fun c => LaurentSeries.mem_degreeGE.2 fun n hn => HahnSeries.coeff_single_of_ne hn.ne) hroot
      hf x hv
  have h1 : P ≤ LinearMap.ker χ :=
    hPχ _ (fun v hv => (hT v).1 hv [] (by simp [W])) fun n x v _ => hχ n x v
  have h2 : P = ⊥ :=
    (N.eq_bot_or_top P hP).resolve_right fun h => h0 (h1 (h ▸ Submodule.mem_top))
  by_contra! h
  exact hu ((Submodule.mem_bot ℂ).1 (h2 ▸ hTP ((hT u).2 h)))

/-- **General position**: there is a linear form with value `1` at the vacuum that kills the loops
in `t⁻¹`, and for finitely many vectors that are not zero there is a word without pole that moves
them to vectors on which it is not zero. -/
theorem exists_apply_wordApply_ne_zero :
    ∃ χ : Module.Dual ℂ N.V, χ N.v₀ = 1 ∧
      (∀ (n : ℕ) (x : PointDerivation ℂ H) (v : N.V),
        χ (N.ρ.toLieHom (loop hκ hκs (HahnSeries.single (-n : ℤ) 1 ⊗ₜ x)) v) = 0) ∧
      ∀ (J : Type) [Finite J] (u : J → N.V), (∀ j, u j ≠ 0) →
        ∃ w : List (ι × LaurentSeries ℂ), (∀ q ∈ w, q.2 ∈ degreeGE 0) ∧
          ∀ j, χ (D.wordApply N.ρ w (u j)) ≠ 0 := by
  classical
  obtain ⟨χ, h0, hχ⟩ := N.exists_projection
  refine ⟨χ, h0, hχ, fun J _ u hu => ?_⟩
  have := Fintype.ofFinite J
  have hn : ∀ (i : ι) (m : ℤ) (v : N.V), ∃ k, (modeMap N.ρ m (D.rootVector i) ^ k) v = 0 :=
    N.isVacuumModule.exists_pow_apply_eq_zero
  suffices h : ∀ s : Finset J, ∃ w : List (ι × LaurentSeries ℂ), (∀ q ∈ w, q.2 ∈ degreeGE 0) ∧
      ∀ j ∈ s, χ (D.wordApply N.ρ w (u j)) ≠ 0 by simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨w, hw, hws⟩ := ih
    obtain ⟨w', hw', hwa⟩ := N.exists_apply_wordApply_ne_zero_of_ne_zero hD (by simp [h0]) hχ (hu a)
    let sc : ℂ → List (ι × LaurentSeries ℂ) → List (ι × LaurentSeries ℂ) := fun c w =>
      w.map (Prod.map id fun f => c • f)
    let sp : Polynomial ℂ → List (ι × LaurentSeries ℂ) → List (ι × LaurentSeries (Polynomial ℂ)) :=
      fun q w => w.map (Prod.map id fun f => q • f.map (Algebra.ofId ℂ (Polynomial ℂ)))
    let p : J → Polynomial ℂ := fun j => evalForm (Polynomial ℂ) χ (D.wordVector N.isSmooth (u j)
      (sp Polynomial.X w ++ sp (1 - Polynomial.X) w'))
    have hp : ∀ (j : J) (c : ℂ), (p j).eval c =
        χ (D.wordApply N.ρ (sc c w ++ sc (1 - c) w') (u j)) := fun j c => by
      have h1 : ∀ q (w : List (ι × LaurentSeries ℂ)), (sp q w).map
          (Prod.map id fun f => f.map (Polynomial.aeval c : Polynomial ℂ →ₐ[ℂ] ℂ)) =
            sc (q.eval c) w := fun q w => by
        simp only [sp, sc, List.map_map]
        refine List.map_congr_left fun p _ => Prod.ext rfl (HahnSeries.ext (funext fun n => ?_))
        simp [Polynomial.aeval_def, Algebra.ofId_apply]
      have h2 := evalForm_rTensor (Polynomial.aeval c) χ (D.wordVector N.isSmooth (u j)
        (sp Polynomial.X w ++ sp (1 - Polynomial.X) w'))
      rw [D.rTensor_wordVector _ N.isSmooth hn, List.map_append, h1, h1, D.wordVector_eq_tmul] at h2
      rw [← Polynomial.coe_aeval_eq_eval, ← h2]
      simp [evalForm]
    have happend : ∀ (w w' : List (ι × LaurentSeries ℂ)) v, D.wordApply N.ρ (w ++ w') v =
        D.wordApply N.ρ w (D.wordApply N.ρ w' v) := fun w w' v => List.foldr_append ..
    have hzero : ∀ (w : List (ι × LaurentSeries ℂ)) v, D.wordApply N.ρ (sc 0 w) v = v :=
      fun w v => by
        induction w with
        | nil => rfl
        | cons p w ih =>
          change LieAlgebra.expSum (N.ρ.toLieHom (loop hκ hκs (((0 : ℂ) • p.2) ⊗ₜ _)))
            (D.wordApply N.ρ (sc 0 w) v) = v
          rw [ih, show (0 : ℂ) • p.2 = 0 from HahnSeries.ext (funext fun n => zero_mul _),
            TensorProduct.zero_tmul, map_zero, map_zero,
            LieAlgebra.expSum_eq_sum (N := 1) (by simp)]
          simp
    have hone : ∀ w, sc 1 w = w := fun w =>
      (List.map_congr_left (f := Prod.map id fun f => (1 : ℂ) • f) (g := id) fun p _ =>
        Prod.ext rfl (HahnSeries.ext (funext fun n => one_mul _))).trans (List.map_id w)
    have h1 : ∏ j ∈ insert a s, p j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j hj h => by
      rcases Finset.mem_insert.1 hj with rfl | hj
      · have h2 := hp j 0
        rw [h, Polynomial.eval_zero, happend, hzero, sub_zero, hone] at h2
        exact hwa h2.symm
      · have h2 := hp j 1
        rw [h, Polynomial.eval_zero, happend, sub_self, hzero, hone] at h2
        exact hws j hj h2.symm
    obtain ⟨c, hc⟩ : ∃ c, (∏ j ∈ insert a s, p j).eval c ≠ 0 := by
      by_contra! h
      exact h1 (Polynomial.funext fun c => by rw [h, Polynomial.eval_zero])
    have hsc : ∀ (c : ℂ) (w : List (ι × LaurentSeries ℂ)), (∀ q ∈ w, q.2 ∈ degreeGE 0) →
        ∀ q ∈ sc c w, q.2 ∈ degreeGE 0 := fun c w hw q hq => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hq
      exact fun n hn => (congrArg (c * ·) (hw r hr n hn)).trans (mul_zero c)
    refine ⟨sc c w ++ sc (1 - c) w', fun q hq => ?_, fun j hj => ?_⟩
    · exact (List.mem_append.1 hq).elim (hsc c w hw q) (hsc _ w' hw' q)
    · rw [← hp]
      rw [Polynomial.eval_prod] at hc
      exact Finset.prod_ne_zero_iff.1 hc j hj

end HopfAlgebra.CellDatum.VacuumModule
