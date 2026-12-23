/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Homology.FilteredComplex
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Homology.HomologicalComplex

/-!
# Filtrations by subcomplexes

A complex of modules with a decreasing filtration by subcomplexes is the same as a filtered complex
that is recorded inside the direct sum of its terms.

## Main results

* `FilteredComplex.OfModules.isFiltration_iff`: the filtrations of a complex.
* `FilteredComplex.OfModules.exists_homologicalComplex`: the complex of a filtered complex.
-/

open CategoryTheory DirectSum

namespace FilteredComplex.OfModules

universe u v w

variable {R : Type u} [Ring R] {ι : Type w} {c : ComplexShape ι}

/-- The terms of a direct sum are independent and span it. -/
theorem iSupIndep_range_lof [DecidableEq ι] (X : ι → Type v) [∀ i, AddCommGroup (X i)]
    [∀ i, Module R (X i)] : iSupIndep (fun i => LinearMap.range (lof R ι X i)) ∧
      ⨆ i, LinearMap.range (lof R ι X i) = ⊤ := by
  refine ⟨fun i => Submodule.disjoint_def.2 ?_, eq_top_iff.2 fun x _ => ?_⟩
  · rintro _ ⟨x, rfl⟩ hx
    have h : ⨆ (j) (_ : j ≠ i), LinearMap.range (lof R ι X j) ≤
        LinearMap.ker (DirectSum.component R ι X i) := iSup₂_le fun j hj => by
      rintro _ ⟨y, rfl⟩
      exact (component.of R i j y).trans (dif_neg hj)
    have h1 := component.lof_self R i x
    rw [LinearMap.mem_ker.1 (h hx)] at h1
    rw [← h1, map_zero]
  · induction x using DirectSum.induction_on with
    | zero => exact zero_mem _
    | of i x => exact Submodule.mem_iSup_of_mem i ⟨x, rfl⟩
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- **Filtrations by subcomplexes.** Submodules `F i p` of the terms of a complex `K` decrease in `p`
and are subcomplexes exactly if they are the filtration of a filtered complex with the terms and the
differential of `K`. -/
theorem isFiltration_iff (K : HomologicalComplex (ModuleCat.{v} R) c)
    (F : ∀ i, ℤ → Submodule R (K.X i)) :
    ((∀ i, Antitone (F i)) ∧ ∀ i j p, ∀ x ∈ F i p, K.d i j x ∈ F j p) ↔
      ∃ (C : OfModules.{u, max v w} R c) (e : ∀ i, K.X i ≃ₗ[R] C.component i),
        (∀ i j, c.Rel i j → ∀ x, ((e j (K.d i j x) : C.component j) : C.space) =
          C.differential (e i x)) ∧ ∀ i p x, x ∈ F i p ↔ (e i x : C.space) ∈ C.piece i p := by
  classical
  constructor
  · rintro ⟨h1, h2⟩
    let l (i) : K.X i →ₗ[R] ⨁ i, K.X i := lof R ι (fun i => K.X i) i
    have hl (i) : Function.Injective (l i) := DirectSum.of_injective i
    let D : (⨁ i, K.X i) →ₗ[R] ⨁ i, K.X i := toModule R ι _ fun i =>
      l (c.next i) ∘ₗ (K.d i (c.next i)).hom
    have hD (i j) (h : c.Rel i j) (x : K.X i) : D (l i x) = l j (K.d i j x) := by
      obtain rfl := c.next_eq' h
      exact toModule_lof ..
    have hD' (i) (h : ∀ j, ¬ c.Rel i j) (x : K.X i) : D (l i x) = 0 := by
      refine (toModule_lof ..).trans ?_
      rw [K.shape _ _ (h _)]
      exact map_zero (l _)
    refine ⟨{ space := ModuleCat.of R (⨁ i, K.X i)
              differential := D
              component := fun i => LinearMap.range (l i)
              piece := fun i p => (F i p).map (l i)
              antitone := fun i p q hpq => Submodule.map_mono (h1 i hpq)
              piece_le_component := fun i p => LinearMap.map_le_range
              iSupIndep_component := ?_
              iSup_component := ?_
              differential_comp_self := ?_
              component_le_comap := ?_
              component_le_ker := ?_
              piece_le_comap := ?_ }, fun i => LinearEquiv.ofInjective (l i) (hl i), ?_, ?_⟩
    · exact (iSupIndep_range_lof fun i => K.X i).1
    · exact (iSupIndep_range_lof fun i => K.X i).2
    · refine DirectSum.linearMap_ext _ fun i => LinearMap.ext fun x => ?_
      change D (D (l i x)) = 0
      by_cases h : ∃ j, c.Rel i j
      · obtain ⟨j, hj⟩ := h
        rw [hD i j hj]
        by_cases h' : ∃ k, c.Rel j k
        · obtain ⟨k, hk⟩ := h'
          rw [hD j k hk]
          have := congrArg (fun f => l k (f.hom x)) (K.d_comp_d i j k)
          exact this.trans (map_zero (l k))
        · exact hD' j (not_exists.1 h') _
      · rw [hD' i (not_exists.1 h), map_zero]
    · rintro i j h _ ⟨x, rfl⟩
      exact ⟨_, (hD i j h x).symm⟩
    · rintro i h _ ⟨x, rfl⟩
      exact hD' i h x
    · rintro i j p h _ ⟨x, hx, rfl⟩
      exact ⟨_, h2 i j p x hx, (hD i j h x).symm⟩
    · exact fun i j h x => (hD i j h x).symm
    · intro i p x
      change x ∈ F i p ↔ l i x ∈ (F i p).map (l i)
      refine ⟨Submodule.mem_map_of_mem, fun h => ?_⟩
      obtain ⟨y, hy, h⟩ := Submodule.mem_map.1 h
      exact hl i h ▸ hy
  · rintro ⟨C, e, he, hF⟩
    refine ⟨fun i p q hpq x hx => (hF i p x).2 (C.antitone i hpq ((hF i q x).1 hx)),
      fun i j p x hx => ?_⟩
    by_cases h : c.Rel i j
    · exact (hF j p _).2 (he i j h x ▸ C.piece_le_comap i j p h ((hF i p x).1 hx))
    · rw [K.shape i j h]
      exact zero_mem _

/-- **Every filtered complex** in this sense comes from a complex of modules, whose terms are its
components. -/
theorem exists_homologicalComplex (C : OfModules.{u, v} R c) :
    ∃ (K : HomologicalComplex (ModuleCat.{v} R) c) (e : ∀ i, K.X i ≃ₗ[R] C.component i),
      ∀ i j, c.Rel i j → ∀ x, ((e j (K.d i j x) : C.component j) : C.space) =
        C.differential (e i x) := by
  classical
  let d (i j) (h : c.Rel i j) : C.component i →ₗ[R] C.component j :=
    C.differential.restrict (C.component_le_comap i j h)
  let D (i j) : ModuleCat.of R (C.component i) ⟶ ModuleCat.of R (C.component j) :=
    if h : c.Rel i j then ModuleCat.ofHom (d i j h) else 0
  have hD (i j) (h : c.Rel i j) : D i j = ModuleCat.ofHom (d i j h) := dif_pos h
  refine ⟨{ X := fun i => ModuleCat.of R (C.component i)
            d := D
            shape := fun i j h => dif_neg h
            d_comp_d' := fun i j k hij hjk => ?_ }, fun i => LinearEquiv.refl R _, fun i j h x => ?_⟩
  · rw [hD i j hij, hD j k hjk]
    ext x
    exact LinearMap.congr_fun C.differential_comp_self x.1
  · change ((D i j).hom x).1 = _
    rw [hD i j h]
    rfl

end FilteredComplex.OfModules
