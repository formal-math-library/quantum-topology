import Canon.Lemmas.Homology.Iterated
import Canon.Lemmas.Soergel.Rasmussen.Components

/-!
# Triply graded homology as an iterated homology

For a complex `M` of graded bimodules the triply graded homology is built from graded pieces:
Koszul cycles and boundaries of a fixed tridegree. The Koszul differential is homogeneous, so the
triply graded homology is the iterated homology of the Koszul differential and of the differential
of `M` on the module of all Koszul chains.

## Main results

* `FurtherTheorems.TriplyGraded.nonempty_iterHomology_linearEquiv_tripleHomology`.
* `FurtherTheorems.TriplyGraded.nonempty_tripleHomology_shift`.
-/

open Soergel Soergel.BimoduleComplex

namespace FurtherTheorems.TriplyGraded

variable {k : Type} [Field k] {n : ℕ} (M : BimoduleComplex k n)

/-- A chain of a tridegree that is a Koszul boundary is the boundary of a homogeneous chain. -/
theorem mem_hochschildBoundaries_of_mem_range {i p b : ℤ} {f : Finset (Fin n) → M.carrier}
    (hf : f ∈ M.koszulChains i p b) (hr : f ∈ LinearMap.range M.hochschildDiff) :
    f ∈ M.hochschildBoundaries i p b := by
  rw [← M.chainComp_of_mem hf]
  exact M.chainComp_mem_hochschildBoundaries i p b hr

/-- The triply graded homology is the iterated homology of the Koszul differential and of the
differential of the complex. -/
theorem nonempty_iterHomology_linearEquiv_tripleHomology (i p b : ℤ) :
    Nonempty (iterHomology M.hochschildDiff M.vert (M.koszulChains i p (b - 1))
      (M.koszulChains i p b) ≃ₗ[k] tripleHomology M i p b) := by
  have hcyc : ∀ z ∈ iterCycles M.hochschildDiff M.vert (M.koszulChains i p b),
      z ∈ M.hochschildCycles i p b := fun z hz =>
    ⟨(mem_iterCycles.1 hz).1, LinearMap.mem_ker.2 (mem_iterCycles.1 hz).2.1⟩
  let ι : ↥(iterCycles M.hochschildDiff M.vert (M.koszulChains i p b)) →ₗ[k]
      hochschildHomology M i p b :=
    hochschildHomology.mk M i p b ∘ₗ
      (LinearMap.id.restrict (p := iterCycles M.hochschildDiff M.vert (M.koszulChains i p b))
        (q := M.hochschildCycles i p b) hcyc)
  have hι : ∀ z, ι z ∈ LinearMap.ker (hochschildHomologyMap M i p b (b + 1) rfl) := by
    rintro ⟨z, hz⟩
    obtain ⟨hzP, -, y, hy⟩ := mem_iterCycles.1 hz
    rw [LinearMap.mem_ker]
    change hochschildHomology.mk M i p (b + 1) ⟨M.vert z, _⟩ = 0
    rw [hochschildHomology.mk_eq_zero_iff]
    exact mem_hochschildBoundaries_of_mem_range M (M.compLeft_d_mem_koszulChains rfl hzP) ⟨y, hy⟩
  let g : ↥(iterCycles M.hochschildDiff M.vert (M.koszulChains i p b)) →ₗ[k]
      tripleHomology M i p b :=
    (Submodule.mkQ _) ∘ₗ (ι.codRestrict _ hι)
  have hker : LinearMap.ker g =
      (iterBoundaries M.hochschildDiff M.vert (M.koszulChains i p (b - 1))
        (M.koszulChains i p b)).submoduleOf
        (iterCycles M.hochschildDiff M.vert (M.koszulChains i p b)) := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker]
    change Submodule.Quotient.mk _ = 0 ↔
      z ∈ iterBoundaries M.hochschildDiff M.vert (M.koszulChains i p (b - 1)) (M.koszulChains i p b)
    rw [Submodule.Quotient.mk_eq_zero]
    change ι ⟨z, hz⟩ ∈
      LinearMap.range (hochschildHomologyMap M i p (b - 1) b (sub_add_cancel b 1)) ↔ _
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨⟨v, hv⟩, rfl⟩ := hochschildHomology.mk_surjective M i p (b - 1) c
      have h1 : hochschildHomology.mk M i p b
          (⟨M.vert v, M.compLeft_d_mem_hochschildCycles (sub_add_cancel b 1) v hv⟩ -
            ⟨z, hcyc z hz⟩) = 0 := by
        rw [map_sub, sub_eq_zero]
        exact hc
      rw [hochschildHomology.mk_eq_zero_iff] at h1
      obtain ⟨u, hu, hDu⟩ : M.vert v - z ∈ M.hochschildBoundaries i p b := h1
      refine mem_iterBoundaries.2 ⟨-u, v, ?_, hv.1, LinearMap.mem_ker.1 hv.2, ?_⟩
      · rw [map_neg, hDu]
        exact neg_mem (sub_mem (M.compLeft_d_mem_koszulChains (sub_add_cancel b 1) hv.1)
          (hcyc z hz).1)
      · rw [map_neg, hDu]
        abel
    · intro h
      obtain ⟨u, v, hu, hv, hDv, rfl⟩ := mem_iterBoundaries.1 h
      have hvc : v ∈ M.hochschildCycles i p (b - 1) := ⟨hv, LinearMap.mem_ker.2 hDv⟩
      refine ⟨hochschildHomology.mk M i p (b - 1) ⟨v, hvc⟩, ?_⟩
      rw [hochschildHomologyMap_mk, ← sub_eq_zero]
      change hochschildHomology.mk M i p b
        (⟨M.vert v, M.compLeft_d_mem_hochschildCycles (sub_add_cancel b 1) v hvc⟩ -
          ⟨_, hcyc _ hz⟩) = 0
      rw [hochschildHomology.mk_eq_zero_iff]
      change M.vert v - (M.hochschildDiff u + M.vert v) ∈ M.hochschildBoundaries i p b
      have h2 : M.vert v - (M.hochschildDiff u + M.vert v) = -(M.hochschildDiff u) := by abel
      rw [h2]
      exact neg_mem (mem_hochschildBoundaries_of_mem_range M hu ⟨u, rfl⟩)
  have hsurj : Function.Surjective g := by
    intro c
    obtain ⟨⟨c', hc'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨⟨z, hz⟩, rfl⟩ := hochschildHomology.mk_surjective M i p b c'
    have h0 : hochschildHomology.mk M i p (b + 1)
        ⟨M.vert z, M.compLeft_d_mem_hochschildCycles rfl z hz⟩ = 0 := LinearMap.mem_ker.1 hc'
    rw [hochschildHomology.mk_eq_zero_iff] at h0
    obtain ⟨y, -, hy⟩ : M.vert z ∈ M.hochschildBoundaries i p (b + 1) := h0
    have hzi : z ∈ iterCycles M.hochschildDiff M.vert (M.koszulChains i p b) :=
      mem_iterCycles.2 ⟨hz.1, LinearMap.mem_ker.1 hz.2, y, hy⟩
    exact ⟨⟨z, hzi⟩, rfl⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker.symm).trans (g.quotKerEquivOfSurjective hsurj)⟩

/-- The triply graded homology of a complex with shifted internal degree. -/
theorem nonempty_tripleHomology_shift (s i q c : ℤ) :
    Nonempty (tripleHomology (M.shift s 0) i q c ≃ₗ[k] tripleHomology M i (q - s) c) := by
  have h1 : (M.shift s 0).vert = M.vert := by
    refine LinearMap.ext fun f => funext fun I => ?_
    change (((0 : ℤ).negOnePow : ℤ) : k) • M.d (f I) = M.d (f I)
    rw [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_smul]
  have h2 : ∀ c, (M.shift s 0).koszulChains i q c = M.koszulChains i (q - s) c := fun c =>
    congrArg (M.koszulChains i (q - s)) (sub_zero c)
  obtain ⟨e⟩ := nonempty_iterHomology_linearEquiv_tripleHomology (M.shift s 0) i q c
  obtain ⟨e'⟩ := nonempty_iterHomology_linearEquiv_tripleHomology M i (q - s) c
  have h3 : Nonempty (iterHomology M.hochschildDiff M.vert (M.koszulChains i (q - s) (c - 1))
      (M.koszulChains i (q - s) c) ≃ₗ[k] tripleHomology (M.shift s 0) i q c) := by
    rw [← h1, ← h2, ← h2]
    exact ⟨e⟩
  exact ⟨h3.some.symm.trans e'⟩

end FurtherTheorems.TriplyGraded
