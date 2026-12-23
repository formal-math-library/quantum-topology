import Canon.KnotResurgence.OneLoopInvariant
import Canon.ThreeDIndex.Index

/-!
# Flattenings are the integer solutions of the Neumann–Zagier equation

With the rows of a set of basic edges and of one peripheral loop at each cusp, the Neumann–Zagier
equation `A f + B f'' = ν` has as its integer solutions exactly the combinatorial flattenings: the
equations of the edges left out follow from those of the edges kept.
-/

open Finset Matrix

namespace TuraevViro.GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {ι : Type*}

/-- A sum of exponents against `(f, 1 - f - f'', f'')`, in terms of `f` and `f''` alone. -/
private theorem sum_flattening (c : T.Tet → Fin 3 → ℤ) (f f'' : T.Tet → ℤ) :
    ∑ t, ∑ j, c t j * ![f t, 1 - f t - f'' t, f'' t] j =
      ∑ t, (c t 0 - c t 1) * f t + ∑ t, (c t 2 - c t 1) * f'' t + ∑ t, c t 1 := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [Fin.sum_univ_three, Matrix.cons_val]
  ring

open Classical in
/-- Integers `f` and `f''` solve the Neumann–Zagier equation `A f + B f'' = ν` of basic edges and
peripheral loops, with `ν = (2, …, 2, 0, …, 0) - G' (1, …, 1)`, exactly if `(f, 1 - f - f'', f'')`
is a combinatorial flattening along every one of the loops. -/
theorem isCombinatorialFlattening_iff_neumannZagier [Nonempty ι] [Fintype ι] {e : T.Tet ≃ T.Edge}
    {r : ι ↪ T.Tet} {L : ι → T.CuspLoop}
    (hB : T.IsBasicEdges (fun _ => 1) ((univ \ univ.map r).map e.toEmbedding))
    (hL : ∃ f, ∀ i, T.IsCombinatorialFlattening (L i) f) (f f'' : T.Tet → ℤ) :
    (∀ i, T.IsCombinatorialFlattening (L i) fun t => ![f t, 1 - f t - f'' t, f'' t]) ↔
      (T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1) *ᵥ f +
          (T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1) *ᵥ f'' =
        (fun t => if t ∈ Set.range r then 0 else 2) - T.gluingMatrix e r L 1 *ᵥ 1 := by
  have hloop : ∀ k t j, T.gluingMatrix e r L j (r k) t = (L k).cornerCount t j := fun k t j => by
    rw [gluingMatrix, r.injective.extend_apply]
  have hedge : ∀ i ∉ Set.range r, ∀ t j, T.gluingMatrix e r L j i t = T.edgeCount (e i) t j :=
    fun i hi t j => by rw [gluingMatrix, Function.extend_apply' _ _ _ hi]
  have hrow : ∀ i, ((T.gluingMatrix e r L 0 - T.gluingMatrix e r L 1) *ᵥ f +
      (T.gluingMatrix e r L 2 - T.gluingMatrix e r L 1) *ᵥ f'' + T.gluingMatrix e r L 1 *ᵥ 1) i =
      ∑ t, ∑ j, T.gluingMatrix e r L j i t * ![f t, 1 - f t - f'' t, f'' t] j := fun i => by
    rw [sum_flattening fun t j => T.gluingMatrix e r L j i t]
    simp [mulVec, dotProduct]
  rw [eq_sub_iff_add_eq, funext_iff]
  simp only [hrow]
  constructor
  · intro h i
    by_cases hi : i ∈ Set.range r
    · obtain ⟨k, rfl⟩ := hi
      rw [if_pos ⟨k, rfl⟩, ← (h k).2.2.2]
      simp only [hloop]
    · rw [if_neg hi, ← (h (Classical.arbitrary ι)).2.2.1 (e i)]
      simp only [hedge i hi]
  · intro h i
    obtain ⟨g, hg⟩ := hL
    refine ⟨(hg i).1, fun t => by simp only [Fin.sum_univ_three, Matrix.cons_val]; ring,
      fun x => ?_, ?_⟩
    · -- the difference to a flattening pairs to zero with the kept rows, so with all rows
      have hg' : g = fun t => ![g t 0, 1 - g t 0 - g t 2, g t 2] := by
        funext t j
        have := (hg i).2.1 t
        rw [Fin.sum_univ_three] at this
        fin_cases j
        exacts [rfl, by simp; omega, rfl]
      let φ : (T.Tet → ℤ × ℤ) →ₗ[ℤ] ℤ := ∑ t, ((f t - g t 0) • LinearMap.fst ℤ ℤ ℤ +
        (f'' t - g t 2) • LinearMap.snd ℤ ℤ ℤ) ∘ₗ LinearMap.proj t
      have hφ : ∀ y, φ (T.edgeEquationRow (fun _ => 1) y) =
          ∑ t, ∑ j, (T.edgeCount y t j : ℤ) * ![f t, 1 - f t - f'' t, f'' t] j - 2 := fun y => by
        rw [← (hg i).2.2.1 y, hg', sum_flattening fun t j => (T.edgeCount y t j : ℤ),
          sum_flattening fun t j => (T.edgeCount y t j : ℤ), add_sub_add_right_eq_sub,
          ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
        simp only [φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.add_apply,
          LinearMap.smul_apply, LinearMap.proj_apply, LinearMap.fst_apply, LinearMap.snd_apply,
          edgeEquationRow, smul_eq_mul]
        refine sum_congr rfl fun t _ => ?_
        rw [show (1 + 2 : Fin 3) = 0 from rfl, show (1 + 1 : Fin 3) = 2 from rfl]
        ring
      have hker : Submodule.span ℤ (Set.range fun y : {y // y ∈
          (univ \ univ.map r).map e.toEmbedding} => T.edgeEquationRow (fun _ => 1) y.1) ≤
          LinearMap.ker φ := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨⟨y, hy⟩, rfl⟩
        obtain ⟨k, hk, rfl⟩ := mem_map.1 hy
        have hk' : k ∉ Set.range r := fun ⟨a, ha⟩ => by simp [← ha] at hk
        have := h k
        simp only [hedge k hk', if_neg hk'] at this
        exact (hφ _).trans (sub_eq_zero.2 this)
      exact sub_eq_zero.1 ((hφ x).symm.trans (hker (hB.2.2 x)))
    · have := h (r i)
      rw [if_pos ⟨i, rfl⟩] at this
      simpa only [hloop] using this

end TuraevViro.GluedTetrahedra
