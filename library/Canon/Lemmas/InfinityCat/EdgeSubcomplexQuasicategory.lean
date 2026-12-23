import Canon.InfinityCat.EdgeSubcomplex
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Horn
import Mathlib.Tactic.FinCases

/-!
# One-full subcategories are quasicategories

A set of edges of a quasicategory closed under composition cuts out a quasicategory: an inner horn
of dimension above two has all edges of its filler, and that of dimension two misses only the
composite.

See more: Lurie, *Higher topos theory*, Remark 1.2.11.

## Main results

* `InfinityCat.quasicategory_edgeSubcomplex`
-/

universe u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

/-- The simplices with edges in a set closed under composition form a quasicategory. -/
theorem quasicategory_edgeSubcomplex {X : SSet.{u}} [Quasicategory X] (P : Set (X _⦋1⦌))
    (hP : ∀ t : X _⦋2⦌, X.δ 2 t ∈ P → X.δ 0 t ∈ P → X.δ 1 t ∈ P) :
    Quasicategory (edgeSubcomplex X P : SSet.{u}) := by
  refine ⟨fun n i σ₀ h0 hn => ?_⟩
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h0 hn (σ₀ ≫ (edgeSubcomplex X P).ι)
  have hhorn : ∀ y : (Δ[n + 2] : SSet.{u}) _⦋1⦌, y ∈ (horn (n + 2) i).obj (op ⦋1⦌) →
      σ.app _ y ∈ P := fun y hy => by
    have h₁ : (σ₀.app (op ⦋1⦌) ⟨y, hy⟩).1 = σ.app (op ⦋1⦌) y :=
      congrArg (fun φ => φ.app (op ⦋1⦌) ⟨y, hy⟩) hσ
    have h₂ := (σ₀.app (op ⦋1⦌) ⟨y, hy⟩).2 (𝟙 _)
    rw [op_id, Functor.map_id_apply, h₁] at h₂
    exact h₂
  have hall : ∀ y : (Δ[n + 2] : SSet.{u}) _⦋1⦌, σ.app _ y ∈ P := by
    intro y
    by_cases hy : y ∈ (horn (n + 2) i).obj (op ⦋1⦌)
    · exact hhorn y hy
    obtain _ | n := n
    · obtain rfl : i = 1 := by
        fin_cases i
        · exact absurd h0 (lt_irrefl _)
        · rfl
        · exact absurd hn (lt_irrefl _)
      have hy₀ : y 0 = 0 ∧ y 1 = 2 := by
        rw [mem_horn_iff_notMem_range] at hy
        push Not at hy
        obtain ⟨a, ha⟩ := hy 0 (by decide)
        obtain ⟨b, hb⟩ := hy 2 (by decide)
        have hm : y 0 ≤ y 1 := stdSimplex.monotone_apply y (Fin.zero_le _)
        fin_cases a <;> fin_cases b <;> simp_all
      let top : (Δ[2] : SSet.{u}) _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)
      have hyt : y = (Δ[2] : SSet.{u}).δ 1 top := stdSimplex.ext _ _ fun l => by
        fin_cases l
        · exact hy₀.1
        · exact hy₀.2
      rw [hyt, δ_naturality_apply]
      refine hP _ ?_ ?_ <;> rw [← δ_naturality_apply] <;> refine hhorn _ ?_ <;>
        rw [mem_horn_iff_notMem_range]
      · exact ⟨2, by decide, fun ⟨l, hl⟩ => by fin_cases l <;> exact absurd hl (by decide)⟩
      · exact ⟨0, by decide, fun ⟨l, hl⟩ => by fin_cases l <;> exact absurd hl (by decide)⟩
    · exact absurd ((horn_obj_eq_univ i 1 (by omega)).symm ▸ Set.mem_univ y) hy
  have hr : Subcomplex.range σ ≤ edgeSubcomplex X P := by
    rintro d _ ⟨x, rfl⟩ e
    rw [← NatTrans.naturality_apply]
    exact hall _
  refine ⟨Subcomplex.lift σ hr, ?_⟩
  rw [← cancel_mono (edgeSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι]
  exact hσ

end InfinityCat
