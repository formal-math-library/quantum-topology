/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Tiles.TriangulationPattern
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.FlagTriangulation
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.PatternFlags

/-!
# Smooth flag complexes with many triangles

The flags of a pattern make a pattern again, so a closed oriented surface has flag complexes with
any number of triangles in each component, and their triangles can be taken smooth.

## Main results

* `FurtherTheorems.GraphHQFT.exists_flags`: different triangles in given components.
-/

open Set Function
open Relation (EqvGen)
open FieldTheoryResults.Orbifold (SurfacePattern FlagComplex)

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {S : BordismB.ClosedOrientedManifold 2}

/-- The triangles of a flag complex as a pattern. -/
def flagPattern {F : Type} [Fintype F] (K : FlagComplex S.carrier F) : SurfacePattern S where
  card := Fintype.card F
  tri i := K.tri ((Fintype.equivFin F).symm i)
  positive i := K.positive ((Fintype.equivFin F).symm i)
  mate a := (Fintype.equivFin F (K.adj a.2 ((Fintype.equivFin F).symm a.1)), a.2)
  mate_mate a := by simp [K.adj_adj]
  mate_ne a h := by
    have h₁ := congrArg K.positive ((Equiv.eq_symm_apply _).2 (Prod.ext_iff.1 h).1)
    rw [K.positive_adj] at h₁
    exact Bool.not_ne_self _ h₁
  tri_edge a q := by
    rw [Equiv.symm_apply_apply]
    exact K.tri_eq_tri_iff.2 ⟨rfl, .rel _ _ ⟨a.2, stdSimplex.map_succAbove_apply_self _ _, rfl⟩⟩
  direction a := by
    rw [Equiv.symm_apply_apply, K.positive_adj]
    cases K.positive ((Fintype.equivFin F).symm a.1) <;> simp
  glued := by
    rintro ⟨i, y⟩ ⟨i', y'⟩ h
    obtain ⟨hy, hfg⟩ := K.tri_eq_tri_iff.1 h
    simp only at hy hfg
    subst hy
    have key : ∀ f g, EqvGen (K.Around y) f g → EqvGen (fun z z' : Fin (Fintype.card F) × _ =>
        ∃ k q, z.2 = stdSimplex.map (Fin.succAbove k) q ∧
          z' = (Fintype.equivFin F (K.adj k ((Fintype.equivFin F).symm z.1)),
            stdSimplex.map k.succAbove q))
        (Fintype.equivFin F f, y) (Fintype.equivFin F g, y) := by
      intro f g hfg
      induction hfg with
      | rel f g hfg =>
        obtain ⟨j, hj, rfl⟩ := hfg
        obtain ⟨q, hq⟩ := stdSimplex.exists_map_succAbove_eq j y hj
        exact .rel _ _ ⟨j, q, hq.symm, by simp [hq]⟩
      | refl f => exact .refl _
      | symm f g _ ih => exact ih.symm _ _
      | trans f g k _ _ ih ih' => exact ih.trans _ _ _ ih'
    simpa using key _ _ hfg
  surjective p := by
    obtain ⟨f, y, h⟩ := K.surjective p
    exact ⟨Fintype.equivFin F f, y, by rw [Equiv.symm_apply_apply, h]⟩
  vertex_injective i l l' h := by
    have h' := congrFun (congrArg Subtype.val (K.tri_eq_tri_iff.1 h).1) l'
    by_contra hne
    simp [Ne.symm hne] at h'

/-- Different triangles of a pattern in given components. -/
theorem exists_pattern_injective {ι : Type*} [Finite ι] (x : ι → S.carrier) :
    ∃ (P : SurfacePattern S) (f : ι → Fin P.card), Injective f ∧
      ∀ i y, P.tri (f i) y ∈ connectedComponent (x i) := by
  classical
  cases nonempty_fintype ι
  suffices key : ∀ s : Finset ι, ∃ (P : SurfacePattern S) (f : ι → Fin P.card),
      (∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j) ∧ ∀ i y, P.tri (f i) y ∈ connectedComponent (x i) by
    obtain ⟨P, f, h, h'⟩ := key Finset.univ
    exact ⟨P, f, fun i j => h i (Finset.mem_univ i) j (Finset.mem_univ j), h'⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨P⟩ := exists_surfacePattern S
    choose f y hf using fun i => P.surjective (x i)
    exact ⟨P, f, by simp, fun i z => (isPreconnected_range (P.tri (f i)).continuous)
      |>.subset_connectedComponent ⟨y i, hf i⟩ (mem_range_self z)⟩
  | @insert a s ha ih =>
    obtain ⟨P, f, hf, hx⟩ := ih
    let e := Fintype.equivFin (Fin P.card × Fin 6)
    refine ⟨flagPattern P.flagComplex, fun i => e (f i, if i = a then 1 else 0),
      fun i hi j hj h => ?_, fun i y => ?_⟩
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (e.injective h)
      simp only at h₁ h₂
      by_cases hia : i = a <;> by_cases hja : j = a
      · rw [hia, hja]
      · simp [hia, hja] at h₂
      · simp [hia, hja] at h₂
      · exact hf i (Finset.mem_of_mem_insert_of_ne hi hia) j
          (Finset.mem_of_mem_insert_of_ne hj hja) h₁
    · show P.flagComplex.tri (e.symm (e _)) y ∈ _
      rw [e.symm_apply_apply]
      exact hx i _

/-- **Smooth flag complexes with different triangles in given components.** -/
theorem exists_flags {ι : Type*} [Finite ι] (x : ι → S.carrier) :
    ∃ (F : Type) (_ : Finite F) (K : FlagComplex S.carrier F) (f : ι → F),
      K.HasSmoothTriangles ∧ Injective f ∧ ∀ i y, K.tri (f i) y ∈ connectedComponent (x i) := by
  obtain ⟨P, f, hf, hx⟩ := exists_pattern_injective x
  obtain ⟨H, h, h0, -, h1, hs, -⟩ := P.flagComplex.exists_orderedTriangulation
  refine ⟨_, inferInstance, P.flagComplex.map h, fun i => (f i, 0), hs,
    fun i j e => hf (Prod.ext_iff.1 e).1, fun i y => ?_⟩
  set p := P.flagComplex.tri (f i, 0) y
  have hp : p ∈ connectedComponent (x i) := hx i _
  rw [connectedComponent_eq hp]
  show h p ∈ _
  rw [← h1]
  exact (isPreconnected_range (H.continuous.comp (Continuous.prodMk_left p)))
    |>.subset_connectedComponent ⟨0, h0 p⟩ ⟨1, rfl⟩

end FurtherTheorems.GraphHQFT

end
