import Canon.Lemmas.Links2.Proofs.TriangleSurface.Complex
import Canon.Lemmas.Perm.NeighbourSwaps
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.SimplicialComplex.SingularManifold
import Mathlib.GroupTheory.Perm.Fin

/-!
# Orientations of tetrahedra: the proofs' version and the official one

The proofs orient a finite set of tetrahedra by a relation between four points, of which only the
values on the ordered tetrahedra matter. The official version orients a simplicial complex by the
set of its positively ordered tetrahedra. For the complex that the tetrahedra generate the two
conditions agree.
-/

open Finset

namespace Published2.Links.TriangleSurface

variable {α : Type*} [DecidableEq α]

/-- The values of a map on four numbers, listed. -/
theorem image_univ_fin_four (v : Fin 4 → α) : univ.image v = {v 0, v 1, v 2, v 3} := by
  ext x
  simp [Fin.exists_fin_succ, eq_comm]

/-- A relation orients finitely many tetrahedra in the sense of the proofs exactly if the ordered
tetrahedra for which it holds are an official orientation of the complex that they generate. -/
theorem isTetrahedralOrientation_iff {Q : Finset (Finset α)} (hQ : ∀ q ∈ Q, q.card = 4)
    (P : α → α → α → α → Prop) :
    Canon.TriangleSurface.IsTetrahedralOrientation Q P ↔
      (complex Q).IsOrientation {v | univ.image v ∈ Q ∧ P (v 0) (v 1) (v 2) (v 3)} := by
  have inj : ∀ v : Fin 4 → α, univ.image v ∈ Q → Function.Injective v := fun v hv => by
    have h := card_image_iff.1 ((hQ _ hv).trans (card_fin 4).symm)
    rwa [coe_univ, Set.injOn_univ] at h
  have mem : ∀ v : Fin 4 → α, Function.Injective v →
      (univ.image v ∈ (complex Q).faces ↔ univ.image v ∈ Q) := fun v hv =>
    mem_complex_iff_mem hQ four_ne_zero ((card_image_of_injective univ hv).trans (card_fin 4))
  have im : ∀ (v : Fin 4 → α) (π : Equiv.Perm (Fin 4)), univ.image (v ∘ π) = univ.image v :=
    fun v π => by rw [← image_image, image_univ_equiv]
  let R : (Fin 4 → α) → Prop := fun v => P (v 0) (v 1) (v 2) (v 3)
  have list : ∀ v : Fin 4 → α, univ.image v ∈ Q ↔ ({v 0, v 1, v 2, v 3} : Finset α) ∈ Q :=
    fun v => by rw [image_univ_fin_four]
  have rot : Equiv.Perm.sign (finRotate 4) = -1 := by decide
  constructor
  · intro h
    have sw : ∀ v : Fin 4 → α, univ.image v ∈ Q → ∀ i : Fin 3,
        (R (v ∘ Equiv.swap i.castSucc i.succ) ↔ ¬ R v) := fun v hv i => by
      fin_cases i
      · exact h.swap_fst _ _ _ _ ((list v).1 hv)
      · exact h.swap_mid _ _ _ _ ((list v).1 hv)
      · exact h.swap_last _ _ _ _ ((list v).1 hv)
    have perm : ∀ v, univ.image v ∈ Q → ∀ π : Equiv.Perm (Fin 4),
        (R (v ∘ π) ↔ (R v ↔ Equiv.Perm.sign π = 1)) := fun v hv =>
      Equiv.Perm.comp_iff_of_swap fun σ i => sw (v ∘ σ) (by rwa [im]) i
    have perm' : ∀ v, univ.image v ∈ Q → (R (v ∘ finRotate 4) ↔ ¬ R v) := fun v hv => by
      rw [perm v hv, rot]
      simp
    refine ⟨fun v hv => ⟨inj v hv.1, (mem v (inj v hv.1)).2 hv.1⟩, fun v hv hK π => ?_,
      fun v w hv hK hw hK' h0 hi => ?_, ?_, fun s hs => ?_⟩
    · have hQv := (mem v hv).1 hK
      have hQπ : univ.image (v ∘ π) ∈ Q := by rwa [im]
      exact (and_iff_right hQπ).trans ((perm v hQv π).trans
        (iff_congr (and_iff_right hQv).symm Iff.rfl))
    · have hQv := (mem v hv).1 hK
      have hQw := (mem w hw).1 hK'
      have h1 := (list (v ∘ finRotate 4)).1 (by rwa [im])
      have h2 := (list (w ∘ finRotate 4)).1 (by rwa [im])
      have e := h.opposite (v 1) (v 2) (v 3) (v 0) (w 0) h1
        (by rw [hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)]; exact h2) h0
      have e' : R (v ∘ finRotate 4) ↔ ¬ R (w ∘ finRotate 4) := by
        refine e.trans (not_congr (iff_of_eq ?_))
        rw [hi 1 (by decide), hi 2 (by decide), hi 3 (by decide)]
        rfl
      rw [perm' v hQv, perm' w hQw] at e'
      exact (and_iff_right hQv).trans ((not_iff_not.1 e').trans
        (not_congr (and_iff_right hQw).symm))
    · exact (Q.biUnion powerset).finite_toSet.subset fun s hs => by
        obtain ⟨-, t, ht, hst⟩ := hs
        exact mem_biUnion.2 ⟨t, ht, mem_powerset.2 hst⟩
    · obtain ⟨-, t, ht, hst⟩ := hs
      exact (card_le_card hst).trans (hQ t ht).le
  · rintro ⟨-, h, h', -, -⟩
    have odd : ∀ v : Fin 4 → α, univ.image v ∈ Q → ∀ π : Equiv.Perm (Fin 4),
        Equiv.Perm.sign π = -1 → (R (v ∘ π) ↔ ¬ R v) := fun v hQv π hπ => by
      have hQπ : univ.image (v ∘ π) ∈ Q := by rwa [im]
      have key := h v (inj v hQv) ((mem v (inj v hQv)).2 hQv) π
      rw [hπ, iff_false_right (show ¬ (-1 : ℤˣ) = 1 by decide)] at key
      exact (and_iff_right hQπ).symm.trans (key.trans (not_congr (and_iff_right hQv)))
    have sw : ∀ a b c d, ({a, b, c, d} : Finset α) ∈ Q → ∀ i : Fin 3,
        (R (![a, b, c, d] ∘ Equiv.swap i.castSucc i.succ) ↔ ¬ P a b c d) := fun a b c d hq i =>
      odd ![a, b, c, d] ((list _).2 hq) _ (Equiv.Perm.sign_swap (Fin.castSucc_lt_succ (i := i)).ne)
    refine ⟨fun a b c d hq => sw a b c d hq 0, fun a b c d hq => sw a b c d hq 1,
      fun a b c d hq => sw a b c d hq 2, fun a b c d d' hq hq' hd => ?_⟩
    have im4 : ∀ x, ({a, b, c, x} : Finset α) ∈ Q → univ.image ![x, a, b, c] ∈ Q := fun x hx => by
      rw [← im _ (finRotate 4)]
      exact (list _).2 hx
    have last : ∀ x, ({a, b, c, x} : Finset α) ∈ Q → (P a b c x ↔ ¬ P x a b c) := fun x hx =>
      odd ![x, a, b, c] (im4 x hx) (finRotate 4) rot
    have hv := im4 d hq
    have hw := im4 d' hq'
    have key := h' ![d, a, b, c] ![d', a, b, c] (inj _ hv) ((mem _ (inj _ hv)).2 hv) (inj _ hw)
      ((mem _ (inj _ hw)).2 hw) hd fun i hi => by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi
        rfl
    rw [last d hq, last d' hq']
    exact not_congr ((and_iff_right hv).symm.trans (key.trans (not_congr (and_iff_right hw))))

end Published2.Links.TriangleSurface
