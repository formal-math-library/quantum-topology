/-
The gap formulas under automorphisms that keep the boundary classes.
-/
import Canon.Lemmas.GoldmanTuraev.Gap.ArtinMove
import Canon.Lemmas.GroupTheory.FreeGroup.HurwitzNormalForm

/-!
# Automorphisms that keep the boundary

An endomorphism of the free group that sends every generator to a conjugate of a generator and the
product of the generators to a conjugate of itself is, up to conjugation, a product of Artin's
generators, by Artin's normal form.  Hence both operations on classes commute with it.

## Main results

* `GoldmanTuraev.Gap.classBracket_map`, `GoldmanTuraev.Gap.classCobracket_map`.

## See more

* E. Artin, *Theory of braids*, Ann. of Math. 48 (1947).
-/

open FreeGroup (of mk IsConjLetter)
open Braid (hurwitzAt hurwitzRun)

noncomputable section

namespace GoldmanTuraev.Gap

variable {n : ℕ}

/-- The endomorphism that sends the generators to the entries of a list. -/
def substitute (L : List (FreeGroup (Fin n))) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun k : Fin n => L.getD k 1

theorem substitute_of (L : List (FreeGroup (Fin n))) (k : Fin n) :
    substitute L (of k) = L.getD k 1 :=
  FreeGroup.lift_apply_of

/-- The list of the generators. -/
def generators (n : ℕ) : List (FreeGroup (Fin n)) :=
  List.ofFn of

theorem getD_generators {m : ℕ} (h : m < n) : (generators n).getD m 1 = of ⟨m, h⟩ := by
  simp [generators, h]

theorem substitute_generators : substitute (generators n) = MonoidHom.id _ :=
  FreeGroup.ext_hom _ _ fun k => by
    rw [substitute_of, getD_generators k.isLt, MonoidHom.id_apply]

/-- A move of the list is composition with the move of the generators. -/
theorem substitute_hurwitzAt {L : List (FreeGroup (Fin n))} (hL : L.length = n) {i : ℕ} (s : Bool)
    (hi : i + 1 < n) : substitute (hurwitzAt i s L) =
      (substitute L).comp (substitute (hurwitzAt i s (generators n))) := by
  refine FreeGroup.ext_hom _ _ fun k => ?_
  have hg : ∀ m (h : m < n), substitute L ((generators n).getD m 1) = L.getD m 1 := fun m h => by
    rw [getD_generators h, substitute_of]
  rw [MonoidHom.comp_apply, substitute_of, substitute_of, Braid.getD_hurwitzAt i s L (by omega),
    Braid.getD_hurwitzAt i s (generators n) (by simpa [generators] using hi)]
  cases s <;> split_ifs <;>
    simp only [cond_true, cond_false, map_mul, map_inv, hg i (by omega), hg (i + 1) hi,
      hg k k.isLt]

variable (K : Type*) [Field K]

theorem isEquivariant_move {i : ℕ} (s : Bool) (hi : i + 1 < n) :
    IsEquivariant K (substitute (hurwitzAt i s (generators n))) := by
  have hg : i + 1 < (generators n).length := by simpa [generators] using hi
  have hA : IsEquivariant K (substitute (hurwitzAt i true (generators n))) := by
    refine isEquivariant_artin (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) rfl ?_ ?_ fun k h₁ h₂ => ?_
    all_goals rw [substitute_of, Braid.getD_hurwitzAt i true _ hg]
    · simp [generators, show i < n by omega, hi]
    · simp [generators, show i < n by omega]
    · rw [if_neg (fun h => h₁ (Fin.ext h)), if_neg (fun h => h₂ (Fin.ext h)),
        getD_generators k.isLt]
  cases s
  · refine hA.of_inverse (fun a => ?_) fun a => ?_
    · rw [← MonoidHom.comp_apply, ← substitute_hurwitzAt
        (by rw [Braid.length_hurwitzAt]; simp [generators]) true hi,
        show hurwitzAt i true (hurwitzAt i false (generators n)) = generators n from
          Braid.hurwitzAt_hurwitzAt i false _, substitute_generators, MonoidHom.id_apply]
    · rw [← MonoidHom.comp_apply, ← substitute_hurwitzAt
        (by rw [Braid.length_hurwitzAt]; simp [generators]) false hi,
        show hurwitzAt i false (hurwitzAt i true (generators n)) = generators n from
          Braid.hurwitzAt_hurwitzAt i true _, substitute_generators, MonoidHom.id_apply]
  · exact hA

theorem isEquivariant_hurwitzRun (w : List (ℕ × Bool)) {L : List (FreeGroup (Fin n))}
    (hL : L.length = n) (hw : ∀ a ∈ w, a.1 + 1 < n) (h : IsEquivariant K (substitute L)) :
    IsEquivariant K (substitute (hurwitzRun w L)) := by
  induction w generalizing L with
  | nil => exact h
  | cons a w ih =>
    refine ih (L := hurwitzAt a.1 a.2 L) (by rw [Braid.length_hurwitzAt, hL])
      (fun b hb => hw b (List.mem_cons_of_mem _ hb)) ?_
    rw [substitute_hurwitzAt hL a.2 (hw a List.mem_cons_self)]
    exact h.comp (isEquivariant_move K a.2 (hw a List.mem_cons_self))

/-- Fixing the product and permuting the generators up to conjugation gives equivariance. -/
theorem isEquivariant_of_prod_eq {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (h : ∀ i, ∃ j, IsConj (of j) (φ (of i)))
    (hprod : φ (List.ofFn of).prod = (List.ofFn of).prod) : IsEquivariant K φ := by
  have hL : ∀ c ∈ List.ofFn fun i => φ (of i), IsConjLetter c := fun c hc => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
    obtain ⟨j, hj⟩ := h i
    obtain ⟨g, hg⟩ := isConj_iff.1 hj
    exact ⟨g, (j, true), hg.symm⟩
  have hP : (List.ofFn fun i => φ (of i)).prod = ((List.finRange n).map of).prod := by
    rw [← List.ofFn_eq_map, ← hprod, map_list_prod, List.map_ofFn]
    rfl
  obtain ⟨Y, -, hY⟩ := FreeGroup.exists_hurwitzReach_of_prod_eq _ hL (List.finRange n) hP
  obtain rfl : Y = [] := by
    have hlen := hY.length_eq
    simp only [List.length_append, List.length_map, List.length_finRange, List.length_ofFn] at hlen
    cases Y with
    | nil => rfl
    | cons y Y => simp at hlen
  rw [List.flatMap_nil, List.append_nil, ← List.ofFn_eq_map] at hY
  obtain ⟨w, hw, hrun⟩ := hY.symm
  have hgen : substitute (List.ofFn fun i => φ (of i)) = φ :=
    FreeGroup.ext_hom _ _ fun k => by simp [substitute_of]
  rw [← hgen, ← hrun]
  exact isEquivariant_hurwitzRun K w (by simp) (fun a ha => by simpa using hw a ha)
    (by rw [← generators, substitute_generators]; exact isEquivariant_id)

theorem exists_isEquivariant {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (h : ∀ i, ∃ j, IsConj (of j) (φ (of i)))
    (hprod : IsConj (φ (List.ofFn of).prod) (List.ofFn of).prod) :
    ∃ ψ, IsEquivariant K ψ ∧ ConjClasses.map φ = ConjClasses.map ψ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 hprod
  refine ⟨(MulAut.conj c).toMonoidHom.comp φ, isEquivariant_of_prod_eq K (fun i => ?_) hc,
    funext fun x => ?_⟩
  · obtain ⟨j, hj⟩ := h i
    exact ⟨j, hj.trans (isConj_iff.2 ⟨c, rfl⟩)⟩
  · obtain ⟨a, rfl⟩ := ConjClasses.mk_surjective x
    exact ConjClasses.mk_eq_mk_iff_isConj.2 (isConj_iff.2 ⟨c, rfl⟩)

/-- **The bracket commutes with a map that keeps the boundary classes.** -/
theorem classBracket_map {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (h : ∀ i, ∃ j, IsConj (of j) (φ (of i)))
    (hprod : IsConj (φ (List.ofFn of).prod) (List.ofFn of).prod)
    (x y : ConjClasses (FreeGroup (Fin n))) :
    classBracket K (ConjClasses.map φ x) (ConjClasses.map φ y) =
      Finsupp.mapDomain (ConjClasses.map φ) (classBracket K x y) := by
  obtain ⟨ψ, hψ, he⟩ := exists_isEquivariant K h hprod
  rw [he]
  exact hψ.classBracket_map x y

/-- **The cobracket commutes with a map that keeps the boundary classes.** -/
theorem classCobracket_map {φ : FreeGroup (Fin n) →* FreeGroup (Fin n)}
    (h : ∀ i, ∃ j, IsConj (of j) (φ (of i)))
    (hprod : IsConj (φ (List.ofFn of).prod) (List.ofFn of).prod)
    (x : ConjClasses (FreeGroup (Fin n))) :
    classCobracket K (ConjClasses.map φ x) =
      Finsupp.mapDomain (Prod.map (ConjClasses.map φ) (ConjClasses.map φ))
        (classCobracket K x) := by
  obtain ⟨ψ, hψ, he⟩ := exists_isEquivariant K h hprod
  rw [he]
  exact hψ.classCobracket_map x

end GoldmanTuraev.Gap

end
