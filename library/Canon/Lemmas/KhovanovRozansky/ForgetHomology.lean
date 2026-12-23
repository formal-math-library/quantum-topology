/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KhovanovRozansky.InducedMap
import Canon.Lemmas.KhovanovRozansky.MatchedMaps

/-!
# Erasing marks is an isomorphism onto link homology

The homology of the complex of a marked link diagram, each of whose components without crossings has
a mark, is link homology (Proposition 35 of Khovanov and Rozansky), and the isomorphism erases the
marks.

## Main results

* `KhovanovRozansky.LinkMarking.exists_forget_homology`.
-/

noncomputable section

namespace KhovanovRozansky.LinkMarking

variable {n : ℕ} {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X}

/-- **Erasing marks is an isomorphism onto link homology.**  If every component without crossings
has a mark, then `forget` takes the cycles `Z` of the marked diagram, in each parity and bidegree,
to representatives of classes of link homology, every class has such a representative, and the
cycles over zero are the sums of an image of each of the two differentials. -/
theorem exists_forget_homology (hm : ∀ l, 0 < m.loopMarks l) (ε : ZMod 2) (i j : ℤ) :
    ∃ (Z : Submodule ℚ (m.Chain n)) (F : Z →ₗ[ℚ] (linkComplex n X.1 X.2 ε j).homology i),
      (∀ v, v ∈ Z ↔ m.IsCycle n ε i j v) ∧
      (∀ v, Represents n X ε i j (m.forget n v.1) (parityInclusion n X i j ε (F v))) ∧
      Function.Surjective F ∧
      ∀ v, F v = 0 ↔ ∃ x z, m.HasTridegree n ε (i - 1) j z ∧ m.factorDifferential n z = 0 ∧
        v.1 = m.factorDifferential n x + m.edgeDifferential n z := by
  classical
  let Z : Submodule ℚ (m.Chain n) :=
    { carrier := {v | m.IsCycle n ε i j v}
      zero_mem' := ⟨fun γ a ha => by simp at ha, map_zero _, by rw [map_zero]; exact zero_mem _⟩
      add_mem' := by
        rintro u v ⟨t, d, b⟩ ⟨t', d', b'⟩
        refine ⟨?_, by rw [map_add, d, d', add_zero], by rw [map_add]; exact add_mem b b'⟩
        simpa using DiscMatching.hasTridegree_sub_smul t t' (-1)
      smul_mem' := by
        rintro c v ⟨t, d, ⟨u, hu⟩⟩
        exact ⟨hasTridegree_rat_smul n t c, by rw [LinearMap.map_smul_of_tower, d, smul_zero],
          c • u, by rw [LinearMap.map_smul_of_tower, LinearMap.map_smul_of_tower, hu]⟩ }
  have hex (v : Z) : ∃ y, Represents n X ε i j (m.forget n v.1) (parityInclusion n X i j ε y) := by
    obtain ⟨z, hz⟩ := exists_represents (v.2.forget hm)
    obtain ⟨y, rfl⟩ := DiscMatching.exists_parityInclusion_eq hz
    exact ⟨y, hz⟩
  choose y hy using hex
  let F : Z →ₗ[ℚ] (linkComplex n X.1 X.2 ε j).homology i :=
    { toFun := y
      map_add' := fun u v => DiscMatching.parityInclusion_injective ε i j ((hy (u + v)).eq
        (by simpa using (hy u).add (hy v)))
      map_smul' := fun c v => DiscMatching.parityInclusion_injective ε i j ((hy (c • v)).eq
        (by simpa using (hy v).smul c)) }
  refine ⟨Z, F, fun _ => Iff.rfl, hy, fun w => ?_, fun v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨u, hu, hw⟩ := exists_isCycle_represents (n := n) w
    obtain ⟨v, hv, rfl⟩ := exists_isCycle_forget_eq hm hu
    exact ⟨⟨v, hv⟩, DiscMatching.parityInclusion_injective ε i j ((hy ⟨v, hv⟩).eq hw)⟩
  · have h0 := hy v
    rw [show y v = 0 from h, map_zero] at h0
    exact exists_eq_of_represents_zero hm v.2 h0
  · obtain ⟨x, z, t, d, e⟩ := h
    refine DiscMatching.parityInclusion_injective ε i j ((hy v).eq ?_)
    rw [map_zero]
    refine represents_zero_of_eq (x := m.forget n x) (z := m.forget n z) (v.2.forget hm).1
      (v.2.forget hm).2.1 (t.forget hm) ?_ ?_
    · rw [← forget_factorDifferential hm, d, map_zero]
    · rw [← forget_factorDifferential hm, ← forget_edgeDifferential hm, ← map_add, e]

end KhovanovRozansky.LinkMarking

end
