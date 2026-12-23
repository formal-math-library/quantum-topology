import Canon.Lemmas.Homology.Iterated
import Mathlib.Tactic.Abel

/-!
# The homology of the homology along a graded map with an acyclic kernel

Let `V` be a module with submodules `P i j k`, a differential `D` from `P i j k` to
`P (i + 1) (j + 1) k` and an endomorphism `E` from `P i j k` to `P i j (k + 1)`. The homology of
the map that `E` induces on the homology of `D` is, at the tridegree `(i, j, k)`, the quotient of
two submodules of `P i j k`. This file compares it with the iterated homology of two endomorphisms
`D'`, `E'` of another module along a map `π` whose kernel is acyclic for `D`.

## Main results

* `FurtherTheorems.TriplyGraded.nonempty_graded_linearEquiv_iterHomology`.
-/

namespace FurtherTheorems.TriplyGraded

variable {R V V' : Type*} [Ring R] [AddCommGroup V] [Module R V] [AddCommGroup V'] [Module R V']
  (D E : V →ₗ[R] V) (D' E' : V' →ₗ[R] V') (P : ℤ → ℤ → ℤ → Submodule R V)
  (P' : ℤ → ℤ → ℤ → Submodule R V') (π : V →ₗ[R] V')

/-- A linear map `π` that intertwines `D` with `D'` and `E` with `E'`, carries the graded pieces
onto the graded pieces and has an acyclic kernel in every tridegree induces an isomorphism from the
homology of the homology, formed with homogeneous elements, to the iterated homology. -/
theorem nonempty_graded_linearEquiv_iterHomology (hD : ∀ v, π (D v) = D' (π v))
    (hE : ∀ v, π (E v) = E' (π v)) (hDD : ∀ v, D (D v) = 0) (hDE : ∀ v, D v = 0 → D (E v) = 0)
    (hDP : ∀ i j k, ∀ v ∈ P i j k, D v ∈ P (i + 1) (j + 1) k)
    (hEP : ∀ i j k, ∀ v ∈ P i j k, E v ∈ P i j (k + 1))
    (hP : ∀ i j k, (P i j k).map π = P' i j k)
    (hD' : ∀ i j k, ∀ x ∈ P' (i + 1) (j + 1) k, x ∈ LinearMap.range D' → ∃ y ∈ P' i j k, D' y = x)
    (hE' : ∀ i j k, ∀ x ∈ P' i j k, E' x ∈ P' i j (k + 1))
    (hK : ∀ i j k, ∀ z ∈ P (i + 1) (j + 1) k, π z = 0 → D z = 0 → ∃ u ∈ P i j k, π u = 0 ∧ D u = z)
    (i j k : ℤ) :
    Nonempty ((↥(P i j k ⊓ LinearMap.ker D ⊓ ((P (i - 1) (j - 1) (k + 1)).map D).comap E) ⧸
      ((P (i - 1) (j - 1) k).map D ⊔ (P i j (k - 1) ⊓ LinearMap.ker D).map E).submoduleOf
        (P i j k ⊓ LinearMap.ker D ⊓ ((P (i - 1) (j - 1) (k + 1)).map D).comap E)) ≃ₗ[R]
          iterHomology D' E' (P' i j (k - 1)) (P' i j k)) := by
  -- the statements about `D` in the form in which they are used
  have hK' : ∀ k, ∀ z ∈ P i j k, π z = 0 → D z = 0 →
      ∃ u ∈ P (i - 1) (j - 1) k, π u = 0 ∧ D u = z := fun k z hz =>
    hK (i - 1) (j - 1) k z (by rwa [sub_add_cancel, sub_add_cancel])
  have hD'' : ∀ k, ∀ x ∈ P' i j k, x ∈ LinearMap.range D' →
      ∃ y ∈ P (i - 1) (j - 1) k, D' (π y) = x := by
    intro k x hx hr
    obtain ⟨y, hy, rfl⟩ := hD' (i - 1) (j - 1) k x (by rwa [sub_add_cancel, sub_add_cancel]) hr
    rw [← hP] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv, rfl⟩
  have hDP' : ∀ k, ∀ v ∈ P (i - 1) (j - 1) k, D v ∈ P i j k := fun k v hv => by
    have h := hDP (i - 1) (j - 1) k v hv
    rwa [sub_add_cancel, sub_add_cancel] at h
  -- a cycle of `D'` in a piece lifts to a cycle of `D` in the piece
  have hlift : ∀ k, ∀ w ∈ P' i j k, D' w = 0 → ∃ v ∈ P i j k, D v = 0 ∧ π v = w := by
    intro k w hw hDw
    rw [← hP] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    obtain ⟨u, hu, hu0, huv⟩ := hK i j k (D v) (hDP i j k v hv) (by rw [hD, hDw]) (hDD v)
    exact ⟨v - u, sub_mem hv hu, by rw [map_sub, huv, sub_self], by rw [map_sub, hu0, sub_zero]⟩
  set Z := P i j k ⊓ LinearMap.ker D ⊓ ((P (i - 1) (j - 1) (k + 1)).map D).comap E
  set B := (P (i - 1) (j - 1) k).map D ⊔ (P i j (k - 1) ⊓ LinearMap.ker D).map E
  have hmap : ∀ v ∈ Z, π v ∈ iterCycles D' E' (P' i j k) := by
    rintro v ⟨⟨hvP, hDv⟩, u, -, hu⟩
    refine mem_iterCycles.2 ⟨hP i j k ▸ Submodule.mem_map_of_mem hvP, ?_, π u, ?_⟩
    · rw [← hD, LinearMap.mem_ker.1 hDv, map_zero]
    · rw [← hD, hu, hE]
  let f : ↥Z →ₗ[R] ↥(iterCycles D' E' (P' i j k)) :=
    (π.comp Z.subtype).codRestrict _ fun v => hmap v v.2
  let B' := (iterBoundaries D' E' (P' i j (k - 1)) (P' i j k)).submoduleOf
    (iterCycles D' E' (P' i j k))
  have hB : B.submoduleOf Z = B'.comap f := by
    ext ⟨v, hv⟩
    show v ∈ B ↔ π v ∈ iterBoundaries D' E' (P' i j (k - 1)) (P' i j k)
    constructor
    · intro h
      obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, ⟨hb, hDb⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 h
      refine mem_iterBoundaries.2 ⟨π a, π b, ?_, hP i j (k - 1) ▸ Submodule.mem_map_of_mem hb,
        ?_, ?_⟩
      · rw [← hD, ← hP]
        exact Submodule.mem_map_of_mem (hDP' k a ha)
      · rw [← hD, LinearMap.mem_ker.1 hDb, map_zero]
      · rw [map_add, hD, hE]
    · intro h
      obtain ⟨a, b, ha, hb, hDb, hab⟩ := mem_iterBoundaries.1 h
      obtain ⟨b', hb', hDb', rfl⟩ := hlift (k - 1) b hb hDb
      obtain ⟨a', ha', haa'⟩ := hD'' k (D' a) ha ⟨a, rfl⟩
      have hEb' : E b' ∈ P i j k := by
        have h1 := hEP i j (k - 1) b' hb'
        rwa [sub_add_cancel] at h1
      obtain ⟨u, hu, -, huv⟩ := hK' k (v - D a' - E b')
        (sub_mem (sub_mem hv.1.1 (hDP' k a' ha')) hEb')
        (by rw [map_sub, map_sub, hab, hD, hE, haa']; abel)
        (by rw [map_sub, map_sub, LinearMap.mem_ker.1 hv.1.2, hDD, hDE b' hDb']; abel)
      refine Submodule.mem_sup.2 ⟨D (a' + u), ⟨_, add_mem ha' hu, rfl⟩, E b',
        ⟨b', ⟨hb', LinearMap.mem_ker.2 hDb'⟩, rfl⟩, ?_⟩
      rw [map_add, huv]
      abel
  have hsurj : Function.Surjective f := by
    rintro ⟨w, hw⟩
    obtain ⟨hwP, hDw, y, hy⟩ := mem_iterCycles.1 hw
    obtain ⟨v, hvP, hDv, rfl⟩ := hlift k w hwP hDw
    obtain ⟨y', hy', hyy'⟩ := hD'' (k + 1) (E' (π v)) (hE' i j k _ hwP) ⟨y, hy⟩
    obtain ⟨u, hu, -, huv⟩ := hK' (k + 1) (E v - D y')
      (sub_mem (hEP i j k v hvP) (hDP' (k + 1) y' hy'))
      (by rw [map_sub, hE, hD, hyy', sub_self]) (by rw [map_sub, hDE v hDv, hDD, sub_zero])
    refine ⟨⟨v, ⟨hvP, LinearMap.mem_ker.2 hDv⟩, y' + u, add_mem hy' hu, ?_⟩, rfl⟩
    rw [map_add, huv]
    abel
  refine ⟨LinearEquiv.ofBijective (Submodule.mapQ (B.submoduleOf Z) B' f hB.le) ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero, hB]
    exact hx
  · intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective B' y
    obtain ⟨v, rfl⟩ := hsurj w
    exact ⟨Submodule.Quotient.mk v, rfl⟩

end FurtherTheorems.TriplyGraded
