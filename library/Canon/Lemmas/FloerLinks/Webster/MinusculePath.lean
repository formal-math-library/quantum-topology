import Canon.Lemmas.FloerLinks.Webster.MinusculeWeights

/-!
# Paths of a minuscule weight

A list of labels is a path from a weight `x` when, along the list, each label is lowered from a
weight with the value `1` on its coroot. Two paths with the same labels differ by exchanges of
neighbouring orthogonal labels.

## Main statements

* `FloerLinks.Webster.IsPath.erase_orthogonal`: a label can be taken out of a path when the
  final weight has the value `-1` on it and it does not occur further on.
* `FloerLinks.Webster.IsPath.reflTransGen_orthogonalSwap`: paths with the same labels are
  joined by exchanges of orthogonal labels.
-/

universe u

namespace FloerLinks.Webster

open QuantumGroup

variable {I : Type u} (C : CartanDatum I)

/-- The weight reached from `x` by lowering by the simple roots of a list. -/
def pathWeight (x : I → ℤ) (u : List I) : I → ℤ := fun j => x j - (u.map (C.cartan j)).sum

/-- Along the list each label is lowered from a weight with the value `1` on its coroot. -/
def IsPath (x : I → ℤ) (u : List I) : Prop :=
  ∀ A i B, u = A ++ i :: B → pathWeight C x A i = 1

/-- Two lists of labels differ by one exchange of neighbouring orthogonal labels. -/
def OrthogonalSwap (u v : List I) : Prop :=
  ∃ A B a b, C.cartan a b = 0 ∧ u = A ++ a :: b :: B ∧ v = A ++ b :: a :: B

variable {C} {x : I → ℤ}

/-- The empty list does not move the weight. -/
@[simp]
theorem pathWeight_nil (x : I → ℤ) : pathWeight C x [] = x := by
  funext j
  simp [pathWeight]

/-- One more label lowers by its simple root. -/
theorem pathWeight_append_singleton (u : List I) (i : I) :
    pathWeight C x (u ++ [i]) = pathWeight C x u - C.simpleRoot i := by
  funext j
  simp [pathWeight, CartanDatum.simpleRoot, sub_sub]

/-- The value of the weight after a concatenation. -/
theorem pathWeight_append (u v : List I) (j : I) :
    pathWeight C x (u ++ v) j = pathWeight C x u j - (v.map (C.cartan j)).sum := by
  simp [pathWeight, sub_sub]

/-- The value of the weight after a label in the middle. -/
theorem pathWeight_append_cons (u v : List I) (i j : I) :
    pathWeight C x (u ++ i :: v) j = pathWeight C x (u ++ v) j - C.cartan j i := by
  simp [pathWeight]
  ring

/-- The weight sees only the labels. -/
theorem pathWeight_perm {u v : List I} (h : u.Perm v) : pathWeight C x u = pathWeight C x v := by
  funext j
  rw [pathWeight, pathWeight, (h.map _).sum_eq]

/-- The empty list is a path. -/
theorem isPath_nil (x : I → ℤ) : IsPath C x [] := fun A i B h => by simp at h

/-- A path ends with a label of value `1`. -/
theorem isPath_append_singleton {u : List I} {i : I} :
    IsPath C x (u ++ [i]) ↔ IsPath C x u ∧ pathWeight C x u i = 1 := by
  refine ⟨fun h => ⟨fun A j B e => h A j (B ++ [i]) (by simp [e]), h u i [] rfl⟩, ?_⟩
  rintro ⟨h, hi⟩ A j B e
  rcases List.eq_nil_or_concat B with rfl | ⟨B, b, rfl⟩
  · obtain ⟨rfl, e⟩ := List.append_inj' e rfl
    obtain rfl : i = j := by simpa using e
    exact hi
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
    exact h A j B (List.append_inj' e rfl).1

/-- A path of a minuscule weight passes through minuscule weights. -/
theorem IsPath.minuscule (hx : IsMinusculeWeight C x) :
    ∀ {u : List I}, IsPath C x u → IsMinusculeWeight C (pathWeight C x u) := by
  intro u
  induction u using List.reverseRecOn with
  | nil => exact fun _ => by rwa [pathWeight_nil]
  | append_singleton u i ih =>
    intro h
    rw [isPath_append_singleton] at h
    rw [pathWeight_append_singleton]
    exact (ih h.1).sub_simpleRoot h.2

/-- When a label and the list without it are paths, the label does not occur again. -/
theorem IsPath.not_mem {A B : List I} {j : I} (h : IsPath C x (A ++ j :: B))
    (h' : IsPath C x (A ++ B)) : j ∉ B := by
  intro hj
  obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hj
  have h1 := h (A ++ j :: B₁) j B₂ (by simp)
  have h2 := h' (A ++ B₁) j B₂ (by simp)
  rw [pathWeight_append_cons, h2, C.cartan_diag] at h1
  omega

/-- A label that does not occur again and on which the final weight of the path has the value
`-1` commutes with the labels after it, and the list without it is a path. -/
theorem IsPath.erase_orthogonal {A B : List I} {j : I} (h : IsPath C x (A ++ j :: B))
    (hB : j ∉ B) (hend : pathWeight C x (A ++ j :: B) j = -1) :
    (∀ b ∈ B, C.cartan j b = 0) ∧ IsPath C x (A ++ B) := by
  have hA := h A j B rfl
  have hsum : (B.map (C.cartan j)).sum = 0 := by
    rw [pathWeight_append_cons, pathWeight_append, hA, C.cartan_diag] at hend
    omega
  have horth : ∀ b ∈ B, C.cartan j b = 0 := by
    intro b hb
    obtain ⟨B₁, B₂, rfl⟩ := List.append_of_mem hb
    have hle : ∀ L : List I, j ∉ L → (L.map (C.cartan j)).sum ≤ 0 := by
      intro L hL
      induction L with
      | nil => simp
      | cons a L ih =>
        rw [List.mem_cons, not_or] at hL
        have := C.cartan_nonpos j a hL.1
        have := ih hL.2
        simp only [List.map_cons, List.sum_cons]
        omega
    rw [List.mem_append, List.mem_cons, not_or, not_or] at hB
    have := hle B₁ hB.1
    have := hle B₂ hB.2.2
    have := C.cartan_nonpos j b hB.2.1
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hsum
    omega
  refine ⟨horth, fun A' i B' e => ?_⟩
  rcases List.append_eq_append_iff.1 e with ⟨M, rfl, hM⟩ | ⟨M, rfl, hM⟩
  · have hi : C.cartan j i = 0 := horth i (by rw [hM]; simp)
    have := h (A ++ j :: M) i B' (by simp [hM])
    rw [pathWeight_append_cons] at this
    have h0 : C.cartan i j = 0 := by
      have h2 := C.symm j i
      rw [hi, mul_zero] at h2
      exact (mul_eq_zero.1 h2.symm).resolve_left (Int.natCast_ne_zero.2 (C.d_pos i).ne')
    omega
  · rcases M with _ | ⟨m, M⟩
    · simp only [List.nil_append] at hM
      obtain rfl := hM
      have hi : C.cartan j i = 0 := horth i (by simp)
      have := h (A' ++ [j]) i B' (by simp)
      rw [pathWeight_append_cons, List.append_nil] at this
      have h0 : C.cartan i j = 0 := by
        have h2 := C.symm j i
        rw [hi, mul_zero] at h2
        exact (mul_eq_zero.1 h2.symm).resolve_left (Int.natCast_ne_zero.2 (C.d_pos i).ne')
      simp only [List.append_nil] at *
      omega
    · rw [List.cons_append, List.cons.injEq] at hM
      obtain ⟨rfl, rfl⟩ := hM
      exact h A' i (M ++ j :: B) (by simp)

/-- An exchange of orthogonal labels only permutes. -/
theorem OrthogonalSwap.perm {u v : List I} (h : OrthogonalSwap C u v) : u.Perm v := by
  obtain ⟨A, B, a, b, -, rfl, rfl⟩ := h
  exact List.Perm.append_left A (List.Perm.swap b a B)

/-- Exchanges only permute. -/
theorem perm_of_reflTransGen {u v : List I}
    (h : Relation.ReflTransGen (OrthogonalSwap C) u v) : u.Perm v := by
  induction h with
  | refl => exact List.Perm.refl u
  | tail _ h ih => exact ih.trans h.perm

/-- An exchange is undone by an exchange. -/
theorem OrthogonalSwap.symm {u v : List I} (h : OrthogonalSwap C u v) : OrthogonalSwap C v u := by
  obtain ⟨A, B, a, b, hab, rfl, rfl⟩ := h
  refine ⟨A, B, b, a, ?_, rfl, rfl⟩
  have h2 := C.symm a b
  rw [hab, mul_zero] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (Int.natCast_ne_zero.2 (C.d_pos b).ne')

/-- Exchanges before a last label. -/
theorem reflTransGen_append_singleton {u v : List I} (i : I)
    (h : Relation.ReflTransGen (OrthogonalSwap C) u v) :
    Relation.ReflTransGen (OrthogonalSwap C) (u ++ [i]) (v ++ [i]) := by
  refine h.lift (· ++ [i]) fun a b hab => ?_
  obtain ⟨A, B, p, q, hpq, rfl, rfl⟩ := hab
  exact ⟨A, B ++ [i], p, q, hpq, by simp, by simp⟩

/-- A label moves to the end through labels orthogonal to it. -/
theorem reflTransGen_move {A : List I} {j : I} : ∀ (B : List I), (∀ b ∈ B, C.cartan j b = 0) →
    Relation.ReflTransGen (OrthogonalSwap C) (A ++ j :: B) (A ++ B ++ [j]) := by
  intro B
  induction B using List.reverseRecOn with
  | nil => exact fun _ => by simpa using Relation.ReflTransGen.refl
  | append_singleton B b ih =>
    intro h
    have h1 := reflTransGen_append_singleton b (ih fun c hc => h c (by simp [hc]))
    rw [List.append_assoc (A ++ B), List.cons_append] at h1
    simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 ⊢
    refine h1.tail ⟨A ++ B, [], j, b, h b (by simp), ?_, ?_⟩ <;> simp

/-- Two paths with the same labels differ by exchanges of orthogonal labels. -/
theorem IsPath.reflTransGen_orthogonalSwap :
    ∀ {u v : List I}, IsPath C x u → IsPath C x v → u.Perm v →
      Relation.ReflTransGen (OrthogonalSwap C) u v := by
  classical
  intro u v
  induction v using List.reverseRecOn generalizing u with
  | nil => intro _ _ h; rw [List.perm_nil.1 h]
  | append_singleton v b ih =>
    intro hu hv hp
    have hb : b ∈ u := hp.mem_iff.2 (by simp)
    obtain ⟨A, B, rfl, hB⟩ : ∃ A B, u = A ++ b :: B ∧ b ∉ B := by
      obtain ⟨B', A', hA', hu'⟩ :=
        List.eq_append_cons_of_mem (a := b) (xs := u.reverse) (List.mem_reverse.2 hb)
      refine ⟨A'.reverse, B'.reverse, ?_, by simpa using hu'⟩
      rw [← List.reverse_reverse u, hA']
      simp
    have hend : pathWeight C x (A ++ b :: B) b = -1 := by
      rw [pathWeight_perm hp, pathWeight_append_singleton, Pi.sub_apply,
        (isPath_append_singleton.1 hv).2, CartanDatum.simpleRoot, C.cartan_diag]
      norm_num
    obtain ⟨horth, hAB⟩ := hu.erase_orthogonal hB hend
    refine (reflTransGen_move B horth).trans (reflTransGen_append_singleton b
      (ih hAB (isPath_append_singleton.1 hv).1 ?_))
    refine (List.perm_append_right_iff [b]).1 (List.Perm.trans ?_ hp)
    exact (List.perm_middle.trans (List.perm_append_singleton _ _).symm).symm

end FloerLinks.Webster
