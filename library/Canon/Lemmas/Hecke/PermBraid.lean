import Canon.Lemmas.Garside.Inversion
import Canon.Skein.Hecke.Basic
import Canon.Topology.Knot.Braid.SigmaRelations
import Mathlib.Tactic.Module

/-!
# Positive permutation braids in the Hecke algebras of type `A`

Facts on the words, lengths and positive permutation braids of `Canon.Skein.Hecke.Basic`, in the
Hecke algebra `HeckeAlgebra.SlNParam x N n` with the relation
`x σᵢ − x⁻¹ σᵢ⁻¹ = x ^ N − x ^ (-N)`:

* the length of a permutation is its number of inversions (`permLength_eq_invCount`);
* the positive permutation braid is the product of the generators along any word of least
  length (`permBraid_eq_prod`, Matsumoto's lemma), it is a unit, and it is the generator itself
  for the transposition of two neighbouring points;
* the relations of the generators: the quadratic relation in polynomial form, the braid relation,
  the formula for the inverse, and the orthogonality of the symmetriser and the antisymmetriser
  of two neighbouring points;
* a sum over the permutations of a list of words of least length, as a sum along the words
  (`sum_wordPerm`).
-/

namespace HeckeAlgebra

variable {k : Type*} [Field k] (x : kˣ) (N : ℕ)

/-- The identity permutation has length zero. -/
theorem permLength_one {n : ℕ} : permLength (1 : Equiv.Perm (Fin n)) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], rfl, rfl⟩)

/-- The positive permutation braid of the identity permutation is `1`. -/
theorem permBraid_one {n : ℕ} : permBraid x N n 1 = 1 := by
  have : reducedWord (1 : Equiv.Perm (Fin n)) = [] := by
    unfold reducedWord
    split_ifs with h
    · exact List.eq_nil_of_length_eq_zero (h.choose_spec.1.trans permLength_one)
    · rfl
  simp [permBraid, this]

/-- The transposition of two neighbouring points has length one. -/
theorem permLength_swap_adj {n : ℕ} (i : Fin (n - 1)) (a b : Fin n) (ha : a.1 = i.1)
    (hb : b.1 = i.1 + 1) : permLength (Equiv.swap a b) = 1 := by
  have hw : wordPerm [i] = Equiv.swap a b := by
    simp only [wordPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    congr 1 <;> exact Fin.ext (by simp [ha, hb])
  refine le_antisymm (Nat.sInf_le ⟨[i], rfl, hw⟩) ?_
  refine le_csInf ⟨1, [i], rfl, hw⟩ ?_
  rintro m ⟨w, rfl, hw'⟩
  rcases w with _ | ⟨j, w⟩
  · exfalso
    have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π a) hw'
    simp [wordPerm, Equiv.swap_apply_left] at h1
    have := congrArg Fin.val h1
    omega
  · simp

/-- The positive permutation braid of the transposition of two neighbouring points is the
generator between them. -/
theorem permBraid_swap_adj {n : ℕ} (i : Fin (n - 1)) (a b : Fin n) (ha : a.1 = i.1)
    (hb : b.1 = i.1 + 1) : permBraid x N n (Equiv.swap a b) = generator x N n i := by
  have hl := permLength_swap_adj i a b ha hb
  have hw : wordPerm [i] = Equiv.swap a b := by
    simp only [wordPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    congr 1 <;> exact Fin.ext (by simp [ha, hb])
  have key : ∀ w : List (Fin (n - 1)),
      w.length = permLength (Equiv.swap a b) ∧ wordPerm w = Equiv.swap a b → w = [i] := by
    rintro w ⟨hlen, hw'⟩
    rw [hl] at hlen
    obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 hlen
    congr 1
    by_contra hji
    have hji' : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
    have h1 := congrArg (fun π : Equiv.Perm (Fin n) => π a) hw'
    simp only [wordPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Equiv.swap_apply_left] at h1
    rw [Equiv.swap_apply_def] at h1
    split_ifs at h1 with e1 e2 <;> simp only [Fin.ext_iff] at * <;> omega
  have hr : reducedWord (Equiv.swap a b) = [i] := by
    unfold reducedWord
    split_ifs with h
    · exact key _ h.choose_spec
    · exact absurd ⟨[i], by rw [hl]; rfl, hw⟩ h
  simp [permBraid, hr]

/-- The generators of the Hecke algebra are units. -/
theorem isUnit_generator {n : ℕ} (i : Fin (n - 1)) : IsUnit (generator x N n i) :=
  (Group.isUnit (BraidGroup.sigma i)).map ofBraid

/-- The positive permutation braid of a permutation is a unit. -/
theorem isUnit_permBraid {n : ℕ} (π : Equiv.Perm (Fin n)) : IsUnit (permBraid x N n π) := by
  refine List.prod_isUnit fun a ha => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
  exact isUnit_generator x N i

/-- The `Ring.inverse` of a positive permutation braid is its two-sided inverse. -/
theorem permBraid_mul_inverse {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permBraid x N n π * Ring.inverse (permBraid x N n π) = 1 ∧
      Ring.inverse (permBraid x N n π) * permBraid x N n π = 1 :=
  ⟨Ring.mul_inverse_cancel _ (isUnit_permBraid x N π),
    Ring.inverse_mul_cancel _ (isUnit_permBraid x N π)⟩

/-- The chosen word of a permutation that is the permutation of some word has the least length
and the right permutation. -/
theorem reducedWord_spec {n : ℕ} (π : Equiv.Perm (Fin n)) (w₀ : List (Fin (n - 1)))
    (h₀ : wordPerm w₀ = π) :
    (reducedWord π).length = permLength π ∧ wordPerm (reducedWord π) = π := by
  have h : ∃ w : List (Fin (n - 1)), w.length = permLength π ∧ wordPerm w = π :=
    Nat.sInf_mem (s := {l | ∃ w : List (Fin (n - 1)), w.length = l ∧ wordPerm w = π})
      ⟨_, w₀, rfl, h₀⟩
  unfold reducedWord
  rw [dif_pos h]
  exact h.choose_spec

/-- The length of a permutation is its number of inversions. -/
theorem permLength_eq_invCount {n : ℕ} (π : Equiv.Perm (Fin n)) :
    permLength π = Garside.Perm.invCount π := by
  rcases n with _ | p
  · have h0 : Garside.Perm.invCount π = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
    rw [h0]
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le (s := {l | ∃ w : List (Fin (0 - 1)),
      w.length = l ∧ wordPerm w = π}) ⟨[], rfl, Subsingleton.elim _ _⟩)
  · obtain ⟨w₀, hw₀, hr₀⟩ := Garside.Perm.exists_isReduced π
    refine le_antisymm ?_ ?_
    · refine (Nat.sInf_le (s := {l | ∃ w : List (Fin (p + 1 - 1)),
        w.length = l ∧ wordPerm w = π}) ⟨w₀, rfl, hw₀⟩).trans_eq ?_
      rw [← hr₀, hw₀]
    · obtain ⟨w, hl, hw⟩ : ∃ w : List (Fin (p + 1 - 1)), w.length = permLength π ∧
          wordPerm w = π :=
        Nat.sInf_mem (s := {l | ∃ w : List (Fin (p + 1 - 1)), w.length = l ∧ wordPerm w = π})
          ⟨_, w₀, rfl, hw₀⟩
      rw [← hl, ← hw]
      exact Garside.Perm.invCount_wordPerm_le (m := p) w

/-- Matsumoto's lemma for the positive permutation braids: the braid of `π` is the product of the
generators along every word of least length for `π`, so the chosen reduced word is harmless. -/
theorem permBraid_eq_prod {n : ℕ} {π : Equiv.Perm (Fin n)} {w : List (Fin (n - 1))}
    (hw : wordPerm w = π) (hl : w.length = permLength π) :
    permBraid x N n π = (w.map (generator x N n)).prod := by
  obtain ⟨hl', hw'⟩ := reducedWord_spec π w hw
  rw [permBraid]
  rcases n with _ | p
  · have hnil : ∀ u : List (Fin (0 - 1)), u = [] := fun u => by
      rcases u with _ | ⟨a, u⟩
      · rfl
      · exact a.elim0
    rw [hnil w, hnil (reducedWord π)]
  · have red : ∀ u : List (Fin (p + 1 - 1)), wordPerm u = π → u.length = permLength π →
        Garside.Perm.IsReduced (m := p) u := fun u hu hlu => by
      rw [Garside.Perm.IsReduced, hlu, permLength_eq_invCount, ← hu]
      rfl
    refine Garside.Perm.matsumoto (m := p) (σ := generator x N (p + 1)) ?_ ?_
      (red _ hw' hl') (red _ hw hl) (hw'.trans hw.symm)
    · intro i j hij
      exact ((BraidGroup.sigma_commute_of_lt (n := p + 1) i j (by omega)).map ofBraid).eq
    · intro i j hij
      have := congrArg (ofBraid (Λ := k) (x := x⁻¹) (z := (x : k) ^ N - ((x : k) ^ N)⁻¹))
        (BraidGroup.sigma_braid_of_succ (n := p + 1) i j hij)
      rw [map_mul, map_mul, map_mul, map_mul] at this
      exact this

/-- The quadratic relation in polynomial form, `σᵢ² = x⁻¹ (x ^ N − x ^ (-N)) σᵢ + x⁻²`. -/
theorem generator_mul_self {n : ℕ} (i : Fin (n - 1)) :
    generator x N n i * generator x N n i =
      ((↑x⁻¹ : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹)) • generator x N n i +
        ((↑x⁻¹ : k) ^ 2) • (1 : SlNParam x N n) := by
  have h : (↑(x⁻¹)⁻¹ : k) • generator x N n i -
      (↑x⁻¹ : k) • (ofBraid (BraidGroup.sigma i)⁻¹ : SlNParam x N n) =
        algebraMap k _ ((x : k) ^ N - ((x : k) ^ N)⁻¹) := by
    have h := RingQuot.mkAlgHom_rel k (Rel.quadratic (Λ := k) (x := x⁻¹)
      (z := (x : k) ^ N - ((x : k) ^ N)⁻¹) (n := n) i)
    rw [map_sub, map_smul, map_smul, AlgHom.commutes] at h
    exact h
  have hinv : (ofBraid (BraidGroup.sigma i)⁻¹ : SlNParam x N n) * generator x N n i = 1 := by
    show ofBraid (BraidGroup.sigma i)⁻¹ * ofBraid (BraidGroup.sigma i) = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have hq := congrArg (fun y => (↑x⁻¹ : k) • (y * generator x N n i)) h
  simp only [sub_mul, smul_mul_assoc, hinv, smul_sub, smul_smul, inv_inv, Units.inv_mul,
    one_smul] at hq
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_smul,
    sub_eq_iff_eq_add] at hq
  rw [hq, pow_two]

/-- The braid relation `σᵢ σⱼ σᵢ = σⱼ σᵢ σⱼ` of two neighbouring generators. -/
theorem generator_braid {n : ℕ} (i j : Fin (n - 1)) (hij : i.1 + 1 = j.1) :
    generator x N n i * generator x N n j * generator x N n i =
      generator x N n j * generator x N n i * generator x N n j := by
  have := congrArg (ofBraid (Λ := k) (x := x⁻¹) (z := (x : k) ^ N - ((x : k) ^ N)⁻¹))
    (BraidGroup.sigma_braid_of_succ i j hij)
  rw [map_mul, map_mul, map_mul, map_mul] at this
  exact this

/-- The inverse of a generator: `σᵢ⁻¹ = x² σᵢ − x (x ^ N − x ^ (-N))`. -/
theorem inverse_generator {n : ℕ} (i : Fin (n - 1)) :
    Ring.inverse (generator x N n i) = ((x : k) ^ 2) • generator x N n i -
      ((x : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹)) • (1 : SlNParam x N n) := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have h : generator x N n i * (((x : k) ^ 2) • generator x N n i -
      ((x : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹)) • (1 : SlNParam x N n)) = 1 := by
    rw [mul_sub, mul_smul_comm, mul_smul_comm, mul_one, generator_mul_self, smul_add, smul_smul,
      smul_smul, Units.val_inv_eq_inv_val]
    have e1 : (x : k) ^ 2 * ((x : k)⁻¹ * ((x : k) ^ N - ((x : k) ^ N)⁻¹)) =
        (x : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹) := by field_simp
    have e2 : (x : k) ^ 2 * (x : k)⁻¹ ^ 2 = 1 := by field_simp
    rw [e1, e2, one_smul, add_sub_cancel_left]
  calc Ring.inverse (generator x N n i)
      = Ring.inverse (generator x N n i) * (generator x N n i * (((x : k) ^ 2) • generator x N n i -
          ((x : k) * ((x : k) ^ N - ((x : k) ^ N)⁻¹)) • (1 : SlNParam x N n))) := by
        rw [h, mul_one]
    _ = _ := by rw [← mul_assoc, Ring.inverse_mul_cancel _ (isUnit_generator x N i), one_mul]

/-- The symmetriser and the antisymmetriser of the same two neighbouring points are orthogonal:
`(1 + x ^ (N+1) σᵢ) (1 − x ^ (1-N) σᵢ) = 0`. -/
theorem one_add_smul_generator_mul_one_sub {n : ℕ} (i : Fin (n - 1)) :
    (1 + (x : k) ^ (N + 1) • generator x N n i) *
      (1 + (-((x ^ (1 - (N : ℤ)) : kˣ) : k)) • generator x N n i) = 0 := by
  have hx : (x : k) ≠ 0 := x.ne_zero
  have hy : (x : k) ^ N ≠ 0 := pow_ne_zero _ hx
  have e2 : ((x ^ (1 - (N : ℤ)) : kˣ) : k) = (x : k) * ((x : k) ^ N)⁻¹ := by
    rw [Units.val_zpow_eq_zpow_val, zpow_sub₀ hx, zpow_one, zpow_natCast, div_eq_mul_inv]
  have hs := generator_mul_self x N i
  rw [Units.val_inv_eq_inv_val] at hs
  rw [e2, pow_succ']
  simp only [mul_add, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, hs]
  match_scalars <;> field_simp <;> ring

/-- A sum of positive permutation braids over the permutations of a list of words of least
length is the sum of the products of the generators along the words. -/
theorem sum_wordPerm {n : ℕ} (ws : List (List (Fin (n - 1))))
    (hnd : (ws.map wordPerm).Nodup)
    (hred : ∀ w ∈ ws, Garside.Perm.invCount (wordPerm w) = w.length) (c : k) :
    ∑ π ∈ (ws.map wordPerm).toFinset, c ^ permLength π • permBraid x N n π =
      (ws.map fun w => c ^ w.length • (w.map (generator x N n)).prod).sum := by
  rw [List.sum_toFinset _ hnd, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
  have hl : w.length = permLength (wordPerm w) := by rw [permLength_eq_invCount, hred w hw]
  rw [Function.comp_apply, ← hl, permBraid_eq_prod x N rfl hl]

end HeckeAlgebra
