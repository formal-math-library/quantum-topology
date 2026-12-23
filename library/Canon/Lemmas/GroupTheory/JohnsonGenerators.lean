/-
Every generator of the target of the Johnson homomorphism is a displacement.
-/
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Mathlib.GroupTheory.Perm.Sign

/-!
# The generators of the image of the Johnson homomorphism

For any three generators of the free group there is an automorphism in the commutator subgroup of
the stabiliser of the surface word that is trivial on `H` and whose displacement is their
trilinear map.  Two twists turn the seed into triples with two elements of one handle, the mixing
and the twists give the triples in three handles, and exchanges of handles move them everywhere.

## Main results

* `Surface.Johnson.exists_mem_commutator_displacement`
* `Surface.Johnson.displacementFunctions`: the subgroup they generate, all of it realised.
-/

open scoped commutatorElement IsMulCommutative

noncomputable section

namespace Surface.Johnson

variable {g n : ℕ}

variable (g) in
/-- The displacements of the commutator subgroup of the stabiliser of the word. -/
abbrev commutatorDisplacements : AddSubgroup (Homology g →ₗ[ℤ] Values g) :=
  displacementGroup ⁅wordStabilizer g, wordStabilizer g⁆

/-- The trilinear map of three generators is a displacement in the commutator subgroup. -/
abbrev Reached (p q r : Fin g ⊕ Fin g) : Prop :=
  trilinear (Finsupp.single p 1) (Finsupp.single q 1) (Finsupp.single r 1) ∈
    commutatorDisplacements g

theorem reached_self (p r : Fin g ⊕ Fin g) : Reached p p r := by
  simp [Reached, trilinear_single_self]

theorem Reached.swap {p q r : Fin g ⊕ Fin g} (h : Reached p q r) : Reached q p r := by
  unfold Reached
  rw [trilinear_single_swap]
  exact neg_mem h

theorem Reached.rotate {p q r : Fin g ⊕ Fin g} (h : Reached p q r) : Reached q r p := by
  rwa [Reached, ← trilinear_rotate]

/-- If some automorphism of the stabiliser fixes `p` and `q` and adds `r'` to `r`, then a
reached `(p, q, r)` gives `(p, q, r')`. -/
theorem Reached.change {β : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hβ : β ∈ wordStabilizer g)
    (hform : PreservesForm β) {p q r r' : Fin g ⊕ Fin g}
    (hp : FreeGroup.linMap β.toMonoidHom (Finsupp.single p 1) = Finsupp.single p 1)
    (hq : FreeGroup.linMap β.toMonoidHom (Finsupp.single q 1) = Finsupp.single q 1)
    (hr : FreeGroup.linMap β.toMonoidHom (Finsupp.single r 1) =
      Finsupp.single r 1 + Finsupp.single r' 1)
    (h : Reached p q r) : Reached p q r' := by
  have h' := (trilinear_map_mem hβ hform).1 h
  rw [hp, hq, hr, trilinear_add] at h'
  exact (AddSubgroup.add_mem_cancel_left _ h).1 h'

/-- A reached triple may be moved by any permutation of the handles. -/
theorem Reached.perm {p q r : Fin g ⊕ Fin g} (h : Reached p q r) (σ : Equiv.Perm (Fin g)) :
    Reached (Sum.map σ σ p) (Sum.map σ σ q) (Sum.map σ σ r) := by
  cases g with
  | zero => rcases p with p | p <;> exact p.elim0
  | succ n =>
    have hσ : σ ∈ Submonoid.closure
        (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; exact Submonoid.mem_top σ
    induction hσ using Submonoid.closure_induction generalizing p q r with
    | mem σ hσ =>
      obtain ⟨k, rfl⟩ := hσ
      obtain ⟨β, hβ, hform, hval⟩ := exists_swap k
      have h' := (trilinear_map_mem hβ hform).1 h
      rwa [hval, hval, hval] at h'
    | one => simpa using h
    | mul σ τ _ _ hσ hτ =>
      have h' := hσ (hτ h)
      simpa only [Sum.map_map, Equiv.Perm.coe_mul, Function.comp_def] using h'

/-- The seed and the twists of the second handle give the triples in the first two handles. -/
theorem reached_seed (n : ℕ) :
    Reached (g := n + 2) (.inl 0) (.inr 0) (.inl 1) ∧
      Reached (g := n + 2) (.inl 0) (.inr 0) (.inr 1) := by
  obtain ⟨α, hα, hdis⟩ := exists_seed n
  obtain ⟨β, hβ, hform, hb, hne⟩ := exists_twist_right (1 : Fin (n + 2))
  have h := (trilinear_map_mem hβ hform).2 ⟨α, hα, hdis⟩
  rw [hne (.inl 0) (by simp), hne (.inr 0) (by simp), hb, trilinear_add,
    add_sub_cancel_left] at h
  obtain ⟨γ, hγ, hform', ha, hne'⟩ := exists_twist_left (1 : Fin (n + 2))
  exact ⟨h, Reached.change hγ hform' (hne' _ (by simp)) (hne' _ (by simp)) ha h⟩

/-- The first three handles are different. -/
theorem zero_ne_two_and_one_ne_two (n : ℕ) :
    (0 : Fin (n + 3)) ≠ 2 ∧ (1 : Fin (n + 3)) ≠ 2 := by
  have h : 2 % (n + 3) = 2 := Nat.mod_eq_of_lt (by omega)
  constructor <;> intro h' <;> simpa [h] using congrArg Fin.val h'

/-- The mixing gives three left generators in three handles. -/
theorem reached_three (n : ℕ) : Reached (g := n + 3) (.inl 0) (.inl 1) (.inl 2) := by
  have h₂ : Reached (g := n + 3) (.inl 0) (.inr 0) (.inl 2) := by
    have h := (reached_seed (n + 1)).1.perm (Equiv.swap (1 : Fin (n + 3)) 2)
    simpa [Equiv.swap_apply_of_ne_of_ne (zero_ne_one (α := Fin (n + 3)))
      (zero_ne_two_and_one_ne_two n).1] using h
  obtain ⟨β, hβ, hform, hb, hne⟩ := exists_mixing (n + 1)
  have h := (trilinear_map_mem hβ hform).1 h₂
  rw [hne (.inl 0) (by simp) (by simp), hne (.inl 2) (by simp) (by simp), hb,
    ← trilinear_rotate, trilinear_add] at h
  have h' : trilinear (g := n + 3) (Finsupp.single (.inl 2) 1) (Finsupp.single (.inl 0) 1)
      (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1) ∈ commutatorDisplacements (n + 3) :=
    (AddSubgroup.add_mem_cancel_left _ h₂.rotate.rotate).1 h
  have h0 : Reached (g := n + 3) (.inl 2) (.inl 0) (.inl 0) := (reached_self _ _).rotate.rotate
  have hsum := trilinear_add (g := n + 3) (Finsupp.single (.inl 2) 1) (Finsupp.single (.inl 0) 1)
    (Finsupp.single (.inl 1) 1 - Finsupp.single (.inl 0) 1) (Finsupp.single (.inl 0) 1)
  rw [sub_add_cancel] at hsum
  have h₁ : Reached (g := n + 3) (.inl 2) (.inl 0) (.inl 1) := by
    rw [Reached, hsum]
    exact add_mem h' h0
  exact h₁.rotate

/-- Two generators of one handle and one of another handle. -/
theorem reached_two {i k : Fin g} (hik : i ≠ k) :
    Reached (.inl i) (.inr i) (.inl k) ∧ Reached (.inl i) (.inr i) (.inr k) := by
  rcases g with - | - | n
  · exact i.elim0
  · exact absurd (Subsingleton.elim (α := Fin 1) i k) hik
  · let σ : Equiv.Perm (Fin (n + 2)) :=
      (Equiv.swap (Equiv.swap 0 i 1) k) * Equiv.swap 0 i
    have h0 : σ 0 = i := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne _ hik]
      intro h
      exact absurd ((Equiv.swap (0 : Fin (n + 2)) i).injective
        ((Equiv.swap_apply_left 0 i).trans h)) (by simp)
    have h1 : σ 1 = k := by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    have h := (reached_seed n).1.perm σ
    have h' := (reached_seed n).2.perm σ
    simp only [Sum.map_inl, Sum.map_inr, h0, h1] at h h'
    exact ⟨h, h'⟩

/-- Three left generators in three handles. -/
theorem reached_left {i j k : Fin g} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Reached (.inl i) (.inl j) (.inl k) := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 3 := by
    refine ⟨g - 3, ?_⟩
    have h := Finset.card_le_univ ({i, j, k} : Finset (Fin g))
    rw [Finset.card_insert_of_notMem (by simp [hij, hik]), Finset.card_pair hjk,
      Fintype.card_fin] at h
    omega
  let τ₀ : Equiv.Perm (Fin (m + 3)) := Equiv.swap 0 i
  let τ₁ : Equiv.Perm (Fin (m + 3)) := Equiv.swap (τ₀ 1) j * τ₀
  let σ : Equiv.Perm (Fin (m + 3)) := Equiv.swap (τ₁ 2) k * τ₁
  have e0 : τ₀ 0 = i := Equiv.swap_apply_left 0 i
  have e1 : τ₁ 0 = i ∧ τ₁ 1 = j := by
    refine ⟨?_, by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩
    rw [Equiv.Perm.mul_apply, e0, Equiv.swap_apply_of_ne_of_ne _ hij]
    exact fun h => absurd (τ₀.injective (e0.trans h)) (by simp)
  have e2 : σ 0 = i ∧ σ 1 = j ∧ σ 2 = k := by
    refine ⟨?_, ?_, by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]⟩
    · rw [Equiv.Perm.mul_apply, e1.1, Equiv.swap_apply_of_ne_of_ne _ hik]
      exact fun h => absurd (τ₁.injective (e1.1.trans h)) (zero_ne_two_and_one_ne_two m).1
    · rw [Equiv.Perm.mul_apply, e1.2, Equiv.swap_apply_of_ne_of_ne _ hjk]
      exact fun h => absurd (τ₁.injective (e1.2.trans h)) (zero_ne_two_and_one_ne_two m).2
  have h := (reached_three m).perm σ
  simpa only [Sum.map_inl, e2] using h

/-- The handle of a generator. -/
abbrev handle : Fin g ⊕ Fin g → Fin g := Sum.elim id id

/-- Changing a left generator to the right one of the same handle. -/
theorem Reached.of_left {p q : Fin g ⊕ Fin g} {k : Fin g} (hp : handle p ≠ k) (hq : handle q ≠ k)
    (h : Reached p q (.inl k)) : ∀ r, handle r = k → Reached p q r := by
  rintro (r | r) (rfl : r = k)
  · exact h
  · obtain ⟨β, hβ, hform, hr, hne⟩ := exists_twist_left r
    refine h.change hβ hform (hne _ ?_) (hne _ ?_) hr
    · rintro rfl; exact hp rfl
    · rintro rfl; exact hq rfl

/-- Every triple of generators is reached. -/
theorem reached (p q r : Fin g ⊕ Fin g) : Reached p q r := by
  -- two entries in one handle
  have hpair : ∀ p q r : Fin g ⊕ Fin g, handle p = handle q → Reached p q r := by
    intro p q r hpq
    rcases eq_or_ne p q with rfl | hne
    · exact reached_self p r
    obtain ⟨i, hi⟩ : ∃ i, (p = .inl i ∧ q = .inr i) ∨ (p = .inr i ∧ q = .inl i) := by
      rcases p with p | p <;> rcases q with q | q <;> simp_all [handle]
    suffices h : Reached (.inl i) (.inr i) r by
      rcases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact h.swap
    rcases r with k | k <;> rcases eq_or_ne i k with rfl | hik
    · exact (reached_self _ _).rotate.rotate.swap
    · exact (reached_two hik).1
    · exact (reached_self _ _).rotate.rotate
    · exact (reached_two hik).2
  by_cases hpq : handle p = handle q
  · exact hpair p q r hpq
  by_cases hqr : handle q = handle r
  · exact (hpair q r p hqr).rotate.rotate
  by_cases hpr : handle p = handle r
  · exact (hpair r p q hpr.symm).rotate
  set i := handle p
  set j := handle q
  set k := handle r
  have h1 : Reached (.inl i) (.inl j) r :=
    (reached_left hpq hpr hqr).of_left (by simpa [handle] using hpr)
      (by simpa [handle] using hqr) r rfl
  have h2 : Reached r (.inl i) q :=
    h1.rotate.rotate.of_left (Ne.symm hqr) (by simpa [handle] using hpq) q rfl
  exact (h2.rotate.rotate.of_left (Ne.symm hpq) (Ne.symm hpr) p rfl).rotate.rotate

variable (g) in
/-- The functions on the generators given by the displacements in the commutator subgroup. -/
def displacementFunctions : Subgroup (Fin g ⊕ Fin g → SecondQuotient g) :=
  (AddSubgroup.toSubgroup (commutatorDisplacements g)).map
    (MonoidHom.mk'
      (fun T y => val ((Multiplicative.toAdd T : Homology g →ₗ[ℤ] Values g) (Finsupp.single y 1)))
      fun _ _ => funext fun _ => val_add _ _)

/-- Each of these functions is the displacement of an element of the commutator subgroup of the
stabiliser of the surface word that is trivial on `H`. -/
theorem exists_of_mem_displacementFunctions {t : Fin g ⊕ Fin g → SecondQuotient g}
    (ht : t ∈ displacementFunctions g) :
    ∃ α ∈ ⁅MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g),
        MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g)⁆,
      (∀ f, expo (α f) = expo f) ∧ ∀ y : Fin g ⊕ Fin g,
        ((α (FreeGroup.of y) * (FreeGroup.of y)⁻¹ : FreeGroup (Fin g ⊕ Fin g)) :
          SecondQuotient g) = t y := by
  obtain ⟨T, ⟨α, hα, h⟩, rfl⟩ := ht
  refine ⟨α, hα, fun f => (h f).1, fun y => ?_⟩
  obtain ⟨-, h'⟩ := h (FreeGroup.of y)
  change cls (α (FreeGroup.of y) * (FreeGroup.of y)⁻¹) = _
  rw [map_mul, map_inv, h', mul_inv_cancel_right, expo_of]
  rfl

/-- The displacement function of three generators is one of them. -/
theorem mem_displacementFunctions (i j k : Fin g ⊕ Fin g) :
    (fun y : Fin g ⊕ Fin g =>
      ((⁅FreeGroup.of j, FreeGroup.of k⁆ : FreeGroup (Fin g ⊕ Fin g)) : SecondQuotient g) ^
          Matrix.J (Fin g) ℤ i y *
        ((⁅FreeGroup.of k, FreeGroup.of i⁆ : FreeGroup (Fin g ⊕ Fin g)) : SecondQuotient g) ^
          Matrix.J (Fin g) ℤ j y *
        ((⁅FreeGroup.of i, FreeGroup.of j⁆ : FreeGroup (Fin g ⊕ Fin g)) : SecondQuotient g) ^
          Matrix.J (Fin g) ℤ k y) ∈ displacementFunctions g := by
  refine ⟨Multiplicative.ofAdd (trilinear (Finsupp.single i 1) (Finsupp.single j 1)
    (Finsupp.single k 1)), reached i j k, funext fun y => ?_⟩
  simp only [MonoidHom.mk'_apply, toAdd_ofAdd, trilinear, LinearMap.add_apply,
    LinearMap.smulRight_apply, val_add, val_zsmul, form_single, val_bracket_single]
  rfl

/-- For any three generators an element of the commutator subgroup of the stabiliser of the
surface word is trivial on `H` and displaces each generator `y` by
`[j, k] ^ J(i, y) [k, i] ^ J(j, y) [i, j] ^ J(k, y)` in the quotient by the term `2`. -/
theorem exists_mem_commutator_displacement (i j k : Fin g ⊕ Fin g) :
    ∃ α ∈ ⁅MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g),
        MulAction.stabilizer (MulAut (FreeGroup (Fin g ⊕ Fin g))) (surfaceRelator g)⁆,
      ∀ y : Fin g ⊕ Fin g,
        ((α (FreeGroup.of y) * (FreeGroup.of y)⁻¹ : FreeGroup (Fin g ⊕ Fin g)) :
          SecondQuotient g) =
          ((⁅FreeGroup.of j, FreeGroup.of k⁆ : FreeGroup (Fin g ⊕ Fin g)) : SecondQuotient g) ^
              Matrix.J (Fin g) ℤ i y *
            ((⁅FreeGroup.of k, FreeGroup.of i⁆ : FreeGroup (Fin g ⊕ Fin g)) : SecondQuotient g) ^
              Matrix.J (Fin g) ℤ j y *
            ((⁅FreeGroup.of i, FreeGroup.of j⁆ : FreeGroup (Fin g ⊕ Fin g)) : SecondQuotient g) ^
              Matrix.J (Fin g) ℤ k y := by
  obtain ⟨α, hα, -, h⟩ := exists_of_mem_displacementFunctions (mem_displacementFunctions i j k)
  exact ⟨α, hα, h⟩

end Surface.Johnson
