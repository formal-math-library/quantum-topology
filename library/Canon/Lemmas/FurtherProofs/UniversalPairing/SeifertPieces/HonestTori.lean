/-
Seifert pieces with matched boundary tori: the orientation characters and the Euler numbers.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Dihedral
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Levels

/-!
# Bordered Seifert groups with matched boundary tori

Let two bordered Seifert groups lie in one profinite group, with the same closure up to
conjugation, so that the fibre and the circle of each boundary torus go, up to conjugation, to the
elements of a boundary torus to which an isomorphism of the tori carries them.  The closures may
belong to a topology that is coarser than the profinite one: the homomorphisms to dihedral groups of
large prime order that take the tori to rotations are enough to see that the orientation characters
agree, that the isomorphisms of the tori have the same degree, and that their twists balance the
Euler numbers.

## Main definitions

* `UniversalPairing.IsHonestGraph`: the matched groups.

## Main results

* `UniversalPairing.IsHonestGraph.exists_sign_eq`: the orientation characters.
* `UniversalPairing.IsHonestGraph.exists_signs`: the degrees of the isomorphisms of the tori.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered DihedralGroup

namespace UniversalPairing

variable {ε ε' : Bool} {g g' q q' n n' : ℕ} {α : Fin q → ℕ} {α' : Fin q' → ℕ} {β : Fin q → ℤ}
  {β' : Fin q' → ℤ}

/-- **Two bordered Seifert groups with matched boundary tori.**  At every level the fibre and the
circle of the torus `j` have as partners conjugates of the fibre to the power `b j`, and of the
circle `σ j` to the power `a j` times the fibre to the power `c j`, by one element.  For large
primes the levels see the homomorphisms to dihedral groups that respect the orientation
characters. -/
structure IsHonestGraph
    (R : ℕ → Subgroup (BorderedGroup ε g n α β × BorderedGroup ε' g' n' α' β'))
    (σ : Fin n ≃ Fin n') (a b : Fin n → ℤˣ) (c : Fin n → ℤ) : Prop extends IsLevelGraph R where
  /-- The partners of the fibre and of the boundary circles. -/
  exists_conj : ∀ k j, ∃ y, (fibre, y * fibre ^ (b j : ℤ) * y⁻¹) ∈ R k ∧
    (periph j, y * (periph (σ j) ^ (a j : ℤ) * fibre ^ c j) * y⁻¹) ∈ R k
  /-- Dihedral groups of large prime order are seen. -/
  exists_prime (M : ℕ) : ∃ N ≥ M, N.Prime ∧
    (∀ f : BorderedGroup ε' g' n' α' β' →* DihedralGroup N, IsOriented f → IsSeen R f) ∧
    ∀ f : BorderedGroup ε g n α β →* DihedralGroup N, IsOriented f →
      ∃ k, ∀ x, (x, 1) ∈ R k → f x = 1

/-- A bordered group has finitely many homomorphisms to a finite group. -/
instance finite_monoidHom_bordered {G : Type*} [Group G] [Finite G] :
    Finite (BorderedGroup ε g n α β →* G) :=
  have : Finite (cond ε Bool Unit) := by
    cases ε
    exacts [inferInstanceAs (Finite Unit), inferInstanceAs (Finite Bool)]
  .of_injective (fun f a => f (PresentedGroup.of a)) fun _ _ h =>
    PresentedGroup.ext fun a => congrFun h a

/-- Signs are determined by their classes modulo a number greater than two. -/
theorem units_eq_of_cast_eq {N : ℕ} (hN : 2 < N) {u v : ℤˣ}
    (h : ((u : ℤ) : ZMod N) = ((v : ℤ) : ZMod N)) : u = v := by
  have h2 : ((2 : ℤ) : ZMod N) ≠ 0 := fun h0 => by
    have := Int.le_of_dvd two_pos ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
    omega
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
  · rfl
  · exact absurd (by push_cast at h ⊢; linear_combination h) h2
  · exact absurd (by push_cast at h ⊢; linear_combination -h) h2
  · rfl

/-- Large primes are prime to all multiplicities. -/
theorem coprime_of_sum_lt (hα : ∀ i, α i ≠ 0) {N : ℕ} (hN : N.Prime) (h : ∑ i, α i < N)
    (i : Fin q) : (α i).Coprime N :=
  ((Nat.Prime.coprime_iff_not_dvd hN).2 fun hd =>
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (hα i)) hd).not_gt
      ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_lt h)).symm

/-- The Euler number times the product of the multiplicities is an integer, with the right class
modulo all numbers that are prime to the multiplicities. -/
theorem exists_cast_eulerSum (hα : ∀ i, α i ≠ 0) (β : Fin q → ℤ) :
    ∃ z : ℤ, (z : ℚ) = (∏ i, (α i : ℚ)) * ∑ i, (β i : ℚ) / α i ∧
      ∀ N, (∀ i, (α i).Coprime N) → (z : ZMod N) = (∏ i, (α i : ZMod N)) * eulerSum N α β := by
  refine ⟨∑ i, β i * ∏ l ∈ Finset.univ.erase i, (α l : ℤ), ?_, fun N hN => ?_⟩
  · push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    field_simp [hα i]
  · push_cast
    rw [eulerSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    linear_combination (-(β i : ZMod N) * ∏ l ∈ Finset.univ.erase i, (α l : ZMod N)) *
      ZMod.coe_mul_inv_eq_one _ (hN i)

/-- Over an orientable base nothing reverses the orientation. -/
theorem sign_eq_one (x : BorderedGroup true g n α β) : sign x = 1 :=
  DFunLike.congr_fun (PresentedGroup.ext (φ := sign) (ψ := 1) fun a => by
    rcases a with _ | a | a
    · exact sign_fibre
    · exact sign_of _
    · exact sign_of _) x

namespace IsHonestGraph

variable {R : ℕ → Subgroup (BorderedGroup ε g n α β × BorderedGroup ε' g' n' α' β')}
  {σ : Fin n ≃ Fin n'} {a b : Fin n → ℤˣ} {c : Fin n → ℤ} (h : IsHonestGraph R σ a b c)
include h

/-- **The orientation characters agree** from some level on. -/
theorem exists_sign_eq (hn : 0 < n) (hα' : ∀ i, α' i ≠ 0) :
    ∃ k, ∀ l ≥ k, ∀ x y, (x, y) ∈ R l → sign x = sign y := by
  obtain ⟨N, hN, hp, hseen, -⟩ := h.exists_prime (∑ i, α' i + 3)
  have : NeZero N := ⟨hp.ne_zero⟩
  obtain ⟨f', hf', ht', -⟩ := exists_isOriented_of_coprime (ε := ε') (g := g') (β := β')
    (coprime_of_sum_lt hα' hp (by omega)) 1 (Pi.single (σ ⟨0, hn⟩) (eulerSum N α' β')) (by simp)
  obtain ⟨f, k, hf⟩ := h.exists_transfer (hseen f' hf')
  refine ⟨k, fun l hl x y hxy => ?_⟩
  obtain ⟨z, hz, -⟩ := h.exists_conj l ⟨0, hn⟩
  have h1 : f fibre = r (((sign z * b ⟨0, hn⟩ : ℤˣ) : ℤ) : ZMod N) := by
    rw [hf l hl _ _ hz, hf'.map_conj (by rw [map_zpow, ht', r_zpow, one_mul])]
    push_cast
    rfl
  have h2 := congrArg f (conj_fibre_bordered x)
  rw [map_mul, map_mul, map_inv, map_zpow, h1, conj_r, r_zpow, r.injEq, hf l hl x y hxy, hf',
    ← Int.cast_mul, ← Int.cast_mul, ← Units.val_mul, ← Units.val_mul] at h2
  have h3 := units_eq_of_cast_eq (by omega) h2
  rw [mul_comm (sign y)] at h3
  exact (mul_left_cancel h3).symm

/-- **The degrees and the twists of the isomorphisms of the tori**, seen modulo a prime: their signs
are those of an isomorphism of the bases and of the fibres, and the twists balance the Euler
numbers. -/
theorem exists_signs_mod (hn : 0 < n) (hα : ∀ i, α i ≠ 0) (hα' : ∀ i, α' i ≠ 0) (M : ℕ) :
    ∃ N ≥ M, N.Prime ∧ (∀ i, (α i).Coprime N) ∧ (∀ i, (α' i).Coprime N) ∧
      ∃ (u : Fin n → ℤˣ) (d s : ℤˣ), (∀ j, a j = d * u j) ∧ (∀ j, b j = s * u j) ∧
        (ε = true → ∀ j, u j = 1) ∧
          ((d : ℤ) : ZMod N) * eulerSum N α' β' + ∑ j, (((u j : ℤ) * c j : ℤ) : ZMod N) =
            ((s : ℤ) : ZMod N) * eulerSum N α β := by
  obtain ⟨N, hNM, hp, hseen, -⟩ := h.exists_prime (∑ i, α i + ∑ i, α' i + M + 3)
  have hN : 2 < N := by omega
  have : NeZero N := ⟨hp.ne_zero⟩
  have hco := coprime_of_sum_lt hα hp (by omega)
  have hco' := coprime_of_sum_lt hα' hp (by omega)
  refine ⟨N, by omega, hp, hco, hco', ?_⟩
  obtain ⟨k₁, h₁⟩ := h.exists_sign_eq hn hα'
  obtain ⟨k₂, h₂⟩ := h.exists_forall_transfer hseen
  choose y hy hy' using h.exists_conj (max k₁ k₂)
  set u : Fin n → ℤˣ := fun j => sign (y j)
  have key : ∀ (t : ZMod N) (z : Fin n' → ZMod N), ∑ j, z j = eulerSum N α' β' * t →
      ∃ w, (∀ i, ((u i : ℤ) : ZMod N) * (((b i : ℤ) : ZMod N) * t) = w) ∧
        ∑ j, ((u j : ℤ) : ZMod N) * (((a j : ℤ) : ZMod N) * z (σ j) + c j * t) =
          eulerSum N α β * w := by
    intro t z hz
    obtain ⟨f', hf', ht', hz'⟩ := exists_isOriented_of_coprime (ε := ε') (g := g') hco' t z hz
    obtain ⟨f, hf⟩ := h₂ f' hf'
    have hfo : IsOriented f := fun x => by
      obtain ⟨w, hw⟩ := h.exists_right (max k₁ k₂) x
      rw [hf _ (le_max_right _ _) _ _ hw, hf', h₁ _ (le_max_left _ _) _ _ hw]
    obtain ⟨w, hw⟩ := hfo.exists_fibre
    refine ⟨w, fun i => r.inj ?_, hfo.sum_periph hco hw fun j => ?_⟩
    · rw [← hw, hf _ (le_max_right _ _) _ _ (hy i),
        hf'.map_conj (by rw [map_zpow, ht', r_zpow]), mul_comm t]
    · rw [hf _ (le_max_right _ _) _ _ (hy' j), hf'.map_conj (by
        rw [map_mul, map_zpow, map_zpow, ht', hz', r_zpow, r_zpow, r_mul_r]), mul_comm t,
        mul_comm (z (σ j))]
  set i₀ : Fin n := ⟨0, hn⟩
  have hs : ∀ i, u i * b i = u i₀ * b i₀ := fun i => by
    obtain ⟨w, hw, -⟩ := key 1 (Pi.single (σ i₀) (eulerSum N α' β')) (by simp)
    exact units_eq_of_cast_eq hN (by simpa using (hw i).trans (hw i₀).symm)
  have hd : ∀ i, u i * a i = u i₀ * a i₀ := fun i => by
    by_cases hi : i = i₀
    · rw [hi]
    obtain ⟨w, hw, hw'⟩ := key 0 (Pi.single (σ i) 1 - Pi.single (σ i₀) 1) (by simp)
    have hw0 : w = 0 := by simpa using (hw i₀).symm
    refine units_eq_of_cast_eq hN (sub_eq_zero.1 ?_)
    rw [← mul_zero (eulerSum N α β), ← hw0, ← hw']
    simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
  refine ⟨u, u i₀ * a i₀, u i₀ * b i₀, fun j => ?_, fun j => ?_, fun he j => ?_, ?_⟩
  · rw [← hd j, mul_right_comm, Int.units_mul_self, one_mul]
  · rw [← hs j, mul_right_comm, Int.units_mul_self, one_mul]
  · subst he
    obtain ⟨x, hx⟩ := h.exists_left (max k₁ k₂) (y j)
    exact (h₁ _ (le_max_left _ _) _ _ hx).symm.trans (sign_eq_one x)
  · obtain ⟨w, hw, hw'⟩ := key 1 (Pi.single (σ i₀) (eulerSum N α' β')) (by simp)
    have e : w = (((u i₀ * b i₀ : ℤˣ) : ℤ) : ZMod N) := by
      rw [← hw i₀, mul_one]
      push_cast
      rfl
    rw [← e, mul_comm w, ← hw']
    simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, mul_assoc]

/-- **The degrees and the twists of the isomorphisms of the tori**: their signs are those of an
isomorphism of the bases and of the fibres, and the twists balance the Euler numbers. -/
theorem exists_signs (hn : 0 < n) (hα : ∀ i, α i ≠ 0) (hα' : ∀ i, α' i ≠ 0) :
    ∃ (u : Fin n → ℤˣ) (d s : ℤˣ), (∀ j, a j = d * u j) ∧ (∀ j, b j = s * u j) ∧
      (ε = true → ∀ j, u j = 1) ∧
        ((s : ℤ) : ℚ) * ∑ i, (β i : ℚ) / α i =
          ((d : ℤ) : ℚ) * ∑ i, (β' i : ℚ) / α' i + ∑ j, (((u j : ℤ) * c j : ℤ) : ℚ) := by
  obtain ⟨z, hz, hzN⟩ := exists_cast_eulerSum hα β
  obtain ⟨z', hz', hzN'⟩ := exists_cast_eulerSum hα' β'
  -- the difference of both sides, multiplied by all denominators
  let Z : (Fin n → ℤˣ) × ℤˣ × ℤˣ → ℤ := fun t => (∏ i, (α i : ℤ)) * (t.2.1 * z') +
    (∏ i, (α i : ℤ)) * (∏ i, (α' i : ℤ)) * ∑ j, (t.1 j : ℤ) * c j -
      (∏ i, (α' i : ℤ)) * (t.2.2 * z)
  obtain ⟨M, hM⟩ := (Set.finite_range fun t => (Z t).natAbs).bddAbove
  obtain ⟨N, hN, hp, hco, hco', u, d, s, ha, hb, hu, he⟩ := h.exists_signs_mod hn hα hα' (M + 1)
  refine ⟨u, d, s, ha, hb, hu, ?_⟩
  have h1 : (Z (u, d, s) : ZMod N) = 0 := by
    simp only [Z]
    push_cast at he ⊢
    rw [hzN N hco, hzN' N hco']
    linear_combination (∏ i, (α i : ZMod N)) * (∏ i, (α' i : ZMod N)) * he
  have h2 : Z (u, d, s) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1) ?_
    have h3 : (Z (u, d, s)).natAbs ≤ M := hM ⟨(u, d, s), rfl⟩
    rw [Int.abs_eq_natAbs]
    exact Int.ofNat_lt.2 (by omega)
  have hP : (∏ i, (α i : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (hα i)
  have hP' : (∏ i, (α' i : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (hα' i)
  have h4 : ((Z (u, d, s) : ℤ) : ℚ) = 0 := by rw [h2, Int.cast_zero]
  simp only [Z] at h4
  push_cast at h4 ⊢
  rw [hz, hz'] at h4
  refine mul_left_cancel₀ (mul_ne_zero hP hP') ?_
  linear_combination -h4

end IsHonestGraph

end UniversalPairing
