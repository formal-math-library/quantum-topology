import Canon.Lemmas.Braid.GarsideDivisors
import Canon.Lemmas.Braid.PositiveLattice
import Canon.Published.Garside.Monoid

/-!
# Garside systems and right LCM monoids

A Garside system is a monoid `M` with generators `σ i` that satisfy the braid relations, a length
function, a homomorphism to a symmetric group, left cancellation and least common right multiples of
any two elements with a common right multiple. The last two properties say that `M` is a right LCM
monoid. Together with the others they leave no choice: `M` is the monoid of positive braids.

## Main results

* `Published.Links.GarsideSystem.garsideSystem_iff`: a braid system is a Garside system exactly when
  its monoid is a right LCM monoid.
* `Published.Links.GarsideSystem.garsideSystem_iff_exists_mulEquiv`: the Garside systems are the
  monoid of positive braids on `m + 1` strands with its generators, its word length and the
  permutations of the braids, up to isomorphism.
-/

open Garside.Perm Braid

namespace Published.Links.GarsideSystem

variable {m : ℕ} {M : Type*} [Monoid M] {σ : Fin m → M} {len : M → ℕ}
  {ρ : M →* Equiv.Perm (Fin (m + 1))}

/-- A braid system is a Garside system, in the sense of `Garside.Perm.GarsideSystem`, if and only if
its monoid satisfies `Published.Garside.IsRightLCMMonoid`. -/
theorem garsideSystem_iff :
    GarsideSystem σ len ρ ↔ BraidSystem σ len ρ ∧ Published.Garside.IsRightLCMMonoid M :=
  ⟨fun h => ⟨h.toBraidSystem, h.cancel, h.lcm⟩,
    fun ⟨h, h'⟩ => { h with cancel := h'.left_cancel, lcm := h'.exists_lcm }⟩

/-- In a Garside system a common right multiple of two distant generators is a right multiple of
their product. -/
theorem mul_dvd_of_far (h : GarsideSystem σ len ρ) {i j : Fin m} (hij : (i : ℕ) + 2 ≤ j) {z : M}
    (hi : σ i ∣ z) (hj : σ j ∣ z) : σ i * σ j ∣ z := by
  obtain ⟨l, hil, hjl, hl⟩ := h.lcm _ _ z hi hj
  have hlz := hl z hi hj
  have hld : l ∣ σ i * σ j := hl _ (dvd_mul_right _ _) (h.comm i j hij ▸ dvd_mul_right _ _)
  suffices len (σ i * σ j) ≤ len l from h.eq_of_dvd_of_len_le hld this ▸ hlz
  rw [h.len_mul, h.len_gen, h.len_gen]
  by_contra! hlt
  have e : σ i = σ j := (h.eq_of_dvd_of_len_le hil (by rw [h.len_gen]; omega)).trans
    (h.eq_of_dvd_of_len_le hjl (by rw [h.len_gen]; omega)).symm
  have e' := congrArg (fun x => (ρ x i.castSucc : ℕ)) e
  simp only [h.perm_gen, adjSwap_val, Fin.val_castSucc] at e'
  split_ifs at e' <;> omega

/-- In a Garside system a common right multiple of two neighbouring generators is a right multiple
of the two sides of their braid relation. -/
theorem mul_mul_dvd_of_near (h : GarsideSystem σ len ρ) {i j : Fin m} (hij : (i : ℕ) + 1 = j)
    {z : M} (hi : σ i ∣ z) (hj : σ j ∣ z) : σ i * σ j * σ i ∣ z := by
  obtain ⟨l, hil, hjl, hl⟩ := h.lcm _ _ z hi hj
  have hlz := hl z hi hj
  have hld : l ∣ σ i * σ j * σ i := hl _ (mul_assoc (σ i) _ _ ▸ dvd_mul_right _ _)
    (by rw [h.braid i j hij, mul_assoc]; exact dvd_mul_right _ _)
  suffices len (σ i * σ j * σ i) ≤ len l from h.eq_of_dvd_of_len_le hld this ▸ hlz
  rw [h.len_mul, h.len_mul, h.len_gen, h.len_gen]
  have hΔ : l ∣ fundamental σ := hl _ (h.gen_dvd_fundamental i) (h.gen_dvd_fundamental j)
  have h1 := h.perm_inv_lt_of_gen_dvd hΔ hil
  have h2 := h.perm_inv_lt_of_gen_dvd hΔ hjl
  have e : i.succ = j.castSucc := Fin.ext (by simpa using hij)
  rw [h.mem_range_permBraid_iff.1 (h.dvd_fundamental_iff.1 hΔ), ← invCount_inv]
  have hsub : {(i.castSucc, i.succ), (i.succ, j.succ), (i.castSucc, j.succ)} ⊆
      inversions (ρ l)⁻¹ := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rw [mem_inversions]
    rcases hp with rfl | rfl | rfl
    · exact ⟨Fin.castSucc_lt_succ, h1⟩
    · exact ⟨e ▸ Fin.castSucc_lt_succ, e ▸ h2⟩
    · exact ⟨Fin.castSucc_lt_succ.trans (e ▸ Fin.castSucc_lt_succ), (e ▸ h2 :).trans h1⟩
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  refine (Finset.card_eq_three.2 ⟨_, _, _, ?_, ?_, ?_, rfl⟩).symm <;>
    simp [Fin.ext_iff, ← hij]

/-- The homomorphism from the positive braids to a Garside system reflects divisibility by a
generator. -/
theorem σ_dvd_of_dvd_map (h : GarsideSystem σ len ρ) {φ : PositiveBraidMonoid (m + 1) →* M}
    (hφ : ∀ i : Fin m, φ (PositiveBraidMonoid.σ (n := m + 1) i) = σ i)
    {x : PositiveBraidMonoid (m + 1)} {i : Fin m} (hi : σ i ∣ φ x) :
    PositiveBraidMonoid.σ (n := m + 1) i ∣ x := by
  induction hN : len (φ x) using Nat.strong_induction_on generalizing x i with
  | _ N ih =>
    subst hN
    obtain ⟨w, rfl⟩ := PositiveBraidMonoid.mk_surjective (m + 1) x
    cases w using FreeMonoid.casesOn with
    | one =>
      have := h.len_le_of_dvd hi
      rw [map_one, map_one, h.len_one, h.len_gen] at this
      omega
    | of_mul j w =>
      rw [map_mul, PositiveBraidMonoid.mk_of] at hi ih ⊢
      generalize PositiveBraidMonoid.mk (m + 1) w = x at *
      rw [map_mul, hφ] at hi ih
      have hj : σ j ∣ σ j * φ x := dvd_mul_right _ _
      have hlen : len (σ j * φ x) = 1 + len (φ x) := by rw [h.len_mul, h.len_gen]
      have far : σ j * σ i ∣ σ j * φ x → PositiveBraidMonoid.σ (n := m + 1) j *
          PositiveBraidMonoid.σ (n := m + 1) i = PositiveBraidMonoid.σ (n := m + 1) i *
            PositiveBraidMonoid.σ (n := m + 1) j →
          PositiveBraidMonoid.σ (n := m + 1) i ∣ PositiveBraidMonoid.σ (n := m + 1) j * x := by
        intro hd hc
        obtain ⟨y, rfl⟩ := ih _ (by omega) (h.dvd_of_mul_dvd_mul hd) rfl
        rw [← mul_assoc, hc, mul_assoc]
        exact dvd_mul_right _ _
      have near : σ j * (σ i * σ j) ∣ σ j * φ x → PositiveBraidMonoid.σ (n := m + 1) j *
          PositiveBraidMonoid.σ (n := m + 1) i * PositiveBraidMonoid.σ (n := m + 1) j =
            PositiveBraidMonoid.σ (n := m + 1) i * PositiveBraidMonoid.σ (n := m + 1) j *
              PositiveBraidMonoid.σ (n := m + 1) i →
          PositiveBraidMonoid.σ (n := m + 1) i ∣ PositiveBraidMonoid.σ (n := m + 1) j * x := by
        intro hd hc
        have hd' := h.dvd_of_mul_dvd_mul hd
        obtain ⟨y, rfl⟩ := ih _ (by omega) ((dvd_mul_right _ _).trans hd') rfl
        rw [map_mul, hφ] at hd' hlen
        obtain ⟨z, rfl⟩ := ih _ (by rw [map_mul, hφ, hlen, h.len_mul, h.len_gen]; omega)
          (h.dvd_of_mul_dvd_mul hd') rfl
        rw [← mul_assoc, ← mul_assoc, hc, mul_assoc, mul_assoc]
        exact dvd_mul_right _ _
      rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
      · rcases (Nat.succ_le_of_lt hij).eq_or_lt with hij | hij
        · refine near ?_ (PositiveBraidMonoid.σ_braid (n := m + 1) hij).symm
          rw [← mul_assoc, ← h.braid i j hij]
          exact mul_mul_dvd_of_near h hij hi hj
        · exact far (h.comm i j hij ▸ mul_dvd_of_far h hij hi hj)
            (PositiveBraidMonoid.σ_comm (n := m + 1) hij).symm
      · exact Fin.ext hij ▸ dvd_mul_right _ _
      · rcases (Nat.succ_le_of_lt hij).eq_or_lt with hij | hij
        · refine near ?_ (PositiveBraidMonoid.σ_braid (n := m + 1) hij)
          rw [← mul_assoc]
          exact mul_mul_dvd_of_near h hij hj hi
        · exact far (mul_dvd_of_far h hij hj hi) (PositiveBraidMonoid.σ_comm (n := m + 1) hij)

/-- The homomorphism from the positive braids to a Garside system reflects left divisibility. -/
theorem dvd_of_map_dvd_map (h : GarsideSystem σ len ρ) {φ : PositiveBraidMonoid (m + 1) →* M}
    (hφ : ∀ i : Fin m, φ (PositiveBraidMonoid.σ (n := m + 1) i) = σ i)
    {x y : PositiveBraidMonoid (m + 1)} (hxy : φ x ∣ φ y) : x ∣ y := by
  obtain ⟨w, rfl⟩ := PositiveBraidMonoid.mk_surjective (m + 1) x
  induction w using FreeMonoid.inductionOn' generalizing y with
  | one => exact one_dvd y
  | of_mul i w ih =>
    rw [map_mul, PositiveBraidMonoid.mk_of] at hxy ⊢
    rw [map_mul, hφ] at hxy
    obtain ⟨y, rfl⟩ := σ_dvd_of_dvd_map h hφ ((dvd_mul_right _ _).trans hxy)
    rw [map_mul, hφ] at hxy
    exact mul_dvd_mul_left _ (ih (h.dvd_of_mul_dvd_mul hxy))

/-- A monoid `M` with elements `σ i`, a function `len` and a homomorphism `ρ` is a Garside system,
in the sense of `Garside.Perm.GarsideSystem`, if and only if it is isomorphic to the monoid
`Braid.PositiveBraidMonoid` of positive braids on `m + 1` strands by an isomorphism that takes the
generators to the `σ i`, the word length to `len` and the permutation of a braid to `ρ`. -/
theorem garsideSystem_iff_exists_mulEquiv :
    GarsideSystem σ len ρ ↔ ∃ e : PositiveBraidMonoid (m + 1) ≃* M,
      (∀ i : Fin m, e (PositiveBraidMonoid.σ (n := m + 1) i) = σ i) ∧
      (∀ x, len (e x) = Multiplicative.toAdd (PositiveBraidMonoid.length (m + 1) x)) ∧
      ∀ x, ρ (e x) = BraidGroup.toPerm (m + 1) (PositiveBraidMonoid.toBraidGroup (m + 1) x) := by
  constructor
  · intro h
    let φ : PositiveBraidMonoid (m + 1) →* M :=
      PositiveBraidMonoid.lift (n := m + 1) σ h.comm h.braid
    have hφ : ∀ i : Fin m, φ (PositiveBraidMonoid.σ (n := m + 1) i) = σ i := fun i =>
      PositiveBraidMonoid.lift_σ (n := m + 1) _ _ _ i
    let L : M →* Multiplicative ℕ :=
      { toFun x := Multiplicative.ofAdd (len x)
        map_one' := congrArg _ h.len_one
        map_mul' x y := congrArg _ (h.len_mul x y) }
    have hL : L.comp φ = PositiveBraidMonoid.length (m + 1) := PositiveBraidMonoid.hom_ext fun i =>
      (congrArg (fun x => Multiplicative.ofAdd (len x)) (hφ i)).trans (congrArg _ (h.len_gen i))
    have hP : ρ.comp φ =
        (BraidGroup.toPerm (m + 1)).comp (PositiveBraidMonoid.toBraidGroup (m + 1)) := by
      refine PositiveBraidMonoid.hom_ext fun i => (congrArg ρ (hφ i)).trans ?_
      rw [h.perm_gen, MonoidHom.comp_apply, PositiveBraidMonoid.toBraidGroup_σ,
        BraidGroup.toPerm_σ]
      rfl
    refine ⟨MulEquiv.ofBijective φ ⟨fun x y hxy => ?_, fun x => ?_⟩, hφ, fun x => ?_, fun x => ?_⟩
    · obtain ⟨c, rfl⟩ := dvd_of_map_dvd_map h hφ (dvd_of_eq hxy)
      have hc : len (φ c) = 0 := by
        have := congrArg len hxy
        rw [map_mul, h.len_mul] at this
        omega
      have : PositiveBraidMonoid.length (m + 1) c = 1 := by
        rw [← hL]
        exact congrArg Multiplicative.ofAdd hc
      rw [PositiveBraidMonoid.length_eq_one_iff.1 this, mul_one]
    · obtain ⟨w, rfl⟩ := h.gen x
      refine ⟨(w.map (PositiveBraidMonoid.σ (n := m + 1))).prod, ?_⟩
      rw [map_list_prod, List.map_map]
      exact congrArg _ (List.map_congr_left fun i _ => hφ i)
    · exact congrArg Multiplicative.toAdd (DFunLike.congr_fun hL x)
    · exact DFunLike.congr_fun hP x
  · rintro ⟨e, hσ, hlen, hρ⟩
    have hdvd : ∀ {a b : PositiveBraidMonoid (m + 1)}, e a ∣ e b ↔ a ∣ b := map_dvd_iff e
    refine ⟨⟨⟨fun i j hij => ?_, fun i j hij => ?_⟩, fun x => ?_, ?_, fun x y => ?_, fun i => ?_,
      fun i => ?_⟩, fun a b c habc => ?_, fun a b c hac hbc => ?_⟩
    · rw [← hσ, ← hσ, ← map_mul, PositiveBraidMonoid.σ_comm (n := m + 1) hij, map_mul]
    · rw [← hσ, ← hσ, ← map_mul, ← map_mul, PositiveBraidMonoid.σ_braid (n := m + 1) hij, map_mul,
        map_mul]
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨w, rfl⟩ := PositiveBraidMonoid.mk_surjective (m + 1) x
      induction w using FreeMonoid.inductionOn' with
      | one => exact ⟨[], by simp⟩
      | of_mul i w ih =>
        obtain ⟨w', hw'⟩ := ih
        exact ⟨i :: w', by rw [map_mul, PositiveBraidMonoid.mk_of, map_mul, hσ, List.map_cons,
          List.prod_cons, hw']⟩
    · rw [← map_one e, hlen, map_one, toAdd_one]
    · obtain ⟨x, rfl⟩ := e.surjective x
      obtain ⟨y, rfl⟩ := e.surjective y
      rw [← map_mul, hlen, hlen, hlen, map_mul, toAdd_mul]
    · rw [← hσ, hlen, PositiveBraidMonoid.length_σ, toAdd_ofAdd]
    · rw [← hσ, hρ, PositiveBraidMonoid.toBraidGroup_σ, BraidGroup.toPerm_σ]
      rfl
    · obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      obtain ⟨c, rfl⟩ := e.surjective c
      rw [← map_mul, ← map_mul, e.injective.eq_iff] at habc
      rw [PositiveBraidMonoid.left_cancel a b c habc]
    · obtain ⟨a, rfl⟩ := e.surjective a
      obtain ⟨b, rfl⟩ := e.surjective b
      obtain ⟨c, rfl⟩ := e.surjective c
      obtain ⟨l, hal, hbl, hl⟩ := PositiveBraidMonoid.exists_lcm a b ⟨c, hdvd.1 hac, hdvd.1 hbc⟩
      refine ⟨e l, hdvd.2 hal, hdvd.2 hbl, fun x hax hbx => ?_⟩
      obtain ⟨x, rfl⟩ := e.surjective x
      exact hdvd.2 (hl x (hdvd.1 hax) (hdvd.1 hbx))

end Published.Links.GarsideSystem
