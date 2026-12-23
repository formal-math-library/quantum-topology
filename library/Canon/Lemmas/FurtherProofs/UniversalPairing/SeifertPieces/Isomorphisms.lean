/-
Isomorphisms of Seifert pieces with matched boundary tori.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Base

/-!
# Isomorphisms of bordered Seifert groups with matched boundary tori

Let two bordered Seifert groups with matched boundary tori lie in one profinite group.  There are
two cases in which they have an isomorphism that is, up to conjugation, the given one on every
boundary torus.

* Both groups are identified with the same bordered Seifert group, and the given isomorphism of one
  torus respects the orientations.
* The exceptional fibres are matched, and one torus is visible: the finite quotients in which the
  fibre and all other tori are trivial are seen.

## Main definitions

* `UniversalPairing.RespectsTori`: isomorphisms with given values on the boundary tori.

## Main results

* `UniversalPairing.IsHonestGraph.exists_respectsTori_of_eq`: the first case.
* `UniversalPairing.IsHonestGraph.exists_respectsTori_of_isSeen`: the second case.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered DihedralGroup

namespace UniversalPairing

variable {ε ε' : Bool} {g g' q q' n n' : ℕ} {α : Fin q → ℕ} {α' : Fin q' → ℕ} {β : Fin q → ℤ}
  {β' : Fin q' → ℤ} {σ : Fin n ≃ Fin n'} {a b : Fin n → ℤˣ} {c : Fin n → ℤ}

/-- **An isomorphism with given values on the boundary tori**, up to conjugation: the fibre and the
circle of the torus `j` go to the fibre to the power `b j`, and to the circle `σ j` to the power
`a j` times the fibre to the power `c j`. -/
def RespectsTori (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β') (σ : Fin n ≃ Fin n')
    (a b : Fin n → ℤˣ) (c : Fin n → ℤ) : Prop :=
  ∀ j, ∃ y, φ fibre = y * fibre ^ (b j : ℤ) * y⁻¹ ∧
    φ (periph j) = y * (periph (σ j) ^ (a j : ℤ) * fibre ^ c j) * y⁻¹

/-- The isomorphism with given invariants. -/
theorem exists_respectsTori (hε : ε = false → 0 < g) (hα : ∀ i, α i ≠ 0) (τ : Fin q ≃ Fin q')
    {u : Fin n → ℤˣ} {d s : ℤˣ} (ha : ∀ j, a j = d * u j) (hb : ∀ j, b j = s * u j)
    (hu : ε = true → ∀ j, u j = 1) (hτ : ∀ i, α' (τ i) = α i)
    (hβ : ∀ i, (α i : ℤ) ∣ (d : ℤ) * β' (τ i) - (s : ℤ) * β i)
    (he : ((s : ℤ) : ℚ) * ∑ i, (β i : ℚ) / α i =
      ((d : ℤ) : ℚ) * ∑ i, (β' i : ℚ) / α' i + ∑ j, (((u j : ℤ) * c j : ℤ) : ℚ)) :
    ∃ φ : BorderedGroup ε g n α β ≃* BorderedGroup ε g n' α' β', RespectsTori φ σ a b c := by
  obtain ⟨φ, y, hφ, hy⟩ := exists_isMarked_of_invariants (g := g) hε hα σ τ s d u hu c hτ hβ he
  refine ⟨φ, fun j => ⟨y j, ?_, ?_⟩⟩
  · rw [← conj_zpow, conj_fibre_bordered, hy, ← zpow_mul, hφ.map_fibre, hb, ← Units.val_mul,
      mul_left_comm, Int.units_mul_self, mul_one]
  · rw [hφ.map_periph, ha]

namespace IsHonestGraph

/-- **Two groups with one model**: it is enough that the given isomorphism of one torus respects the
orientations. -/
theorem exists_respectsTori_of_eq
    {R : ℕ → Subgroup (BorderedGroup ε g n α β × BorderedGroup ε g n' α β)}
    (h : IsHonestGraph R σ a b c) (hε : ε = false → 0 < g) (hα : ∀ i, α i ≠ 0) {j : Fin n}
    (hj : a j = b j) :
    ∃ φ : BorderedGroup ε g n α β ≃* BorderedGroup ε g n' α β, RespectsTori φ σ a b c := by
  obtain ⟨u, d, s, ha, hb, hu, he⟩ := h.exists_signs j.pos hα hα
  obtain rfl : d = s := mul_right_cancel ((ha j).symm.trans (hj.trans (hb j)))
  exact exists_respectsTori hε hα (.refl _) ha hb hu (fun i => rfl) (fun i => by simp) he

variable {R : ℕ → Subgroup (BorderedGroup ε g n α β × BorderedGroup ε' g' n' α' β')}

/-- The direction of the fibre is seen from some level on. -/
theorem exists_fibre_eq (h : IsHonestGraph R σ a b c) (hn : 0 < n) (hα' : ∀ i, α' i ≠ 0) :
    ∃ k, ∀ l ≥ k, ∀ v v' : ℤˣ, (fibre, fibre ^ (v : ℤ)) ∈ R l → (fibre, fibre ^ (v' : ℤ)) ∈ R l →
      v = v' := by
  obtain ⟨N, hN, hp, hseen, -⟩ := h.exists_prime (∑ i, α' i + 3)
  have : NeZero N := ⟨hp.ne_zero⟩
  obtain ⟨f', hf', ht', -⟩ := exists_isOriented_of_coprime (ε := ε') (g := g') (β := β')
    (coprime_of_sum_lt hα' hp (by omega)) 1 (Pi.single (σ ⟨0, hn⟩) (eulerSum N α' β')) (by simp)
  obtain ⟨f, k, hf⟩ := h.exists_transfer (hseen f' hf')
  refine ⟨k, fun l hl v v' hv hv' => units_eq_of_cast_eq (N := N) (by omega) ?_⟩
  have h1 := (hf l hl _ _ hv).symm.trans (hf l hl _ _ hv')
  rw [map_zpow, map_zpow, ht', r_zpow, r_zpow, one_mul, one_mul, r.injEq] at h1
  exact h1

/-- **The types of matched exceptional fibres agree** when one torus is visible. -/
theorem dvd_of_isSeen (h : IsHonestGraph R σ a b c) (hα' : ∀ i, α' i ≠ 0)
    (hco' : ∀ i, IsCoprime (α' i : ℤ) (β' i)) {τ : Fin q ≃ Fin q'} (hτ : ∀ i, α' (τ i) = α i)
    {x : Fin q → BorderedGroup ε g n α β} {x' : Fin q' → BorderedGroup ε' g' n' α' β'}
    (hx : ∀ i, x i ^ α i = fibre) (hxc : ∀ i, x i ^ (-β i) = coneElement i)
    (hx' : ∀ i, x' i ^ α' i = fibre) (hxc' : ∀ i, x' i ^ (-β' i) = coneElement i)
    {e : Fin q → ℤˣ} (he : ∀ k i, ∃ y, (x i, y * x' (τ i) ^ (e i : ℤ) * y⁻¹) ∈ R k) (j : Fin n)
    (hj : ∀ m ≠ 0, ∀ f : BorderedGroup ε' g' n' α' β' →* DihedralGroup m, f fibre = 1 →
      (∀ l ≠ σ j, f (periph l) = 1) → IsSeen R f) (i : Fin q) :
    (α i : ℤ) ∣ a j * b j * β' (τ i) - β i := by
  have hαi : α i ≠ 0 := hτ i ▸ hα' _
  have : NeZero (α i) := ⟨hαi⟩
  obtain ⟨f', hf', ht', hc', hz', -⟩ := exists_isOriented (ε := ε') (g := g') (α := α') (β := β')
    (N := α i) 0 (Pi.single (τ i) 1) (Pi.single (σ j) (-1)) 0 (fun l => by
      by_cases hl : l = τ i
      · subst hl
        simp [hτ]
      · simp [hl]) (by simp)
  obtain ⟨f, k₁, hf⟩ := h.exists_transfer (hj _ hαi f' (by simpa using ht') fun l hl => by
    simpa [hl] using hz' l)
  obtain ⟨k₂, h₂⟩ := h.exists_sign_eq j.pos hα'
  obtain ⟨k₃, h₃⟩ := h.exists_fibre_eq j.pos hα'
  obtain ⟨k, hk₁, hk₂, hk₃⟩ : ∃ k, k₁ ≤ k ∧ k₂ ≤ k ∧ k₃ ≤ k :=
    ⟨max k₁ (max k₂ k₃), by omega, by omega, by omega⟩
  replace hf := hf k hk₁
  choose y hy hy' using h.exists_conj k
  choose w hw using he k
  have hfo : IsOriented f := fun x => by
    obtain ⟨z, hz⟩ := h.exists_right k x
    rw [hf _ _ hz, hf', h₂ _ hk₂ _ _ hz]
  have ht : f fibre = r 0 := by
    rw [hf _ _ (hy j), hf'.map_conj (s := 0) (by rw [map_zpow, ht']; simp), mul_zero]
  -- the directions of the fibre
  have hdir : sign (w i) * e i = sign (y j) * b j := by
    refine h₃ k hk₃ _ _ ?_ ?_
    · have := pow_mem (hw i) (α i)
      rw [Prod.pow_mk, hx, conj_pow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        ← hτ, hx', ← conj_zpow, conj_fibre_bordered, ← zpow_mul] at this
      exact this
    · have := hy j
      rwa [← conj_zpow, conj_fibre_bordered, ← zpow_mul] at this
  -- the angles of the exceptional fibres
  have hroot : ∀ l, ∃ v : ℤ, (α' l : ℤ) ∣ v * β' l - 1 ∧
      f' (x' l) = r (-(v : ZMod (α i)) * Pi.single (M := fun _ => ZMod (α i)) (τ i) 1 l) :=
    fun l => by
      obtain ⟨u, v, huv⟩ := hco' l
      refine ⟨v, ⟨-u, by linear_combination huv⟩, ?_⟩
      have h4 : x' l = fibre ^ u * coneElement l ^ (-v) := by
        rw [← hx', ← hxc', ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
          show (α' l : ℤ) * u + -β' l * -v = 1 by linear_combination huv, zpow_one]
      rw [h4, map_mul, map_zpow, map_zpow, ht', hc', r_zpow, r_zpow, r_mul_r]
      congr 1
      push_cast
      ring
  choose v hv hv' using hroot
  have hcone : ∀ l, f (coneElement l) = r (((β l * (sign (w l) * e l : ℤˣ) * v (τ l) : ℤ) :
      ZMod (α i)) * Pi.single (M := fun _ => ZMod (α i)) i 1 l) := fun l => by
    rw [← hxc, map_zpow, hf _ _ (hw l), hf'.map_conj (by rw [map_zpow, hv', r_zpow]), r_zpow]
    congr 1
    by_cases hl : l = i
    · subst hl
      simp only [Pi.single_eq_same]
      push_cast
      ring
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (τ.injective.ne hl)]
      ring
  have hper : ∀ l, f (periph l) = r (((sign (y l) * a l : ℤˣ) : ZMod (α i)) *
      Pi.single (M := fun _ => ZMod (α i)) j (-1) l) := fun l => by
    rw [hf _ _ (hy' l), hf'.map_conj (by
      rw [map_mul, map_zpow, map_zpow, ht', hz', r_zpow, r_zpow, r_mul_r])]
    congr 1
    by_cases hl : l = j
    · subst hl
      simp only [Pi.single_eq_same]
      push_cast
      ring
    · rw [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne (σ.injective.ne hl)]
      ring
  have hsum := hfo.sum_eq_zero hcone hper
  simp only [Pi.single_apply, mul_ite, mul_one, mul_neg, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, hdir] at hsum
  have hdvd : ((v (τ i) * β' (τ i) - 1 : ℤ) : ZMod (α i)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← hτ]
    exact hv _
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hu : ((sign (y j) : ℤ) : ZMod (α i)) * ((sign (y j) : ℤ) : ZMod (α i)) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  have hb : ((b j : ℤ) : ZMod (α i)) * ((b j : ℤ) : ZMod (α i)) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  push_cast at hsum hdvd ⊢
  linear_combination (-((sign (y j) : ℤ) : ZMod (α i)) * (b j : ℤ) * β' (τ i)) * hsum +
    (-((a j : ℤ) : ZMod (α i)) * (b j : ℤ) * β' (τ i) +
      β i * (b j : ℤ) * (b j : ℤ) * v (τ i) * β' (τ i)) * hu +
    β i * v (τ i) * β' (τ i) * hb + β i * hdvd

/-- **Two groups with matched exceptional fibres and a visible torus**: they have an isomorphism
that is the given one on every boundary torus. -/
theorem exists_respectsTori_of_isSeen (h : IsHonestGraph R σ a b c) (hε : ε = false → 0 < g)
    (hε' : ε' = false → 0 < g') (hα' : ∀ i, α' i ≠ 0)
    (hco' : ∀ i, IsCoprime (α' i : ℤ) (β' i)) {τ : Fin q ≃ Fin q'} (hτ : ∀ i, α' (τ i) = α i)
    {x : Fin q → BorderedGroup ε g n α β} {x' : Fin q' → BorderedGroup ε' g' n' α' β'}
    (hx : ∀ i, x i ^ α i = fibre) (hxc : ∀ i, x i ^ (-β i) = coneElement i)
    (hx' : ∀ i, x' i ^ α' i = fibre) (hxc' : ∀ i, x' i ^ (-β' i) = coneElement i)
    {e : Fin q → ℤˣ} (he : ∀ k i, ∃ y, (x i, y * x' (τ i) ^ (e i : ℤ) * y⁻¹) ∈ R k) (j : Fin n)
    (hj : ∀ m ≠ 0, ∀ f : BorderedGroup ε' g' n' α' β' →* DihedralGroup m, f fibre = 1 →
      (∀ l ≠ σ j, f (periph l) = 1) → IsSeen R f) :
    ∃ φ : BorderedGroup ε g n α β ≃* BorderedGroup ε' g' n' α' β', RespectsTori φ σ a b c := by
  have hα : ∀ i, α i ≠ 0 := fun i => hτ i ▸ hα' _
  obtain ⟨rfl, rfl⟩ := h.base_eq j.pos hα hα' hε hε'
  obtain ⟨u, d, s, ha, hb, hu, hsum⟩ := h.exists_signs j.pos hα hα'
  refine exists_respectsTori hε hα τ ha hb hu hτ (fun i => ?_) hsum
  have h1 := (h.dvd_of_isSeen hα' hco' hτ hx hxc hx' hxc' he j hj i).mul_left s
  have h2 : (s : ℤ) * (a j * b j) = d := by
    rw [← Units.val_mul, ← Units.val_mul, ha, hb]
    congr 1
    rcases Int.units_eq_one_or d with rfl | rfl <;> rcases Int.units_eq_one_or s with rfl | rfl <;>
      rcases Int.units_eq_one_or (u j) with hj | hj <;> simp [hj]
  rwa [mul_sub, ← mul_assoc, h2] at h1

end IsHonestGraph

end UniversalPairing
