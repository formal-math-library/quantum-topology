/-
Seifert pieces with matched boundary tori: the bases.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.HonestTori

/-!
# The bases of bordered Seifert groups with matched boundary tori

The homomorphisms to a dihedral group of large prime order that are trivial on all boundary tori
are given by the angles of the generators of the surface.  So their number determines the genus, and
two bordered Seifert groups with matched boundary tori have the same base.

## Main results

* `UniversalPairing.IsHonestGraph.symm`: the groups exchanged.
* `UniversalPairing.IsHonestGraph.base_eq`: the orientability and the genus of the base.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered DihedralGroup

namespace UniversalPairing

variable {ε ε' : Bool} {g g' q q' n n' : ℕ} {α : Fin q → ℕ} {α' : Fin q' → ℕ} {β : Fin q → ℤ}
  {β' : Fin q' → ℤ} {R : ℕ → Subgroup (BorderedGroup ε g n α β × BorderedGroup ε' g' n' α' β')}
  {σ : Fin n ≃ Fin n'} {a b : Fin n → ℤˣ} {c : Fin n → ℤ}

section SurfaceValue

variable {N : ℕ}

theorem surfaceValue_injective : Function.Injective (surfaceValue ε : ZMod N → _) := by
  cases ε
  exacts [fun _ _ h => sr.inj h, fun _ _ h => r.inj h]

/-- The elements of a dihedral group that are values of generators of the surface. -/
theorem exists_eq_surfaceValue {x : DihedralGroup N} (h : rotationSign N x = cond ε 1 (-1)) :
    ∃ s, x = surfaceValue ε s := by
  rcases x with i | i <;> cases ε
  · exact absurd h (by rw [rotationSign_r]; decide)
  · exact ⟨i, rfl⟩
  · exact ⟨i, rfl⟩
  · exact absurd h (by rw [rotationSign_sr]; decide)

end SurfaceValue

namespace IsHonestGraph

/-- **The two groups exchanged.** -/
theorem symm (h : IsHonestGraph R σ a b c) :
    IsHonestGraph (fun k => (R k).comap MulEquiv.prodComm.toMonoidHom) σ.symm (a ∘ σ.symm)
      (b ∘ σ.symm) fun j => -(a (σ.symm j) * b (σ.symm j) * c (σ.symm j)) where
  toIsLevelGraph := h.toIsLevelGraph.symm
  exists_conj k j := by
    obtain ⟨y, hy, hy'⟩ := h.exists_conj k (σ.symm j)
    obtain ⟨x, hx⟩ := h.exists_left k y
    rw [σ.apply_symm_apply] at hy'
    have hb : ∀ u : ℤˣ, (u : ℤ) * u = 1 := fun u => by
      rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have key : ∀ {u : BorderedGroup ε g n α β} {w}, (u, y * w * y⁻¹) ∈ R k →
        (x⁻¹ * u * x⁻¹⁻¹, w) ∈ R k := fun {u w} huw => by
      simpa [mul_assoc] using mul_mem (mul_mem (inv_mem hx) huw) hx
    have h1 : (x⁻¹ * fibre ^ (b (σ.symm j) : ℤ) * x⁻¹⁻¹, fibre) ∈ R k := by
      have := zpow_mem (key hy) (b (σ.symm j))
      rwa [Prod.pow_mk, conj_zpow, ← zpow_mul, hb, zpow_one] at this
    refine ⟨x⁻¹, h1, ?_⟩
    have h2 := zpow_mem (mul_mem (key hy') (zpow_mem h1 (-c (σ.symm j)))) (a (σ.symm j))
    rw [Prod.pow_mk, Prod.mk_mul_mk, Prod.pow_mk, conj_zpow, conj_mul, conj_zpow, ← zpow_mul,
      ((commute_periph_fibre _).zpow_right _).mul_zpow, ← zpow_mul, zpow_neg fibre (c _),
      mul_inv_cancel_right, ← zpow_mul, hb, zpow_one] at h2
    rwa [show (b (σ.symm j) : ℤ) * -c (σ.symm j) * a (σ.symm j) =
      -(a (σ.symm j) * b (σ.symm j) * c (σ.symm j)) by ring] at h2
  exists_prime M := by
    obtain ⟨N, hN, hp, h1, h2⟩ := h.exists_prime M
    exact ⟨N, hN, hp, h2, h1⟩

/-- The number of generators of the surface is at least that of the second surface. -/
theorem card_le (h : IsHonestGraph R σ a b c) (hn : 0 < n) (hα : ∀ i, α i ≠ 0)
    (hα' : ∀ i, α' i ≠ 0) :
    Nat.card (Fin g' × cond ε' Bool Unit) ≤ Nat.card (Fin g × cond ε Bool Unit) := by
  obtain ⟨N, hN, hp, hseen, -⟩ := h.exists_prime (∑ i, α i + 3)
  have : NeZero N := ⟨hp.ne_zero⟩
  have hco := coprime_of_sum_lt hα hp (by omega)
  obtain ⟨k₁, h₁⟩ := h.exists_sign_eq hn hα'
  obtain ⟨k₂, h₂⟩ := h.exists_forall_transfer hseen
  have hfin : ∀ (e : Bool) (m : ℕ), Finite (Fin m × cond e Bool Unit) := fun e m => by
    cases e
    exacts [inferInstanceAs (Finite (Fin m × Unit)), inferInstanceAs (Finite (Fin m × Bool))]
  have := hfin ε g
  have := hfin ε' g'
  have key : ∀ v' : Fin g' × cond ε' Bool Unit → ZMod N, ∃ (v : Fin g × cond ε Bool Unit → ZMod N)
      (f : BorderedGroup ε g n α β →* DihedralGroup N)
      (f' : BorderedGroup ε' g' n' α' β' →* DihedralGroup N),
      (∀ x y, (x, y) ∈ R (max k₁ k₂) → f x = f' y) ∧ f fibre = 1 ∧ (∀ i, f (coneElement i) = 1) ∧
        (∀ j, f (periph j) = 1) ∧
        (∀ p, f (PresentedGroup.of (some (Sum.inr p))) = surfaceValue ε (v p)) ∧
          ∀ p, f' (PresentedGroup.of (some (Sum.inr p))) = surfaceValue ε' (v' p) := fun v' => by
    obtain ⟨f', hf', ht', -, hz', hv'⟩ := exists_isOriented (ε := ε') (α := α') (β := β') (n := n')
      0 0 0 v' (by simp) (by simp)
    obtain ⟨f, hf⟩ := h₂ f' hf'
    replace hf := hf _ (le_max_right k₁ k₂)
    have hfo : IsOriented f := fun x => by
      obtain ⟨w, hw⟩ := h.exists_right (max k₁ k₂) x
      rw [hf _ _ hw, hf', h₁ _ (le_max_left _ _) _ _ hw]
    choose y hy hy' using h.exists_conj (max k₁ k₂)
    have ht : f fibre = r 0 := by
      rw [hf _ _ (hy ⟨0, hn⟩), hf'.map_conj (s := 0) (by rw [map_zpow, ht']; simp), mul_zero]
    have hz : ∀ j, f (periph j) = r 0 := fun j => by
      rw [hf _ _ (hy' j), hf'.map_conj (s := 0) (by
        rw [map_mul, map_zpow, map_zpow, ht', hz']; simp), mul_zero]
    obtain ⟨x, hx⟩ := hfo.exists_cone
    have hx0 : ∀ i, x i = 0 := fun i => by
      have h3 := IsOriented.cone_eq_zero ht hx i
      linear_combination (α i : ZMod N)⁻¹ * h3 - x i * ZMod.coe_mul_inv_eq_one _ (hco i)
    have hv : ∀ p, ∃ s : ZMod N, f (PresentedGroup.of (some (Sum.inr p))) = surfaceValue ε s :=
      fun p => exists_eq_surfaceValue ((hfo _).trans (sign_of _))
    choose v hv using hv
    exact ⟨v, f, f', hf, ht, fun i => by rw [hx, hx0, r_zero], hz, hv, hv'⟩
  choose v f f' hff ht hc hz hv hv' using key
  have hinj : Function.Injective v := fun w₁ w₂ hw => by
    have h3 : f w₁ = f w₂ := PresentedGroup.ext fun x => by
      rcases x with _ | x | p
      · exact (ht _).trans (ht _).symm
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) x
        · exact (hc _ _).trans (hc _ _).symm
        · exact (hz _ _).trans (hz _ _).symm
      · rw [hv, hv, hw]
    funext p
    obtain ⟨x, hx⟩ := h.exists_left (max k₁ k₂) (PresentedGroup.of (some (Sum.inr p)))
    have h4 := (hff w₁ _ _ hx).symm.trans ((DFunLike.congr_fun h3 x).trans (hff w₂ _ _ hx))
    rw [hv', hv'] at h4
    exact surfaceValue_injective h4
  have h5 := Nat.card_le_card_of_injective v hinj
  rw [Nat.card_fun, Nat.card_fun, Nat.card_zmod] at h5
  exact (Nat.pow_le_pow_iff_right hp.one_lt).1 h5

/-- The second base is orientable when the first one is. -/
theorem eq_true_of_eq_true (h : IsHonestGraph R σ a b c) (hn : 0 < n) (hα' : ∀ i, α' i ≠ 0)
    (hε' : ε' = false → 0 < g') (hε : ε = true) : ε' = true := by
  subst hε
  cases ε' with
  | true => rfl
  | false =>
    obtain ⟨k, hk⟩ := h.exists_sign_eq hn hα'
    obtain ⟨x, hx⟩ := h.exists_left k (PresentedGroup.of (some (Sum.inr (⟨0, hε' rfl⟩, ()))))
    have h1 := (hk k le_rfl _ _ hx).symm.trans (sign_eq_one x)
    rw [sign_of] at h1
    have h2 : (-1 : ℤˣ) = 1 := h1
    exact absurd h2 (by decide)

/-- **Matched bordered Seifert groups have the same base.** -/
theorem base_eq (h : IsHonestGraph R σ a b c) (hn : 0 < n) (hα : ∀ i, α i ≠ 0)
    (hα' : ∀ i, α' i ≠ 0) (hε : ε = false → 0 < g) (hε' : ε' = false → 0 < g') :
    ε = ε' ∧ g = g' := by
  have hn' : 0 < n' := (Fin.equiv_iff_eq.1 ⟨σ⟩).symm ▸ hn
  have h1 : ε = ε' := by
    have h2 := h.eq_true_of_eq_true hn hα' hε'
    have h3 := h.symm.eq_true_of_eq_true hn' hα hε
    cases ε <;> cases ε' <;> simp_all
  subst h1
  refine ⟨rfl, ?_⟩
  have h4 := (h.card_le hn hα hα').antisymm (h.symm.card_le hn' hα' hα)
  cases ε
  · simpa using h4.symm
  · simpa using h4.symm

end IsHonestGraph

end UniversalPairing
