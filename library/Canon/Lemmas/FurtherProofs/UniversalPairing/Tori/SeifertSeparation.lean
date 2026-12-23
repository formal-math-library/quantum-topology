/-
Boundary circles of Seifert fibrations are told apart in finite quotients.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Split
import Canon.Lemmas.FurtherProofs.UniversalPairing.Tori.SeifertArcs

/-!
# Separation of boundary tori of Seifert manifolds

Let `V` be a small normal subgroup of finite index in the group of a Seifert manifold with boundary.
The actions along an arc give finite quotients in which the elements of `V` have order `p` and
commute, and in which an element of `V` in one boundary torus, no power of the fibre, agrees with an
element of another torus only if an element of `V` carries the one torus to the other.

## Main definitions

* `UniversalPairing.SeparatesCircle`: this property of a boundary circle.

## Main results

* `UniversalPairing.exists_separatesCircle`
-/

open LowDimensionalTopology LowDimensionalTopology.SeifertBordered

namespace UniversalPairing

variable {ε : Bool} {g r m n : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- Elements of the circle `l` are told apart from those of the other circles in finite quotients,
for each normal subgroup `V` of finite index that does not contain `z`. -/
def SeparatesCircle (l : Fin n) (z : BorderedGroup ε g n α β) : Prop :=
  ∀ (V : Subgroup (BorderedGroup ε g n α β)) [V.Normal] [V.FiniteIndex], z ∉ V →
    ∀ (p : ℕ) [NeZero p], ∃ K : Subgroup (BorderedGroup ε g n α β), K.Normal ∧ K.FiniteIndex ∧
      (∀ y ∈ V, y ^ p ∈ K) ∧ (∀ y ∈ V, ∀ y' ∈ V, y * y' * y⁻¹ * y'⁻¹ ∈ K) ∧
      ∀ k i : ℤ, ¬ (p : ℤ) ∣ k → periph l ^ k * fibre ^ i ∈ V →
        ∀ s j, ∀ y ∈ peripheralSubgroup j, s * y * s⁻¹ ∈ V →
          periph l ^ k * fibre ^ i * (s * y * s⁻¹)⁻¹ ∈ K →
            j = l ∧ ∃ v ∈ V, v * s ∈ peripheralSubgroup l

/-- An element that shows a subgroup to be small. -/
theorem exists_separatesCircle_last (hL : IsLarge ε g (m + 1) α) :
    ∃ z : BorderedGroup ε g (m + 1) α β, z ≠ 1 ∧ SeparatesCircle (Fin.last m) z := by
  obtain ⟨b, hb, harc⟩ := exists_arcAction hL
  obtain ⟨ρ, hsurj, hker, hρ⟩ := exists_toFreeProduct ε g m α β
  obtain ⟨b, rfl⟩ := hsurj b
  set W : BorderedGroup ε g (m + 1) α β := periph (Fin.last m)
  set w : FactorProduct ε g m α := lastValue⁻¹
  have hW : ρ W = w⁻¹ := by rw [map_periph_last hρ, inv_inv]
  have hfib : ρ fibre = 1 := MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_zpowers _)
  have hmal : ∀ x : BorderedGroup ε g (m + 1) α β, x * W * x⁻¹ ∈ peripheralSubgroup (Fin.last m) →
      x ∈ peripheralSubgroup (Fin.last m) := fun x hx =>
    (eq_and_mem_of_conj_periph hL (p := 1) (q := 0) one_ne_zero (by simpa using hx)).2
  have hWmem : W ∈ peripheralSubgroup (Fin.last m) := mem_peripheralSubgroup.2 ⟨1, 0, by simp [W]⟩
  refine ⟨b * W * b⁻¹ * W * (b * W * b⁻¹)⁻¹ * W⁻¹, fun h => ?_, fun V _ _ hV p _ => ?_⟩
  · obtain ⟨k, i, hki⟩ := mem_peripheralSubgroup.1 (hmal _ (hmal _ (by
      rw [mul_inv_eq_one.1 h]
      exact hWmem)))
    refine hb ⟨-k, ?_⟩
    rw [← hki, map_mul, map_zpow, map_zpow, hfib, one_zpow, mul_one, hW, inv_zpow']
  have hVn : (V.map ρ).Normal := Subgroup.Normal.map inferInstance ρ hsurj
  have hVf : (V.map ρ).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero
    Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_map_dvd V hsurj)⟩
  obtain ⟨Ψ, κ, hΨ, hcirc⟩ := harc (QuotientGroup.mk' (V.map ρ)) p
  set q := QuotientGroup.mk' (V.map ρ)
  have hq : ∀ y ∈ V, q (ρ y) = 1 := fun y hy =>
    (QuotientGroup.eq_one_iff _).2 (Subgroup.mem_map_of_mem ρ hy)
  -- elements with trivial image in the quotient
  have hq' : ∀ y, q (ρ y) = 1 → ∃ v ∈ V, ∃ i : ℤ, y = v * fibre ^ i := fun y hy => by
    obtain ⟨v, hv, hvy⟩ := (QuotientGroup.eq_one_iff _).1 hy
    obtain ⟨i, hi⟩ : v⁻¹ * y ∈ Subgroup.zpowers fibre := by
      rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hvy, inv_mul_cancel]
    exact ⟨v, hv, i, (mul_inv_cancel_left v y).symm.trans (congrArg _ hi.symm)⟩
  have hbq : q (ρ b) * q w * (q (ρ b))⁻¹ ∉ Subgroup.zpowers (q w) := by
    rintro ⟨i, hi⟩
    simp only at hi
    obtain ⟨v, hv, j, hj⟩ := hq' (b * W * b⁻¹ * W ^ (-i)) (by
      simp only [map_mul, map_inv, map_zpow, hW, inv_zpow', neg_neg]
      rw [hi]
      group)
    have hc : Commute (fibre ^ j * W ^ i) W :=
      ((commute_periph_fibre _).symm.zpow_left j).mul_left (Commute.zpow_self W i)
    have hA : b * W * b⁻¹ = v * (fibre ^ j * W ^ i) := by
      rw [← mul_assoc, ← hj]
      group
    refine hV ?_
    rw [hA, mul_assoc v, hc.eq, show v * (W * (fibre ^ j * W ^ i)) * (v * (fibre ^ j * W ^ i))⁻¹ *
      W⁻¹ = v * (W * v⁻¹ * W⁻¹) by group]
    exact mul_mem hv (Subgroup.Normal.conj_mem inferInstance _ (inv_mem hv) W)
  refine ⟨(Ψ.comp ρ).ker, inferInstance, inferInstance, fun y hy => ?_, fun y hy y' hy' => ?_,
    fun k i hk hki s j y hy hs hK => ?_⟩
  · rw [MonoidHom.mem_ker, map_pow]
    exact hΨ.fibred.pow_eq_one (by simp) (hq y hy)
  · rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv]
    have h1 := hΨ.fibred.commute (hq y hy) (hq y' hy')
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, h1.eq, mul_inv_cancel_right, mul_inv_cancel]
  · obtain ⟨a, c, rfl⟩ := mem_peripheralSubgroup.1 hy
    have hρx : ρ (W ^ k * fibre ^ i) = w ^ (-k) := by
      rw [map_mul, map_zpow, map_zpow, hfib, one_zpow, mul_one, hW, inv_zpow']
    have hρy : ρ (s * (periph j ^ a * fibre ^ c) * s⁻¹) =
        ρ s * ρ (periph j) ^ a * (ρ s)⁻¹ := by
      rw [map_mul, map_mul, map_mul, map_zpow, map_zpow, hfib, one_zpow, mul_one, map_inv]
    have h1 : Ψ (w ^ (-k)) = Ψ (ρ s * ρ (periph j) ^ a * (ρ s)⁻¹) := by
      rw [← hρx, ← hρy]
      rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hK
      exact hK
    have hwk : q w ^ (-k) = 1 := by rw [← map_zpow, ← hρx, hq _ hki]
    have hk' : ¬ (p : ℤ) ∣ -k := by rwa [dvd_neg]
    cases j using Fin.lastCases with
    | last =>
      rw [hW, inv_zpow' w a] at h1
      obtain ⟨e, he⟩ := hΨ.mem_zpowers_of_conj hbq hk' hwk h1
      obtain ⟨v, hv, d, hd⟩ := hq' (s * W ^ e) (by
        rw [map_mul, map_mul, map_zpow, map_zpow, hW, map_inv, ← he]
        group)
      refine ⟨rfl, v⁻¹, inv_mem hv, ?_⟩
      rw [← mul_inv_cancel_right s (W ^ e), hd, mul_assoc v, inv_mul_cancel_left]
      exact mul_mem (mem_peripheralSubgroup.2 ⟨0, d, by simp⟩) (inv_mem (zpow_mem hWmem e))
    | cast j =>
      rw [map_periph_castSucc hρ] at h1 hρy
      have h2 := hq _ hs
      rw [hρy, map_mul, map_mul, map_inv, conj_eq_one_iff] at h2
      rw [map_mul, map_mul, hcirc j a h2, mul_one, ← map_mul, mul_inv_cancel, map_one] at h1
      exact absurd h1 (hΨ.map_zpow_ne_one (fun h => hbq (mul_mem (mul_mem h
        (Subgroup.mem_zpowers _)) (inv_mem h))) hk' hwk)

/-- **Boundary circles are told apart in finite quotients**, by subgroups that do not contain a
certain element. -/
theorem exists_separatesCircle (hL : IsLarge ε g n α) (l : Fin n) :
    ∃ z : BorderedGroup ε g n α β, z ≠ 1 ∧ SeparatesCircle l z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL.bordered
  -- an automorphism that carries the circle to the last one
  obtain ⟨φ, u, hφ, hu⟩ := exists_isMarked_of_invariants (ε := ε) (g := g) (α := α) (β := β)
    (A := α) (B := β) hL.crosscap (fun i => by have := hL.two_le i; omega)
    (Equiv.swap l (Fin.last m)) (Equiv.refl _) 1 1 1 (fun _ _ => rfl) 0 (fun _ => rfl)
    (fun i => by simp) (by simp)
  obtain ⟨z, hz, hzl⟩ := exists_separatesCircle_last (β := β) hL
  have hmap : ∀ j (a c : ℤ), φ (periph j ^ a * fibre ^ c) =
      u j * (periph (Equiv.swap l (Fin.last m) j) ^ a * fibre ^ c) * (u j)⁻¹ := fun j a c => by
    have hc : Commute (u j) (fibre ^ c) := (commute_fibre_of_sign (hu j)).zpow_right c
    rw [map_mul, map_zpow, map_zpow, hφ.map_fibre, hφ.map_periph]
    simp only [Pi.one_apply, mul_one, Units.val_one, zpow_one, Pi.zero_apply, zpow_zero]
    rw [conj_zpow, mul_assoc, hc.inv_left.eq, ← mul_assoc, ← mul_assoc]
  refine ⟨φ.symm z, by simpa using hz, fun V _ _ hV p _ => ?_⟩
  have hVn : (V.map φ.toMonoidHom).Normal := Subgroup.Normal.map inferInstance _ φ.surjective
  have hVf : (V.map φ.toMonoidHom).FiniteIndex := ⟨ne_zero_of_dvd_ne_zero
    Subgroup.FiniteIndex.index_ne_zero (Subgroup.index_map_dvd V φ.surjective)⟩
  obtain ⟨K, hK, hK', hp, hcomm, hsep⟩ := hzl (V.map φ.toMonoidHom) (by
    rintro ⟨v, hv, hvz⟩
    exact hV (by rwa [← hvz, MulEquiv.coe_toMonoidHom, φ.symm_apply_apply])) p
  have hmem : ∀ {v}, v ∈ V → φ v ∈ V.map φ.toMonoidHom := fun hv => Subgroup.mem_map_of_mem _ hv
  refine ⟨K.comap φ.toMonoidHom, inferInstance, ⟨?_⟩, fun y hy => ?_, fun y hy y' hy' => ?_,
    fun k i hk hki s j y hy hs hys => ?_⟩
  · rw [Subgroup.index_comap_of_surjective _ φ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero
  · simpa using hp _ (hmem hy)
  · simpa using hcomm _ (hmem hy) _ (hmem hy')
  obtain ⟨a, c, rfl⟩ := mem_peripheralSubgroup.1 hy
  have h1 := hmem hki
  rw [hmap, Equiv.swap_apply_left] at h1
  have h2 := hmem hs
  rw [map_mul, map_mul, hmap, map_inv] at h2
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, map_mul, map_inv, map_mul φ (s * _),
    map_mul φ s, hmap, hmap, map_inv, Equiv.swap_apply_left] at hys
  obtain ⟨hj, v, hv, hvs⟩ := hsep k i hk
    (by simpa [mul_assoc] using hVn.conj_mem _ h1 (u l)⁻¹) ((u l)⁻¹ * φ s * u j)
    (Equiv.swap l (Fin.last m) j) _ (mem_peripheralSubgroup.2 ⟨a, c, rfl⟩)
    (by simpa [mul_assoc] using hVn.conj_mem _ h2 (u l)⁻¹)
    (by simpa [mul_assoc] using hK.conj_mem _ hys (u l)⁻¹)
  obtain rfl : j = l := by rw [Equiv.swap_apply_eq_iff.1 hj, Equiv.swap_apply_right]
  obtain ⟨v, hv, rfl⟩ := hv
  obtain ⟨a', c', hac⟩ := mem_peripheralSubgroup.1 hvs
  refine ⟨rfl, _, Subgroup.Normal.conj_mem inferInstance v hv (φ.symm (u j)),
    mem_peripheralSubgroup.2 ⟨a', c', φ.injective ?_⟩⟩
  rw [hmap, hj, hac]
  simp [mul_assoc]

end UniversalPairing
