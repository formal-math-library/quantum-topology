/-
Every closed connected oriented 3-manifold as surgery on a pure braid framed zero.
-/
import Canon.Bridge.Proofs.Manifold3.Ohtsuki.LeafSlide
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.EvenPure

/-!
# Pure braids framed zero

Every closed connected oriented 3-manifold is the result of surgery on the closure of a pure braid
all of whose strands are framed zero.  Start from even framings.  A strand with a kink is a
component that runs around itself once; exchanging the crossing of the kink for two strands framed
zero lowers its framing by two.  A strand that slides over a new one, framed the opposite way, with
a meridian framed zero, becomes framed zero, so that a negative framing is exchanged for a positive
one.

## Main results

* `KuperbergHennings.exists_zeroFramed_pure_presented`.
-/

open Canon Canon.BraidGroup Export.ClosureSurgery FurtherProofs.PureSurgery

namespace FurtherProofs.KuperbergHennings

variable {k n : ℕ} {X : ClosedOrientedManifold 3}

/-- The last strand slides over a new one, framed the opposite way, that has a meridian. -/
theorem exists_pure_neg {β : Canon.BraidGroup (n + 1)} (hβ : toPerm β = 1) (φ : Fin n → ℤ) (c : ℤ)
    (h : X ∈ presented β (Fin.snoc φ c)) :
    ∃ γ : Canon.BraidGroup (n + 3), toPerm γ = 1 ∧
      X ∈ presented γ (Fin.snoc (Fin.snoc (Fin.snoc φ 0) 0) (-c)) := by
  set a := natGen (n + 3) n with ha
  set b := natGen (n + 3) (n + 1) with hb
  have hab : a * b * a = b * a * b := natGen_braid (by omega)
  set Z : Canon.BraidGroup (n + 2) :=
    (natGen (n + 2) n)⁻¹ * inclusion (n + 1).le_succ β * natGen (n + 2) n with hZ
  set u : FreeGroup (Fin (n + 1)) := FreeGroup.of (Fin.last n) with hu
  have hZp : toPerm Z = 1 := by
    rw [map_mul, map_mul, toPerm_inclusion _ _ hβ, mul_one, map_inv, inv_mul_cancel]
  refine ⟨inclusion (n + 2).le_succ Z * pairLoop (n + 1) u * natGen (n + 3) (n + 1) ^ (2 * -c),
    by rw [map_mul, map_mul, toPerm_pairLoop, toPerm_natGen_zpow_two_mul, mul_one, mul_one,
      toPerm_inclusion _ _ hZp], ?_⟩
  have h1 := slideFraming_of_fixes_last (X := Z) (by rw [hZp]; rfl) u (Fin.snoc φ 0) c (-c)
  rw [add_neg_cancel] at h1
  have h2 := presented_pairSlide (n + 1) Z u (Fin.snoc (Fin.snoc (Fin.snoc φ 0) c) (-c))
  rw [h1, Fin.snoc_last] at h2
  rw [h2]
  set c₀ := inclusion (show n + 1 ≤ n + 3 by omega) β with hc₀
  have hcb : Commute c₀ b := inclusion_commute_natGen _ le_rfl β
  have hai : inclusion (n + 2).le_succ (natGen (n + 2) n) = a := inclusion_natGen _ (by omega)
  have h3 : b * a * b⁻¹ = a⁻¹ * b * a := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, mul_assoc, eq_inv_mul_iff_mul_eq, ← mul_assoc, hab,
      ← mul_assoc]
  have h4 : inclusion (n + 2).le_succ Z * outerLoop (n + 1) u = (b * a)⁻¹ * (c₀ * b ^ 2) *
      (b * a) := by
    rw [PureSurgery.outerLoop_eq_conj, hu, FreeGroup.lift_apply_of,
      lastLoop_of_succ_eq (k := Fin.last n) rfl, Fin.val_last, map_pow, hai, hZ, map_mul, map_mul,
      map_inv, hai, inclusion_inclusion, ← hc₀]
    calc a⁻¹ * c₀ * a * (b * a ^ 2 * b⁻¹) = a⁻¹ * c₀ * a * (b * a * b⁻¹) * (b * a * b⁻¹) := by
          rw [pow_two]; group
      _ = a⁻¹ * b⁻¹ * (b * c₀) * b * b * a := by rw [h3]; group
      _ = _ := by rw [← hcb.eq, pow_two]; group
  have h5 := presented_pair β (Fin.snoc φ c) 1 (e := 1) (.inl rfl) (-c)
  rw [map_one, mul_one, inclusion_inclusion, mul_one, ← presented_conj _ (b * a)] at h5
  rw [← h5] at h
  convert h using 2
  · rw [h4, hb, zpow_ofNat]
  · rw [map_mul, Equiv.Perm.coe_mul, ← Function.comp_assoc, hb, snoc_snoc_comp_toPerm_natGen,
      ← hai, snoc_comp_toPerm_inclusion, snoc_snoc_comp_toPerm_natGen]

/-- The last strand, given a kink, is exchanged for three strands, two of them framed zero. -/
theorem exists_pure_sub_two {β : Canon.BraidGroup (k + 1)} (hβ : toPerm β = 1) (φ : Fin k → ℤ)
    (c : ℤ) (h : X ∈ presented β (Fin.snoc φ c)) :
    ∃ γ : Canon.BraidGroup (k + 3), toPerm γ = 1 ∧
      X ∈ presented γ (Fin.snoc (Fin.snoc (Fin.snoc φ (c - 2)) 0) 0) := by
  set s := natGen (k + 2) k with hs
  have h1 := presented_stabilization β (Fin.snoc φ c) true
  rw [Fin.snoc_last, ← presented_conj _ (s ^ 2)⁻¹, map_inv, toPerm_natGen_sq, inv_one,
    Equiv.Perm.coe_one, Function.comp_id] at h1
  rw [← h1] at h
  have h2 := mem_presented_split β (FreeGroup.of (Fin.last k)) (X := X)
    (φ := Fin.snoc (Fin.snoc φ c) c) (by
      convert h using 2
      rw [FreeGroup.lift_apply_of, lastLoop_of_succ_eq (k := Fin.last k) rfl, Fin.val_last, ← hs,
        stabilization, cond_true, ← natGen_val]
      show _ = _ * (_ * s) * _
      group)
  set u : FreeGroup (Fin (k + 2)) :=
    FreeGroup.map Fin.castSucc (FreeGroup.of (Fin.last k)) * FreeGroup.of (Fin.last (k + 1)) with hu
  set Z := inclusion (show k + 1 ≤ k + 3 by omega) β *
    (natGen (k + 3) (k + 1) * natGen (k + 3) k * natGen (k + 3) (k + 1))⁻¹ with hZ
  refine ⟨FreeGroup.lift (lastLoop (k + 2)) u *
    (inclusion (show k + 1 ≤ k + 3 by omega) β * (natGen (k + 3) k ^ 2)⁻¹), ?_, ?_⟩
  · rw [map_mul toPerm, toPerm_lift_lastLoop, map_mul toPerm, toPerm_inclusion _ _ hβ, map_inv,
      toPerm_natGen_sq, inv_one, mul_one, mul_one]
  have hZp : toPerm Z = Equiv.swap (Fin.last k).castSucc.castSucc (Fin.last (k + 2)) := by
    rw [hZ, map_mul, toPerm_inclusion _ _ hβ, one_mul, map_inv, map_mul, map_mul,
      toPerm_natGen (k + 2) (by omega), toPerm_natGen (k + 2) (by omega),
      Equiv.swap_mul_swap_mul_swap (Fin.ne_of_val_ne (by simp)) (Fin.ne_of_val_ne (by simp; omega)),
      Equiv.swap_inv, Equiv.swap_comm]
    rfl
  have hcyc : ∀ p : Fin (k + 2), (toPerm Z).SameCycle (Fin.last (k + 2)) p.castSucc ↔
      p = (Fin.last k).castSucc := fun p => by
    rw [hZp]
    constructor
    · intro h
      by_contra hp
      exact Fin.castSucc_ne_last p (h.eq_of_right (Equiv.swap_apply_of_ne_of_ne
        (fun e => hp (Fin.castSucc_injective _ e)) (Fin.castSucc_ne_last p))).symm
    · rintro rfl
      exact ⟨1, by rw [zpow_one, Equiv.swap_apply_right]⟩
  have hw : (loopWinding Z u).toAdd = 1 := by
    rw [hu, map_mul, FreeGroup.map.of, loopWinding, FreeGroup.lift_apply_of,
      FreeGroup.lift_apply_of, if_pos ((hcyc _).2 rfl), if_neg]
    · rfl
    · rw [hcyc]
      exact (Fin.castSucc_ne_last _).symm
  convert h2 using 4
  funext p
  induction p using Fin.lastCases with
  | last => rw [if_pos ((hcyc _).2 rfl), hw, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]; rfl
  | cast p =>
    rw [if_neg fun h => Fin.castSucc_ne_last p (Fin.castSucc_injective _ ((hcyc _).1 h)),
      Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc, sub_zero]

/-- The steps that bring an even framing to zero. -/
private def steps (c : ℤ) : ℕ := c.toNat + 2 * (-c).toNat

/-- Every manifold presented by an evenly framed pure braid is presented by a pure braid framed
zero. -/
theorem exists_pure_zero {γ : Canon.BraidGroup (n + 1)} (hγ : toPerm γ = 1) {ψ : Fin (n + 1) → ℤ}
    (hψ : ∀ i, Even (ψ i)) (h : X ∈ presented γ ψ) :
    ∃ (m : ℕ) (β : Canon.BraidGroup (m + 1)), toPerm β = 1 ∧ X ∈ presented β 0 := by
  generalize hN : ∑ i, steps (ψ i) = N
  induction N using Nat.strong_induction_on generalizing n γ ψ with
  | _ N ih =>
    by_cases h0 : ψ = 0
    · exact ⟨n, γ, hγ, h0 ▸ h⟩
    obtain ⟨p, hp⟩ := Function.ne_iff.1 h0
    obtain ⟨g, hg⟩ := toPerm_surjective (n + 1) (Equiv.swap p (Fin.last n))
    have h' := (presented_conj γ g ψ).symm ▸ h
    have hpure : toPerm (g⁻¹ * γ * g) = 1 := by
      rw [map_mul, map_mul, hγ, mul_one, map_inv, inv_mul_cancel]
    obtain ⟨φ, hφ'⟩ : ∃ φ : Fin n → ℤ, ∀ q, φ q = ψ (toPerm g q.castSucc) := ⟨_, fun _ => rfl⟩
    have hφ : ψ ∘ toPerm g = Fin.snoc φ (ψ p) := funext fun q => by
      induction q using Fin.lastCases with
      | last => rw [Function.comp_apply, hg, Equiv.swap_apply_right, Fin.snoc_last]
      | cast q => rw [Fin.snoc_castSucc, hφ']; rfl
    have hφe : ∀ i, Even (φ i) := fun i => hφ' i ▸ hψ _
    have hsum : ∑ i, steps (φ i) + steps (ψ p) = N := by
      simp only [← hN, hφ', ← Equiv.sum_comp (toPerm g) fun i => steps (ψ i),
        Fin.sum_univ_castSucc, hg, Equiv.swap_apply_right]
    have he : ∀ {m : ℕ} {θ : Fin m → ℤ} {c : ℤ}, (∀ i, Even (θ i)) → Even c →
        ∀ i, Even ((Fin.snoc θ c : Fin (m + 1) → ℤ) i) := fun hθ hc i => by
      induction i using Fin.lastCases with
      | last => rwa [Fin.snoc_last]
      | cast i => rw [Fin.snoc_castSucc]; exact hθ i
    have hs : ∀ {m : ℕ} (θ : Fin m → ℤ) (c : ℤ),
        ∑ i, steps ((Fin.snoc θ c : Fin (m + 1) → ℤ) i) = ∑ i, steps (θ i) + steps c :=
      fun θ c => by simp [Fin.sum_univ_castSucc]
    obtain ⟨r, hr⟩ := hψ p
    rw [hφ] at h'
    rw [Pi.zero_apply] at hp
    obtain hlt | hlt := lt_or_gt_of_ne hp
    · obtain ⟨β, hβ, hX⟩ := exists_pure_neg hpure φ (ψ p) h'
      refine ih _ ?_ hβ (he (he (he hφe Even.zero) Even.zero) (hψ p).neg) hX rfl
      have h1 : steps (-ψ p) < steps (ψ p) := by simp only [steps]; omega
      rw [hs, hs, hs, ← hsum, show steps 0 = 0 from rfl]
      omega
    · obtain ⟨β, hβ, hX⟩ := exists_pure_sub_two hpure φ (ψ p) h'
      refine ih _ ?_ hβ (he (he (he hφe ((hψ p).sub even_two)) Even.zero) Even.zero)
        hX rfl
      have h1 : steps (ψ p - 2) < steps (ψ p) := by simp only [steps]; omega
      rw [hs, hs, hs, ← hsum, show steps 0 = 0 from rfl]
      omega

/-- **Every closed connected oriented 3-manifold is presented by a pure braid framed zero.** -/
theorem exists_zeroFramed_pure_presented (X : BordismB.ClosedOrientedManifold 3)
    [ConnectedSpace X.carrier] :
    ∃ (n : ℕ) (γ : Canon.BraidGroup (n + 1)), toPerm γ = 1 ∧ X.toOther ∈ presented γ 0 :=
  let ⟨_, _, _, hγ, hψ, h⟩ := exists_even_pure_presented X
  exists_pure_zero hγ hψ h

end FurtherProofs.KuperbergHennings
