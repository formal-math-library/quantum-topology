/-
Braids of strands up to absorbed ones.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Fullness.Actions

/-!
# Braids up to absorbed ones

The double crossings of bundles are quotients of curls of intervals, so on an even number of
strands every pure braid of simple crossings is absorbed.  Every other one is an absorbed tangle,
possibly a crossing of the second and third strands, and a braid of the strands from the third on.

## Main results

* `HandleCalculus.Strands.absorbed_of_mem_pure`: pure braids are absorbed.
* `HandleCalculus.Strands.exists_front`: a braid up to absorbed ones, at the first strand.
* `HandleCalculus.Strands.exists_front_two`: the same at the first two strands.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat Kirby.HandlebodyCat

namespace HandleCalculus.Strands

variable {W : MorphismProperty HandlebodyCat} {N n L R : ℕ}

/-- The double crossing of either sign by curls. -/
theorem twist_tensor_eq (s : Bool) (a b : ℕ) :
    @ActionAlgebra.omega _ _ _ (signedBraiding (!s)) (KirbyTangleCat.mk a) ⟨b⟩ =
      place 0 b (twist (!s) a) (N := a + b) (N' := a + b) (by omega) (by omega) ≫
        place a 0 (twist (!s) b) (N := a + b) (N' := a + b) (by omega) (by omega) ≫
          twist s (a + b) := by
  have e : (bundleTwist (!s) (KirbyTangleCat.mk a) ⊗ₘ bundleTwist (!s) ⟨b⟩) =
      place 0 b (twist (!s) a) (N := a + b) (N' := a + b) (by omega) (by omega) ≫
        place a 0 (twist (!s) b) (N := a + b) (N' := a + b) (by omega) (by omega) := by
    rw [eq_of_heq (place_left_heq _ _ _), eq_of_heq (place_right_heq _ _ _)]
    exact tensorHom_def _ _
  rw [← Category.assoc, ← e]
  simp only [twist]
  rw [show bundleTwist s (KirbyTangleCat.mk (a + b)) = _ from bundleTwist_tensor s ⟨a⟩ ⟨b⟩]
  refine (?_ : _ = _).trans (Category.assoc _ _ _)
  rw [tensorHom_comp_tensorHom]
  have h : ∀ A : KirbyTangleCat, bundleTwist (!s) A ≫ bundleTwist s A = 𝟙 A := fun A => by
    simpa using bundleTwist_comp (!s) A
  rw [h, h, id_tensorHom_id]
  exact (Category.id_comp _).symm

theorem omega_eq (a b : ℕ) :
    omega a b = place 0 b (twist false a) (N := a + b) (N' := a + b) (by omega) (by omega) ≫
      place a 0 (twist false b) (N := a + b) (N' := a + b) (by omega) (by omega) ≫
        twist true (a + b) :=
  (show omega a b = _ from signedBraiding_omega true ⟨a⟩ ⟨b⟩).trans (twist_tensor_eq true a b)

theorem omegaInv_eq (a b : ℕ) :
    omegaInv a b = place 0 b (twist true a) (N := a + b) (N' := a + b) (by omega) (by omega) ≫
      place a 0 (twist true b) (N := a + b) (N' := a + b) (by omega) (by omega) ≫
        twist false (a + b) :=
  twist_tensor_eq false a b

/-- The double crossings of neighbouring intervals are absorbed. -/
theorem absorbed_placed_omega (hW : ContainsHandles W) {a b : ℕ} (hN : N = 2 * n)
    (h : L + (a + b) + R = N) :
    Absorbed W (place L R (omega a b) h h) ∧ Absorbed W (place L R (omegaInv a b) h h) := by
  constructor
  all_goals
    first | rw [omega_eq] | rw [omegaInv_eq]
    rw [← place_comp (L := L) (R := R) (M := N) _ _ _ h,
      ← place_comp (L := L) (R := R) (M := N) _ _ _ h,
      place_place, place_place]
    exact (absorbed_placed_twist hW _ hN _).comp hW
      ((absorbed_placed_twist hW _ hN _).comp hW (absorbed_placed_twist hW _ hN _))

theorem absorbed_double (hW : ContainsHandles W) (hN : N = 2 * n) {i d : ℕ} (h : i + d < N - 1) :
    Absorbed W (tangOf (Chains.double (gen N) i d)) ∧
      Absorbed W (tangOf (Chains.double (gen N) i d)⁻¹) := by
  obtain ⟨R, hR⟩ : ∃ R, i + (1 + d + 1) + R = N := ⟨N - (i + (1 + d + 1)), by omega⟩
  have e : tangOf (Chains.double (gen N) i d) = place i (1 + R) (omegaInv 1 d) (N' := N)
      (by omega) (by omega) ≫ place i R (omega 1 (d + 1)) (by omega) (by omega) := by
    rw [tangOf_double hR, outer_eq, ← place_comp (L := i) (R := R) (M := N) _ _ _ hR,
      place_place, place_place]
    simp only [Nat.add_zero, Nat.zero_add]
  have e' : tangOf (Chains.double (gen N) i d)⁻¹ = place i R (omegaInv 1 (d + 1)) (N' := N)
      (by omega) (by omega) ≫ place i (1 + R) (omega 1 d) (by omega) (by omega) := by
    refine tangOf_inv_eq ?_
    rw [e, Category.assoc, ← Category.assoc (place i (1 + R) (omega 1 d) _ _), place_comp,
      omega_comp_omegaInv, place_id, castEnds_self, Category.id_comp, place_comp,
      omegaInv_comp_omega, place_id, castEnds_self]
  rw [e, e']
  exact ⟨(absorbed_placed_omega hW hN _).2.comp hW (absorbed_placed_omega hW hN _).1,
    (absorbed_placed_omega hW hN _).2.comp hW (absorbed_placed_omega hW hN _).1⟩

/-- Pure braids on an even number of strands are absorbed. -/
theorem absorbed_of_mem_pure (hW : ContainsHandles W) (hN : N = 2 * n)
    {g : (Aut (KirbyTangleCat.mk N))ᵐᵒᵖ} (hg : g ∈ Chains.pure (gen N) (N - 1)) :
    Absorbed W (tangOf g) := by
  refine (?_ : Absorbed W (tangOf g) ∧ Absorbed W (tangOf g⁻¹)).1
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, d, h, rfl⟩ := hx
    exact absorbed_double hW hN h
  | one =>
    rw [inv_one, tangOf_one]
    have := absorbed_castEnds hW (a := n) hN.symm (rfl : N = N)
    rw [castEnds_self] at this
    exact ⟨this, this⟩
  | mul x y _ _ hx hy =>
    rw [mul_inv_rev, tangOf_mul, tangOf_mul]
    exact ⟨hx.1.comp hW hy.1, hy.2.comp hW hx.2⟩
  | inv x _ hx =>
    rw [inv_inv]
    exact ⟨hx.2, hx.1⟩

/-- Crossings within the pairs are absorbed. -/
theorem absorbed_gen (hW : ContainsHandles W) (hN : N = 2 * n) {i : ℕ} (hi : i + 2 ≤ N)
    (hev : ∃ j, i = 2 * j) : Absorbed W (tangOf (gen N i)) := by
  obtain ⟨j, rfl⟩ := hev
  rw [tangOf_gen (R := 2 * (n - j - 1)) (by omega)]
  exact (absorbed_crossing hW).1.placed hW rfl rfl _ _

/-- A chain of an even length from an even place, followed by the next one, is absorbed. -/
theorem absorbed_chain_mul_chain (hW : ContainsHandles W) (hN : N = 2 * n) {m j : ℕ}
    (hm : ∃ i, m = 2 * i) (h : m + (2 * j + 2) ≤ N) :
    Absorbed W
      (tangOf (Chains.chain (gen N) m (2 * j) * Chains.chain (gen N) (m + 1) (2 * j))) := by
  obtain ⟨i, rfl⟩ := hm
  obtain ⟨r, hr⟩ : ∃ r, 2 * i + (2 * j + 2) + 2 * r = N := ⟨n - i - j - 1, by omega⟩
  rw [tangOf_mul, tangOf_chain (R := 1 + 2 * r) (by omega) (by omega),
    tangOf_chain (R := 2 * r) (by omega) (by omega)]
  have e : place (2 * i) (1 + 2 * r) (xing (2 * j) 1) (N := N) (N' := N) (by omega) (by omega) ≫
      place (2 * i + 1) (2 * r) (xing (2 * j) 1) (N' := N) (by omega) (by omega) =
      place (2 * i) (2 * r) (xing (2 * j) 2) (by omega) (by omega) := by
    rw [show xing (2 * j) 2 = xing (2 * j) (1 + 1) from rfl, xing_add_right,
      ← place_comp (M := N) _ _ _ (by omega), place_place, place_place]
    simp only [Nat.add_zero, Nat.zero_add]
  rw [e]
  exact (absorbed_xing hW (i := j) (j := 1) rfl rfl).1.placed hW rfl rfl _ _

theorem later_le {Γ : Type*} [Group Γ] (a : ℕ → Γ) {m m' n : ℕ} (h : m ≤ m') :
    Chains.later a m' n ≤ Chains.later a m n :=
  Subgroup.closure_mono <| by
    rintro _ ⟨k, h1, h2, rfl⟩
    exact ⟨k, by omega, h2, rfl⟩

/-- Every braid is an absorbed one followed by a braid of the strands after the first. -/
theorem exists_front (hW : ContainsHandles W) (hN : N = 2 * n) (h0 : 0 < n)
    {w : (Aut (KirbyTangleCat.mk N))ᵐᵒᵖ} (hw : w ∈ Chains.later (gen N) 0 (N - 1)) :
    ∃ q, Absorbed W (tangOf q) ∧ ∃ v ∈ Chains.later (gen N) 1 (N - 1), w = q * v := by
  obtain ⟨g, hg, e, he, v, hv, rfl⟩ :=
    Chains.exists_eq_mul_chain_mul (isBraidSystem_gen N) (N - 1) 0 (Nat.zero_add _) w hw
  suffices ∃ q, Absorbed W (tangOf q) ∧ ∃ v' ∈ Chains.later (gen N) 1 (N - 1),
      Chains.chain (gen N) 0 e = q * v' by
    obtain ⟨q, hq, v', hv', e'⟩ := this
    refine ⟨g * q, ?_, v' * v, mul_mem hv' hv, by rw [e']; group⟩
    rw [tangOf_mul]
    exact (absorbed_of_mem_pure hW hN hg).comp hW hq
  have key : ∀ j, 2 * j + 2 ≤ N → ∃ q, Absorbed W (tangOf q) ∧
      ∃ v' ∈ Chains.later (gen N) 1 (N - 1), Chains.chain (gen N) 0 (2 * j) = q * v' := by
    intro j hj
    exact ⟨_, absorbed_chain_mul_chain hW hN ⟨0, rfl⟩ (by omega), _,
      inv_mem (Chains.chain_mem_later (a := gen N) (m := 1) (e := 2 * j) (n := N - 1) (by omega)),
      (mul_inv_cancel_right _ _).symm⟩
  obtain ⟨j, rfl | rfl⟩ : ∃ j, e = 2 * j ∨ e = 2 * j + 1 := ⟨e / 2, by omega⟩
  · exact key j (by omega)
  · obtain ⟨q, hq, v', hv', e'⟩ := key j (by omega)
    refine ⟨gen N (2 * j) * q, ?_, v', hv', by rw [Chains.chain, e', Nat.zero_add, mul_assoc]⟩
    rw [tangOf_mul]
    exact (absorbed_gen hW hN (by omega) ⟨j, rfl⟩).comp hW hq

/-- Every braid is an absorbed one, then possibly a crossing of the second and third strands, then
a braid of the strands after the second. -/
theorem exists_front_two (hW : ContainsHandles W) (hN : N = 2 * n) (h0 : 0 < n)
    {w : (Aut (KirbyTangleCat.mk N))ᵐᵒᵖ} (hw : w ∈ Chains.later (gen N) 0 (N - 1)) :
    ∃ q, Absorbed W (tangOf q) ∧ ∃ u ∈ Chains.later (gen N) 2 (N - 1),
      w = q * u ∨ (4 ≤ N ∧ w = q * gen N 1 * u) := by
  obtain ⟨q₀, hq₀, v₀, hv₀, rfl⟩ := exists_front hW hN h0 hw
  obtain ⟨g, hg, e, he, v, hv, rfl⟩ :=
    Chains.exists_eq_mul_chain_mul (isBraidSystem_gen N) (N - 2) 1 (by omega) v₀ hv₀
  have hg' : Absorbed W (tangOf (q₀ * g)) := by
    rw [tangOf_mul]
    exact hq₀.comp hW (absorbed_of_mem_pure hW hN hg)
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · exact ⟨q₀ * g, hg', v, hv, Or.inl (by simp [Chains.chain, mul_assoc])⟩
  have key : ∀ j, 2 * j + 4 ≤ N → ∃ q, Absorbed W (tangOf q) ∧
      ∃ u ∈ Chains.later (gen N) 2 (N - 1),
        Chains.chain (gen N) 1 (2 * j + 1) = q * gen N 1 * u := by
    intro j hj
    have hc : Chains.chain (gen N) 3 (2 * j) ∈ Chains.later (gen N) 3 (N - 1) :=
      Chains.chain_mem_later (by omega)
    have hcomm : Commute (gen N 1) (Chains.chain (gen N) 3 (2 * j))⁻¹ := by
      refine Commute.inv_right ?_
      have : Chains.later (gen N) 3 (N - 1) ≤ Subgroup.centralizer {gen N 1} := by
        rw [Chains.later, Subgroup.closure_le]
        rintro _ ⟨k, h1, h2, rfl⟩
        exact Subgroup.mem_centralizer_singleton_iff.2
          ((isBraidSystem_gen N).comm 1 k (by omega) h2).eq.symm
      exact (Subgroup.mem_centralizer_singleton_iff.1 (this hc)).symm
    refine ⟨_, absorbed_chain_mul_chain hW hN (m := 2) ⟨1, rfl⟩ (j := j) (by omega),
      (Chains.chain (gen N) 3 (2 * j))⁻¹, later_le _ (by omega) (inv_mem hc), ?_⟩
    rw [Chains.chain_succ_right, show 2 + 1 = 3 from rfl, show 1 + 1 = 2 from rfl]
    rw [mul_assoc (_ * _) (gen N 1), hcomm.eq]
    group
  obtain ⟨j, rfl | rfl⟩ : ∃ j, e = 2 * j ∨ e = 2 * j + 1 := ⟨e / 2, by omega⟩
  · obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨q, hq, u, hu, e'⟩ := key j (by omega)
    refine ⟨q₀ * g * gen N (2 * j + 2) * q, ?_, u * v, mul_mem hu hv,
      Or.inr ⟨by omega, ?_⟩⟩
    · rw [tangOf_mul, tangOf_mul]
      exact (hg'.comp hW (absorbed_gen hW hN (by omega) ⟨j + 1, by omega⟩)).comp hW hq
    · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega, Chains.chain, e',
        show 1 + (2 * j + 1) = 2 * j + 2 by omega]
      group
  · obtain ⟨q, hq, u, hu, e'⟩ := key j (by omega)
    refine ⟨q₀ * g * q, ?_, u * v, mul_mem hu hv, Or.inr ⟨by omega, ?_⟩⟩
    · rw [tangOf_mul]
      exact hg'.comp hW hq
    · rw [e']
      group

end HandleCalculus.Strands
