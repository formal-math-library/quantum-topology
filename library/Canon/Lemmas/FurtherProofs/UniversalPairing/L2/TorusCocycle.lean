/-
Cocycles that are coboundaries on given commutative subgroups.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.Cocycle

/-!
# Cocycles that are coboundaries on commutative subgroups

Let `X` be a group with a homomorphism `f` to a finite group `G` and finitely many infinite
commutative subgroups with few generators.  The cocycles of `X` with values in the functions on
`G` that are coboundaries on each of the subgroups are the zeros of few linear functions on all
cocycles: their number, divided by the order of `G`, is as small as one likes as soon as `f` is
injective on a finite set.  For the fundamental group of a piece of a torus decomposition these
are the cocycles that extend to the manifold.

## Main results

* `Canon.ProfiniteBoundary.IsCocycle.exists_forall_eq_sub`: on a commutative group a
  cocycle is a coboundary if for all generators the sums over the orbits are zero.
* `Canon.ProfiniteBoundary.exists_finset_linearMap_isCoboundaryOn`: few linear functions.
-/

open Finset

universe u

namespace Canon.ProfiniteBoundary

variable {T X G : Type*} [Group T] [Group X] [Group G]

/-- A cocycle that on the elements of a set is the change of one function. -/
def IsCoboundaryOn (f : X →* G) (z : X → G → ℝ) (S : Set X) : Prop :=
  ∃ u : G → ℝ, ∀ g ∈ S, ∀ x, z g x = u (x * f g) - u x

/-- A coboundary on a set is one on each smaller set. -/
theorem IsCoboundaryOn.mono {f : X →* G} {z : X → G → ℝ} {S S' : Set X}
    (h : IsCoboundaryOn f z S) (hS : S' ⊆ S) : IsCoboundaryOn f z S' :=
  h.imp fun _ hu g hg => hu g (hS hg)

/-- On a commutative group a cocycle is a coboundary if its sums over the orbits are zero for all
elements of a generating set. -/
theorem IsCocycle.exists_forall_eq_sub {f : T →* G} [Fintype f.range] {z : T → G → ℝ}
    (hz : IsCocycle f z) (hT : ∀ a b : T, a * b = b * a) {s : Set T}
    (hs : Subgroup.closure s = ⊤) (h0 : ∀ t ∈ s, ∀ x, ∑ a : f.range, z t (x * a) = 0) :
    ∃ u : G → ℝ, ∀ g x, z g x = u (x * f g) - u x := by
  -- the sums over the orbits are additive
  have hadd : ∀ g h x, ∑ a : f.range, z (g * h) (x * a) =
      ∑ a : f.range, z g (x * a) + ∑ a : f.range, z h (x * a) := fun g h x => by
    rw [← Equiv.sum_comp (Equiv.mulRight (⟨f g, g, rfl⟩ : f.range)) fun a => z h (x * a),
      ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by
      rw [hz, Equiv.coe_mulRight, Subgroup.coe_mul, mul_assoc]
  have hall : ∀ g x, ∑ a : f.range, z g (x * a) = 0 := fun g x => by
    have hg : g ∈ Subgroup.closure s := hs ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem t ht => exact h0 t ht x
    | one => exact sum_eq_zero fun a _ => hz.map_one _
    | mul a b _ _ ha hb => rw [hadd, ha, hb, add_zero]
    | inv a _ ha =>
      have h := hadd a a⁻¹ x
      rw [ha, zero_add, mul_inv_cancel] at h
      rw [← h]
      exact sum_eq_zero fun a _ => hz.map_one _
  -- it vanishes on the kernel
  have hker : ∀ k, f k = 1 → ∀ x, z k x = 0 := fun k hk x => by
    have hconst : ∀ a : f.range, z k (x * a) = z k x := by
      rintro ⟨_, g, rfl⟩
      have h1 := hz k g x
      have h2 := hz g k x
      rw [hT g k, h1, hk, mul_one] at h2
      linarith
    have h := hall k x
    rw [sum_congr rfl fun a _ => hconst a, sum_const, nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (card_ne_zero_of_mem (mem_univ 1)))
  have hfac : ∀ g h, f g = f h → z g = z h := fun g h hgh => funext fun x => by
    have h1 := hz (g * h⁻¹) h x
    have hk : f (g * h⁻¹) = 1 := by
      rw [map_mul, _root_.map_inv, hgh, mul_inv_cancel]
    rwa [inv_mul_cancel_right, hker _ hk, hk, mul_one, zero_add] at h1
  -- the average over the finite image
  let c : f.range → T := fun b => b.2.choose
  have hc : ∀ b : f.range, f (c b) = b := fun b => b.2.choose_spec
  have hn : (Fintype.card f.range : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun x => -((Fintype.card f.range : ℝ)⁻¹ * ∑ b, z (c b) x), fun g x => ?_⟩
  have hsum : ∑ b, z (c b) x = Fintype.card f.range * z g x + ∑ b, z (c b) (x * f g) := by
    rw [← Equiv.sum_comp (Equiv.mulLeft (⟨f g, g, rfl⟩ : f.range)) fun b => z (c b) x,
      ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    rw [← hz, hfac (c _) (g * c b)]
    rw [hc, map_mul, hc]
    rfl
  beta_reduce
  rw [hsum]
  field_simp
  ring

/-- **Cocycles that are coboundaries on infinite commutative subgroups.** They are the zeros of
few linear functions, as soon as a finite set of elements is not killed. -/
theorem exists_finset_linearMap_isCoboundaryOn {ι : Type*} [Finite ι] {T : ι → Type*}
    [∀ j, Group (T j)] (hT : ∀ j, ∀ a b : T j, a * b = b * a) {r : ℕ} {t : ∀ j, Fin r → T j}
    (ht : ∀ j, Subgroup.closure (Set.range (t j)) = ⊤) {φ : ∀ j, T j →* X}
    (hφ : ∀ j, (Set.range (φ j)).Infinite) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset X, 1 ∉ E ∧ ∀ {G : Type u} [Group G] [Finite G] (f : X →* G),
      (∀ e ∈ E, f e ≠ 1) → ∃ (n : ℕ) (Φ : (X → G → ℝ) →ₗ[ℝ] Fin n → ℝ), n ≤ ε * Nat.card G ∧
        ∀ z, IsCocycle f z → Φ z = 0 → ∀ j, IsCoboundaryOn f z (Set.range (φ j)) := by
  classical
  have := Fintype.ofFinite ι
  let N : ℕ := ⌈Fintype.card ι * r / ε⌉₊ + 1
  have hN : (Fintype.card ι * r : ℝ) ≤ ε * N := by
    have h := (div_le_iff₀' hε).1 ((Nat.le_ceil (Fintype.card ι * r / ε : ℝ)).trans
      (Nat.cast_le.2 (Nat.le_succ _)))
    exact h
  choose S hS hSN using fun j => (hφ j).exists_subset_card_eq N
  refine ⟨(univ.biUnion fun j => (S j ×ˢ S j).image fun p => p.1 * p.2⁻¹).erase 1,
    notMem_erase _ _, fun {G} _ _ f hf => ?_⟩
  let R : ι → Subgroup G := fun j => (f.comp (φ j)).range
  -- the images of the subgroups are large
  have hR : ∀ j, N ≤ Nat.card (R j) := fun j => by
    have hinj : Set.InjOn f (S j) := fun a ha b hb hab => by
      by_contra hne
      refine hf (a * b⁻¹) (mem_erase.2 ⟨fun h => hne (mul_inv_eq_one.1 h), mem_biUnion.2
        ⟨j, mem_univ j, mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, rfl⟩⟩⟩) ?_
      rw [map_mul, map_inv, hab, mul_inv_cancel]
    rw [← hSN j, ← card_image_of_injOn hinj, ← Nat.card_eq_finsetCard]
    refine Nat.card_mono (R j : Set G).toFinite fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hy
    obtain ⟨b, rfl⟩ := hS j ha
    exact ⟨b, rfl⟩
  -- the sums over the orbits for the generators
  have := fun j => Fintype.ofFinite (R j)
  let κ := Σ j, Fin r × (G ⧸ R j)
  let e : κ ≃ Fin (Nat.card κ) := Finite.equivFin κ
  let F : κ → (X → G → ℝ) → ℝ := fun i z =>
    ∑ a : R i.1, z (φ i.1 (t i.1 i.2.1)) (i.2.2.out * a)
  let Φ : (X → G → ℝ) →ₗ[ℝ] Fin (Nat.card κ) → ℝ :=
    { toFun := fun z i => F (e.symm i) z
      map_add' := fun z w => funext fun i => sum_add_distrib
      map_smul' := fun c z => funext fun i => by
        simp only [F, Pi.smul_apply, smul_eq_mul, mul_sum, RingHom.id_apply] }
  refine ⟨Nat.card κ, Φ, ?_, fun z hz h0 j => ?_⟩
  · have hκ : Nat.card κ * N ≤ Fintype.card ι * r * Nat.card G := by
      rw [Nat.card_sigma, sum_mul, mul_assoc, ← smul_eq_mul (Fintype.card ι), ← card_univ,
        ← sum_const]
      refine sum_le_sum fun j _ => ?_
      rw [Nat.card_prod, Nat.card_fin, mul_assoc]
      refine Nat.mul_le_mul_left r ?_
      rw [← (R j).card_mul_index, mul_comm]
      exact Nat.mul_le_mul_right _ (hR j)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.succ_pos _)
    refine le_of_mul_le_mul_right ?_ hNpos
    calc (Nat.card κ * N : ℝ) ≤ Fintype.card ι * r * Nat.card G := mod_cast hκ
      _ ≤ ε * N * Nat.card G := by gcongr
      _ = ε * Nat.card G * N := by ring
  · refine ((hz.comp (φ j)).exists_forall_eq_sub (hT j) (ht j) ?_).imp fun u hu =>
      Set.forall_mem_range.2 hu
    rintro _ ⟨m, rfl⟩ x
    have h : F ⟨j, m, x⟩ z = 0 := by
      simpa [Φ] using congrFun h0 (e ⟨j, m, x⟩)
    have hx : (x : G ⧸ R j).out⁻¹ * x ∈ R j :=
      QuotientGroup.eq.1 (Quotient.out_eq' (x : G ⧸ R j))
    rw [← h]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (Equiv.sum_comp (Equiv.mulLeft (⟨_, hx⟩ : R j))
      fun a => z (φ j (t j m)) ((x : G ⧸ R j).out * a))
    rw [Equiv.coe_mulLeft, Subgroup.coe_mul, ← mul_assoc, mul_inv_cancel_left]

end Canon.ProfiniteBoundary
