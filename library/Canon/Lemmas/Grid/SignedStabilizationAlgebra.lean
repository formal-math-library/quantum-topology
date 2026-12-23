/-
The operator algebra behind the invariance of grid homology under stabilization, with signs.
-/
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# Stabilization: the operator algebra with signs

Abstract form of the comparison between the grid complex `C'` of a stabilized diagram and the
grid complex `C` of the original diagram, over any commutative ring and with the signs of a sign
assignment.

The complex `C'` is the sum of two submodules `I` and `N`.  Its differential is
`d' = D0 + V1 D1`, and `H0 + V1 H1` is a homotopy between the variables `V2` and `V1`:
`d' (H0 + V1 H1) + (H0 + V1 H1) d' = V2 - V1`; the coefficients of the powers of `V1` in this
formula are the identities `A3` and `A4`.  The complex `C` is compared with `I` through
`s : C → C'` and `E : C' → C`.

* `Grid.SignedStabOne`: the operators have the block shapes of the first pattern
  (`D0` preserves `N`, `D1` maps `I` to `N` and kills `N`, `H0` kills `I`, `H1` kills `I` and
  preserves `N`).  Then `Ψ = E ∘ H0` and `Φ = D1 ∘ s` anticommute with the differentials,
  `Ψ ∘ Φ = -1`, and `Ψ` is injective on homology; so `Φ` is bijective on homology.
* `Grid.SignedStabTwo`: the block shapes of the second pattern (`D0` preserves `I`, `D1` kills
  `I` and maps `N` to `I`, `H0` maps into `N`, `H1` kills `I` and preserves `N`).  Then
  `Ψ = E ∘ (1 + d' H1)` and `Φ = s` are chain maps, `Ψ ∘ Φ = 1`, and `Ψ` is injective on
  homology; so `Φ` is bijective on homology.
-/

namespace Grid

variable {k C C' : Type*} [CommRing k] [AddCommGroup C] [Module k C]
  [AddCommGroup C'] [Module k C']

/-- The hypotheses common to the two patterns of a stabilization, with signs: `C' = I ⊕ N`, the
differential `d' = D0 + V1 D1` of `C'` squares to zero, `H1` kills `I` and preserves `N`, the
variables `V1`, `V2` preserve `I` and `N`, `V1` commutes with `D0`, `H0`, `H1` and `V2` with
`D0`, the homotopy identities `A3` and `A4` hold, `E` kills `N`, `s` maps into `I`,
`E ∘ s = 1`, `E ∘ V1 = E ∘ V2`, the kernel of `E` on `I` is `(V1 - V2) I`, `V1 - V2` is
injective, `E` intertwines `D0` on `I` with `d`, and the component in `I` of `D0 ∘ s` is
`s ∘ d`. -/
structure SignedStabAlgebra (d : C →ₗ[k] C) (d' D0 D1 H0 H1 V1 V2 : C' →ₗ[k] C')
    (I N : Submodule k C') (E : C' →ₗ[k] C) (s : C →ₗ[k] C') : Prop where
  decomp : ∀ z, ∃ i ∈ I, ∃ n ∈ N, z = i + n
  disj : ∀ z ∈ I, z ∈ N → z = 0
  d'_eq : ∀ z, d' z = D0 z + V1 (D1 z)
  d'_d' : ∀ z, d' (d' z) = 0
  H1_I : ∀ i ∈ I, H1 i = 0
  H1_N : ∀ n ∈ N, H1 n ∈ N
  V1_I : ∀ i ∈ I, V1 i ∈ I
  V1_N : ∀ n ∈ N, V1 n ∈ N
  V2_I : ∀ i ∈ I, V2 i ∈ I
  V2_N : ∀ n ∈ N, V2 n ∈ N
  V1_D0 : ∀ z, V1 (D0 z) = D0 (V1 z)
  V1_H0 : ∀ z, V1 (H0 z) = H0 (V1 z)
  V1_H1 : ∀ z, V1 (H1 z) = H1 (V1 z)
  V2_D0 : ∀ z, V2 (D0 z) = D0 (V2 z)
  A3 : ∀ z, D0 (H0 z) + H0 (D0 z) = V2 z
  A4 : ∀ z, D0 (H1 z) + H1 (D0 z) + D1 (H0 z) + H0 (D1 z) = -z
  E_N : ∀ n ∈ N, E n = 0
  s_I : ∀ c, s c ∈ I
  E_s : ∀ c, E (s c) = c
  E_V : ∀ z, E (V1 z) = E (V2 z)
  ker_E : ∀ i ∈ I, E i = 0 → ∃ j ∈ I, i = V1 j - V2 j
  V_inj : ∀ z, V1 z - V2 z = 0 → z = 0
  E_D0 : ∀ i ∈ I, E (D0 i) = d (E i)
  D0_s : ∀ c, D0 (s c) - s (d c) ∈ N

/-- The first pattern, with signs: besides `Grid.SignedStabAlgebra`, the operator `D0` preserves
`N`, `D1` maps `I` into `N` and kills `N`, `H0` kills `I`, and `D0`, `D1` anticommute (`A2`). -/
structure SignedStabOne (d : C →ₗ[k] C) (d' D0 D1 H0 H1 V1 V2 : C' →ₗ[k] C')
    (I N : Submodule k C') (E : C' →ₗ[k] C) (s : C →ₗ[k] C') : Prop
    extends SignedStabAlgebra d d' D0 D1 H0 H1 V1 V2 I N E s where
  D0_N : ∀ n ∈ N, D0 n ∈ N
  D1_I : ∀ i ∈ I, D1 i ∈ N
  D1_N : ∀ n ∈ N, D1 n = 0
  H0_I : ∀ i ∈ I, H0 i = 0
  A2 : ∀ z, D0 (D1 z) + D1 (D0 z) = 0

/-- The second pattern, with signs: besides `Grid.SignedStabAlgebra`, the operator `D0`
preserves `I`, `D1` kills `I` and maps `N` into `I`, and `H0` maps into `N`. -/
structure SignedStabTwo (d : C →ₗ[k] C) (d' D0 D1 H0 H1 V1 V2 : C' →ₗ[k] C')
    (I N : Submodule k C') (E : C' →ₗ[k] C) (s : C →ₗ[k] C') : Prop
    extends SignedStabAlgebra d d' D0 D1 H0 H1 V1 V2 I N E s where
  D0_I : ∀ i ∈ I, D0 i ∈ I
  D1_I : ∀ i ∈ I, D1 i = 0
  D1_N : ∀ n ∈ N, D1 n ∈ I
  H0_N : ∀ z, H0 z ∈ N

variable {d : C →ₗ[k] C} {d' D0 D1 H0 H1 V1 V2 : C' →ₗ[k] C'} {I N : Submodule k C'}
  {E : C' →ₗ[k] C} {s : C →ₗ[k] C'}

/-- Under `Grid.SignedStabAlgebra` the operator `H1` maps into `N`. -/
theorem SignedStabAlgebra.H1_mem (h : SignedStabAlgebra d d' D0 D1 H0 H1 V1 V2 I N E s)
    (z : C') : H1 z ∈ N := by
  obtain ⟨i, hi, n, hn, rfl⟩ := h.decomp z
  rw [map_add, h.H1_I i hi, zero_add]
  exact h.H1_N n hn

/-! ### The first pattern -/

/-- First pattern: the operator `D1` maps into `N`. -/
theorem SignedStabOne.D1_mem (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C') :
    D1 z ∈ N := by
  obtain ⟨i, hi, n, hn, rfl⟩ := h.decomp z
  rw [map_add, h.D1_N n hn, add_zero]
  exact h.D1_I i hi

/-- First pattern: `Φ = D1 ∘ s` anticommutes with the differentials.

Proof: `D1 D1 s = 0` because `D1 s` lies in `N`; `D0 D1 s = -D1 D0 s` by `A2`; `D0 s = s d` up
to `N`, which `D1` kills. -/
theorem SignedStabOne.phi_comm (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) (c : C) :
    d' (D1 (s c)) = -D1 (s (d c)) := by
  have e1 : D1 (D1 (s c)) = 0 := h.D1_N _ (h.D1_mem _)
  have e2 : D1 (D0 (s c)) = D1 (s (d c)) := by
    have := h.D1_N _ (h.D0_s c)
    rwa [map_sub, sub_eq_zero] at this
  rw [h.d'_eq, e1, map_zero, add_zero, ← e2]
  linear_combination (norm := abel) h.A2 (s c)

/-- First pattern: `Ψ = E ∘ H0` anticommutes with the differentials.

Proof: `E D0 = d E` on `I` and `E` kills `N ⊇ D0 N`, so `d Ψ = E D0 H0`; `Ψ d' = E H0 D0 +
E V1 H0 D1 = E H0 D0 + E V2 H0 D1`; by `A4`, `H0 D1 = -1 - D0 H1 - H1 D0 - D1 H0`, and the last
three operators map into `N`, so `Ψ d' = E H0 D0 - E V2`, which is `-E D0 H0` by `A3`. -/
theorem SignedStabOne.psi_comm (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C') :
    E (H0 (d' z)) = -d (E (H0 z)) := by
  obtain ⟨y, hy, u, hu, hyu⟩ := h.decomp (H0 z)
  have e1 : E (H0 z) = E y := by rw [hyu, map_add, h.E_N u hu, add_zero]
  have e2 : E (D0 (H0 z)) = E (D0 y) := by
    rw [hyu, map_add, map_add, h.E_N _ (h.D0_N u hu), add_zero]
  have e3 : d (E (H0 z)) = E (D0 (H0 z)) := by rw [e1, e2, h.E_D0 y hy]
  have e4 : E (V2 (H0 (D1 z))) = -E (V2 z) := by
    have hN : D0 (H1 z) + H1 (D0 z) + D1 (H0 z) ∈ N :=
      N.add_mem (N.add_mem (h.D0_N _ (h.H1_mem z)) (h.H1_mem _)) (h.D1_mem _)
    have : H0 (D1 z) = -z - (D0 (H1 z) + H1 (D0 z) + D1 (H0 z)) := by
      linear_combination (norm := abel) h.A4 z
    rw [this, map_sub, map_sub, h.E_N _ (h.V2_N _ hN), sub_zero, map_neg, map_neg]
  have e5 : E (H0 (d' z)) = E (H0 (D0 z)) - E (V2 z) := by
    rw [h.d'_eq, map_add, map_add, ← h.V1_H0, h.E_V, e4, sub_eq_add_neg]
  have e6 : E (D0 (H0 z)) + E (H0 (D0 z)) = E (V2 z) := by
    rw [← map_add, h.A3]
  rw [e3, e5]
  linear_combination (norm := abel) e6

/-- First pattern: `Ψ ∘ Φ = -1`.

Proof: by `A4`, `H0 D1 s = -s - D0 H1 s - H1 D0 s - D1 H0 s`; `H1 s = 0`, `H0 s = 0`, and
`H1 D0 s` lies in `N`. -/
theorem SignedStabOne.psi_phi (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) (c : C) :
    E (H0 (D1 (s c))) = -c := by
  have e := h.A4 (s c)
  rw [h.H1_I _ (h.s_I c), h.H0_I _ (h.s_I c), map_zero, map_zero, zero_add, add_zero] at e
  have : H0 (D1 (s c)) = -s c - H1 (D0 (s c)) := by
    linear_combination (norm := abel) e
  rw [this, map_sub, map_neg, h.E_s, h.E_N _ (h.H1_mem _), sub_zero]

/-- First pattern: on `I`, the operator `H0 ∘ d'` is `V2 - V1` up to `N`.

Proof: for `w` in `I`, `H0 D0 w = V2 w` by `A3`, and `H0 D1 w = -w - H1 D0 w` by `A4`. -/
theorem SignedStabOne.H0_d'_add_mem (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) {w : C'}
    (hw : w ∈ I) : H0 (d' w) + (V1 w - V2 w) ∈ N := by
  have e3 := h.A3 w
  rw [h.H0_I w hw, map_zero, zero_add] at e3
  have e4 := h.A4 w
  rw [h.H1_I w hw, h.H0_I w hw, map_zero, map_zero, zero_add, add_zero] at e4
  have e5 : H0 (D1 w) = -w - H1 (D0 w) := by
    linear_combination (norm := abel) e4
  have : H0 (d' w) + (V1 w - V2 w) = -V1 (H1 (D0 w)) := by
    rw [h.d'_eq, map_add, ← h.V1_H0, e3, e5, map_sub, map_neg]
    abel
  rw [this]
  exact N.neg_mem (h.V1_N _ (h.H1_mem _))

/-- First pattern: `Ψ` is injective on homology: a cycle of `C'` whose image under `Ψ` is a
boundary is a boundary.

Proof: replacing `z` by `z₁ = z - d' Φ b` we may assume `Ψ z = 0`.  The component of `H0 z₁` in
`I` is killed by `E`, so it is `(V1 - V2) w` with `w` in `I`; since `H0 d' w` is `(V2 - V1) w`
up to `N`, the cycle `z₂ = z₁ + d' w` has `H0 z₂` in `N`.  Write `z₂ = y + u`.  Then `H0 u` lies
in `N`, `d' y = -D0 u`, and `(V1 - V2) y`, which is `-H0 d' y = H0 D0 u = V2 u - D0 H0 u` up to
`N`, lies in `I` and in `N`; so `y = 0`, the cycle `z₂ = u` lies in `N`, and by `A4`,
`u = -D0 (H1 u) = -d' (H1 u)`. -/
theorem SignedStabOne.psi_injective (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C')
    (hz : d' z = 0) (b : C) (hb : E (H0 z) = d b) : ∃ w, z = d' w := by
  -- first reduction: `Ψ z₁ = 0`
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = z - d' (D1 (s b)) := ⟨_, rfl⟩
  have hz₁c : d' z₁ = 0 := by rw [hz₁, map_sub, hz, h.d'_d', sub_zero]
  have hΨz₁ : E (H0 z₁) = 0 := by
    rw [hz₁, map_sub, map_sub, h.psi_comm, h.psi_phi, hb, map_neg]
    abel
  obtain ⟨y₁, hy₁, u₁, hu₁, hyu₁⟩ := h.decomp (H0 z₁)
  have hEy₁ : E y₁ = 0 := by
    rw [hyu₁, map_add, h.E_N u₁ hu₁, add_zero] at hΨz₁
    exact hΨz₁
  obtain ⟨w, hw, hyw⟩ := h.ker_E y₁ hy₁ hEy₁
  -- second reduction: `H0 z₂ ∈ N`
  obtain ⟨z₂, hz₂⟩ : ∃ z₂, z₂ = z₁ + d' w := ⟨_, rfl⟩
  have hz₂c : d' z₂ = 0 := by rw [hz₂, map_add, hz₁c, h.d'_d', add_zero]
  have hH0z₂ : H0 z₂ ∈ N := by
    have : H0 z₂ = u₁ + (H0 (d' w) + (V1 w - V2 w)) := by
      rw [hz₂, map_add, hyu₁, hyw]
      abel
    rw [this]
    exact N.add_mem hu₁ (h.H0_d'_add_mem hw)
  obtain ⟨y, hy, u, hu, hyu⟩ := h.decomp z₂
  have hH0u : H0 u ∈ N := by
    have : H0 z₂ = H0 u := by rw [hyu, map_add, h.H0_I y hy, zero_add]
    rwa [← this]
  have hd'u : d' u = D0 u := by rw [h.d'_eq, h.D1_N u hu, map_zero, add_zero]
  have hd'y : d' y = -D0 u := by
    have : d' y + d' u = 0 := by rw [← map_add, ← hyu, hz₂c]
    rw [← hd'u]
    linear_combination (norm := abel) this
  have hyN : V1 y - V2 y ∈ N := by
    have hH0D0u : H0 (D0 u) ∈ N := by
      have : H0 (D0 u) = V2 u - D0 (H0 u) := by
        linear_combination (norm := abel) h.A3 u
      rw [this]
      exact N.sub_mem (h.V2_N u hu) (h.D0_N _ hH0u)
    have : V1 y - V2 y = (H0 (d' y) + (V1 y - V2 y)) + H0 (D0 u) := by
      rw [hd'y, map_neg]
      abel
    rw [this]
    exact N.add_mem (h.H0_d'_add_mem hy) hH0D0u
  have hy0 : y = 0 := h.V_inj y (h.disj _ (I.sub_mem (h.V1_I y hy) (h.V2_I y hy)) hyN)
  have hz₂u : z₂ = u := by rw [hyu, hy0, zero_add]
  have hD0u : D0 u = 0 := by rw [← hd'u, ← hz₂u, hz₂c]
  have hu_eq : d' (H1 u) = -u := by
    have e4 := h.A4 u
    rw [hD0u, h.D1_N u hu, h.D1_N _ hH0u, map_zero, map_zero, add_zero, add_zero, add_zero]
      at e4
    rw [h.d'_eq, h.D1_N _ (h.H1_mem u), map_zero, add_zero, e4]
  refine ⟨-H1 u - w + D1 (s b), ?_⟩
  rw [map_add, map_sub, map_neg, hu_eq, ← hz₂u, hz₂, hz₁]
  abel

/-- First pattern: `Φ = D1 ∘ s` is injective on homology: an element whose image is a boundary
is a boundary. -/
theorem SignedStabOne.phi_injective (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) (c : C)
    (hc : D1 (s c) ∈ LinearMap.range d') : c ∈ LinearMap.range d := by
  obtain ⟨w, hw⟩ := hc
  refine ⟨E (H0 w), ?_⟩
  have e := h.psi_comm w
  rw [hw, h.psi_phi] at e
  exact (neg_injective e).symm

/-- First pattern: `Φ = D1 ∘ s` is surjective on homology: every cycle of `C'` is homologous to
the image of a cycle of `C`. -/
theorem SignedStabOne.phi_surjective (h : SignedStabOne d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C')
    (hz : d' z = 0) : ∃ c, d c = 0 ∧ z - D1 (s c) ∈ LinearMap.range d' := by
  have hc : d (-E (H0 z)) = 0 := by
    rw [map_neg, ← h.psi_comm, hz, map_zero, map_zero]
  refine ⟨-E (H0 z), hc, ?_⟩
  have hcyc : d' (z - D1 (s (-E (H0 z)))) = 0 := by
    rw [map_sub, hz, h.phi_comm, hc, map_zero, map_zero, neg_zero, sub_zero]
  have hΨ : E (H0 (z - D1 (s (-E (H0 z))))) = d 0 := by
    rw [map_sub, map_sub, h.psi_phi, map_zero]
    abel
  obtain ⟨w, hw⟩ := h.psi_injective _ hcyc 0 hΨ
  exact ⟨w, hw.symm⟩

/-! ### The second pattern -/

/-- Second pattern: the operator `D1` maps into `I`. -/
theorem SignedStabTwo.D1_mem (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C') :
    D1 z ∈ I := by
  obtain ⟨i, hi, n, hn, rfl⟩ := h.decomp z
  rw [map_add, h.D1_I i hi, zero_add]
  exact h.D1_N n hn

/-- Second pattern: `D1 ∘ H0` is minus the identity on `I`, by `A4`. -/
theorem SignedStabTwo.D1_H0 (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) {i : C'}
    (hi : i ∈ I) : D1 (H0 i) = -i := by
  have e := h.A4 i
  rw [h.H1_I i hi, h.H1_I _ (h.D0_I i hi), h.D1_I i hi, map_zero, map_zero, zero_add, zero_add,
    add_zero] at e
  exact e

/-- Second pattern: on `I`, the operator `d' ∘ H0` is `V2 - V1 - H0 ∘ D0`, by `A3` and `A4`. -/
theorem SignedStabTwo.d'_H0 (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) {i : C'}
    (hi : i ∈ I) : d' (H0 i) = V2 i - V1 i - H0 (D0 i) := by
  rw [h.d'_eq, h.D1_H0 hi, map_neg]
  linear_combination (norm := abel) h.A3 i

/-- Second pattern: the chain map `T = 1 + d' H1 + H1 d'` splits into a part in `I` and the
element `-H0 (D1 z)` of `N`, by `A4`. -/
theorem SignedStabTwo.add_d'_H1_add_H1_d' (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s)
    (z : C') :
    z + d' (H1 z) + H1 (d' z) = -D1 (H0 z) + V1 (D1 (H1 z)) - H0 (D1 z) := by
  have e1 : H1 (d' z) = H1 (D0 z) := by
    rw [h.d'_eq, map_add, ← h.V1_H1, h.H1_I _ (h.D1_mem z), map_zero, add_zero]
  rw [e1, h.d'_eq (H1 z)]
  linear_combination (norm := abel) h.A4 z

/-- Second pattern: `Ψ = E ∘ (1 + d' H1)` is a chain map.

Proof: `Ψ = E T` with `T = 1 + d' H1 + H1 d'`, a chain map, because `E` kills the range of
`H1`.  By `A4`, `T z = i - H0 a` with `i = -D1 H0 z + V1 D1 H1 z` and `a = D1 z` in `I`.  Now
`E d' i = E D0 i = d E i = d E T z`, and `d' H0 a = V2 a - V1 a - H0 D0 a` by `A3` and `A4`,
which `E` kills. -/
theorem SignedStabTwo.psi_comm (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C') :
    E (d' z + d' (H1 (d' z))) = d (E (z + d' (H1 z))) := by
  have hi : -D1 (H0 z) + V1 (D1 (H1 z)) ∈ I :=
    I.add_mem (I.neg_mem (h.D1_mem _)) (h.V1_I _ (h.D1_mem _))
  have ha : D1 z ∈ I := h.D1_mem z
  have hT := h.add_d'_H1_add_H1_d' z
  have eR : E (z + d' (H1 z)) = E (-D1 (H0 z) + V1 (D1 (H1 z))) := by
    have e1 : z + d' (H1 z) = -D1 (H0 z) + V1 (D1 (H1 z)) - H0 (D1 z) - H1 (d' z) := by
      linear_combination (norm := abel) hT
    rw [e1, map_sub E, h.E_N _ (h.H1_mem _), sub_zero, map_sub E, h.E_N _ (h.H0_N _), sub_zero]
  have eL : E (d' z + d' (H1 (d' z))) = E (D0 (-D1 (H0 z) + V1 (D1 (H1 z)))) := by
    have e2 : d' z + d' (H1 (d' z)) =
        D0 (-D1 (H0 z) + V1 (D1 (H1 z))) - (V2 (D1 z) - V1 (D1 z) - H0 (D0 (D1 z))) := by
      have e := congrArg d' hT
      rw [map_add, map_add, h.d'_d', add_zero, map_sub, h.d'_H0 ha, h.d'_eq (-D1 (H0 z) + _),
        h.D1_I _ hi, map_zero, add_zero] at e
      exact e
    rw [e2, map_sub E, map_sub E, map_sub E, h.E_N _ (h.H0_N _), h.E_V, sub_self, sub_zero,
      sub_zero]
  rw [eL, eR, h.E_D0 _ hi]

/-- Second pattern: `Φ = s` is a chain map. -/
theorem SignedStabTwo.phi_comm (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) (c : C) :
    d' (s c) = s (d c) := by
  rw [h.d'_eq, h.D1_I _ (h.s_I c), map_zero, add_zero]
  exact sub_eq_zero.mp
    (h.disj _ (I.sub_mem (h.D0_I _ (h.s_I c)) (h.s_I _)) (h.D0_s c))

/-- Second pattern: `Ψ ∘ Φ = 1`. -/
theorem SignedStabTwo.psi_phi (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) (c : C) :
    E (s c + d' (H1 (s c))) = c := by
  rw [h.H1_I _ (h.s_I c), map_zero, add_zero, h.E_s]

/-- Second pattern: `Ψ` is injective on homology: a cycle of `C'` whose image under `Ψ` is a
boundary is a boundary.

Proof: replacing `z` by `z₁ = z - d' Φ b` we may assume `Ψ z = 0`.  The cycle
`u = z₁ + d' (H1 z₁)` is homologous to `z₁`, and by `A4`, `u = i₁ - H0 a` with `a = D1 z₁` and
`i₁` in `I`.  Since `E` kills `u` and `N`, `i₁ = (V1 - V2) j` with `j` in `I`.  The component in
`I` of `d' u = 0` is `D0 i₁ + (V1 - V2) a = 0`, so `(V1 - V2) (D0 j + a) = 0` and `a = -D0 j`.
Then `d' (H0 j) = (V2 - V1) j - H0 (D0 j) = -u`. -/
theorem SignedStabTwo.psi_injective (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C')
    (hz : d' z = 0) (b : C) (hb : E (z + d' (H1 z)) = d b) : ∃ w, z = d' w := by
  obtain ⟨z₁, hz₁⟩ : ∃ z₁, z₁ = z - d' (s b) := ⟨_, rfl⟩
  have hz₁c : d' z₁ = 0 := by rw [hz₁, map_sub, hz, h.d'_d', sub_zero]
  obtain ⟨a, ha⟩ : ∃ a, a = D1 z₁ := ⟨_, rfl⟩
  obtain ⟨i₁, hi₁⟩ : ∃ i₁, i₁ = -D1 (H0 z₁) + V1 (D1 (H1 z₁)) := ⟨_, rfl⟩
  have haI : a ∈ I := ha ▸ h.D1_mem z₁
  have hi₁I : i₁ ∈ I := hi₁ ▸ I.add_mem (I.neg_mem (h.D1_mem _)) (h.V1_I _ (h.D1_mem _))
  have hu : z₁ + d' (H1 z₁) = i₁ - H0 a := by
    have e := h.add_d'_H1_add_H1_d' z₁
    rw [hz₁c, map_zero, add_zero, ← hi₁, ← ha] at e
    exact e
  have hEi₁ : E i₁ = 0 := by
    have e : E (z₁ + d' (H1 z₁)) = 0 := by
      have e' : z₁ + d' (H1 z₁) = (z + d' (H1 z)) - (d' (s b) + d' (H1 (d' (s b)))) := by
        rw [hz₁, map_sub, map_sub]
        abel
      rw [e', map_sub, hb, h.psi_comm, h.psi_phi, sub_self]
    rw [hu, map_sub, h.E_N _ (h.H0_N _), sub_zero] at e
    exact e
  obtain ⟨j, hj, hij⟩ := h.ker_E i₁ hi₁I hEi₁
  have hI : D0 i₁ + (V1 a - V2 a) = 0 := by
    have hdu : d' (i₁ - H0 a) = 0 := by rw [← hu, map_add, hz₁c, h.d'_d', add_zero]
    rw [map_sub, h.d'_H0 haI, h.d'_eq i₁, h.D1_I i₁ hi₁I, map_zero, add_zero] at hdu
    have hmem : D0 i₁ + (V1 a - V2 a) ∈ N := by
      have e : D0 i₁ + (V1 a - V2 a) = -H0 (D0 a) := by
        linear_combination (norm := abel) hdu
      rw [e]
      exact N.neg_mem (h.H0_N _)
    exact h.disj _ (I.add_mem (h.D0_I _ hi₁I) (I.sub_mem (h.V1_I _ haI) (h.V2_I _ haI))) hmem
  have haj : a = -D0 j := by
    have e : V1 (D0 j + a) - V2 (D0 j + a) = 0 := by
      rw [hij, map_sub] at hI
      rw [map_add, map_add, h.V1_D0, h.V2_D0, ← hI]
      abel
    linear_combination (norm := abel) h.V_inj _ e
  have e1 : d' (H0 j) = -(z₁ + d' (H1 z₁)) := by
    rw [h.d'_H0 hj, hu, hij, haj, map_neg]
    abel
  refine ⟨-H0 j - H1 z₁ + s b, ?_⟩
  rw [map_add, map_sub, map_neg, e1, hz₁]
  abel

/-- Second pattern: `Φ = s` is injective on homology: an element whose image is a boundary is
a boundary. -/
theorem SignedStabTwo.phi_injective (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) (c : C)
    (hc : s c ∈ LinearMap.range d') : c ∈ LinearMap.range d := by
  obtain ⟨w, hw⟩ := hc
  refine ⟨E (w + d' (H1 w)), ?_⟩
  rw [← h.psi_comm, hw, h.psi_phi]

/-- Second pattern: `Φ = s` is surjective on homology: every cycle of `C'` is homologous to the
image of a cycle of `C`. -/
theorem SignedStabTwo.phi_surjective (h : SignedStabTwo d d' D0 D1 H0 H1 V1 V2 I N E s) (z : C')
    (hz : d' z = 0) : ∃ c, d c = 0 ∧ z - s c ∈ LinearMap.range d' := by
  have hc : d (E (z + d' (H1 z))) = 0 := by
    rw [← h.psi_comm, hz, map_zero, map_zero, add_zero, map_zero]
  refine ⟨E (z + d' (H1 z)), hc, ?_⟩
  have hcyc : d' (z - s (E (z + d' (H1 z)))) = 0 := by
    rw [map_sub, hz, h.phi_comm, hc, map_zero, sub_zero]
  have hΨ : E (z - s (E (z + d' (H1 z))) + d' (H1 (z - s (E (z + d' (H1 z)))))) = d 0 := by
    have e : z - s (E (z + d' (H1 z))) + d' (H1 (z - s (E (z + d' (H1 z))))) =
        (z + d' (H1 z)) - (s (E (z + d' (H1 z))) + d' (H1 (s (E (z + d' (H1 z)))))) := by
      rw [map_sub, map_sub]
      abel
    rw [e, map_sub, h.psi_phi, sub_self, map_zero]
  obtain ⟨w, hw⟩ := h.psi_injective _ hcyc 0 hΨ
  exact ⟨w, hw.symm⟩

end Grid
