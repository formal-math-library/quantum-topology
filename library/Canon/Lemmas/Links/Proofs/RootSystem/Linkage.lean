import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.RootSum
import Canon.Lemmas.RootSystem.Walls.Defs
import Canon.Published.RootSystem.Linkage

/-!
# Walls, regular weights and strong linkage

`QuantumGroup.CartanDatum.IsWallAt` describes a wall at `ℓ` by its positive root `β` and its level
`n`, and `Published.RootSystem.IsWall` is about the hyperplane. The walls of the two notions are the
same hyperplanes, and each hyperplane has only one positive root and one level, because a positive
root is not a multiple of another one. The regular weights and the strong linkage relation, which
are defined from the walls, are then the same.

## Main definitions

* `Published.Links.Linkage.hyperplane`: the hyperplane of a root and a level.

## Main results

* `Published.Links.Linkage.isWallAt_iff`, `Published.Links.Linkage.isWall_iff`: the walls agree.
* `Published.Links.Linkage.isRegularAt_iff`: the regular weights agree.
* `Published.Links.Linkage.stronglyLinkedAt_iff`: the strong linkage relations agree.
-/

namespace Published.Links.Linkage

open QuantumGroup QuantumGroup.CartanDatum RootSystem Set

variable {I : Type*} [Fintype I] {C : CartanDatum I} {ℓ : ℕ} {β γ : I → ℤ}

/-- The hyperplane `⟨x + ρ, β^∨⟩ = n` in the real span of the weights. -/
def hyperplane (C : CartanDatum I) (β : I → ℤ) (n : ℤ) : Set (I → ℝ) :=
  {x | realCorootPairing C β (fun i => x i + C.rho i) = n}

/-- The levels of the walls of a root `β` are the multiples of the order `ℓ_β`. -/
theorem two_mul_dvd_iff (hβ : β ∈ C.roots) (n : ℤ) :
    2 * (ℓ : ℤ) ∣ n * C.rootNorm β ↔ ∃ k : ℤ, n = k * rootLevel C ℓ β := by
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form hβ
  have h : rootLevel C ℓ β = ℓ / ℓ.gcd (C.d i) := by
    rw [rootLevel, hi, Int.mul_ediv_cancel_left _ two_ne_zero, Int.gcd_natCast_natCast]
  have h' : 2 * (ℓ : ℤ) ∣ n * (2 * C.d i) ↔ ℓ ∣ C.d i * n.natAbs := by
    rw [mul_left_comm, mul_dvd_mul_iff_left two_ne_zero, ← Int.natCast_dvd_natCast, mul_comm n,
      Nat.cast_mul, Int.natCast_natAbs, ← abs_dvd_abs, ← abs_dvd_abs (_ : ℤ) (_ * |n|)]
    simp [abs_mul]
  rw [hi, h', h, ← Nat.dvd_gcd_mul_iff_dvd_mul,
    ← Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) (Nat.gcd_pos_of_pos_right _ (C.d_pos i)),
    ← Int.natCast_dvd_natCast, Int.natCast_natAbs, dvd_abs]
  exact exists_congr fun k => by rw [mul_comm]

/-- On the weights the real pairing with the coroot of a root is the integral one. -/
theorem realCorootPairing_intCast (hβ : β ∈ C.roots) (x : I → ℤ) :
    realCorootPairing C β (fun i => (x i : ℝ)) = C.corootPairing β x := by
  have h : (C.rootNorm β : ℝ) ≠ 0 := by exact_mod_cast (C.rootNorm_pos_of_mem_roots hβ).ne'
  rw [realCorootPairing, div_eq_iff h]
  exact_mod_cast (C.corootPairing_mul_rootNorm hβ x).symm

/-- A weight lies on the hyperplane of a root `β` and a level `n` exactly when `⟨x + ρ, β^∨⟩ = n`
holds for the integral pairing. -/
theorem intCast_mem_hyperplane_iff (hβ : β ∈ C.roots) (n : ℤ) (x : I → ℤ) :
    (fun i => (x i : ℝ)) ∈ hyperplane C β n ↔ C.corootPairing β (x + C.rho) = n := by
  have h := realCorootPairing_intCast hβ (x + C.rho)
  simp only [Pi.add_apply, Int.cast_add] at h
  rw [hyperplane, mem_ofPred_eq, h, Int.cast_inj]

/-- A root is not a proper multiple of an element of the root lattice. -/
theorem isUnit_of_smul_mem_roots {m : ℤ} (h : m • γ ∈ C.roots) : IsUnit m := by
  classical
  refine C.roots_induction (P := fun β => ∀ γ, β = m • γ → IsUnit m) (fun i γ hγ => ?_)
    (fun i β _ ih γ hγ => ih (C.rootReflection i γ) ?_) h γ rfl
  · have := congrFun hγ i
    rw [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at this
    exact IsUnit.of_mul_eq_one _ this.symm
  · rw [← rootReflection_smul, ← hγ, rootReflection_rootReflection]

/-- A positive root is not a multiple of another one. -/
theorem eq_of_proportional (hβ : β ∈ C.positiveRoots) (hγ : γ ∈ C.positiveRoots)
    (h : ∀ i j, β i * γ j = β j * γ i) : β = γ := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (C.ne_zero_of_mem_roots hγ.1)
  have hγj : 0 < γ j := lt_of_le_of_ne (hγ.2 j) hj.symm
  have hβj : 0 < β j := lt_of_le_of_ne (hβ.2 j) fun h0 =>
    C.ne_zero_of_mem_roots hβ.1 (funext fun i => by
      have := h i j
      rw [← h0, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right hj)
  obtain ⟨u, v, huv, hu, hv⟩ := Int.exists_gcd_one (Int.gcd_pos_of_ne_zero_left (γ j) hβj.ne')
  have hg : 0 < (Int.gcd (β j) (γ j) : ℤ) := by exact_mod_cast Int.gcd_pos_of_ne_zero_left _ hβj.ne'
  have hu0 : 0 < u := pos_of_mul_pos_left (hu ▸ hβj) hg.le
  have hv0 : 0 < v := pos_of_mul_pos_left (hv ▸ hγj) hg.le
  have hi : ∀ i, β i * v = u * γ i := fun i => mul_right_cancel₀ hg.ne' (by
    linear_combination h i j - β i * hv + γ i * hu)
  have hdvd : ∀ i, u ∣ β i := fun i =>
    (Int.isCoprime_iff_gcd_eq_one.2 huv).dvd_of_dvd_mul_right ⟨γ i, hi i⟩
  choose δ hδ using hdvd
  have hβδ : β = u • δ := funext hδ
  have hγδ : γ = v • δ := funext fun i => mul_left_cancel₀ hu0.ne' (by
    rw [← hi, hδ, Pi.smul_apply, smul_eq_mul]
    ring)
  have hu1 := Int.isUnit_iff.1 (isUnit_of_smul_mem_roots (hβδ ▸ hβ.1))
  have hv1 := Int.isUnit_iff.1 (isUnit_of_smul_mem_roots (hγδ ▸ hγ.1))
  rw [hβδ, hγδ, show u = v by omega]

/-- The points of a hyperplane, with the invariant form. -/
theorem mem_hyperplane_iff (hβ : β ∈ C.roots) {n : ℤ} {x : I → ℝ} : x ∈ hyperplane C β n ↔
    2 * ∑ i, β i * (C.d i * (x i + C.rho i)) = n * C.rootNorm β := by
  have h : (C.rootNorm β : ℝ) ≠ 0 := by exact_mod_cast (C.rootNorm_pos_of_mem_roots hβ).ne'
  rw [hyperplane, mem_ofPred_eq, realCorootPairing, div_eq_iff h]

/-- A hyperplane belongs to one positive root and one level. -/
theorem hyperplane_injective (hβ : β ∈ C.positiveRoots) (hγ : γ ∈ C.positiveRoots) {m n : ℤ}
    (h : hyperplane C β m = hyperplane C γ n) : β = γ ∧ m = n := by
  classical
  have hd : ∀ i, (C.d i : ℝ) ≠ 0 := fun i => by exact_mod_cast (C.d_pos i).ne'
  obtain ⟨x, hx⟩ : (hyperplane C β m).Nonempty := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (C.ne_zero_of_mem_roots hβ.1)
    have hj' : (β j : ℝ) ≠ 0 := by exact_mod_cast hj
    refine ⟨(Pi.single j (m * C.rootNorm β / (2 * (β j * C.d j)) : ℝ) : I → ℝ) -
      fun i => (C.rho i : ℝ), ?_⟩
    rw [mem_hyperplane_iff hβ.1, Finset.sum_eq_single j]
    · have := hd j
      simp only [Pi.sub_apply, sub_add_cancel, Pi.single_eq_same]
      field_simp
    · intro i _ hij
      simp [hij]
    · simp
  have key : β = γ := eq_of_proportional hβ hγ fun i k => by
    have hmem : ∀ {δ : I → ℤ} {l : ℤ}, δ ∈ C.roots → x ∈ hyperplane C δ l →
        ((x + Pi.single i (β k * C.d k : ℝ) - Pi.single k (β i * C.d i : ℝ) ∈
          hyperplane C δ l) ↔ (δ i * C.d i * (β k * C.d k) : ℝ) = δ k * C.d k * (β i * C.d i)) := by
      intro δ l hδ hxl
      rw [mem_hyperplane_iff hδ] at hxl ⊢
      have hsum : ∑ j, (δ j * (C.d j * ((x + Pi.single i (β k * C.d k : ℝ) -
          Pi.single k (β i * C.d i : ℝ) : I → ℝ) j + C.rho j)) : ℝ) =
          ∑ j, (δ j * (C.d j * (x j + C.rho j)) : ℝ) + δ i * C.d i * (β k * C.d k) -
            δ k * C.d k * (β i * C.d i) := by
        have hj : ∀ j, (δ j * (C.d j * ((x + Pi.single i (β k * C.d k : ℝ) -
            Pi.single k (β i * C.d i : ℝ) : I → ℝ) j + C.rho j)) : ℝ) =
            δ j * (C.d j * (x j + C.rho j)) +
              (if j = i then (δ j * C.d j * (β k * C.d k) : ℝ) else 0) -
              (if j = k then (δ j * C.d j * (β i * C.d i) : ℝ) else 0) := fun j => by
          rw [Pi.sub_apply, Pi.add_apply, Pi.single_apply, Pi.single_apply]
          split_ifs <;> ring
        simp only [hj, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, if_true]
      rw [hsum]
      constructor
      · intro h'
        linarith
      · intro h'
        linarith
    have h1 := (hmem hγ.1 (h ▸ hx)).1 (h ▸ (hmem hβ.1 hx).2 (by ring))
    have h2 : (C.d i * C.d k : ℝ) * (β i * γ k) = C.d i * C.d k * (β k * γ i) := by
      linear_combination -h1
    exact_mod_cast mul_left_cancel₀ (mul_ne_zero (hd i) (hd k)) h2
  subst key
  have hx' : x ∈ hyperplane C β n := h ▸ hx
  exact ⟨rfl, Int.cast_injective (α := ℝ) (hx.symm.trans hx')⟩

/-- **The walls agree.** The hyperplanes that are walls in the sense of
`Published.RootSystem.IsWall` are those whose root and level form a wall in the sense of
`QuantumGroup.CartanDatum.IsWallAt`. -/
theorem isWall_iff (H : Set (I → ℝ)) :
    IsWall C ℓ H ↔ ∃ β n, C.IsWallAt ℓ β n ∧ H = hyperplane C β n := by
  constructor
  · rintro ⟨β, hβ, k, rfl⟩
    refine ⟨β, k * rootLevel C ℓ β, ⟨hβ, (two_mul_dvd_iff hβ.1 _).2 ⟨k, rfl⟩⟩, ?_⟩
    simp [hyperplane]
  · rintro ⟨β, n, ⟨hβ, hn⟩, rfl⟩
    obtain ⟨k, rfl⟩ := (two_mul_dvd_iff hβ.1 _).1 hn
    exact ⟨β, hβ, k, by simp [hyperplane]⟩

/-- **The walls agree.** A positive root `β` and a level `n` form a wall in the sense of
`QuantumGroup.CartanDatum.IsWallAt` exactly when their hyperplane `⟨x + ρ, β^∨⟩ = n` is a wall in
the sense of `Published.RootSystem.IsWall`. -/
theorem isWallAt_iff (n : ℤ) :
    C.IsWallAt ℓ β n ↔ β ∈ C.positiveRoots ∧ IsWall C ℓ (hyperplane C β n) := by
  refine ⟨fun h => ⟨h.1, (isWall_iff _).2 ⟨β, n, h, rfl⟩⟩, fun ⟨hβ, h⟩ => ?_⟩
  obtain ⟨γ, m, hw, hγ⟩ := (isWall_iff _).1 h
  obtain ⟨rfl, rfl⟩ := hyperplane_injective hβ hw.1 hγ
  exact hw

/-- **The regular weights agree**: `QuantumGroup.CartanDatum.IsRegularAt` and
`Published.RootSystem.IsRegular` hold for the same weights. -/
theorem isRegularAt_iff (x : I → ℤ) : C.IsRegularAt ℓ x ↔ IsRegular C ℓ x := by
  constructor
  · intro h H hH hx
    obtain ⟨β, n, hw, rfl⟩ := (isWall_iff H).1 hH
    exact h β n hw ((intCast_mem_hyperplane_iff hw.1.1 n x).1 hx)
  · exact fun h β n hw hx => h _ ((isWall_iff _).2 ⟨β, n, hw, rfl⟩)
      ((intCast_mem_hyperplane_iff hw.1.1 n x).2 hx)

/-- **The strong linkage relations agree**: `QuantumGroup.CartanDatum.StronglyLinkedAt` and
`Published.RootSystem.StronglyLinked` hold for the same pairs of weights. -/
theorem stronglyLinkedAt_iff (x y : I → ℤ) :
    C.StronglyLinkedAt ℓ x y ↔ StronglyLinked C ℓ x y := by
  rw [StronglyLinkedAt, StronglyLinked]
  refine iff_of_eq (congrArg (fun r => Relation.ReflTransGen r x y) (funext₂ fun x y => propext ?_))
  constructor
  · rintro ⟨β, n, ⟨hβ, hn⟩, hle, hxy⟩
    obtain ⟨k, rfl⟩ := (two_mul_dvd_iff hβ.1 _).1 hn
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hle)
    refine ⟨β, hβ, k, m, by omega, ?_⟩
    rw [wallReflection, hm, natCast_zsmul, add_sub_right_comm] at hxy
    exact add_right_cancel hxy
  · rintro ⟨β, hβ, k, m, hm, rfl⟩
    refine ⟨β, k * rootLevel C ℓ β, ⟨hβ, (two_mul_dvd_iff hβ.1 _).2 ⟨k, rfl⟩⟩, by omega, ?_⟩
    rw [wallReflection, hm, add_sub_cancel_left, natCast_zsmul, sub_add_eq_add_sub]

end Published.Links.Linkage
