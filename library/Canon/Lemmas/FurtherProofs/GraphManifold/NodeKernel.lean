/-
The kernel of the map from a pair of pants times the circle to the group of a node.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CodeOrder
import Canon.Lemmas.FurtherProofs.GraphManifold.FreeProductWords

/-!
# Equations in the group of a node

The group of the pair of pants times the circle at a reduced node is divided by the meridians of the
solid tori only.  So equations between its images are seen in a free product of cyclic groups, which
the boundary circles generate.  There two conjugates of a torus without a solid torus are found that
meet the torus, and one more conjugate of it, in the fibre only.

## Main results

* `GraphManifold.IsNodeGroup.ker_eq`: the kernel.
* `GraphManifold.IsNodeGroup.exists_map_coprodI`: the map to a free product.
* `GraphManifold.IsNodeGroup.exists_conj`: the conjugates.
-/

open Function Monoid

universe u

namespace FurtherProofs.GraphManifold

variable {A : Fin 3 → Gluing} {c : Fin 3 → Option Code} {G : Type u} [Group G] {p : PantsGroup →* G}

/-- **The filled piece embeds into the group of a node**: the group of the pair of pants times the
circle is divided by the meridians of the solid tori only. -/
theorem IsNodeGroup.ker_eq (h : IsNodeGroup A c G p) (hc : IsReducedAt A c) :
    p.ker = Subgroup.normalClosure {x | ∃ j ∈ solidSlots c, x = peripheral j (A j).meridian} :=
  (h.induction (motive := fun _ _ p => (∀ i ∉ solidSlots c, Injective (p.comp (peripheral i))) ∧
      p.ker = Subgroup.normalClosure {x | ∃ j ∈ solidSlots c, x = peripheral j (A j).meridian})
    (fun _ _ _ hp => ⟨fun _ hi => hp.injective hc.isExceptional hi, hp.ker_eq⟩)
    fun i s hi hs _ S _ _ _ _ _ f _ _ hp hf hk => by
      have hk' := (hk.injective ((hp.1 i (by simp [solidSlots, hi, hs])).comp (A i).hom_injective)
        (hf.injective (hc i s hi).1 hs)).1
      exact ⟨fun j hj => hk'.comp (hp.1 j hj),
        (MonoidHom.ker_comp_of_injective _ _ hk').trans hp.2⟩).2

/-- The boundary circles in their cyclic order have product `1`. -/
theorem boundaryWord_mul (i : Fin 3) :
    boundaryWord i * (boundaryWord (i + 1) * boundaryWord (i + 2)) = 1 := by
  fin_cases i <;> simp [boundaryWord]

/-- **A free product of cyclic groups sees equations in the group of a node.**  The fibre is killed,
and the boundary circles other than `i` are the generators. -/
theorem IsNodeGroup.exists_map_coprodI (h : IsNodeGroup A c G p) (hc : IsReducedAt A c) {i : Fin 3}
    (hi : i ∉ solidSlots c) : ∃ (C : Fin 3 → Type) (_ : ∀ j, Group (C j)) (e : ∀ j, C j)
      (ψ : PantsGroup →* CoprodI C), (∀ j, e j ≠ 1) ∧
        (∀ j, e j ^ 2 = 1 → j ∈ solidSlots c ∧ |(A j).1 0 0| = 2) ∧
        (∀ j ≠ i, ψ (boundaryWord j, 1) = CoprodI.of (e j)) ∧ (∀ m, ψ (1, m) = 1) ∧
          ∀ x y, p x = p y → ψ x = ψ y := by
  classical
  let n (j : Fin 3) : ℕ := if j ∈ solidSlots c then ((A j).1 0 0).natAbs else 0
  have hn (j) (hj : j ∈ solidSlots c) : 2 ≤ n j ∧ (n j = 2 → |(A j).1 0 0| = 2) := by
    have := (hc.isExceptional j hj).2
    rw [Gluing.toAdd_meridian, Matrix.cons_val_zero, Int.abs_eq_natAbs] at this
    simp only [n, if_pos hj, Int.abs_eq_natAbs]
    omega
  have hn0 (j) (hj : j ∉ solidSlots c) : n j = 0 := if_neg hj
  let e (j : Fin 3) : Multiplicative (ZMod (n j)) := .ofAdd 1
  have he (j) (m : ℤ) : e j ^ m = 1 ↔ (n j : ℤ) ∣ m := by
    rw [← ofAdd_zsmul, zsmul_one, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
  let b (j : Fin 3) : CoprodI fun j => Multiplicative (ZMod (n j)) := CoprodI.of (e j)
  obtain ⟨f, hf⟩ := exists_map_boundaryWord
    (x := Function.update b i (b (i + 1) * b (i + 2))⁻¹) i (by simp)
  refine ⟨fun j => Multiplicative (ZMod (n j)), inferInstance, e, f.comp (MonoidHom.fst _ _),
    fun j hj => ?_, fun j hj => ?_, fun j hj => (hf j).trans (Function.update_of_ne hj ..),
    fun m => map_one f, fun x y hxy => ?_⟩
  · have h1 := (he j 1).1 (by rwa [zpow_one])
    by_cases hj' : j ∈ solidSlots c
    · have := (hn j hj').1
      have := Int.le_of_dvd one_pos h1
      omega
    · simp [hn0 j hj'] at h1
  · have h1 := (he j 2).1 (by exact_mod_cast hj)
    by_cases hj' : j ∈ solidSlots c
    · have := Int.le_of_dvd two_pos h1
      exact ⟨hj', (hn j hj').2 (le_antisymm (by omega) (hn j hj').1)⟩
    · simp [hn0 j hj'] at h1
  · have h1 : p.ker ≤ (f.comp (MonoidHom.fst _ _)).ker := by
      rw [h.ker_eq hc]
      refine Subgroup.normalClosure_le_normal ?_
      rintro _ ⟨j, hj, rfl⟩
      change f (boundaryWord j ^ (A j).meridian.toAdd 0) = 1
      rw [map_zpow, hf, Function.update_of_ne (ne_of_mem_of_not_mem hj hi), ← map_zpow,
        (he j _).2 (by simp [n, hj, Gluing.toAdd_meridian]), map_one]
    rw [← inv_mul_eq_one, ← map_inv, ← map_mul] at hxy ⊢
    exact h1 hxy

/-- **Two elements that move a torus off itself.**  The conjugates of the torus `i` by the `γ k` meet
neither the torus nor its conjugate by the boundary circle `i + 1` outside the fibre. -/
theorem IsNodeGroup.exists_conj (h : IsNodeGroup A c G p) (hc : IsReducedAt A c) {i : Fin 3}
    (hi : i ∉ solidSlots c) (h2 : ¬ ∀ j ≠ i, j ∈ solidSlots c ∧ |(A j).1 0 0| = 2)
    {a b : PantsGroup} (ha : a = (boundaryWord (i + 1), 1)) (hb : b = (boundaryWord (i + 2), 1)) :
    ∃ γ : Fin 2 → PantsGroup, (γ = ![a * b⁻¹, b⁻¹] ∨ γ = ![a, b⁻¹ * a]) ∧
      ∀ k (v w : Lattice), v.toAdd 0 ≠ 0 →
        p (γ k * peripheral i v * (γ k)⁻¹) ≠ p (peripheral i w) ∧
          p (γ k * peripheral i v * (γ k)⁻¹) ≠ p (a⁻¹ * peripheral i w * a) := by
  obtain ⟨C, _, e, ψ, he, he2, hψ, ht, hp⟩ := h.exists_map_coprodI hc hi
  have h1 : ψ a = CoprodI.of (e (i + 1)) := ha ▸ hψ _ (by simp)
  have h3 : ψ b = CoprodI.of (e (i + 2)) := hb ▸ hψ _ (by simp)
  have h12 : i + 1 ≠ i + 2 := by simp
  have h4 (v : Lattice) : ψ (peripheral i v) = (ψ a * ψ b) ^ (-v.toAdd 0) := by
    have h5 : (boundaryWord i, (1 : Multiplicative ℤ)) = (a * b)⁻¹ := by
      rw [ha, hb, Prod.mk_mul_mk, eq_inv_of_mul_eq_one_left (boundaryWord_mul i)]
      simp
    have h6 : peripheral i v = (boundaryWord i, 1) ^ v.toAdd 0 * (1, .ofAdd (v.toAdd 1)) := by
      simp [peripheral]
    rw [h6, map_mul, ht, mul_one, map_zpow, h5, map_inv, map_mul, zpow_neg, inv_zpow]
  obtain ⟨γ, hγ, hγ'⟩ : ∃ γ : Fin 2 → PantsGroup, (γ = ![a * b⁻¹, b⁻¹] ∨ γ = ![a, b⁻¹ * a]) ∧
      ∀ k (n : ℤ), n ≠ 0 → HasEqualEnds (ψ (γ k) * (ψ a * ψ b) ^ n * (ψ (γ k))⁻¹) := by
    by_cases h5 : e (i + 2) ^ 2 = 1
    · have h6 : e (i + 1) ^ 2 ≠ 1 := fun h6 => h2 fun j hj => he2 j (by
        obtain rfl | rfl : j = i + 1 ∨ j = i + 2 := by omega
        exacts [h6, h5])
      refine ⟨_, .inr rfl, fun k n hn => ?_⟩
      have h7 : (ψ a * ψ b) ^ n =
          (CoprodI.of (e (i + 2))⁻¹ * CoprodI.of (e (i + 1))⁻¹) ^ (-n) := by
        rw [h1, h3, map_inv, map_inv, ← mul_inv_rev, inv_zpow', neg_neg]
      rw [h7]
      refine hasEqualEnds_conj h12.symm (inv_ne_one.2 (he _)) (by rwa [inv_pow, inv_ne_one]) ?_
        (neg_ne_zero.2 hn)
      fin_cases k
      · left
        simp [h1]
      · right
        simp [h1, h3]
    · refine ⟨_, .inl rfl, fun k n hn => ?_⟩
      rw [h1, h3]
      refine hasEqualEnds_conj h12 (he _) h5 ?_ hn
      fin_cases k
      · right
        simp [h1, h3]
      · left
        simp [h3]
  refine ⟨γ, hγ, fun k v w hv => ?_⟩
  have h5 := hγ' k _ (neg_ne_zero.2 hv)
  rw [← h4, ← map_inv, ← map_mul, ← map_mul] at h5
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> rw [hp _ _ h] at h5
  · rw [h4, h1, h3] at h5
    exact not_hasEqualEnds_zpow h12 (he _) (he _) _ h5
  · rw [map_mul, map_mul, h4, map_inv, mul_assoc, mul_zpow_mul, inv_mul_cancel_left, h1, h3] at h5
    exact not_hasEqualEnds_zpow h12.symm (he _) (he _) _ h5

end FurtherProofs.GraphManifold
