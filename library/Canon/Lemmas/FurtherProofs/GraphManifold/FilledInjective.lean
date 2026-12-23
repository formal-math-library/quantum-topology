/-
The free boundary tori of a pair of pants times the circle with solid tori glued to it.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.NodeGroup
import Mathlib.GroupTheory.CoprodI

/-!
# The free tori of a filled piece are incompressible

Solid tori are glued to some of the boundary tori of a pair of pants times the circle, so that they
become neighbourhoods of exceptional fibres.  The groups of the other boundary tori are mapped
injectively to the group of the result.  The fibre is seen by a map to the rational numbers, and the
boundary circle by a map to a free product of two cyclic groups, where the product of the generators
has infinite order.

## Main results

* `GraphManifold.not_isOfFinOrder_of_mul_of`: elements of infinite order in a free product.
* `GraphManifold.exists_map_boundaryWord`: elements with product `1` as images of the boundary.
* `GraphManifold.IsFilled.map_eq_one`: maps that kill the meridians kill the kernel.
* `GraphManifold.IsFilled.injective`: the free tori are incompressible.
-/

open Function Monoid

namespace FurtherProofs.GraphManifold

/-- The product of two non-trivial elements of different factors of a free product has infinite
order. -/
theorem not_isOfFinOrder_of_mul_of {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {i j : ι}
    (hij : i ≠ j) {a : G i} {b : G j} (ha : a ≠ 1) (hb : b ≠ 1) :
    ¬ IsOfFinOrder (CoprodI.of a * CoprodI.of b : CoprodI G) := by
  classical
  rw [isOfFinOrder_iff_pow_eq_one]
  rintro ⟨n, hn, h⟩
  obtain ⟨w, hw⟩ : ∃ w : CoprodI.NeWord G i j, w.prod = (CoprodI.of a * CoprodI.of b) ^ n := by
    clear h
    induction n, hn using Nat.le_induction with
    | base => exact ⟨.append (.singleton a ha) hij (.singleton b hb), by simp⟩
    | succ n hn ih =>
      obtain ⟨w, hw⟩ := ih
      exact ⟨.append w hij.symm (.append (.singleton a ha) hij (.singleton b hb)),
        by simp [hw, pow_succ _ n]⟩
  rw [← hw] at h
  have : w.toWord = .empty := CoprodI.Word.equiv.symm.injective h
  exact w.toList_ne_nil (congrArg CoprodI.Word.toList this)

/-- Three elements whose product is `1` are the images of the boundary circles of the pair of pants
under a map of its group. -/
theorem exists_map_boundaryWord {H : Type*} [Group H] {x : Fin 3 → H} (i : Fin 3)
    (h : x i * (x (i + 1) * x (i + 2)) = 1) :
    ∃ f : FreeGroup (Fin 2) →* H, ∀ j, f (boundaryWord j) = x j := by
  have h0 : x 0 * (x 1 * x 2) = 1 := by
    fin_cases i
    · exact h
    · rwa [← mul_assoc, mul_eq_one_comm] at h
    · rwa [mul_eq_one_comm, mul_assoc] at h
  refine ⟨FreeGroup.lift ![x 1, x 2], fun j => ?_⟩
  fin_cases j
  · simpa [boundaryWord] using (eq_inv_of_mul_eq_one_left h0).symm
  · simp [boundaryWord]
  · simp [boundaryWord]

variable {V : Type*} [Group V] {F : Set (Fin 3)} {v : Fin 3 → Lattice} {p : PantsGroup →* V}

/-- A map that kills the meridians of the solid tori kills the kernel. -/
theorem IsFilled.map_eq_one (h : IsFilled F v p) {H : Type*} [Group H] {φ : PantsGroup →* H}
    (hφ : ∀ j ∈ F, φ (peripheral j (v j)) = 1) {x : PantsGroup} (hx : p x = 1) : φ x = 1 := by
  have : p.ker ≤ φ.ker := by
    rw [h.ker_eq]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, hj, rfl⟩
    exact hφ j hj
  exact this hx

/-- The tori that are not filled stay incompressible. -/
theorem IsFilled.injective (h : IsFilled F v p) (hv : ∀ j ∈ F, IsExceptional (v j)) {i : Fin 3}
    (hi : i ∉ F) : Injective (p.comp (peripheral i)) := by
  classical
  have h1 : i + 1 ≠ i := by simp
  have h2 : i + 2 ≠ i := by simp
  have h12 : i + 1 ≠ i + 2 := by simp
  have hF : ∀ j ∈ F, j ≠ i := fun j hj hji => hi (hji ▸ hj)
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  -- the boundary circle
  have hw0 : w.toAdd 0 = 0 := by
    let n : Fin 3 → ℕ := fun j => if j ∈ F then ((v j).toAdd 0).natAbs else 0
    let a : ∀ j, Multiplicative (ZMod (n j)) := fun j => .ofAdd 1
    have ha : ∀ j, a j ≠ 1 := by
      intro j hj
      have hn : n j = 1 := ZMod.one_eq_zero_iff.1 hj
      by_cases hjF : j ∈ F
      · have := (hv j hjF).2
        rw [Int.abs_eq_natAbs] at this
        simp only [n, if_pos hjF] at hn
        omega
      · simp [n, hjF] at hn
    let b : ∀ j, CoprodI fun j => Multiplicative (ZMod (n j)) := fun j => CoprodI.of (a j)
    obtain ⟨f, hf⟩ := exists_map_boundaryWord
      (x := Function.update b i (b (i + 1) * b (i + 2))⁻¹) i (by simp [h1, h2])
    have := h.map_eq_one (φ := f.comp (MonoidHom.fst _ _)) (fun j hj => ?_) hw
    · by_contra hw0
      change f (boundaryWord i ^ w.toAdd 0) = 1 at this
      rw [map_zpow, hf, Function.update_self, inv_zpow, inv_eq_one] at this
      exact not_isOfFinOrder_of_mul_of (G := fun j => Multiplicative (ZMod (n j))) h12 (ha _)
        (ha _) (isOfFinOrder_iff_zpow_eq_one.2 ⟨_, hw0, this⟩)
    · have hj0 : a j ^ (v j).toAdd 0 = 1 := by
        change (.ofAdd ((v j).toAdd 0 • 1) : Multiplicative (ZMod (n j))) = 1
        rw [zsmul_one, ofAdd_eq_one, ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp [n, hj]
      change f (boundaryWord j ^ (v j).toAdd 0) = 1
      rw [map_zpow, hf, Function.update_of_ne (hF j hj), ← map_zpow, hj0, map_one]
  -- the fibre
  let q : Fin 3 → ℚ := fun j => -(v j).toAdd 1 / (v j).toAdd 0
  obtain ⟨f, hf⟩ := exists_map_boundaryWord
    (x := fun j => Multiplicative.ofAdd (if j = i then -(q (i + 1) + q (i + 2)) else q j)) i
    (by simp [h1, h2, ← ofAdd_add])
  have := h.map_eq_one
    (φ := f.coprod (AddMonoidHom.toMultiplicative (Int.castAddHom ℚ))) (fun j hj => ?_) hw
  · have hw1 : w.toAdd 1 = 0 := by simpa [peripheral, hw0] using this
    ext j
    fin_cases j
    · exact hw0
    · exact hw1
  · have hv0 : ((v j).toAdd 0 : ℚ) ≠ 0 := by
      have := (hv j hj).2
      have : (v j).toAdd 0 ≠ 0 := by grind
      exact_mod_cast this
    change f (boundaryWord j ^ (v j).toAdd 0) * .ofAdd ((v j).toAdd 1 : ℚ) = 1
    rw [map_zpow, hf, if_neg (hF j hj), ← ofAdd_zsmul, ← ofAdd_add, ofAdd_eq_one, zsmul_eq_mul,
      mul_div_cancel₀ _ hv0, neg_add_cancel]

end FurtherProofs.GraphManifold
