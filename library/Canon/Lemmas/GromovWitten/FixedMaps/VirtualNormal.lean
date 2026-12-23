/-
The virtual class of the space of fixed maps and the Euler class of its virtual normal bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.EulerUnit
import Canon.Lemmas.GromovWitten.FixedMaps.NormalBundle

/-!
# The virtual class and the virtual normal bundle of the fixed maps

At a stable map `f` from a curve `C` to the resolved conifold `X` the deformations are given by
`H⁰(C, f^*TX) + Def C - Aut C` and the obstructions by `H¹(C, f^*TX)`.  If a torus fixes `f`, it
acts on these spaces.  The part that it does not move belongs to the space `F` of the fixed maps.
The obstructions in it form a bundle over `F`, whose Euler class gives the virtual class of `F`.
The part that the torus moves is the virtual normal bundle of `F`.

The curve may have discs, which are joined to it over `0`.  Then the nodes with the discs have
smoothings, and at these nodes the sections on both sides have the same value in `TX`.

## Main definitions

* `GromovWitten.FixedMaps.virtualClass`: the virtual class, as a class on `F`.
* `GromovWitten.FixedMaps.normalClass`: the Euler class of the virtual normal bundle.

## Main results

* `GromovWitten.FixedMaps.graphClass_eq`: the integrand of the virtual localisation formula.
-/

open Finset FurtherTheory FurtherNotions GromovWitten.TorusKnotBrane StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.FixedMaps

open StableNodalCurve (Moduli)

/-- The **tensor product** of a torus bundle with a line of the torus of weight `z`. -/
def TorusBundle.twist {V : Type} {g n : V → ℕ} (B : TorusBundle g n) (z : ℂ) : TorusBundle g n :=
  { B with weight := fun i => B.weight i + z }

theorem TorusBundle.twist_single {V : Type} {g n : V → ℕ} (v : V) {ι : Type} [Fintype ι]
    (E : CurveBundle (g v) (n v) fun _ : ι => 1) (a z : ℂ) :
    (single v E a : TorusBundle g n).twist z = single v E (a + z) :=
  rfl

variable {g d h n a b e : ℕ} (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)
  (x : Fin h → ℂ)

/-- The bundle of the **smoothings of the nodes at the discs**: the tensor products of the tangent
lines of the curve with those of the discs, which have the weights `x`. -/
def nodeBundle (t : ℂ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .pi fun i : Fin h => (markBundle Γ m t (i.castAdd n)).twist (x i)

/-- The tangent spaces of the resolved conifold at the nodes with discs. -/
def nodeTangent (α : Fin 3 → ℂ) : TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .pi fun i : Fin h => .pi fun l => .line (.inl (Γ.leg i)) (α l)

/-- The **virtual class** of the space of the fixed maps with a numbered graph, as a class on this
space: the Euler class of the part of the obstructions `H¹(C, f^*TX)` that the torus does not move.
The torus acts on the tangent space of `X` at `0` with the weights `α`, of which `t` is that of the
sphere. -/
def virtualClass (t : ℂ) (α : Fin 3 → ℂ) : evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  (conifoldObstructions Γ m t α).fixed.eulerClass (two_lt_numPoints Γ m)

/-- The Euler class of the **virtual normal bundle** of the space of the fixed maps with a numbered
graph: the part of `H⁰(C, f^*TX) - H¹(C, f^*TX) + Def C - Aut C` that the torus moves.  For every
disc, whose tangent line has the weight `x`, the smoothing of its node is added and the tangent
space of `X` at the node subtracted. -/
def normalClass (t : ℂ) (α : Fin 3 → ℂ) : evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v)) :=
  ((conifoldSections Γ m t α).sum ((defBundle Γ m t).sum (nodeBundle Γ m x t))).moving.eulerClass
      (two_lt_numPoints Γ m) *
    Ring.inverse (((conifoldObstructions Γ m t α).sum ((autBundle Γ m t).sum
      (nodeTangent Γ m α))).moving.eulerClass (two_lt_numPoints Γ m))

theorem eulerClass_twist_markBundle (t z : ℂ) (y : Fin (h + n)) :
    ((markBundle Γ m t y).twist z).eulerClass (two_lt_numPoints Γ m) =
      algebraMap ℂ _ z + (markBundle Γ m t y).eulerClass (two_lt_numPoints Γ m) := by
  by_cases hy : IsPoint Γ m (slotVertex Γ m (.inr y))
  · rw [markBundle, dif_pos hy, TorusBundle.eulerClass_line, ← map_add, add_comm z,
      TorusBundle.twist_single, TorusBundle.eulerClass_line]
  · rw [markBundle, dif_neg hy, TorusBundle.twist_single, TorusBundle.eulerClass_single,
      TorusBundle.eulerClass_single, zero_add, eulerAt_tangentBundle, eulerAt_tangentBundle,
      map_zero, zero_sub, map_neg, ← sub_eq_add_neg, map_sub, AlgHom.commutes]

/-- The torus moves every smoothing of a node at a cover. -/
theorem eulerClass_moving_defBundle {t : ℂ} (ht : t ≠ 0) :
    (defBundle Γ m t).moving.eulerClass (two_lt_numPoints Γ m) =
      (defBundle Γ m t).eulerClass (two_lt_numPoints Γ m) := by
  refine TorusBundle.eulerClass_moving_of_ne_zero _ _ ?_
  rintro ⟨_ | _, s, _⟩
  · exact endWeight_ne_zero Γ ht s.1
  · exact sum_endWeight_ne_zero Γ m ht (card_pos.1 (two_pos.trans_eq s.2.2.symm))

theorem eulerClass_moving_autBundle {t : ℂ} (ht : t ≠ 0) :
    (autBundle Γ m t).moving.eulerClass (two_lt_numPoints Γ m) =
      (autBundle Γ m t).eulerClass (two_lt_numPoints Γ m) :=
  TorusBundle.eulerClass_moving_of_ne_zero _ _ fun s => endWeight_ne_zero Γ ht s.1.1

theorem eulerClass_moving_nodeTangent {α : Fin 3 → ℂ} (hα : ∀ (_ : Fin h) l, α l ≠ 0) :
    (nodeTangent Γ m α).moving.eulerClass (two_lt_numPoints Γ m) =
      ∏ _i : Fin h, algebraMap ℂ _ (∏ l, α l) := by
  rw [TorusBundle.eulerClass_moving_of_ne_zero _ _ (by
    rintro ⟨i, l, _⟩
    exact hα i l), nodeTangent, TorusBundle.eulerClass_pi]
  simp only [TorusBundle.eulerClass_pi, TorusBundle.eulerClass_line, map_prod]

open Classical in
/-- If the torus moves all smoothings of the nodes at the discs, the integrand of the virtual
localisation formula is that of the virtual class and the virtual normal bundle. -/
theorem graphClass_eq {t : ℂ} (ht : t ≠ 0) {α : Fin 3 → ℂ} (hα : ∀ (_ : Fin h) l, α l ≠ 0)
    (hx : ∀ i, x i ≠ 0)
    (hn : (∀ i, IsPoint Γ m (.inl (Γ.leg i)) →
      x i + ∑ s ∈ coverEnds Γ m (.inl (Γ.leg i)), endWeight Γ t s ≠ 0) ∨ virtualClass Γ m t α = 0)
    (κ : Fin n → ℕ) : graphClass Γ m x t α κ =
      virtualClass Γ m t α * Ring.inverse (normalClass Γ m x t α) *
        ∏ y, (-(markBundle Γ m t (y.natAdd h)).eulerClass (two_lt_numPoints Γ m)) ^ κ y := by
  have h0 := (conifoldObstructions Γ m t α).eulerClass_fixed_mul_moving (two_lt_numPoints Γ m)
  rw [graphClass, ← h0]
  obtain hn | hn := hn
  swap
  · rw [virtualClass] at hn ⊢
    simp only [hn, zero_mul]
  have h1 (i : Fin h) : ((markBundle Γ m t (i.castAdd n)).twist (x i)).moving.eulerClass
      (two_lt_numPoints Γ m) = algebraMap ℂ _ (x i) +
        (markBundle Γ m t (i.castAdd n)).eulerClass (two_lt_numPoints Γ m) := by
    rw [← eulerClass_twist_markBundle]
    have hi : slotVertex Γ m (.inr (i.castAdd n)) = .inl (Γ.leg i) := by simp [slotVertex]
    by_cases hy : IsPoint Γ m (slotVertex Γ m (.inr (i.castAdd n)))
    · rw [markBundle, dif_pos hy]
      refine TorusBundle.eulerClass_moving_of_ne_zero _ _ fun _ => ?_
      have h2 := hn i (hi ▸ hy)
      rw [← hi, add_comm] at h2
      exact h2
    · rw [markBundle, dif_neg hy]
      exact TorusBundle.eulerClass_moving_of_ne_zero _ _ fun _ => (zero_add (x i)).trans_ne (hx i)
  have h3 := TorusBundle.isUnit_eulerClass_moving ((conifoldObstructions Γ m t α).sum
    ((autBundle Γ m t).sum (nodeTangent Γ m α))) (two_lt_numPoints Γ m)
  have h4 (w : evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v))) {u} (hu : IsUnit u) :
      Ring.inverse (w * Ring.inverse u) = u * Ring.inverse w := by
    obtain ⟨u, rfl⟩ := hu
    rw [Ring.mul_inverse_rev, Ring.inverse_unit, Ring.inverse_unit, inv_inv]
  have h5 (z : Fin h → evenRing (∀ v, Moduli (Γ.genus v) (numPoints Γ m v))) :
      ∏ i, Ring.inverse (z i) = Ring.inverse (∏ i, z i) :=
    (map_prod MonoidWithZero.inverse z univ).symm
  rw [normalClass, h4 _ h3]
  simp only [TorusBundle.eulerClass_moving_sum, eulerClass_moving_defBundle Γ m ht,
    eulerClass_moving_autBundle Γ m ht, eulerClass_moving_nodeTangent Γ m hα, nodeBundle,
    TorusBundle.eulerClass_moving_pi, h1, prod_mul_distrib, h5, Ring.mul_inverse_rev]
  rw [virtualClass]
  ring

/-- The virtual class is `0` if the torus fixes an obstruction of a cover. -/
theorem virtualClass_eq_zero {t : ℂ} {α : Fin 3 → ℂ} {k : Fin e} {r : ℤ} (hr : 0 < r)
    (hrd : r < (Γ.degree k : ℕ)) (h0 : α 1 + r * (t / (Γ.degree k : ℕ)) = 0) :
    virtualClass Γ m t α = 0 := by
  rw [virtualClass, conifoldObstructions, TorusBundle.eulerClass_fixed_sum,
    TorusBundle.eulerClass_fixed_sum, obstructionBundle, TorusBundle.eulerClass_fixed_sum,
    TorusBundle.eulerClass_fixed_sum]
  have h1 : (TorusBundle.pi fun k => .pi fun r : Ioo (0 : ℤ) (- -1 * Γ.degree k) =>
      (.line (.inl (Γ.ends k).1) (α 1 + (r : ℤ) * (t / (Γ.degree k : ℕ))) :
        TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m))).fixed.eulerClass
          (two_lt_numPoints Γ m) = 0 := by
    rw [TorusBundle.eulerClass_fixed_pi]
    refine prod_eq_zero (mem_univ k) ?_
    rw [TorusBundle.eulerClass_fixed_pi]
    refine prod_eq_zero (mem_univ ⟨r, mem_Ioo.2 ⟨hr, by simpa using hrd⟩⟩) ?_
    rw [h0, TorusBundle.eulerClass_fixed_line_zero]
  rw [h1]
  simp only [mul_zero, zero_mul]

end GromovWitten.FixedMaps
