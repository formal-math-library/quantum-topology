import Canon.Lemmas.Knot.TubeTopology

/-!
# Slabs of the solid torus of a tube

Let `T : Knot.Tube L` be a tubular neighbourhood of a link in a 3-manifold `M`.  The
parametrization `T i : ℝ × ℂ → M` of the `i`-th solid torus is `2π`-periodic in the first
variable, so it is injective on a slab `(a, b) × ℂ` of length at most `2π`.  As it is an open
map, every open subset of such a slab is homeomorphic to its image.

## Main definitions and results

* `Knot.Tube.injOn_Ioo_prod`: the parametrization is injective on a slab.
* `Knot.Tube.isOpenEmbedding_restrict`: it restricts to an open embedding of every open subset
  of a slab.
* `Knot.Tube.imageHomeomorph`: the homeomorphism of an open subset of a slab onto its image.
-/

open scoped Manifold
open Set Topology

namespace Knot.Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The parametrization of a solid torus of a tube is injective on a slab `(a, b) × ℂ` of length
at most `2π`. -/
theorem injOn_Ioo_prod (T : Tube L) (i : Fin n) {a b : ℝ} (hab : b - a ≤ 2 * Real.pi) :
    InjOn (T i) (Ioo a b ×ˢ (univ : Set ℂ)) := by
  rintro ⟨s, w⟩ ⟨hs, -⟩ ⟨t, w'⟩ ⟨ht, -⟩ hst
  obtain ⟨-, rfl, k, hk⟩ := T.apply_eq_iff.1 hst
  have hpi := Real.pi_pos
  have hs' : a < s ∧ s < b := hs
  have ht' : a < t ∧ t < b := ht
  have h1 : (k : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith
  have h2 : (-1 : ℝ) * (2 * Real.pi) < k * (2 * Real.pi) := by linarith
  have h3 : (k : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h4 : (-1 : ℝ) < k := lt_of_mul_lt_mul_right h2 (by positivity)
  have hk0 : k = 0 := by
    have h5 : k < 1 := by exact_mod_cast h3
    have h6 : -1 < k := by exact_mod_cast h4
    omega
  rw [hk0, Int.cast_zero, zero_mul, sub_eq_zero] at hk
  rw [hk]

/-- The parametrization of a solid torus of a tube restricts to an open embedding of every open
subset of a slab `(a, b) × ℂ` of length at most `2π`. -/
theorem isOpenEmbedding_restrict (T : Tube L) (i : Fin n) {a b : ℝ}
    (hab : b - a ≤ 2 * Real.pi) {D : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hDs : D ⊆ Ioo a b ×ˢ (univ : Set ℂ)) : IsOpenEmbedding (D.domRestrict (T i)) :=
  .of_continuous_injective_isOpenMap ((T.continuous i).comp continuous_subtype_val)
    (injOn_iff_injective.1 ((T.injOn_Ioo_prod i hab).mono hDs))
    ((T.isOpenMap i).comp hD.isOpenMap_subtype_val)

/-- An open subset of a slab `(a, b) × ℂ` of length at most `2π` is homeomorphic to its image
in the solid torus of a tube. -/
noncomputable def imageHomeomorph (T : Tube L) (i : Fin n) {a b : ℝ}
    (hab : b - a ≤ 2 * Real.pi) {D : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hDs : D ⊆ Ioo a b ×ˢ (univ : Set ℂ)) : ↥D ≃ₜ ↥(T i '' D) :=
  (T.isOpenEmbedding_restrict i hab hD hDs).toIsEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_domRestrict (T i) D))

/-- The homeomorphism `Knot.Tube.imageHomeomorph` sends a point to its image under the
parametrization. -/
@[simp]
theorem coe_imageHomeomorph (T : Tube L) (i : Fin n) {a b : ℝ}
    (hab : b - a ≤ 2 * Real.pi) {D : Set (ℝ × ℂ)} (hD : IsOpen D)
    (hDs : D ⊆ Ioo a b ×ˢ (univ : Set ℂ)) (x : ↥D) :
    (T.imageHomeomorph i hab hD hDs x : M) = T i x :=
  rfl

end Knot.Tube
