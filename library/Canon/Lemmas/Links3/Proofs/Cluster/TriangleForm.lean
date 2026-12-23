import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Involution.Arrows

/-!
# The form of a triangulated triangle

The proofs about the involution of three flags write the skew-symmetric form of the quiver of an
`m`-triangulated triangle as a sum over the strips between the rows of its vertices, on pairs of
values given by the weights of two corners.  It is the official form, that of the matrix
`Cluster.triangleMatrix`.

## Main result

* `Published3.Links.TriangleForm.triangleForm_eq`
-/

open GarsideBaxter.DonaldsonThomas.Involution

namespace Published3.Links.TriangleForm

variable {m : ℕ}

/-- The form of the triangle on functions of its vertices is that of the matrix of its quiver. -/
theorem triangleForm_pairValue (f g : Cluster.TriangleVertex m → ℤ) :
    triangleForm m (pairValue f g) = Cluster.quiverForm (Cluster.triangleMatrix m) f g := by
  obtain hm | hm := lt_or_ge m 2
  · have : IsEmpty (Cluster.TriangleVertex m) := ⟨fun v => by have := v.valid; omega⟩
    have h : ∀ a p, pairValue f g a p = 0 := fun a p =>
      Prod.ext (dif_neg (by omega)) (dif_neg (by omega))
    simp [triangleForm, strip, wedge, h, Cluster.quiverForm_apply]
  rw [← stateForm_start hm (isCornerFree_pairValue f g), ← formAt_apply]
  refine DFunLike.congr_fun (DFunLike.congr_fun (g := Cluster.quiverForm _) ?_ f) g
  refine AddMonoidHom.functions_ext' _ _ _ fun p => AddMonoidHom.ext_int ?_
  refine AddMonoidHom.functions_ext' _ _ _ fun r => AddMonoidHom.ext_int ?_
  show formAt m _ (Pi.single p 1) (Pi.single r 1) =
    Cluster.quiverForm _ (Pi.single p 1) (Pi.single r 1)
  rw [formAt_apply, stateForm_start hm (isCornerFree_pairValue _ _), triangleForm_single,
    Cluster.quiverForm_apply]
  simp [Pi.single_apply]

/-- **The form of the triangle** is the official one, on values that vanish at the corners. -/
theorem triangleForm_eq {φ : ℕ → ℕ → ℤ × ℤ} (hφ : IsCornerFree m φ) :
    triangleForm m φ = Cluster.quiverForm (Cluster.triangleMatrix m)
      (fun v => (φ v.x v.z).1) fun v => (φ v.x v.z).2 := by
  rw [← triangleForm_pairValue]
  have h : ∀ a p, a + p ≤ m →
      φ a p = pairValue (m := m) (fun v => (φ v.x v.z).1) (fun v => (φ v.x v.z).2) a p := by
    intro a p hap
    by_cases h : a + p ≤ m ∧ a < m ∧ p < m ∧ 0 < a + p
    · rw [pairValue, placeValue_of _ h, placeValue_of _ h]
    · rw [pairValue, placeValue, placeValue, dif_neg h, dif_neg h]
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (a = 0 ∧ p = 0) ∨ (a = 0 ∧ p = m) ∨ (a = m ∧ p = 0) := by omega
      exacts [hφ.zero_zero, hφ.zero_top, hφ.right_zero]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_range] at hp
  exact strip_congr (fun a _ => h a p (by omega)) fun a _ => h a (p + 1) (by omega)

end Published3.Links.TriangleForm
