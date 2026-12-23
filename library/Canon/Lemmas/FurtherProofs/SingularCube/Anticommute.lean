/-
The edges and squares of a cube of groups and maps, in homology.
-/
import Canon.Lemmas.GaugeAnalysis.CubePages
import Canon.Lemmas.FurtherProofs.SingularCube.Total

/-!
# The squares of a cube of complexes

Let a group with a differential be given at every vertex of the cube `{0, 1}^n` and maps that go
down, which add up to a complex.  Then the maps of the edges commute with the differentials, and in
the homology of the vertices the squares of the cube anticommute.

## Main definition

* `FurtherProofs.SingularCube.homMap D f v w`: the map in homology of a pair of vertices.

## Main results

* `FurtherProofs.SingularCube.isChainHom_edge`: the edges.
* `FurtherProofs.SingularCube.homMap_add_homMap`: the squares.
-/

open SingularInstanton Function Finset GaugeAnalysis CubePages

noncomputable section

namespace FurtherProofs.SingularCube

variable {n : ℕ}

/-- The height of the upper end of an edge. -/
theorem sum_update_one {u : Fin n → Fin 2} {i : Fin n} (hi : u i = 0) :
    ∑ k, (update u i 1 k : ℕ) = (∑ k, (u k : ℕ)) + 1 := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ (fun k => (u k : ℕ)) (mem_univ i),
    update_self, hi]
  rw [sum_congr rfl fun k hk => by rw [update_of_ne (ne_of_mem_erase hk)]]
  simp [add_comm]

/-- A multiple of a map of complexes. -/
theorem inducedHom_smul {A B : Type} [AddCommGroup A] [AddCommGroup B] {D₁ : A →+ A} {D₀ : B →+ B}
    {f : A →+ B} (hf : IsChainHom D₁ D₀ f) (n : ℤ) (x : homologyOfBoundary D₁) :
    inducedHom D₁ D₀ (n • f) x = n • inducedHom D₁ D₀ f x := by
  have h : IsChainHom D₁ D₀ (n • f) := fun c => by
    rw [AddMonoidHom.smul_apply, map_zsmul, hf, AddMonoidHom.smul_apply]
  obtain ⟨c, rfl⟩ := classOf_surjective D₁ x
  rw [inducedHom_classOf h, inducedHom_classOf hf, ← map_zsmul]
  rfl

variable {M : (Fin n → Fin 2) → Type} [∀ v, AddCommGroup (M v)] {D : ∀ v, M v →+ M v}
  {f : ∀ v w, M v →+ M w}

/-- The map in homology of a pair of vertices. -/
abbrev homMap (D : ∀ v, M v →+ M v) (f : ∀ v w, M v →+ M w) (v w : Fin n → Fin 2) :
    homologyOfBoundary (D v) →+ homologyOfBoundary (D w) := inducedHom (D v) (D w) (f v w)

variable (hD : ∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • D v) (hf : ∀ v w, ¬w ≤ v → f v w = 0)
  (hc : IsComplexOn f univ)
include hD hf hc

/-- The maps along the edges commute with the differentials. -/
theorem isChainHom_edge {u : Fin n → Fin 2} {i : Fin n} (hi : u i = 0) :
    IsChainHom (D (update u i 1)) (D u) (f (update u i 1) u) := by
  intro c
  have h := hc _ (mem_univ (update u i 1)) _ (mem_univ u) c
  have hne : update u i 1 ≠ u := fun h' => by simpa [hi] using congrFun h' i
  rw [← sum_subset (subset_univ {update u i 1, u}) fun x _ hx => ?_, sum_pair hne, hD, hD] at h
  · rw [sum_update_one hi, pow_succ] at h
    simp only [AddMonoidHom.neg_apply, AddMonoidHom.smul_apply, map_neg, map_zsmul, mul_neg,
      mul_one, neg_smul] at h
    rw [neg_add_eq_zero] at h
    rcases neg_one_pow_eq_or ℤ (∑ k, (u k : ℕ)) with h1 | h1 <;> simpa [h1] using h.symm
  · simp only [mem_insert, mem_singleton, not_or] at hx
    by_cases h1 : x ≤ update u i 1
    · rw [hf x u fun h2 => ?_, AddMonoidHom.zero_apply]
      by_cases h3 : x i = 0
      · refine hx.2 (le_antisymm (fun k => ?_) h2)
        rcases eq_or_ne k i with rfl | hk
        · rw [h3, hi]
        · simpa [hk] using h1 k
      · refine hx.1 (le_antisymm h1 fun k => ?_)
        rcases eq_or_ne k i with rfl | hk
        · rw [update_self]
          exact Fin.one_le_of_ne_zero h3
        · simpa [hk] using h2 k
    · rw [hf _ x h1, AddMonoidHom.zero_apply, map_zero]

/-- The squares anticommute in homology. -/
theorem homMap_add_homMap {u v v' w : Fin n → Fin 2} {i j : Fin n} (hij : i ≠ j) (hi : u i = 0)
    (hj : u j = 0) (hv : v = update u i 1) (hv' : v' = update u j 1) (hw : w = update v j 1)
    (x : homologyOfBoundary (D w)) :
    homMap D f v u (homMap D f w v x) + homMap D f v' u (homMap D f w v' x) = 0 := by
  subst hv hv'
  have hj' : update u i 1 j = 0 := (update_of_ne hij.symm ..).trans hj
  have hi' : update u j 1 i = 0 := (update_of_ne hij ..).trans hi
  have h1 := isChainHom_edge hD hf hc hi
  have h2 := isChainHom_edge hD hf hc hj
  have h3 : IsChainHom (D w) (D (update u i 1)) (f w (update u i 1)) :=
    hw ▸ isChainHom_edge hD hf hc hj'
  have h4 : IsChainHom (D w) (D (update u j 1)) (f w (update u j 1)) := by
    rw [hw, update_comm hij]
    exact isChainHom_edge hD hf hc hi'
  obtain ⟨c, rfl⟩ := classOf_surjective (D w) x
  rw [homMap, homMap, homMap, homMap, inducedHom_classOf h3, inducedHom_classOf h4,
    inducedHom_classOf h1, inducedHom_classOf h2, ← map_add, classOf_eq_zero_iff]
  have h := hc _ (mem_univ w) _ (mem_univ u) c.1
  have hwi : w i = 1 := by simp [hw, hij]
  have hwj : w j = 1 := by simp [hw]
  have hwk {k} (hk : k ≠ i) (hk' : k ≠ j) : w k = u k := by simp [hw, hk, hk']
  rw [← sum_subset (subset_univ {update u i 1, update u j 1, w, u}) fun x _ hx => ?_] at h
  · rw [sum_insert, sum_insert, sum_insert, sum_singleton, hD w, hD u] at h
    · have hc0 : D w c.1 = 0 := c.2
      simp only [AddMonoidHom.smul_apply, hc0, smul_zero, map_zero, zero_add] at h
      refine ⟨-((-1 : ℤ) ^ (∑ k, (u k : ℕ)) • f w u c.1), ?_⟩
      rw [map_neg, map_zsmul, neg_eq_iff_add_eq_zero, add_comm, ← h]
      exact add_assoc _ _ _
    · rw [mem_singleton]
      exact fun h' => by simpa [hi, hwi] using congrFun h' i
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => by simpa [hi', hwi] using congrFun h' i,
        fun h' => by simpa [hj] using congrFun h' j⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => by simpa [hi'] using congrFun h' i,
        fun h' => by simpa [hj', hwj] using congrFun h' j,
        fun h' => by simpa [hi] using congrFun h' i⟩
  · simp only [mem_insert, mem_singleton, not_or] at hx
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hx
    by_cases h1 : x ≤ w
    · rw [hf x u fun h2 => ?_, AddMonoidHom.zero_apply]
      have h3 {k} (hk : k ≠ i) (hk' : k ≠ j) : x k = u k :=
        le_antisymm ((h1 k).trans_eq (hwk hk hk')) (h2 k)
      have key (a b : Fin 2) (ha : x i = a) (hb : x j = b) : x = update (update u i a) j b := by
        funext k
        rcases eq_or_ne k j with rfl | hk
        · rw [update_self, hb]
        · rw [update_of_ne hk]
          rcases eq_or_ne k i with rfl | hk'
          · rw [update_self, ha]
          · rw [update_of_ne hk', h3 hk' hk]
      have e1 : x i = 0 ∨ x i = 1 := by omega
      have e2 : x j = 0 ∨ x j = 1 := by omega
      rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;> have e3 := key _ _ e1 e2
      · exact hx4 (by rw [e3, ← hi, update_eq_self, hi, ← hj, update_eq_self])
      · exact hx2 (by rw [e3, ← hi, update_eq_self])
      · exact hx1 (by rw [e3, ← hj', update_eq_self])
      · exact hx3 (e3.trans hw.symm)
    · rw [hf _ x h1, AddMonoidHom.zero_apply, map_zero]

end FurtherProofs.SingularCube
