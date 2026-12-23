/-
Which tori with punctures are locally planar.
-/
import Canon.Lemmas.Checks.Surface.WeaklyLocallyPlanar
import Canon.Lemmas.FurtherNotions.LocallyPlanar.CyclicTorus
import Canon.Lemmas.Surface.ThricePuncturedTorus

/-!
# Tori with three, four or at least seven punctures

In the cyclic triangulation of the torus with `N` punctures the edges join the punctures `k` to
`k + 1`, `k + 2` and `k + 3`.  For `N ≥ 4` these numbers are not zero modulo `N`, so no edge is a
loop.  For `N ≥ 7` the six numbers `± 1`, `± 2`, `± 3` are different, so no two edges have the same
ends.  For `N = 3` there is another triangulation without loops.

## Main results

* `FurtherNotions.LocallyPlanar.isLocallyPlanar_torus`: from seven punctures on tori are locally planar.
* `FurtherNotions.LocallyPlanar.isWeaklyLocallyPlanar_torus`: in the wider sense, from three on.
-/

open Set Surface

namespace FurtherNotions.LocallyPlanar

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar} {n : ℕ}

/-- The ends of the edges of the cyclic triangulation. -/
theorem ends_cyclicTorus {N : ℕ} [NeZero N] (p : Fin 2 × ZMod N) (i : Fin 3) :
    (CyclicTorus.triangulation N).ends
        (Subtype.val : ↥(CyclicTorus.punctures N)ᶜ → Circle × Circle)
        ((CyclicTorus.triangulation N).side p i) =
      {CyclicTorus.puncture (p.2 + (CyclicTorus.cornerNumber p.1 i : ZMod N)),
        CyclicTorus.puncture (p.2 + (CyclicTorus.cornerNumber p.1 (i + 1) : ZMod N))} := by
  rw [← CyclicTorus.map_corner, ← CyclicTorus.map_corner]
  refine closure_edgeSet_inter _ CyclicTorus.continuous_map (fun _ _ => rfl) (fun p i => ?_) p i
  rw [Subtype.range_coe, notMem_compl_iff, CyclicTorus.map_mem_punctures_iff]
  exact ⟨i, Pi.single_eq_same i 1⟩

/-- The cyclic triangulation has no loops for `N ≥ 4`. -/
theorem corner_ne_cyclicTorus {N : ℕ} [NeZero N] (hN : 4 ≤ N) (p : Fin 2 × ZMod N) (i : Fin 3) :
    CyclicTorus.puncture (p.2 + (CyclicTorus.cornerNumber p.1 i : ZMod N)) ≠
      CyclicTorus.puncture (p.2 + (CyclicTorus.cornerNumber p.1 (i + 1) : ZMod N)) := by
  rw [CyclicTorus.puncture_injective.ne_iff, Ne, add_right_inj, ← sub_eq_zero, ← Int.cast_sub,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hd : ∀ f i, |CyclicTorus.cornerNumber f i - CyclicTorus.cornerNumber f (i + 1)| ≤ 3 ∧
      CyclicTorus.cornerNumber f i - CyclicTorus.cornerNumber f (i + 1) ≠ 0 := by decide
  exact fun h => (hd p.1 i).2 (Int.eq_zero_of_abs_lt_dvd h ((hd p.1 i).1.trans_lt (by omega)))

/-- Tori with at least three punctures have ideal triangulations without self-folded edges and
triangles. -/
theorem isWeaklyLocallyPlanar_torus (h : IsPuncturedSurface ι 1 n) (hn : 3 ≤ n) :
    IsWeaklyLocallyPlanar ι := by
  obtain rfl | hn := hn.eq_or_lt
  · have h3 := ThricePuncturedTorus.isPuncturedSurface_val
    exact Checks.LocallyPlanar.isWeaklyLocallyPlanar_of_isPuncturedSurface ⟨⟨1, 3, h3, by simp⟩,
      _, _, ThricePuncturedTorus.triangulation, ThricePuncturedTorus.side_injective,
      ThricePuncturedTorus.not_subsingleton_closure_edgeSet⟩ h3 h
  · have : NeZero n := ⟨by omega⟩
    exact Checks.LocallyPlanar.isWeaklyLocallyPlanar_of_isPuncturedSurface
      (Checks.LocallyPlanar.isWeaklyLocallyPlanar_of_corners CyclicTorus.isPuncturedSurface_val
        (by simp) (CyclicTorus.triangulation n) ends_cyclicTorus (corner_ne_cyclicTorus hn))
      CyclicTorus.isPuncturedSurface_val h

/-- **Every torus with at least seven punctures is locally planar.** -/
theorem isLocallyPlanar_torus (h : IsPuncturedSurface ι 1 n) (hn : 7 ≤ n) : IsLocallyPlanar ι := by
  have : NeZero n := ⟨by omega⟩
  -- the difference of the ends of a side determines the side, up to its sign the edge
  let u := CyclicTorus.cornerNumber
  let d : Fin 2 → Fin 3 → ℤ := fun f i => u f i - u f (i + 1)
  have hz : ∀ m : ℤ, |m| ≤ 6 → (m : ZMod n) = 0 → m = 0 := fun m hm h =>
    Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd m n).1 h) (by omega)
  have hd1 : ∀ f i f' i', |d f i - d f' i'| ≤ 6 ∧ (d f i - d f' i' = 0 → f = f' ∧ i = i') := by
    decide
  have hd2 : ∀ f i f' i', |d f i + d f' i'| ≤ 6 ∧ (d f i + d f' i' = 0 →
      IdealTriangulation.torusSide f i = IdealTriangulation.torusSide f' i' ∧
      CyclicTorus.shift f i + u f' (i' + 1) = CyclicTorus.shift f' i' + u f i) := by
    decide
  refine (isLocallyPlanar_of_corners CyclicTorus.isPuncturedSurface_val (by simp)
    (CyclicTorus.triangulation n) ends_cyclicTorus (corner_ne_cyclicTorus (by omega))
    ?_).of_isPuncturedSurface CyclicTorus.isPuncturedSurface_val h
  rintro ⟨f, k⟩ i ⟨f', k'⟩ i' h
  simp only [pair_eq_pair_iff, CyclicTorus.puncture_injective.eq_iff] at h
  obtain ⟨ha, hb⟩ | ⟨ha, hb⟩ := h
  · obtain ⟨rfl, rfl⟩ := (hd1 f i f' i').2 (hz _ (hd1 f i f' i').1 (by
      push_cast [d]
      linear_combination ha - hb))
    rw [add_right_cancel ha]
  · obtain ⟨h1, h2⟩ := (hd2 f i f' i').2 (hz _ (hd2 f i f' i').1 (by
      push_cast [d]
      linear_combination ha - hb))
    refine Prod.ext h1 ?_
    have h2' := congrArg (Int.cast : ℤ → ZMod n) h2
    push_cast at h2'
    show k + (CyclicTorus.shift f i : ZMod n) = k' + (CyclicTorus.shift f' i' : ZMod n)
    linear_combination ha + h2'

end FurtherNotions.LocallyPlanar
