/-
Stacked arcs in the slab: the notion of the proofs and the official one.
-/
import Canon.Lemmas.Knot.DiscStringLink.LinkHomotopy
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Stack

/-!
# Stacks of string links

`Canon.SlabTangle.stack U L` puts the arcs `U` into the upper half and the arcs `L` into the lower
half of the slab of the heights from `-1` to `2`.  The official `DiscStringLink.stack` is the
product of two string links in the cylinder over the disc, with the first factor in the lower half
of the heights from `0` to `1`.

## Main result

* `Published2.Links.SlabStack.image_curve_stack`: the arcs of the product of two string links are
  the stacked arcs of the factors, when the cylinder is stretched to the height of the slab.
-/

open Set

namespace Published2.Links.SlabStack

/-- **The stacks agree.**  Map the cylinder over the disc into space by any two functions `u` and
`v` on the disc, and take the heights from `0` to `1` to the heights from `-1` to `2`.  Then the
`i`-th string of the official product `γ.stack γ'` is the `i`-th arc of the stack with the strings
of `γ'` above and those of `γ` below. -/
theorem image_curve_stack {n : ℕ} {p : Fin n ↪ DiscStringLink.openDisc} (u v : ℂ → ℝ)
    (γ γ' : DiscStringLink p) (i : Fin n) :
    let c : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q => !₂[u q.1, v q.1, 3 * q.2 - 1]
    c '' ((γ.stack γ').curve i '' Icc 0 1) =
      Canon.SlabTangle.stack (fun j => c '' (γ'.curve j '' Icc 0 1))
        (fun j => c '' (γ.curve j '' Icc 0 1)) i := by
  intro c
  have low : ∀ q : ℂ × ℝ, c (q.1, q.2 / 2) = Canon.SlabTangle.lowerHalf (c q) := fun q => by
    simp only [c, Canon.SlabTangle.lowerHalf_apply]
    ext j
    fin_cases j <;> simp
    ring
  have high : ∀ q : ℂ × ℝ, c (q.1, 1 / 2 + q.2 / 2) = Canon.SlabTangle.upperHalf (c q) :=
    fun q => by
      simp only [c, Canon.SlabTangle.upperHalf_apply]
      ext j
      fin_cases j <;> simp
      ring
  simp only [Canon.SlabTangle.stack, image_image]
  refine Subset.antisymm ?_ (union_subset ?_ ?_)
  · rintro _ ⟨s, hs, rfl⟩
    beta_reduce
    rw [DiscStringLink.curve_stack]
    split_ifs with h
    · exact .inr ⟨2 * s, ⟨by linarith [hs.1], by linarith⟩, (low _).symm⟩
    · exact .inl ⟨2 * s - 1, ⟨by linarith, by linarith [hs.2]⟩, (high _).symm⟩
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨(s + 1) / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    beta_reduce
    rw [DiscStringLink.curve_stack]
    split_ifs with h
    · obtain rfl : s = 0 := le_antisymm (by linarith) hs.1
      rw [← high, show 2 * ((0 + 1) / 2) = (1 : ℝ) by norm_num, DiscStringLink.curve_one,
        DiscStringLink.curve_zero]
      simp
    · rw [← high, show 2 * ((s + 1) / 2) - 1 = s by ring]
  · rintro _ ⟨s, hs, rfl⟩
    refine ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.2]⟩, ?_⟩
    beta_reduce
    rw [DiscStringLink.curve_stack, if_pos (by linarith [hs.2]), ← low,
      show 2 * (s / 2) = s by ring]

end Published2.Links.SlabStack
