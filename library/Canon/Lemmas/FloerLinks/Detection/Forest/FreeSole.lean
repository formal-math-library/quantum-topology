/-
Lemmas only: free squares where two sectors see one sign.
-/
import Canon.Lemmas.FloerLinks.Detection.Tongue.Sampled

/-!
# Free squares at a vertex with a sole free one

Where the sheets are acute a square has its two sides in different sectors.  So if at a vertex
only the sectors on the two sides of one square see one sign, every square free there is sole
free (`FloerLinks.Detection.IsFreeAt.isSoleFreeAt`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (SameSector IsAcuteAt)

variable {ι : Type*} {sq : ι → Square} {τ : ι → ℤˣ} {c r : ι} {v : Vertex}

/-- **A square free where some square is sole free is sole free.** -/
theorem IsFreeAt.isSoleFreeAt (hac : IsAcuteAt (Set.range sq) v) (hc : IsFreeAt sq τ c v)
    (hr : IsSoleFreeAt sq τ r v) : IsSoleFreeAt sq τ c v := by
  obtain ⟨o, p, hface, h₁, h₂⟩ := hc
  obtain ⟨a, q, -, -, -, honly⟩ := hr
  have hne : ¬SameSector (Set.range sq) v o (o.flip p) := fun hs => by
    have := hac o (o.flip p) p hs ⟨c, hface⟩ ⟨c, by rw [Lattice.octantFace_flip]; exact hface⟩
    rw [Lattice.Octant.side_flip_self] at this
    revert this
    cases o.side p <;> simp
  refine ⟨o, p, hface, h₁, h₂, fun o' ho' => ?_⟩
  rcases honly o h₁ with k₁ | k₁ <;> rcases honly _ h₂ with k₂ | k₂ <;>
    rcases honly o' ho' with k | k <;>
    first
      | exact (hne (k₁.trans k₂.symm)).elim
      | exact .inl (k.trans k₁.symm)
      | exact .inr (k.trans k₂.symm)

end FloerLinks.Detection
