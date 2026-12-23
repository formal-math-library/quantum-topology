import Canon.Lemmas.StatementNotions.PLBlobs.Polytopes

/-!
# Parts of covered manifolds

## Main results

* `PLBlob.isPart_of_isCover`: a manifold in a cover is a part.
-/

open PLTopology

namespace PLBlob

/-- A manifold in a cover is a part. -/
theorem isPart_of_isCover {k : ℕ} {X M M' : Manifold (k + 1)} {N : Manifold k} {a : M → X}
    {b : M' → X} {c : N → M.boundary} {c' : N → M'.boundary} (h : IsCover a b c c') :
    IsPart a := by
  obtain ⟨Z, i, j, hij⟩ := exists_isSum M M'
  exact ⟨Z, .glue (gluingOfCover hij h) (.homeo (.refl _)), .first hij
    (funext (gluingOfCover_proj_left hij h))⟩

end PLBlob
