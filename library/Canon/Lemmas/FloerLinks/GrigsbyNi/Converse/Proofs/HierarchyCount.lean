/-
The hierarchy keeps the count of the first level.
-/
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.LinkEnd
import Canon.Lemmas.FloerLinks.Detection.Refinement.Count

/-!
# The count of the first level along the hierarchy

The first level of an extension of a layout is the subdivided first level, so the count
`firstLevelCount` of vertices less squares and half the curve stays
(`FloerLinks.Lattice.Layout.IsExtension.firstLevelCount_eq`).  So the sampled chain at the end
of the hierarchy has the count of the start.

## Main results

* `FloerLinks.Lattice.IsSampledStart.exists_isSampledChain_count`: granted completions.
-/

noncomputable section

open Set Metric Canon Canon.Sutured Grid Grid.Cubical
open scoped Manifold ContDiff
open FloerLinks.Detection (IsSampledChain firstLevelCount refinedSquare refinedCurve)

namespace FloerLinks.Lattice

/-- Curves with one chain have one set of vertices. -/
theorem eq_of_curveChain_eq {S S' : Finset Vertex} {next next' : Equiv.Perm Vertex}
    (h : IsCurve S next) (h' : IsCurve S' next')
    (e : ∀ u v, curveChain S next u v = curveChain S' next' u v) : S = S' := by
  ext u
  constructor
  · intro hu
    have h₁ := (Detection.curveChain_cases h u (next u)).1.2 ⟨hu, rfl⟩
    rw [e] at h₁
    exact ((Detection.curveChain_cases h' _ _).1.1 h₁).1
  · intro hu
    have h₁ := (Detection.curveChain_cases h' u (next' u)).1.2 ⟨hu, rfl⟩
    rw [← e] at h₁
    exact ((Detection.curveChain_cases h _ _).1.1 h₁).1

open Classical in
/-- **Extensions keep the count of the first level.** -/
theorem Layout.IsExtension.firstLevelCount_eq {L L' : Layout} {M : ℕ} {c₀ : Vertex}
    {K : Set Vertex} {S S' : Finset Vertex} {next next' : Equiv.Perm Vertex}
    (hext : L.IsExtension L' M c₀) (hne : L.squares.Nonempty) (hsam : L.IsSampledAt K S next)
    (hcv' : IsCurve S' next')
    (hb' : ∀ u v, ∑ s ∈ L'.squares.filter (fun s => L'.level s = 0),
      (L'.orientation s : ℤ) * s.boundary u v = curveChain S' next' u v) :
    firstLevelCount S' (fun t : L'.squares => (t : Square)) (fun t => L'.level t) =
      firstLevelCount S (fun t : L.squares => (t : Square)) (fun t => L.level t) := by
  have hM := hext.pos
  have hboundary : ∀ u v, ∑ t ∈ Finset.univ.filter (fun t : L.squares => L.level t = 0),
      Detection.edgeSign (fun t : L.squares => (t : Square)) (fun t => L.orientation t) t u v =
        curveChain S next u v := fun u v => by
    rw [← hsam.boundary u v, Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_coe_sort L.squares fun s =>
      if L.level s = 0 then (L.orientation s : ℤ) * s.boundary u v else 0
  rw [← Detection.firstLevelCount_refined_of_edges (k := M)
    (sq := fun t : L.squares => (t : Square)) (τ := fun t => L.orientation t)
    Subtype.val_injective hsam.curve hboundary hsam.knot hsam.edges hM]
  set f := refinedSquare M (fun t : L.squares => (t : Square)) with hf
  set F := Finset.univ.filter fun x : L.squares × Fin M × Fin M => L.level x.1 = 0 with hF
  have hinj : Function.Injective f :=
    Detection.refinedSquare_injective hM Subtype.val_injective
  -- the first level of the extension
  have hkeep : ∀ x, f x ∈ L'.squares ∧ L'.level (f x) = L.level x.1 ∧
      L'.orientation (f x) = L.orientation x.1 := fun x => by
    have hsub := Detection.isSubsquare_refinedSquare (fun t : L.squares => (t : Square)) x
    obtain ⟨h₁, h₂, h₃⟩ := hext.keep _ x.1.2 _ hsub
    have e : (f x).negSide 1 = (x.1 : Square).negSide 1 := Detection.negSide_refinedSquare _ x 1
    exact ⟨h₁, h₃, by simp only [Layout.orientation, hf, h₂] at e ⊢; rw [e]⟩
  have himage : L'.squares.filter (fun s => L'.level s = 0) = F.image f := by
    ext s'
    simp only [Finset.mem_filter, Finset.mem_image, hF, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hs', h0⟩
      by_cases hold : ∃ s ∈ L.squares, IsSubsquare M s s'
      · obtain ⟨s, hs, hsub⟩ := hold
        obtain ⟨i, j, rfl⟩ := Detection.exists_refinedSquare_eq hM
          (sq := fun t : L.squares => (t : Square)) (t := ⟨s, hs⟩) hsub
        exact ⟨(⟨s, hs⟩, i, j), (hkeep _).2.1.symm.trans h0, rfl⟩
      · obtain ⟨t, ht⟩ := hne
        have := (hext.new s' hs' fun s hs hsub => hold ⟨s, hs, hsub⟩).2 t ht
        omega
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(hkeep x).1, (hkeep x).2.1.trans hx⟩
  have hS' : S' = refinedCurve M S next := by
    refine eq_of_curveChain_eq hcv' (Detection.isCurve_refined hsam.curve) fun u v => ?_
    rw [← hb', himage, Finset.sum_image hinj.injOn, ← Detection.boundary_refined
      (τ := fun t : L.squares => L.orientation t) (lev := fun t : L.squares => L.level t)
      Subtype.val_injective hsam.curve hboundary u v]
    exact Finset.sum_congr (by simp [hF]) fun x _ => by rw [(hkeep x).2.2]; rfl
  have hcard : (Finset.univ.filter fun t : L'.squares => L'.level t = 0).card = F.card := by
    rw [← Finset.card_image_of_injective F hinj, ← himage]
    exact Finset.card_bij (fun t _ => (t : Square)) (fun t ht => by simpa using ht)
      (fun _ _ _ _ => Subtype.ext) fun s hs => ⟨⟨s, (Finset.mem_filter.1 hs).1⟩,
        by simpa using (Finset.mem_filter.1 hs).2, rfl⟩
  have hverts : (Finset.univ.filter fun t : L'.squares => L'.level t = 0).biUnion
      (fun t => Detection.squareVertices (t : Square)) =
        F.biUnion fun x => Detection.squareVertices (f x) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨s, hs⟩, h0, hv⟩
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (himage ▸ Finset.mem_filter.2 ⟨hs, h0⟩)
      exact ⟨x, hx, hv⟩
    · rintro ⟨x, hx, hv⟩
      exact ⟨⟨f x, (hkeep x).1⟩,
        (hkeep x).2.1.trans (Finset.mem_filter.1 hx).2, hv⟩
  simp only [firstLevelCount, hverts, hcard, hS', hF, hf]

variable {l : ℕ} {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l}

/-- **The sampled chain of a completed start has its count**: granted exact and persisting
finished regions, a sampled start with the curve of a link gives a sampled chain on a curve of
the link with the same count of the first level. -/
theorem IsSampledStart.exists_isSampledChain_count (hexact : FinishedRegionsExact)
    (hkeep : FinishedRegionsPersist) {N : ℕ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
    {S₀ : Finset Vertex} {next₀ : Equiv.Perm Vertex}
    (hs : IsSampledStart N L c₀ P) (hP : HasCompletion P) (hcv₀ : IsCurve S₀ next₀)
    (hb₀ : ∀ u v, ∑ s ∈ L.squares.filter (fun s => L.level s = 0),
      (L.orientation s : ℤ) * s.boundary u v = curveChain S₀ next₀ u v)
    (hof : IsCurveOf K S₀ next₀) :
    ∃ (L' : Layout) (lo hi : Vertex) (S : Finset Vertex) (next : Equiv.Perm Vertex), S.Nonempty ∧
      IsSampledChain lo hi S next (fun t : L'.squares => (t : Square))
        (fun t => L'.orientation t) (fun t => L'.level t) ∧ IsCurveOf K S next ∧
      firstLevelCount S (fun t : L'.squares => (t : Square)) (fun t => L'.level t) =
        firstLevelCount S₀ (fun t : L.squares => (t : Square)) (fun t => L.level t) := by
  obtain ⟨L₀, hiso, hclass⟩ := hof
  obtain ⟨M, L', lo, hi, S, next, hext, hS, hchain, hb'⟩ :=
    hs.exists_isExtension_isSampledChain hexact hkeep hP
  obtain ⟨S₁, next₁, hsam⟩ := hs.sampled
  have e : S₁ = S₀ := eq_of_curveChain_eq hsam.curve hcv₀ fun u v =>
    (hsam.boundary u v).symm.trans (hb₀ u v)
  exact ⟨L', lo, hi, S, next, hS, hchain,
    ⟨L₀, hiso, hclass.of_isExtension hext hs.nonempty hcv₀ hb₀ hchain.curve hb'⟩,
    e ▸ hext.firstLevelCount_eq hs.nonempty hsam hchain.curve hb'⟩

end FloerLinks.Lattice

end
