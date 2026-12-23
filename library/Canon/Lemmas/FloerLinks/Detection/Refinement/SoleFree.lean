/-
Lemmas only: the refined squares that are sole free at a given vertex.
-/
import Canon.Lemmas.FloerLinks.Detection.Refinement.Fields
import Canon.Lemmas.FloerLinks.Detection.Forest.Plan
import Canon.Lemmas.FloerLinks.Detection.Tongue.BothSigns

/-!
# Sole free squares after refinement

At a coarse vertex the squares subdividing a sole free square are sole free.  At a point inside a
coarse edge those subdividing a square alone with its sign on the edge are, and at a point inside
a coarse square all its squares are.
-/

open Grid.Cubical

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace OnCoarse coarseCube coarseOctant SameSector IsAcuteAt)

variable {ι : Type*} {k : ℕ} {sq : ι → Square} {τ : ι → ℤˣ} {v : Vertex}
  {y : ι × Fin k × Fin k}

/-- Two octants with one face on a plane are equal or opposite across it. -/
theorem eq_or_eq_flip_of_octantFace_eq {o o' : Lattice.Octant} {p : Plane}
    (h : octantFace v o p = octantFace v o' p) : o' = o ∨ o' = o.flip p := by
  obtain ⟨⟨i, j, l⟩, ⟨i', j', l'⟩⟩ := o, o'
  cases p <;> cases i <;> cases j <;> cases l <;> cases i' <;> cases j' <;> cases l' <;>
    simp [octantFace, Lattice.Octant.flip] at h ⊢ <;> omega

/-- The sectors of a square at a fine vertex and those over them. -/
theorem sameSector_refined_iff (hk : 0 < k) (hac : IsAcuteAt (Set.range sq) (coarseCube k v))
    {o o' : Lattice.Octant} :
    SameSector (Set.range (refinedSquare k sq)) v o o' ↔
      SameSector (Set.range sq) (coarseCube k v) (coarseOctant k v o) (coarseOctant k v o') := by
  rw [range_refinedSquare hk, Lattice.sameSector_subsheets_iff hk hac]

/-- **At a coarse vertex the parts of a sole free square are sole free.** -/
theorem isSoleFreeAt_refined_corner (hac : IsAcuteAt (Set.range sq) (coarseCube k v))
    (hall : ∀ p, OnCoarse k v p) (hf : IsSoleFreeAt sq τ y.1 (coarseCube k v))
    (hv : v ∈ squareVertices (refinedSquare k sq y)) :
    IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) y v := by
  have hk : 0 < k := y.2.1.pos
  obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  obtain ⟨-, ht⟩ := refinedSquare_eq_octantFace hface.symm
  rw [Lattice.coarseOctant_eq_self hall] at ht
  obtain ⟨a, p, ha, h₁, h₂, h₃⟩ := hf
  obtain rfl : p = (refinedSquare k sq y).plane := by
    have e := congrArg Square.plane (ha.symm.trans ht)
    rwa [Lattice.plane_octantFace, Lattice.plane_octantFace] at e
  have hsee := fun b : Lattice.Octant =>
    seesOneSign_refined_corner (τ := τ) (o := b) hk hall hac
  refine ⟨o, _, hface.symm, ?_, ?_, fun b hb => ?_⟩
  · rcases eq_or_eq_flip_of_octantFace_eq (ha.symm.trans ht) with rfl | rfl
    exacts [(hsee _).2 h₁, (hsee _).2 h₂]
  · rcases eq_or_eq_flip_of_octantFace_eq (ha.symm.trans ht) with rfl | rfl
    · exact (hsee _).2 h₂
    · rw [Lattice.Octant.flip_flip]
      exact (hsee _).2 h₁
  · simp only [sameSector_refined_iff hk hac, Lattice.coarseOctant_eq_self hall]
    rcases eq_or_eq_flip_of_octantFace_eq (ha.symm.trans ht) with rfl | rfl
    · exact h₃ b ((hsee b).1 hb)
    · rw [Lattice.Octant.flip_flip]
      exact (h₃ b ((hsee b).1 hb)).symm

/-- **Inside a coarse edge the parts of a square alone there are sole free.** -/
theorem isSoleFreeAt_refined_edge (hsq : Function.Injective sq)
    (hac : IsAcuteAt (Set.range sq) (coarseCube k v)) {P : Plane} (hP : ¬OnCoarse k v P)
    (hon : ∀ q, OnCoarse k v (sidePlane P q))
    (halone : IsAloneAt sq τ y.1 (coarseCube k v) (P.normal.translate (coarseCube k v)))
    (hv : v ∈ squareVertices (refinedSquare k sq y)) :
    IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) y v := by
  have hk : 0 < k := y.2.1.pos
  obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  obtain ⟨hp, ht⟩ := refinedSquare_eq_octantFace hface.symm
  obtain ⟨q, hq⟩ := exists_sidePlane hP hp
  rw [← hq] at ht hface hp
  obtain ⟨hne, honly⟩ := halone
  have hopp : ∀ r, r ≠ y.1 → edgeSign sq τ r (coarseCube k v)
      (P.normal.translate (coarseCube k v)) ≠ 0 →
      edgeSign sq τ r (coarseCube k v) (P.normal.translate (coarseCube k v)) =
        -edgeSign sq τ y.1 (coarseCube k v) (P.normal.translate (coarseCube k v)) :=
    fun r hr hr' => by
      rcases edgeSign_eq_one_or hr' with e | e <;> rcases edgeSign_eq_one_or hne with e' | e' <;>
        first | omega | exact absurd (honly r (e.trans e'.symm)) hr
  set a := coarseOctant k v o
  have ha : a.side P = true := Lattice.side_coarseOctant_of_not_on hP
  have haflip : (a.flip (sidePlane P q)).side P = true := by
    rw [Lattice.Octant.side_flip_of_ne a (sidePlane_ne P q).1.symm, ha]
  refine ⟨o, _, hface.symm, ?_, ?_, fun b hb => ?_⟩
  · exact (seesOneSign_refined_edge hk hP hon hac).2
      ⟨a.side (sidePlane P q) == (sq y.1).negSide (τ y.1), fun a' q' t' ha' hs ht' =>
        status_eq_of_alone hsq hac hopp ha ha' ht ht' hs⟩
  · refine (seesOneSign_refined_edge hk hP hon hac).2
      ⟨(a.flip (sidePlane P q)).side (sidePlane P q) == (sq y.1).negSide (τ y.1),
        fun a' q' t' ha' hs ht' => status_eq_of_alone hsq hac hopp haflip ha'
          (by rw [Lattice.octantFace_flip]; exact ht) ht' ?_⟩
    rwa [Lattice.coarseOctant_flip_of_on hp] at hs
  · obtain ⟨c, hc⟩ := (seesOneSign_refined_edge hk hP hon hac).1 hb
    simp only [sameSector_refined_iff hk hac, Lattice.coarseOctant_flip_of_on hp]
    exact sameSector_of_one_status hne hopp ha (Lattice.side_coarseOctant_of_not_on hP) ht hc

/-- **Inside a coarse square all its squares are sole free.** -/
theorem isSoleFreeAt_refined_inner (hsq : Function.Injective sq)
    (hac : IsAcuteAt (Set.range sq) (coarseCube k v))
    (honly : ∀ p, OnCoarse k v p → p = (refinedSquare k sq y).plane)
    (hv : v ∈ squareVertices (refinedSquare k sq y)) :
    IsSoleFreeAt (refinedSquare k sq) (fun x => τ x.1) y v := by
  have hk : 0 < k := y.2.1.pos
  obtain ⟨o, hface, -, -⟩ := exists_octantFace_eq (mem_squareVertices.1 hv) true
  obtain ⟨hp, ht⟩ := refinedSquare_eq_octantFace hface.symm
  set p₀ := (refinedSquare k sq y).plane
  have heq : ∀ b c : Lattice.Octant, b.side p₀ = c.side p₀ →
      coarseOctant k v b = coarseOctant k v c := fun b c e =>
    Lattice.Octant.ext_side fun p => by
      by_cases hon : OnCoarse k v p
      · rw [honly p hon, Lattice.side_coarseOctant_of_on hp, Lattice.side_coarseOctant_of_on hp, e]
      · rw [Lattice.side_coarseOctant_of_not_on hon, Lattice.side_coarseOctant_of_not_on hon]
  have hsee : ∀ b, sq y.1 = octantFace (coarseCube k v) (coarseOctant k v b) p₀ →
      SeesOneSign (refinedSquare k sq) (fun x => τ x.1) v b := fun b hb => by
    refine (seesOneSign_refined_iff hk).2
      ⟨b.side p₀ == (sq y.1).negSide (τ y.1), fun b' p t hs hon ht' => ?_⟩
    obtain rfl : p = p₀ := honly p hon
    have hside := hac _ _ _ ((Lattice.sameSector_subsheets_iff hk hac).1 hs) ⟨y.1, hb⟩ ⟨t, ht'⟩
    rw [Lattice.side_coarseOctant_of_on hp, Lattice.side_coarseOctant_of_on hp] at hside
    rw [heq b' b hside.symm, ← hb] at ht'
    rw [hsq ht', hside]
  refine ⟨o, p₀, hface.symm, hsee o ht, hsee _ ?_, fun b _ => ?_⟩
  · rw [Lattice.coarseOctant_flip_of_on hp, Lattice.octantFace_flip]
    exact ht
  · simp only [sameSector_refined_iff hk hac]
    rcases Bool.eq_or_eq_not (b.side p₀) (o.side p₀) with e | e
    · exact .inl (heq b o e ▸ .refl)
    · exact .inr (heq b (o.flip p₀) (e.trans (Lattice.Octant.side_flip_self o p₀).symm) ▸ .refl)

end FloerLinks.Detection
