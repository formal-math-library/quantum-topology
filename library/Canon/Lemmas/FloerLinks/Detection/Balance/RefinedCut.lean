/-
Lemmas only: refined sheets are smooth cuts inside squares and inside edges with two squares.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.CutMove
import Canon.Lemmas.FloerLinks.Detection.Forest.RefinedBorder

/-!
# Smooth cuts of refined sheets

Inside a subdivided square the refined sheet separates two sides, and inside a coarse edge at which
just two squares have opposite signs it separates the two sectors round the edge.  So at such
points the refined squares are a smooth cut.

## Main results

* `FloerLinks.Detection.exists_cut_subdivisionPoint`
* `FloerLinks.Detection.exists_cut_edgePoint`
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace OnCoarse coarseCube coarseOctant)

/-- A colouring by the quarters round an edge. -/
def quarterColouring (P : Plane) (c : (Bool × Bool) × Bool × Bool) (o : Lattice.Octant) : Bool :=
  match o.side (sidePlane P true), o.side (sidePlane P false) with
  | false, false => c.1.1
  | false, true => c.1.2
  | true, false => c.2.1
  | true, true => c.2.2

/-- **Two half planes of opposite signs at an edge cut the quarters.** -/
theorem quarterColouring_table (P : Plane) : ∀ f g : Bool × Bool, f ≠ g → ∀ e : Bool,
    ∃ c, IsSmoothColouring (quarterColouring P c) ∧
      ∀ o : Lattice.Octant, o.side P = true → ∀ q : Bool,
        (((q, !o.side (sidePlane P !q)) = f ∨ (q, !o.side (sidePlane P !q)) = g) ↔
          quarterColouring P c o ≠ quarterColouring P c (o.flip (sidePlane P q))) ∧
        ((q, !o.side (sidePlane P !q)) = f →
          (quarterColouring P c o == edgeTurn P q o) = e) ∧
        ((q, !o.side (sidePlane P !q)) = g →
          (quarterColouring P c o == edgeTurn P q o) = !e) := by
  cases P <;> decide +kernel

/-- A colouring by the side of one plane is smooth. -/
theorem isSmoothColouring_side (P : Plane) (b : Bool) :
    IsSmoothColouring fun o => o.side P == b := by
  cases P <;> cases b <;> decide +kernel

variable {ι : Type*} [Fintype ι] {k : ℕ} {sq : ι → Square}

/-- **Inside a subdivided square** the refined sheet is a smooth cut. -/
theorem exists_cut_subdivisionPoint (hsq : Function.Injective sq) (σ : ι → ℤˣ)
    {τ : Square → ℤˣ} (hτ : ∀ x, τ (refinedSquare k sq x) = σ x.1) {t : ι} {p : ℕ × ℕ}
    (hp : IsInnerPoint k p) :
    ∃ col, IsSmoothColouring col ∧
      IsCutAt (univ.image (refinedSquare k sq)) τ (subdivisionPoint k (sq t) p) col := by
  have hk : 0 < k := lt_trans hp.1 hp.2.1
  refine ⟨_, isSmoothColouring_side (sq t).plane ((sq t).negSide (σ t)),
    fun o π => ⟨⟨fun hX => ?_, fun hne => ?_⟩, fun hX => ?_⟩⟩
  · obtain ⟨x, -, hx⟩ := mem_image.1 hX
    obtain ⟨-, rfl⟩ := fst_eq_of_octantFace hsq hp hx
    simp only [Lattice.Octant.side_flip_self]
    cases o.side _ <;> cases (sq t).negSide _ <;> decide
  · obtain rfl : π = (sq t).plane := by
      by_contra hπ
      exact hne (by simp only [Lattice.Octant.side_flip_of_ne o (Ne.symm hπ)])
    obtain ⟨x, -, hx⟩ := exists_refinedSquare_octantFace (v := subdivisionPoint k (sq t) p)
      (o := o) hk ((onCoarse_subdivisionPoint_iff hp _).2 rfl) (sq := sq) (t := t)
      (octantFace_subdivisionPoint hp o).symm
    exact mem_image.2 ⟨x, mem_univ x, hx⟩
  · obtain ⟨x, -, hx⟩ := mem_image.1 hX
    obtain ⟨hxt, rfl⟩ := fst_eq_of_octantFace hsq hp hx
    rw [← hx, hτ, negSide_refinedSquare, hxt]

/-- **Inside an edge with two squares of opposite signs** the refined sheet is a smooth cut. -/
theorem exists_cut_edgePoint (hsq : Function.Injective sq) (σ : ι → ℤˣ) {τ : Square → ℤˣ}
    (hτ : ∀ x, τ (refinedSquare k sq x) = σ x.1) {a b : Vertex} {t t' : ι}
    (ht : edgeSign sq σ t a b ≠ 0) (ht' : edgeSign sq σ t' a b = -edgeSign sq σ t a b)
    (hall : ∀ r, edgeSign sq σ r a b ≠ 0 → r = t ∨ r = t') {m : ℕ} (hm : 0 < m) (hmk : m < k) :
    ∃ col, IsSmoothColouring col ∧
      IsCutAt (univ.image (refinedSquare k sq)) τ (edgePoint k a b m) col := by
  obtain ⟨P, c, n, hn, hnk, e, hends⟩ :=
    exists_axis_point (adjacent_of_boundary_ne_zero (right_ne_zero_of_mul ht)) hm hmk
  rw [← e]
  obtain ⟨hP, hon, hcube⟩ := edgePoint_axis_spec (a := c) P hn hnk
  set v := edgePoint k c (P.normal.translate c) n
  set d := P.normal.translate c
  obtain ⟨hct, hct', hcall⟩ : edgeSign sq σ t c d ≠ 0 ∧
      edgeSign sq σ t' c d = -edgeSign sq σ t c d ∧
      ∀ r, edgeSign sq σ r c d ≠ 0 → r = t ∨ r = t' := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ht, ht', hall⟩
    · refine ⟨fun h => ht (by rw [edgeSign_swap, h, neg_zero]),
        by rw [edgeSign_swap t', ht', ← edgeSign_swap], fun r hr => hall r ?_⟩
      rwa [edgeSign_swap, neg_ne_zero]
  obtain ⟨q₀, b₀, e₀⟩ := exists_edgeSquare (right_ne_zero_of_mul hct)
  obtain ⟨q₁, b₁, e₁⟩ := exists_edgeSquare (p := P) (a := c) (s := sq t') (right_ne_zero_of_mul
    (a := ((σ t' : ℤ))) (by rw [← edgeSign, hct']; exact neg_ne_zero.2 hct))
  have hne : (q₀, b₀) ≠ (q₁, b₁) := fun h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain rfl : t' = t := hsq (e₁.symm.trans e₀)
    omega
  obtain ⟨C, hsmooth, hC⟩ :=
    quarterColouring_table P _ _ hne (decide (edgeSign sq σ t c d = 1))
  refine ⟨_, hsmooth, fun o π => ?_⟩
  set o' := coarseOctant k v o with ho'
  have hP' : o'.side P = true := Lattice.side_coarseOctant_of_not_on hP
  have hside : ∀ q, o'.side (sidePlane P q) = o.side (sidePlane P q) := fun q =>
    Lattice.side_coarseOctant_of_on (hon q)
  have hcolour : quarterColouring P C o = quarterColouring P C o' := by
    simp only [quarterColouring, hside]
  by_cases hπ : π = P
  · subst hπ
    have hnot : octantFace v o π ∉ univ.image (refinedSquare k sq) := fun hX => by
      obtain ⟨x, -, hx⟩ := mem_image.1 hX
      exact hP (refinedSquare_eq_octantFace hx).1
    refine ⟨iff_of_false hnot fun h => h ?_, fun hX => absurd hX hnot⟩
    simp only [quarterColouring, Lattice.Octant.side_flip_of_ne o (sidePlane_ne π true).1,
      Lattice.Octant.side_flip_of_ne o (sidePlane_ne π false).1]
  obtain ⟨q, rfl⟩ := exists_sidePlane_eq hπ
  obtain ⟨hC₁, hC₂, hC₃⟩ := hC o' hP' q
  have hflip : quarterColouring P C (o.flip (sidePlane P q)) =
      quarterColouring P C (o'.flip (sidePlane P q)) := by
    rw [ho', ← Lattice.coarseOctant_flip_of_on (hon q)]
    simp only [quarterColouring, Lattice.side_coarseOctant_of_on (hon _)]
  have hface : octantFace c o' (sidePlane P q) = edgeSquare P c q (!o'.side (sidePlane P !q)) :=
    octantFace_eq_edgeSquare o' hP' q
  have hof : ∀ {r}, sq r = octantFace c o' (sidePlane P q) →
      (r = t ∧ (q, !o'.side (sidePlane P !q)) = (q₀, b₀)) ∨
        (r = t' ∧ (q, !o'.side (sidePlane P !q)) = (q₁, b₁)) := fun {r} hr => by
    have hne : edgeSign sq σ r c d ≠ 0 := by
      rw [edgeSign_eq_of_octantFace hP' hr]
      split_ifs <;> simp
    rcases hcall r hne with rfl | rfl
    · exact .inl ⟨rfl, edgeSquare_injective (a₁ := (_, _)) (a₂ := (_, _))
        (hface.symm.trans (hr.symm.trans e₀.symm))⟩
    · exact .inr ⟨rfl, edgeSquare_injective (a₁ := (_, _)) (a₂ := (_, _))
        (hface.symm.trans (hr.symm.trans e₁.symm))⟩
  refine ⟨⟨fun hX => ?_, fun hne' => ?_⟩, fun hX => ?_⟩
  · obtain ⟨x, -, hx⟩ := mem_image.1 hX
    obtain ⟨-, hx⟩ := refinedSquare_eq_octantFace hx
    rw [hcube] at hx
    rw [hcolour, hflip]
    exact hC₁.1 ((hof hx).imp And.right And.right)
  · rw [hcolour, hflip] at hne'
    obtain ⟨r, hr⟩ : ∃ r, sq r = octantFace c o' (sidePlane P q) := by
      rcases hC₁.2 hne' with h | h <;> simp only [Prod.mk.injEq] at h <;>
        obtain ⟨rfl, hb⟩ := h
      · exact ⟨t, e₀.symm.trans (by rw [hface, hb])⟩
      · exact ⟨t', e₁.symm.trans (by rw [hface, hb])⟩
    obtain ⟨x, -, hx⟩ := exists_refinedSquare_octantFace (v := v) (o := o) (Nat.lt_trans hn hnk)
      (hon q) (sq := sq) (t := r) (by rw [hcube]; exact hr)
    exact mem_image.2 ⟨x, mem_univ x, hx⟩
  · obtain ⟨x, -, hx⟩ := mem_image.1 hX
    obtain ⟨-, hxr⟩ := refinedSquare_eq_octantFace hx
    rw [hcube] at hxr
    rw [← hx, hτ, negSide_refinedSquare, hcolour, ← hside q]
    have hsign := edgeSign_eq_of_octantFace (τ := σ) hP' hxr
    rcases hof hxr with ⟨hr, hq⟩ | ⟨hr, hq⟩
    · have h := hC₂ hq
      rw [← hr] at h
      rw [hsign] at h
      revert h
      cases quarterColouring P C o' <;> cases edgeTurn P q o' <;>
        cases (o'.side (sidePlane P q) == (sq x.1).negSide (σ x.1)) <;> simp
    · have h := hC₃ hq
      rw [show edgeSign sq σ t c d = -edgeSign sq σ x.1 c d by rw [hr, hct', neg_neg],
        hsign] at h
      revert h
      cases quarterColouring P C o' <;> cases edgeTurn P q o' <;>
        cases (o'.side (sidePlane P q) == (sq x.1).negSide (σ x.1)) <;> simp

end FloerLinks.Detection
