/-
The pigments that leave the disc of a placed third move give those on the legs of its triangles.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveChains
import Canon.Lemmas.FloerLinks.Sweep.LocalStep
import Canon.Lemmas.FurtherProofs.LasagnaBraid.CornerColours

/-!
# Pigments outside the disc of a placed third move

A map between two resolutions keeps the outside when its entries join colourings with one pigment
set on each piece with an end off the disc: maps made of pieces in the disc do, and such maps
compose and add.  Each of the six segments at the rim of a placed third move meets such a piece,
so two colourings of a corner that agree outside agree away from either triangle.

* `FurtherProofs.LasagnaBraid.KeepsOutside`: the maps, `KeepsOutside.of_isPieceSum`.
* `FurtherProofs.LasagnaBraid.agreeAway_of_outside`: the legs.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.FoamBetween FoamCat
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep

noncomputable section

namespace FurtherProofs.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

/-- The piece has an end off the disc of the move. -/
def IsOuterPiece (D : DrawnDiagram) (p : D.Piece) : Prop :=
  D.pieceTail p ∉ disc ∨ D.pieceHead p ∉ disc

section Keeps

variable {D : DrawnDiagram} {r r' r'' : D.State}
  {φ φ' : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r')}
  {ψ : StateSpace N ℤ (D.resolution r') →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r'')}

/-- The entries join colourings with the same pigments on the pieces that leave the disc. -/
def KeepsOutside (φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D.resolution r')) : Prop :=
  ∀ γ γ', mapEntries φ γ γ' ≠ 0 → ∀ p, IsOuterPiece D p →
    pigments (⟨r, γ⟩ : Coloured N D) p = pigments (⟨r', γ'⟩ : Coloured N D) p

/-- Composites keep the outside. -/
theorem KeepsOutside.comp (hψ : KeepsOutside ψ) (hφ : KeepsOutside φ) :
    KeepsOutside (ψ.comp φ) := by
  intro γ γ'' h p hp
  rw [mapEntries_comp, Matrix.mul_apply] at h
  obtain ⟨γ', -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hφ γ γ' (left_ne_zero_of_mul hne) p hp).trans (hψ γ' γ'' (right_ne_zero_of_mul hne) p hp)

/-- Sums keep the outside. -/
theorem KeepsOutside.add (hφ : KeepsOutside φ) (hφ' : KeepsOutside φ') :
    KeepsOutside (φ + φ') := by
  intro γ γ' h p hp
  have e : mapEntries (φ + φ') = mapEntries φ + mapEntries φ' := mapEntries_eq fun v γ'' => by
    simp only [LinearMap.add_apply, map_add, Pi.add_apply, stateVector_map, Matrix.add_apply,
      mul_add, Finset.sum_add_distrib]
  rw [e, Matrix.add_apply] at h
  by_cases h₀ : mapEntries φ γ γ' = 0
  · exact hφ' γ γ' (by rwa [h₀, zero_add] at h) p hp
  · exact hφ γ γ' h₀ p hp

/-- Integer multiples keep the outside. -/
theorem KeepsOutside.zsmul (z : ℤ) (hφ : KeepsOutside φ) : KeepsOutside (z • φ) := by
  intro γ γ' h p hp
  rw [mapEntries_zsmul, Matrix.smul_apply] at h
  exact hφ γ γ' (fun h₀ => h (by rw [h₀]; simp)) p hp

/-- Differences keep the outside. -/
theorem KeepsOutside.sub (hφ : KeepsOutside φ) (hφ' : KeepsOutside φ') :
    KeepsOutside (φ - φ') := by
  rw [sub_eq_add_neg, ← neg_one_zsmul]
  exact hφ.add (hφ'.zsmul (-1))

/-- The identity keeps the outside. -/
theorem KeepsOutside.id :
    KeepsOutside (LinearMap.id : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] _) := by
  classical
  intro γ γ' h p _
  rw [mapEntries_id, Matrix.one_apply] at h
  split_ifs at h with e
  · rw [e]
  · exact absurd rfl h

/-- **Pieces in the disc keep the outside**, where the states agree outside. -/
theorem KeepsOutside.of_isPieceSum {L : List (LocalTerm N)} (h : IsPieceSum disc L φ)
    (hsame : ∀ p, IsOuterPiece D p → D.pieceThickness r' p = D.pieceThickness r p) :
    KeepsOutside φ := by
  classical
  intro γ γ' hne p hp
  obtain ⟨-, W, hW, rfl⟩ := h
  by_cases h₀ : D.pieceThickness r p = 0
  · rw [(isPieceColouring_pigments (⟨r, γ⟩ : Coloured N D)).eq_empty h₀,
      (isPieceColouring_pigments (⟨r', γ'⟩ : Coloured N D)).eq_empty ((hsame p hp).trans h₀)]
  rw [mapEntries_sum, Matrix.sum_apply] at hne
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [mapEntries_smul, mapEntries_foamMap] at hj
  obtain ⟨Y, hY, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show colourMatrix N (W j) γ.1 γ'.1 ≠ 0 from fun h0 => hj (mul_eq_zero_of_right _ h0))
  obtain ⟨-, hb, htop⟩ := Finset.mem_filter.1 hY
  obtain ⟨e, rfl⟩ := D.exists_pieceAt (r := r) (x := p) h₀
  obtain ⟨e₁, he₁⟩ := D.exists_pieceAt (r := r') (x := D.pieceAt r e) (by rwa [hsame _ hp])
  refine (D.pieceColour_pieceAt γ.1 e).trans (Eq.trans ?_ ((D.pieceColour_pieceAt γ'.1 e₁).symm.trans
    (congrArg (pigments (⟨r', γ'⟩ : Coloured N D)) he₁)))
  rw [← hb, ← htop]
  exact RootValue.bottomPigments_eq_topPigments (strictConvex_roundDisc _ _)
    (isCompact_roundDisc _ _).isClosed (hW j) Y (e := e) (e₁ := e₁)
    (congrArg D.pieceTail he₁) (congrArg D.pieceHead he₁) hp

end Keeps

section Rim

/-- The six segments at the rim, and the ends of crossings they meet: three come in and three go
out. -/
def rimLink : Fin 6 → Fin 13 := ![0, 1, 2, 7, 8, 9]

/-- The ends of crossings at the rim. -/
def rimEnd : Fin 6 → Fin 5 × Bool :=
  ![(0, true), (0, false), (1, false), (2, false), (4, false), (4, true)]

variable (P : Placed)

/-- The pieces of a crossing outside leave the disc. -/
theorem isOuterPiece_inl (b : Fin P.m) (k : Fin 8) :
    IsOuterPiece P.E (.inr (P.split (.inl b), k)) := by
  have hout := P.fits.2.2.1 (P.split (.inl b)) b.isLt
  rcases (piece_mem_interior (P.split (.inl b)) k).1 with q | q
  · exact .inl (notMem_of_mem_interior convex_disc nonempty_interior_disc hout q)
  · exact .inr (notMem_of_mem_interior convex_disc nonempty_interior_disc hout q)

/-- The states of two corners over one outer choice agree at the pieces that leave the disc. -/
theorem pieceThickness_eq_of_outer (o : Fin P.m → Fin 2) (v v' : Fin 5 → Fin 2) {p : P.E.Piece}
    (hp : IsOuterPiece P.E p) :
    P.E.pieceThickness (splitState P.uncoloured P.split (o, v')) p =
      P.E.pieceThickness (splitState P.uncoloured P.split (o, v)) p := by
  rcases p with e | ⟨c, k⟩
  · rfl
  · obtain ⟨b | a, rfl⟩ := P.split.surjective c
    · rw [FoamCat.pieceThickness_ladder P.uncoloured, FoamCat.pieceThickness_ladder P.uncoloured]
      exact congrArg (fun t => ladderLabel 1 1 t k)
        ((val_splitState P.uncoloured P.split (o, v') (.inl b)).trans
          (val_splitState P.uncoloured P.split (o, v) (.inl b)).symm)
    · refine absurd hp ?_
      rw [IsOuterPiece, not_or, not_not, not_not]
      show P.E.node _ _ ∈ disc ∧ P.E.node _ _ ∈ disc
      rw [(node_inside P.inside a).1, (node_inside P.inside a).1, intPoint_mem, intPoint_mem]
      exact (show ∀ (a : Fin 5) (k : Fin 8), InLattice (Lattice.innerNode (origin a)
        (ladderSource k)) ∧ InLattice (Lattice.innerNode (origin a) (ladderTarget k)) by
          decide +kernel) a k

/-- Where no segment in the disc ends, a piece comes from outside. -/
theorem exists_outer_before {z : ℤ × ℤ} (hz : InLattice z)
    (hno : ∀ f, Inside (Lattice.seg allPlaces links f) → (Lattice.seg allPlaces links f).2 ≠ z)
    {e : Fin P.E.numEdges} (he : P.E.tail e = intPoint z) :
    ∃ f p, P.E.head f = P.E.tail e ∧ P.E.pieceHead p = P.E.head f ∧ IsOuterPiece P.E p ∧
      ∀ r, P.E.pieceThickness r p = 1 := by
  obtain ⟨f, hf, -⟩ := P.E.existsUnique_prev e
  have hhead : P.E.head f ∈ disc := by rw [hf, he, intPoint_mem]; exact hz
  have hout : P.E.tail f ∉ disc := fun hin => by
    obtain ⟨f', hf', -, eh⟩ := exists_inDisc_of_sameInside (sameInside_symm P.inside)
      (show InDisc P.E disc f from ⟨hin, hhead⟩)
    exact hno f' ((inDisc_iff f').1 hf') (intPoint_injective (eh.symm.trans (hf.trans he)))
  by_cases hp : P.E.IsPlain f
  · exact ⟨f, .inl f, hf, rfl, .inl hout,
      fun r => by simp [pieceThickness, hp, P.uncoloured f]⟩
  · obtain ⟨⟨c, l⟩, hx⟩ := (P.E.not_isPlain_iff).1 hp
    obtain ⟨b | a, rfl⟩ := P.split.surjective c
    · refine ⟨f, P.E.exitPiece (P.split (.inl b), l), hf, ?_, isOuterPiece_inl P b _,
        fun r => (P.uncoloured.pieceThickness_exitPiece r _).1⟩
      rw [(entryPiece_ends _).2, hx]
    · refine absurd ?_ hout
      rw [← hx, (strand_inside P.inside a l).1, intPoint_mem]
      exact (show ∀ (a : Fin 5) (l : Bool),
        InLattice (Lattice.innerNode (origin a) (bif l then 0 else 1)) by decide +kernel) a l

/-- Where no segment in the disc starts, a piece goes outside. -/
theorem exists_outer_after {z : ℤ × ℤ} (hz : InLattice z)
    (hno : ∀ f, Inside (Lattice.seg allPlaces links f) → (Lattice.seg allPlaces links f).1 ≠ z)
    {e : Fin P.E.numEdges} (he : P.E.head e = intPoint z) :
    ∃ p, P.E.pieceTail p = P.E.head e ∧ IsOuterPiece P.E p ∧
      ∀ r, P.E.pieceThickness r p = 1 := by
  obtain ⟨f, hf⟩ : ∃ f, P.E.tail f = P.E.head e := ⟨_, P.E.tail_succEdge e⟩
  have htail : P.E.tail f ∈ disc := by rw [hf, he, intPoint_mem]; exact hz
  have hout : P.E.head f ∉ disc := fun hin => by
    obtain ⟨f', hf', et, -⟩ := exists_inDisc_of_sameInside (sameInside_symm P.inside)
      (show InDisc P.E disc f from ⟨htail, hin⟩)
    exact hno f' ((inDisc_iff f').1 hf') (intPoint_injective (et.symm.trans (hf.trans he)))
  by_cases hp : P.E.IsPlain f
  · exact ⟨.inl f, hf, .inr hout, fun r => by simp [pieceThickness, hp, P.uncoloured f]⟩
  · obtain ⟨⟨c, l⟩, hx⟩ := (P.E.not_isPlain_iff).1 hp
    obtain ⟨b | a, rfl⟩ := P.split.surjective c
    · refine ⟨P.E.entryPiece (P.split (.inl b), l), ?_, isOuterPiece_inl P b _,
        fun r => (P.uncoloured.pieceThickness_exitPiece r _).2⟩
      rw [(entryPiece_ends _).1, hx, hf]
    · refine absurd ?_ hout
      rw [← hx, (strand_inside P.inside a l).2, intPoint_mem]
      exact (show ∀ (a : Fin 5) (l : Bool),
        InLattice (Lattice.innerNode (origin a) (bif l then 2 else 3)) by decide +kernel) a l

/-- The rim ends of crossings: three where strands come in, three where they go out. -/
def rimPiece (i : Fin 6) : P.E.Piece :=
  if (i : ℕ) < 3 then P.E.entryPiece (P.split (.inr (rimEnd i).1), (rimEnd i).2)
  else P.E.exitPiece (P.split (.inr (rimEnd i).1), (rimEnd i).2)

/-- **Each rim end carries the pigment of a piece that leaves the disc.** -/
theorem exists_outer_rim (i : Fin 6) :
    ∃ p, IsOuterPiece P.E p ∧ ∀ x : Coloured N P.E, pigments x (rimPiece P i) = pigments x p := by
  obtain ⟨e, hplain, -, et, eh⟩ := exists_link P.inside P.fits (rimLink i)
  have hmid : ∀ x : Coloured N P.E, P.E.pieceThickness x.1 (.inl e) ≠ 0 := fun x => by
    simp [pieceThickness, hplain, P.uncoloured e]
  by_cases hi : (i : ℕ) < 3
  · have hrim : ∀ i : Fin 6, (i : ℕ) < 3 → InLattice (links.getD (rimLink i) (0, 0)).1 ∧
        (∀ f, Inside (Lattice.seg allPlaces links f) →
          (Lattice.seg allPlaces links f).2 ≠ (links.getD (rimLink i) (0, 0)).1) ∧
        (links.getD (rimLink i) (0, 0)).2 =
          Lattice.innerNode (origin (rimEnd i).1) (bif (rimEnd i).2 then 0 else 1) := by
      decide +kernel
    obtain ⟨hz, hno, hn⟩ := hrim i hi
    obtain ⟨f, p, hf, hp, hout, hthick⟩ := exists_outer_before P hz hno et
    refine ⟨p, hout, fun x => ?_⟩
    have hκ := isPieceColouring_pigments x
    have hg := P.E.isThinning_pieceThickness x.1
    rw [rimPiece, if_pos hi]
    refine (hκ.eq_of_meet hg (hmid x)
      (by rw [(P.uncoloured.pieceThickness_exitPiece x.1 _).2]; exact one_ne_zero) rfl ?_).symm.trans
      (hκ.eq_of_meet hg (by rw [hthick]; exact one_ne_zero) (hmid x) hp hf.symm).symm
    rw [(entryPiece_ends _).1, (strand_inside P.inside _ _).1, eh, hn]
  · have hrim : ∀ i : Fin 6, ¬(i : ℕ) < 3 → InLattice (links.getD (rimLink i) (0, 0)).2 ∧
        (∀ f, Inside (Lattice.seg allPlaces links f) →
          (Lattice.seg allPlaces links f).1 ≠ (links.getD (rimLink i) (0, 0)).2) ∧
        (links.getD (rimLink i) (0, 0)).1 =
          Lattice.innerNode (origin (rimEnd i).1) (bif (rimEnd i).2 then 2 else 3) := by
      decide +kernel
    obtain ⟨hz, hno, hn⟩ := hrim i hi
    obtain ⟨p, hp, hout, hthick⟩ := exists_outer_after P hz hno eh
    refine ⟨p, hout, fun x => ?_⟩
    have hκ := isPieceColouring_pigments x
    have hg := P.E.isThinning_pieceThickness x.1
    rw [rimPiece, if_neg hi]
    refine (hκ.eq_of_meet hg
      (by rw [(P.uncoloured.pieceThickness_exitPiece x.1 _).1]; exact one_ne_zero) (hmid x)
      (entryPiece_ends _).2 ?_).trans
      (hκ.eq_of_meet hg (hmid x) (by rw [hthick]; exact one_ne_zero) rfl hp)
    show P.E.tail e = _
    rw [et, hn, (strand_inside P.inside _ _).2]

/-- The segments in the disc that leave a crossing, with that end of it, and those from the rim
with the end they come to. -/
def linkStart : Fin 13 → Fin 5 × Bool ⊕ Fin 6 :=
  ![.inr 0, .inr 1, .inr 2, .inl (0, false), .inl (1, true), .inl (3, false), .inl (3, true),
    .inl (2, false), .inl (4, false), .inl (4, true), .inl (0, true), .inl (1, false),
    .inl (2, true)]

/-- Colourings of one state that agree outside and at the exits of the five crossings agree at the
segments in the disc. -/
theorem pigments_link_eq {x y : Coloured N P.E}
    (hrim : ∀ i, pigments x (rimPiece P i) = pigments y (rimPiece P i))
    (hexit : ∀ a b, pigments x (P.E.exitPiece (P.split (.inr a), b)) =
      pigments y (P.E.exitPiece (P.split (.inr a), b)))
    {e : Fin P.E.numEdges} (hplain : P.E.IsPlain e) {n : Fin 13}
    (ht : P.E.tail e = intPoint (innerTail (.inr n)))
    (hh : P.E.head e = intPoint (innerHead (.inr n))) :
    pigments x (.inl e) = pigments y (.inl e) := by
  have hmid : ∀ z : Coloured N P.E, P.E.pieceThickness z.1 (.inl e) ≠ 0 := fun z => by
    simp [pieceThickness, hplain, P.uncoloured e]
  have htab : (∀ (n : Fin 13) q, linkStart n = .inl q →
      innerTail (.inr n) = Lattice.innerNode (origin q.1) (bif q.2 then 2 else 3)) ∧
      ∀ (n : Fin 13) i, linkStart n = .inr i → (i : ℕ) < 3 ∧
        innerHead (.inr n) = Lattice.innerNode (origin (rimEnd i).1)
          (bif (rimEnd i).2 then 0 else 1) := by
    decide +kernel
  rcases hn : linkStart n with q | i
  · have h : ∀ z : Coloured N P.E,
        pigments z (.inl e) = pigments z (P.E.exitPiece (P.split (.inr q.1), q.2)) := fun z =>
      ((isPieceColouring_pigments z).eq_of_meet (P.E.isThinning_pieceThickness z.1)
        (by rw [(P.uncoloured.pieceThickness_exitPiece z.1 _).1]; exact one_ne_zero) (hmid z)
        (entryPiece_ends _).2 (show P.E.tail e = _ by
          rw [ht, htab.1 n q hn, (strand_inside P.inside _ _).2])).symm
    rw [h, h, hexit]
  · have h : ∀ z : Coloured N P.E, pigments z (.inl e) = pigments z (rimPiece P i) := fun z => by
      rw [rimPiece, if_pos (htab.2 n i hn).1]
      refine (isPieceColouring_pigments z).eq_of_meet (P.E.isThinning_pieceThickness z.1)
        (hmid z) (by rw [(P.uncoloured.pieceThickness_exitPiece z.1 _).2]; exact one_ne_zero)
        rfl ?_
      rw [(entryPiece_ends _).1, (strand_inside P.inside _ _).1, hh, (htab.2 n i hn).2]
    rw [h, h, hrim]

/-- **Agreement outside gives agreement away from a triangle**, the two crossings off it
smoothed. -/
theorem agreeAway_of_outside (l : Bool) {x y : Coloured N P.E} (hstate : x.1 = y.1)
    (hsmooth : ∀ a, (∀ i, braidThree l i ≠ a) → (x.1 (P.split (.inr a)) : ℕ) = 0)
    (hout : ∀ p, IsOuterPiece P.E p → pigments x p = pigments y p) :
    AgreeAway P.E l (fun i => P.split (.inr (braidThree l i))) x y := by
  have hrim : ∀ i, pigments x (rimPiece P i) = pigments y (rimPiece P i) := fun i => by
    obtain ⟨p, hp, h⟩ := exists_outer_rim P i
    rw [h, h, hout p hp]
  have r₀ : pigments x (P.E.entryPiece (P.split (.inr 0), true)) =
      pigments y (P.E.entryPiece (P.split (.inr 0), true)) := hrim 0
  have r₁ : pigments x (P.E.entryPiece (P.split (.inr 0), false)) =
      pigments y (P.E.entryPiece (P.split (.inr 0), false)) := hrim 1
  have r₂ : pigments x (P.E.entryPiece (P.split (.inr 1), false)) =
      pigments y (P.E.entryPiece (P.split (.inr 1), false)) := hrim 2
  have r₃ : pigments x (P.E.exitPiece (P.split (.inr 2), false)) =
      pigments y (P.E.exitPiece (P.split (.inr 2), false)) := hrim 3
  have hsm : ∀ (z : Coloured N P.E), z.1 = x.1 → ∀ a, (∀ i, braidThree l i ≠ a) → ∀ b,
      pigments z (P.E.entryPiece (P.split (.inr a), b)) =
        pigments z (P.E.exitPiece (P.split (.inr a), !b)) := fun z hz a ha b =>
    ends_of_smooth P.uncoloured z _ b (by rw [hz]; exact hsmooth a ha)
  have arc : ∀ (p q : Fin 5 × Bool) (n : Fin 13),
      Lattice.innerNode (origin p.1) (bif p.2 then 2 else 3) = (links.getD n (0, 0)).1 →
      Lattice.innerNode (origin q.1) (bif q.2 then 0 else 1) = (links.getD n (0, 0)).2 →
      ∀ z : Coloured N P.E, pigments z (P.E.entryPiece (P.split (.inr q.1), q.2)) =
        pigments z (P.E.exitPiece (P.split (.inr p.1), p.2)) := fun p q n hp hq z => by
    have h := (isPieceColouring_pigments z).entryPiece_arcEnd (P.E.isThinning_pieceThickness z.1)
      (P.split (.inr p.1), p.2)
    rwa [(arc_link P.inside P.fits hp hq).1] at h
  have h₄ : ∀ a b, (∀ i, braidThree l i ≠ a) → a = 4 →
      pigments x (P.E.exitPiece (P.split (.inr 3), b)) =
        pigments y (P.E.exitPiece (P.split (.inr 3), b)) := fun a b ha h4 => by
    subst h4
    have e : ∀ z : Coloured N P.E, z.1 = x.1 →
        pigments z (P.E.exitPiece (P.split (.inr 3), b)) =
          pigments z (P.E.exitPiece (P.split (.inr 4), b)) := fun z hz => by
      cases b
      · rw [← arc (3, false) (4, true) 5 (by decide) (by decide) z, hsm z hz 4 ha]; rfl
      · rw [← arc (3, true) (4, false) 6 (by decide) (by decide) z, hsm z hz 4 ha]; rfl
    rw [e x rfl, e y hstate.symm]
    cases b
    · exact hrim 4
    · exact hrim 5
  have ha₄ : ∀ i, braidThree l i ≠ 4 := by cases l <;> decide
  have hne : ∀ a, (∀ i, braidThree l i ≠ a) → ∀ {b},
      pigments x (P.E.exitPiece (P.split (.inr a), b)) =
        pigments y (P.E.exitPiece (P.split (.inr a), b)) := by
    intro a ha b
    have key : ∀ l (a : Fin 5), (∀ i, braidThree l i ≠ a) → a = 4 ∨ a = 3 ∧ l = true ∨ a = 0 ∧
        l = false := by decide
    rcases key l a ha with rfl | ⟨rfl, -⟩ | ⟨rfl, -⟩
    · cases b
      · exact hrim 4
      · exact hrim 5
    · exact h₄ 4 b ha₄ rfl
    · have e := fun z (hz : z.1 = x.1) => hsm z hz 0 ha (!b)
      simp only [Bool.not_not] at e
      rw [← e x rfl, ← e y hstate.symm]
      cases b
      exacts [r₀, r₁]
  refine ⟨hstate, fun hexit p hp => ?_, ?_, ?_, ?_, ?_⟩
  · have hall : ∀ a b, pigments x (P.E.exitPiece (P.split (.inr a), b)) =
        pigments y (P.E.exitPiece (P.split (.inr a), b)) := fun a b => by
      by_cases ha : ∃ i, braidThree l i = a
      · obtain ⟨i, rfl⟩ := ha
        exact hexit i b
      · exact hne a (fun i hi => ha ⟨i, hi⟩)
    by_cases hv : P.E.IsValidPiece p
    swap
    · have h0 : ∀ z : Coloured N P.E, pigments z p = ∅ := fun z =>
        (isPieceColouring_pigments z).eq_empty
          (by_contra fun h => hv (P.E.isValidPiece_of_present h))
      rw [h0, h0]
    by_cases ho : IsOuterPiece P.E p
    · exact hout p ho
    rw [IsOuterPiece, not_or, not_not, not_not] at ho
    obtain ⟨-, ht, hh, ⟨a, j, rfl, rfl⟩ | ⟨n, e, rfl, rfl⟩⟩ := P.inner_cases hv ho.1 ho.2
    · have ha : ∀ i, braidThree l i ≠ a := fun i hi => hp i j (by simp [hi])
      refine pigments_eq_of_ends P.uncoloured hstate _ (fun b => ⟨?_, hall a b⟩) j
      rw [hsm x rfl a ha, hsm y hstate.symm a ha, hall]
    · exact pigments_link_eq P hrim hall (fun c => hv e rfl c) ht hh
  · intro b
    cases l
    · cases b
      · exact r₂
      · have h := fun z => arc (0, true) (1, true) 10 (by decide) (by decide) z
        exact (h x).trans ((hne 0 (by decide)).trans (h y).symm)
    · cases b
      exacts [r₁, r₀]
  · cases l
    · have h := fun z => arc (0, false) (2, true) 3 (by decide) (by decide) z
      exact (h x).trans ((hne 0 (by decide)).trans (h y).symm)
    · exact r₂
  · cases l
    · exact r₃
    · have h := fun z => arc (1, true) (3, false) 4 (by decide) (by decide) z
      show pigments x (P.E.exitPiece (P.split (.inr 1), true)) =
        pigments y (P.E.exitPiece (P.split (.inr 1), true))
      rw [← h, ← h, hsm x rfl 3 (by decide), hsm y hstate.symm 3 (by decide)]
      exact hne 3 (by decide)
  · intro b
    cases l
    · exact h₄ 4 b ha₄ rfl
    · cases b
      · exact r₃
      · have h := fun z => arc (2, true) (3, true) 12 (by decide) (by decide) z
        show pigments x (P.E.exitPiece (P.split (.inr 2), true)) =
          pigments y (P.E.exitPiece (P.split (.inr 2), true))
        rw [← h, ← h, hsm x rfl 3 (by decide), hsm y hstate.symm 3 (by decide)]
        exact hne 3 (by decide)

end Rim

end FurtherProofs.LasagnaBraid

end
