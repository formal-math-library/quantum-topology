/-
Entries of maps made of pieces in all placed diagrams, at colourings with the same pigments inside.
-/
import Canon.Lemmas.FloerLinks.Locality.Copies
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.SwitchedCube

/-!
# Entries in placed diagrams

A map between two corners of the cubes of a third move, given by one list of pieces in all placed
diagrams, has an entry at every pair of colourings.  The entries of one diagram are those of any
other at copies of the colourings, up to a factor that does not depend on the map.  So an entry
vanishes in every placed diagram if it does in one.

* `KhovanovStudies.LasagnaBraid.exists_placed_ratio`: **one factor between copies.**
* `KhovanovStudies.LasagnaBraid.mapEntries_eq_zero_of_copy`: **entries vanish with those of a copy.**

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.BraidCorner GlFoam.BraidModel FoamCat
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep FloerLinks.Locality
open FloerLinks.RootValue

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {P P' : Placed} {l l' : Bool} {o : Fin P.m → Fin 2} {o' : Fin P'.m → Fin 2}
  {x y : BraidCorner}

/-- The state of a corner. -/
abbrev placedState (P : Placed) (l : Bool) (o : Fin P.m → Fin 2) (x : BraidCorner) : P.E.State :=
  splitState P.uncoloured P.split (o, x.choice (braidThree l))

/-- A placed diagram agrees with itself outside the disc. -/
theorem agreeOutside_placed (P : Placed) : AgreeOutside P.E P.E disc P.m :=
  ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _, nonempty_interior_disc, P.uncoloured,
    P.uncoloured, P.fits, P.fits, rfl, fun c c' h _ => by
      rw [Fin.ext h]
      exact ⟨rfl, rfl, rfl, rfl⟩⟩

/-- The choices at the crossings of a corner. -/
theorem val_placedState (P : Placed) (l : Bool) (o : Fin P.m → Fin 2) (x : BraidCorner) :
    (∀ i, (placedState P l o x (P.split (.inl i)) : ℕ) = o i) ∧
      ∀ i, (placedState P l o x (P.split (.inr i)) : ℕ) = x.choice (braidThree l) i :=
  ⟨fun i => val_splitState P.uncoloured P.split _ (.inl i),
    fun i => val_splitState P.uncoloured P.split _ (.inr i)⟩

/-- Corners over two outer choices make the same choices inside. -/
theorem innerState_placedState (P P' : Placed) (l : Bool) (o : Fin P.m → Fin 2)
    (o' : Fin P'.m → Fin 2) (x : BraidCorner) (i : ℕ) :
    innerState P.E P.m (placedState P l o x) i =
      innerState P'.E P'.m (placedState P' l o' x) i := by
  have key : ∀ (Q : Placed) (q : Fin Q.m → Fin 2), innerState Q.E Q.m (placedState Q l q x) i =
      if h : i < 5 then (x.choice (braidThree l) ⟨i, h⟩ : ℕ) else 0 := fun Q q => by
    have hn : Q.E.numCrossings = Q.m + 5 := numCrossings_inside Q.inside
    by_cases h : i < 5
    · rw [dif_pos h, innerState, dif_pos (by omega)]
      exact (val_placedState Q l q x).2 ⟨i, h⟩
    · rw [dif_neg h, innerState, dif_neg (by omega)]
  rw [key, key]

/-- A state with the outer and the inner choices of a corner is that of the corner. -/
theorem eq_placedState {r : P.E.State} (ho : SameOuter P.E P.E P.m (placedState P l o x) r)
    (hi : ∀ i, innerState P.E P.m (placedState P l' o y) i = innerState P.E P.m r i) :
    r = placedState P l' o y := by
  refine funext fun c => Fin.ext ?_
  obtain ⟨a | a, rfl⟩ := P.split.surjective c
  · rw [(val_placedState P l' o y).1, ← (val_placedState P l o x).1]
    exact (ho _ _ rfl a.2).symm
  · have h := hi a
    have hlt : P.m + (a : ℕ) < P.E.numCrossings := (P.split (.inr a)).2
    rw [innerState, innerState, dif_pos hlt, dif_pos hlt] at h
    exact h.symm

/-- The entries of a sum of pieces are those of their list. -/
theorem exists_entries_of_isPieceSum {D D' : DrawnDiagram} {r : D.State} {r' : D'.State}
    {U : Set (ℝ × ℝ)} {L : List (LocalTerm N)}
    {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution r')}
    (h : IsPieceSum U L φ) : ∃ W : Fin L.length → FoamBetween (D.resolution r) (D'.resolution r'),
      (∀ k, (L.get k).IsRealizedBy U (W k)) ∧
        mapEntries φ = fun γ γ' => listMatrix L W γ.1 γ'.1 := by
  classical
  obtain ⟨-, W, hW, rfl⟩ := h
  refine ⟨W, hW, mapEntries_eq_listMatrix fun v => ?_⟩
  rw [LinearMap.sum_apply, map_sum, listMatrix, Matrix.vecMul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [LinearMap.smul_apply, map_smul, stateVector_foamMap, Matrix.vecMul_smul, algebraMap_smul]

/-- Corners over one outer choice make the same choices outside. -/
theorem sameOuter_placedState (P : Placed) (l l' : Bool) (o : Fin P.m → Fin 2) (x y : BraidCorner) :
    SameOuter P.E P.E P.m (placedState P l o x) (placedState P l' o y) := fun c c' e hc => by
  obtain rfl := Fin.ext e
  obtain ⟨a | a, rfl⟩ := P.split.surjective c
  · rw [(val_placedState P l o x).1, (val_placedState P l' o y).1]
  · exact absurd hc (by rw [val_splitInside_inr]; omega)

/-- Two placed diagrams are the same inside the disc. -/
theorem sameInside_placed (P P' : Placed) : SameInside P.E P'.E disc P.m P'.m :=
  TangleMaps.sameInside_trans (sameInside_symm P.inside) P'.inside

/-- **Colourings have copies together:** if two colourings of corners agree outside the disc, a
colouring in another placed diagram with the pigments of the first inside has one beside it with
those of the second. -/
theorem exists_placed_copy {γ : {γ // γ ∈ (P.E.resolution (placedState P l o x)).colourings N}}
    {δ : {γ // γ ∈ (P.E.resolution (placedState P l' o y)).colourings N}}
    (hout : SameOuterColours disc γ.1 δ.1)
    {γ' : {γ // γ ∈ (P'.E.resolution (placedState P' l o' x)).colourings N}}
    (h : SameInnerColours disc γ.1 γ'.1) :
    ∃ δ' : {γ // γ ∈ (P'.E.resolution (placedState P' l' o' y)).colourings N},
      SameInnerColours disc δ.1 δ'.1 ∧ SameOuterColours disc γ'.1 δ'.1 := by
  obtain ⟨⟨r, δ'⟩, ho', hc', hcy⟩ := exists_copy_beside (agreeOutside_placed P)
    (agreeOutside_placed P') (sameInside_placed P P') (sameInside_placed P P')
    (x₀ := (⟨_, γ⟩ : Coloured N P.E)) (y₀ := ⟨_, δ⟩) (x := (⟨_, γ'⟩ : Coloured N P'.E))
    (sameOuter_placedState P l l' o x y) hout ⟨innerState_placedState P P' l o o' x, h⟩
  obtain rfl := eq_placedState (l' := l') (y := y) ho' fun i =>
    (innerState_placedState P' P l' o' o y i).trans (hcy.1 i)
  exact ⟨δ', hcy.2, hc'⟩

/-- **One factor between copies** for all maps made of pieces in all placed diagrams. -/
theorem exists_placed_ratio {γ : {γ // γ ∈ (P.E.resolution (placedState P l o x)).colourings N}}
    {δ : {γ // γ ∈ (P.E.resolution (placedState P l' o y)).colourings N}}
    (hout : SameOuterColours disc γ.1 δ.1)
    {γ' : {γ // γ ∈ (P'.E.resolution (placedState P' l o' x)).colourings N}}
    {δ' : {γ // γ ∈ (P'.E.resolution (placedState P' l' o' y)).colourings N}}
    (hout' : SameOuterColours disc γ'.1 δ'.1) (hγ : SameInnerColours disc γ.1 γ'.1)
    (hδ : SameInnerColours disc δ.1 δ'.1) :
    ∃ κ, ∀ φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y,
      HasTerms φ → mapEntries (φ P' o') γ' δ' = κ * mapEntries (φ P o) γ δ := by
  obtain ⟨κ, hκ⟩ := exists_pieces_ratio (agreeOutside_placed P) (agreeOutside_placed P')
    (sameInside_placed P P') (sameInside_placed P P') (x₀ := (⟨_, γ⟩ : Coloured N P.E))
    (y₀ := ⟨_, δ⟩) (x := (⟨_, γ'⟩ : Coloured N P'.E)) (y := ⟨_, δ'⟩)
    (sameOuter_placedState P l l' o x y) hout (sameOuter_placedState P' l l' o' x y) hout'
    ⟨innerState_placedState P P' l o o' x, hγ⟩ ⟨innerState_placedState P P' l' o o' y, hδ⟩
  refine ⟨κ, fun φ ⟨_, _, L, hL⟩ => ?_⟩
  obtain ⟨W, hW, eW⟩ := exists_entries_of_isPieceSum (hL P o)
  obtain ⟨V, hV, eV⟩ := exists_entries_of_isPieceSum (hL P' o')
  rw [eW, eV]
  exact hκ L W V hW hV

variable {φ : ∀ (P : Placed) o, PlacedSpace P N l o x →ₗ[SymPoly N ℤ] PlacedSpace P N l' o y}

/-- An entry that is not zero joins colourings that agree outside the disc. -/
theorem sameOuterColours_of_mapEntries_ne_zero (hφ : HasTerms φ)
    {γ : {γ // γ ∈ (P.E.resolution (placedState P l o x)).colourings N}}
    {δ : {γ // γ ∈ (P.E.resolution (placedState P l' o y)).colourings N}}
    (h : mapEntries (φ P o) γ δ ≠ 0) : SameOuterColours disc γ.1 δ.1 := by
  obtain ⟨-, -, L, hL⟩ := hφ
  obtain ⟨W, hW, eW⟩ := exists_entries_of_isPieceSum (hL P o)
  rw [eW] at h
  exact (colours_of_listMatrix_ne_zero (strictConvex_roundDisc _ _)
    (isCompact_roundDisc _ _).isClosed hW h).2.2

/-- **An entry vanishes with those of a copy:** if in one placed diagram all entries out of a
colouring are zero, so they are in every other out of a colouring with the same pigments inside. -/
theorem mapEntries_eq_zero_of_copy (hφ : HasTerms φ)
    {γ : {γ // γ ∈ (P.E.resolution (placedState P l o x)).colourings N}}
    {γ' : {γ // γ ∈ (P'.E.resolution (placedState P' l o' x)).colourings N}}
    (h : SameInnerColours disc γ.1 γ'.1) (h₀ : ∀ δ', mapEntries (φ P' o') γ' δ' = 0)
    (δ : {γ // γ ∈ (P.E.resolution (placedState P l' o y)).colourings N}) :
    mapEntries (φ P o) γ δ = 0 := by
  by_contra hne
  have hout := sameOuterColours_of_mapEntries_ne_zero hφ hne
  obtain ⟨δ', hδ, hout'⟩ := exists_placed_copy hout h
  obtain ⟨κ, hκ⟩ := exists_placed_ratio hout' hout h.symm hδ.symm
  exact hne ((hκ φ hφ).trans (by rw [h₀, mul_zero]))

end KhovanovStudies.LasagnaBraid

end
