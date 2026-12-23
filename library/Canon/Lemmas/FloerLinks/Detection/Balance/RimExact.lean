/-
The rim shift keeps the exactness on the cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.PatchFrame
import Canon.Lemmas.FloerLinks.Detection.Balance.RimSpot

/-!
# Rim shifts keep exactness

In the coordinates of a spot a rim shift gives two cubes the middle colour, and the patch round
them is exact for either order of the colours (`FloerLinks.Detection.rimPatch_table`).  So
exactness on the cubes passes to the redrawn squares on both sides
(`FloerLinks.Detection.IsRimSpot.isCubeExact_shift`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The sides of squares between ordered colours, the smaller one on the negative side. -/
def orderedSides (col : Vertex → Fin 3) (x y : Vertex) : Option Vertex :=
  if col x = col y then none else some (if col x < col y then x else y)

/-- The cubes of a rim shift in the coordinates of its spot. -/
def rimModel : List Vertex := [⟨0, 0, 0⟩, ⟨1, 0, 0⟩]

/-- The changed pairs of a rim shift in the coordinates of its spot. -/
def rimPairs : List (Vertex × Vertex) :=
  (pairsAmong (patchCubes ⟨2, 1, 1⟩) (inPatch ⟨2, 1, 1⟩)).filter fun q =>
    rimModel.contains q.1 || rimModel.contains q.2

/-- The colours after a rim shift in the coordinates of its spot. -/
def rimModelColour (low mixed : Bool) (d : Vertex) : Fin 3 :=
  if rimModel.contains d then 1 else rimColour low mixed (d.x, d.y, d.z)

/-- The patch of a rim shift is exact, for either colour at it and either parity. -/
theorem rimPatch_table : ∀ e ∈ [(0 : ℤ), 1], ∀ low mixed : Bool,
    IsExactPatch e ⟨2, 1, 1⟩ rimPairs rimModel none
      (orderedSides fun d => rimColour low mixed (d.x, d.y, d.z))
      (orderedSides (rimModelColour low mixed)) := by
  decide +kernel

/-- Every vertex of the patch of a rim shift is a corner of one of its cubes. -/
theorem rimModel_corners : ∀ i ∈ intervalList 0 3, ∀ j ∈ intervalList 0 2, ∀ k ∈ intervalList 0 2,
    ∃ c ∈ rimModel, (⟨i, j, k⟩ : Vertex) ∈ cornerList c := by
  decide

/-- The colours seen from a side: the other sign reverses their order. -/
def sideColour (ε : ℤˣ) (a : Fin 3) : Fin 3 := if ε = 1 then a else a.rev

/-- The colours of a rim seen from a side are those of a rim. -/
theorem sideColour_rimColour (ε : ℤˣ) (low mixed : Bool) (x : ℤ × ℤ × ℤ) :
    sideColour ε (rimColour low mixed x) = rimColour (low != decide (ε = -1)) mixed x := by
  rcases Int.units_eq_one_or ε with rfl | rfl <;> cases low <;> cases mixed <;>
    simp [sideColour, rimColour] <;> split_ifs <;> rfl

/-- The axis of a spot is not the plane towards the double quarter. -/
theorem RimSpot.axis_ne (F : RimSpot) : F.axis ≠ F.doublePlane := by
  obtain ⟨_, p, q, h, _⟩ := F
  cases p <;> cases q <;> simp [RimSpot.axis, thirdPlane] at h ⊢

/-- The coordinates of a placed cube of the patch of a spot. -/
theorem RimSpot.localCube_frameCube (F : RimSpot) (c : Vertex) :
    F.localCube (frameCube F.start F.axis F.doublePlane F.offDouble F.offSingle c) =
      (c.x, c.y, c.z) := by
  obtain ⟨⟨x, y, z⟩, p, q, h, σ, ρ, _⟩ := F
  cases p <;> cases q <;> first
    | exact absurd rfl h
    | (cases σ <;> cases ρ <;>
        simp [RimSpot.localCube, RimSpot.axis, thirdPlane, frameCube, placeAxes, planeCoords,
          relativeTo, orientedCoord, Vertex.translate])

variable {lo hi : Vertex} {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {F : RimSpot}
  {m m' : ℕ}

/-- The placed cubes of a rim shift. -/
theorem RimSpot.frameCube_mem_cubes {c : Vertex} :
    frameCube F.start F.axis F.doublePlane F.offDouble F.offSingle c ∈ F.cubes ↔
      c ∈ rimModel := by
  rw [RimSpot.mem_cubes, F.localCube_frameCube]
  obtain ⟨x, y, z⟩ := c
  simp [rimModel, Vertex.ext_iff]
  omega

/-- **A rim shift keeps exactness on either side.** -/
theorem IsRimSpot.isCubeExact_shift (h : IsRimSpot X τ lev F m m')
    (hroom : ∀ v ∈ cubeVertices F.cubes, ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (ε : ℤˣ) {neg neg' : Square → Bool} (hneg : ∀ s ∈ X, neg s = s.negSide (ε * τ s))
    (hneg' : ∀ s ∈ recolouredSquares X F.movedColour (cubeVertices F.cubes),
      neg' s = s.negSide (ε * recolouredSign τ F.movedColour (cubeVertices F.cubes) s))
    (hexact : IsCubeExact lo hi (X : Set Square) neg) :
    IsCubeExact lo hi
      (recolouredSquares X F.movedColour (cubeVertices F.cubes) : Set Square) neg' := by
  set W := cubeVertices F.cubes
  set f := frameCube F.start F.axis F.doublePlane F.offDouble F.offSingle
  set g := frameVertex F.start F.axis F.doublePlane F.offDouble F.offSingle
  have hmap : IsPatchMap F.start.level f g :=
    isPatchMap_frame F.start F.axis_ne F.offDouble F.offSingle
  set low := F.low != decide (ε = -1)
  have hold : ∀ z, sideColour ε (F.colour (f z)) = rimColour low F.mixed (z.x, z.y, z.z) :=
    fun z => by rw [RimSpot.colour, F.localCube_frameCube, sideColour_rimColour]
  have hnew : ∀ z, sideColour ε (F.movedColour (f z)) = rimModelColour low F.mixed z := fun z => by
    by_cases hz : z ∈ rimModel
    · rw [RimSpot.movedColour, if_pos (RimSpot.frameCube_mem_cubes.2 hz), rimModelColour,
        if_pos (List.contains_iff_mem.2 hz)]
      rcases Int.units_eq_one_or ε with rfl | rfl <;> decide
    · rw [RimSpot.movedColour, if_neg (mt RimSpot.frameCube_mem_cubes.1 hz), rimModelColour,
        if_neg (mt List.contains_iff_mem.1 hz), hold]
  -- between two colours the smaller one is negative, seen from either side
  have hsides : ∀ {sheets : Set Square} {nside : Square → Bool} {t : Square → ℤˣ}
      {col : Vertex → Fin 3} {model : Vertex → Fin 3} {x y : Vertex} {s : Square} {σ : Bool},
      (∀ z, sideColour ε (col (f z)) = model z) → s.cubeOn σ = f y → s.cubeOn (!σ) = f x →
      (s ∈ sheets ↔ col (s.cubeOn true) ≠ col (s.cubeOn false)) →
      (s ∈ sheets → nside s = s.negSide (ε * t s) ∧
        col (s.cubeOn (s.negSide (t s))) < col (s.cubeOn (!s.negSide (t s)))) →
      (s ∈ sheets ↔ orderedSides model x y ≠ none) ∧
        ∀ d, orderedSides model x y = some d → s.cubeOn (nside s) = f d := by
    intro sheets nside t col model x y s σ hcol hy hx hs hlt
    have hinj : ∀ a a' : Fin 3, sideColour ε a = sideColour ε a' ↔ a = a' := fun a a' => by
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [sideColour, Fin.rev_inj]
    have hne : s ∈ sheets ↔ model x ≠ model y := by
      rw [hs, ← hcol x, ← hcol y, ne_eq, ne_eq, hinj]
      cases σ <;> simp only [Bool.not_true, Bool.not_false] at hx <;> rw [hy, hx]
      exact ⟨fun h e => h e.symm, fun h e => h e.symm⟩
    refine ⟨hne.trans (by simp [orderedSides]), fun d hd => ?_⟩
    have hxy : model x ≠ model y := fun e => by simp [orderedSides, e] at hd
    simp only [orderedSides, if_neg hxy, Option.some.injEq] at hd
    obtain ⟨hn, hl⟩ := hlt (hne.2 hxy)
    have hl' : sideColour ε (col (s.cubeOn (nside s))) <
        sideColour ε (col (s.cubeOn (!nside s))) := by
      rw [hn]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa [sideColour] using hl
      · rw [neg_one_mul, negSide_neg, Bool.not_not]
        simp only [sideColour, show (-1 : ℤˣ) ≠ 1 by decide, if_false]
        exact Fin.rev_lt_rev.2 hl
    rcases Bool.eq_or_eq_not (nside s) σ with e | e <;> rw [e] at hl' ⊢
    · rw [hy, hx, hcol, hcol] at hl'
      rw [hy, ← hd, if_neg hl'.asymm]
    · rw [Bool.not_not, hy, hx, hcol, hcol] at hl'
      rw [hx, ← hd, if_pos hl']
  -- the vertices of the patch are corners of the moved cubes
  have hcorner : ∀ v : Vertex, 0 ≤ v.x → v.x ≤ 2 → 0 ≤ v.y → v.y ≤ 1 → 0 ≤ v.z → v.z ≤ 1 →
      g v ∈ W := by
    rintro ⟨i, j, k⟩ h₁ h₂ h₃ h₄ h₅ h₆
    have hmem : ∀ {t : ℤ} {N : ℕ}, 0 ≤ t → t < N → t ∈ intervalList 0 N := fun {t N} h₁ h₂ => by
      simp only [intervalList, List.mem_map, List.mem_range]
      exact ⟨t.toNat, by omega, by omega⟩
    obtain ⟨c, hc, hv⟩ := rimModel_corners i (hmem h₁ (by simp at h₂ ⊢; omega)) j
      (hmem h₃ (by simp at h₄ ⊢; omega)) k (hmem h₅ (by simp at h₆ ⊢; omega))
    exact mem_cubeVertices_of_hasCorner (RimSpot.frameCube_mem_cubes.2 hc)
      ((hmap.hasCorner c _).2 (mem_cornerList.1 hv))
  have hnear : ∀ {x y : Vertex}, inPatch ⟨2, 1, 1⟩ x → inPatch ⟨2, 1, 1⟩ y → y ∈ nextCubes x →
      ∀ {s : Square} {σ : Bool}, s.cubeOn σ = f y → s.cubeOn (!σ) = f x →
        ∃ v ∈ W, v ∈ squareVertices s := by
    intro x y hx hy hxy s σ h₁ h₂
    obtain ⟨v, hxv, hyv, i₁, i₂, i₃, i₄, i₅, i₆⟩ :=
      exists_common_corner (size := ⟨2, 1, 1⟩) (by simp) hx hy hxy
    refine ⟨_, hcorner v i₁ i₂ i₃ i₄ i₅ i₆, mem_squareVertices.2 ?_⟩
    have hy' : HasCorner (s.cubeOn σ) (g v) := h₁ ▸ (hmap.hasCorner y v).2 hyv
    have hx' : HasCorner (s.cubeOn (!σ)) (g v) := h₂ ▸ (hmap.hasCorner x v).2 hxv
    cases σ
    exacts [s.vertex_of_hasCorner hx' hy', s.vertex_of_hasCorner hy' hx']
  have hpar : F.start.level % 2 = 0 ∨ F.start.level % 2 = 1 := Int.emod_two_eq _
  have hpatch := (rimPatch_table (F.start.level % 2) (by simpa using hpar) low F.mixed).congr_level
    (e' := F.start.level) (Int.emod_emod_of_dvd _ (dvd_refl 2))
  have hrec := h.recolour
  refine isCubeExact_of_patch (size := ⟨2, 1, 1⟩) hmap (by simp) hpatch
    (fun v h₁ h₂ h₃ h₄ h₅ h₆ x hxv => ?_) (fun x y hx hy hxy s σ hsy hsx => ?_)
    (fun x y hx hy hxy s σ hsy hsx => ?_) (fun s _ hC => ?_) hexact
  · obtain ⟨o, ho⟩ := Lattice.exists_eq_octantCube (c := f x) (v := g v) fun r => by
      obtain ⟨g₁, g₂, g₃⟩ : HasCorner (f x) (g v) := (hmap.hasCorner x v).2 hxv
      cases r <;> simp only [Lattice.normalCoord] <;> omega
    rw [ho]
    exact hroom _ (hcorner v h₁ h₂ h₃ h₄ h₅ h₆) o
  · have hv := hnear hx hy hxy hsy hsx
    exact hsides (t := τ) hold hsy hsx (h s hv).1 fun hs => ⟨hneg s hs, ((h s hv).2 hs).1⟩
  · have hv := hnear hx hy hxy hsy hsx
    exact hsides (t := recolouredSign τ F.movedColour W) hnew hsy hsx (hrec s hv).1 fun hs =>
      ⟨hneg' s hs, ((hrec s hv).2 hs).1⟩
  · have hoff : ∀ up, s.cubeOn up ∉ F.cubes := fun up hK => by
      obtain ⟨c, hc⟩ := hmap.surjective (s.cubeOn up)
      obtain ⟨d, hd⟩ := hmap.surjective (s.cubeOn (!up))
      obtain ⟨hM₁, hM₂⟩ := hpatch.2.1 c (RimSpot.frameCube_mem_cubes.1 (hc ▸ hK))
      rcases (hmap.adjacent c d).1 ⟨s, up, hc.symm, hd.symm⟩ with hh | hh
      · exact hC ⟨(c, d), hM₁ d hh, !up, hd.symm, by rw [Bool.not_not]; exact hc.symm⟩
      · refine hC ⟨(d, c), hM₂ d ?_, up, hc.symm, hd.symm⟩
        obtain ⟨i, j, k⟩ := c
        obtain ⟨x, y, z⟩ := d
        simp [nextCubes, prevCubes, Vertex.ext_iff] at hh ⊢
        omega
    have hcol : ∀ up, F.movedColour (s.cubeOn up) = F.colour (s.cubeOn up) := fun up =>
      if_neg (hoff up)
    by_cases hsub : squareVertices s ⊆ W
    · have hv : ∃ v ∈ W, v ∈ squareVertices s :=
        ⟨s.base, hsub (mem_squareVertices.2 (.inl rfl)), mem_squareVertices.2 (.inl rfl)⟩
      obtain ⟨h₁, h₂⟩ := h s hv
      obtain ⟨k₁, k₂⟩ := hrec s hv
      have e₁ : s ∈ recolouredSquares X F.movedColour W ↔ s ∈ X := by rw [k₁, h₁, hcol, hcol]
      refine ⟨e₁, fun hs => ?_⟩
      have hs' := e₁.2 hs
      have l₁ := (h₂ hs).1
      have l₂ := (k₂ hs').1
      rw [hcol, hcol] at l₂
      have hside : s.negSide (recolouredSign τ F.movedColour W s) = s.negSide (τ s) := by
        revert l₁ l₂
        cases s.negSide (τ s) <;> cases s.negSide (recolouredSign τ F.movedColour W s) <;>
          simp only [Bool.not_true, Bool.not_false] <;> intro l₁ l₂ <;>
          first | trivial | exact absurd l₂ l₁.asymm
      rw [hneg' s hs', hneg s hs]
      rcases Int.units_eq_one_or ε with rfl | rfl
      · simpa using hside
      · simp only [neg_one_mul, negSide_neg, hside]
    · have e₁ : s ∈ recolouredSquares X F.movedColour W ↔ s ∈ X := by
        rw [mem_recolouredSquares, if_neg hsub]
      exact ⟨e₁, fun hs => by rw [hneg' s (e₁.2 hs), hneg s hs, recolouredSign, if_neg hsub]⟩

end FloerLinks.Detection
