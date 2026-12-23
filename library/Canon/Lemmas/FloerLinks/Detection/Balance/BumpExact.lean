/-
A bump on a flat spot keeps the exactness on the cubes.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Bump
import Canon.Lemmas.FloerLinks.Detection.Balance.PatchFrame

/-!
# Bumps keep exactness

In the coordinates of a spot a bump changes the colours of four cubes above the plane, and the
patch round them is exact for both colours on the negative sides
(`FloerLinks.Detection.bump_table`).  So exactness on the cubes passes to the bumped squares
on both sides (`FloerLinks.Detection.IsFlatSpot.isCubeExact_bump`), and a bump keeps a chain
sampled (`FloerLinks.Detection.IsSampledChain.bump_of_flat`).
-/

open Grid.Cubical

namespace FloerLinks.Detection

/-- The sides of squares between two colours, `b` the colour of the negative ones. -/
def colourSides (col : Vertex → Bool) (b : Bool) (x y : Vertex) : Option Vertex :=
  if col x = col y then none else some (if col x = b then x else y)

/-- The cubes of a bump in the coordinates of its spot. -/
def blockModel : List Vertex := [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨1, 1, 0⟩]

/-- The changed pairs of a bump in the coordinates of its spot. -/
def blockPairs : List (Vertex × Vertex) :=
  (pairsAmong (patchCubes ⟨2, 2, 1⟩) (inPatch ⟨2, 2, 1⟩)).filter fun q =>
    blockModel.contains q.1 || blockModel.contains q.2

/-- The patch of a bump is exact, either colour on the negative sides and either parity. -/
theorem bump_table :
    ∀ e ∈ [(0 : ℤ), 1], ∀ b : Bool, IsExactPatch e ⟨2, 2, 1⟩ blockPairs blockModel
      (if b then none else some ⟨0, 0, -1⟩) (colourSides (fun d => decide (d.z < 0)) b)
      (colourSides (fun d => decide (d.z < 0) || blockModel.contains d) b) := by
  decide +kernel

/-- Every vertex of the patch of a bump is a corner of one of its cubes. -/
theorem blockModel_corners : ∀ i ∈ intervalList 0 3, ∀ j ∈ intervalList 0 3, ∀ k ∈ intervalList 0 2,
    ∃ c ∈ blockModel, (⟨i, j, k⟩ : Vertex) ∈ cornerList c := by
  decide

/-- The plane normal to the first coordinate of a plane. -/
def firstAxis : Plane → Plane
  | .xy => .yz
  | .xz => .yz
  | .yz => .xz

/-- The plane normal to the second coordinate of a plane. -/
def secondAxis : Plane → Plane
  | .xy => .xz
  | .xz => .xy
  | .yz => .xy

/-- The two axes of a plane are different. -/
theorem firstAxis_ne (p : Plane) : firstAxis p ≠ secondAxis p := by
  cases p <;> decide

/-- The coordinates of a placed cube of the patch of a bump. -/
theorem planeCoords_frameCube (s₀ : Square) (up : Bool) (c : Vertex) :
    planeCoords s₀.plane (relativeTo s₀.base
      (frameCube s₀.base (firstAxis s₀.plane) (secondAxis s₀.plane) true up c)) =
      (if up then c.z else -1 - c.z, c.x, c.y) := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s₀
  cases p <;>
    simp [planeCoords, relativeTo, frameCube, placeAxes, firstAxis, secondAxis, Vertex.translate]

variable {lo hi : Vertex} {X : Finset Square} {τ : Square → ℤˣ} {lev : Square → ℕ} {s₀ : Square}
  {up n : Bool} {m : ℕ}

/-- The placed cubes of the block of a bump. -/
theorem frameCube_mem_bumpCubes {c : Vertex} :
    frameCube s₀.base (firstAxis s₀.plane) (secondAxis s₀.plane) true up c ∈ bumpCubes s₀ up ↔
      c ∈ blockModel := by
  rw [mem_bumpCubes]
  simp only [inBlock, planeCoords_frameCube]
  obtain ⟨x, y, z⟩ := c
  cases up <;> simp [blockModel, Vertex.ext_iff] <;> omega

/-- The sides between two colours are those of a colouring of the patch equal to it up to one
exchange of the colours. -/
theorem colourSides_spec {s : Square} {sheets : Set Square} {neg : Square → Bool} {β a : Bool}
    {col : Vertex → Bool} {model : Vertex → Bool} {f : Vertex → Vertex} {x y : Vertex} {σ : Bool}
    (hcol : ∀ z, col (f z) = (model z != a)) (hy : s.cubeOn σ = f y) (hx : s.cubeOn (!σ) = f x)
    (hs : s ∈ sheets ↔ col (s.cubeOn true) ≠ col (s.cubeOn false))
    (hneg : s ∈ sheets → col (s.cubeOn (neg s)) = β) :
    (s ∈ sheets ↔ colourSides model (β != a) x y ≠ none) ∧
      ∀ d, colourSides model (β != a) x y = some d → s.cubeOn (neg s) = f d := by
  have hne : s ∈ sheets ↔ model x ≠ model y := by
    rw [hs]
    cases σ <;> simp only [Bool.not_true, Bool.not_false] at hx <;> rw [hy, hx, hcol, hcol] <;>
      cases model x <;> cases model y <;> cases a <;> decide
  refine ⟨hne.trans (by simp [colourSides]), fun d hd => ?_⟩
  have hxy : model x ≠ model y := fun e => by simp [colourSides, e] at hd
  simp only [colourSides, if_neg hxy, Option.some.injEq] at hd
  have hn := hneg (hne.2 hxy)
  rcases Bool.eq_or_eq_not (neg s) σ with e | e <;> rw [e] at hn ⊢
  · rw [hy, hcol] at hn
    rw [hy, ← hd]
    congr 1
    refine (if_neg fun h => hxy ?_).symm
    rw [h, ← hn]
    cases model y <;> cases a <;> decide
  · rw [hx, hcol] at hn
    rw [hx, ← hd]
    congr 1
    refine (if_pos ?_).symm
    rw [← hn]
    cases model x <;> cases a <;> decide

/-- **A bump keeps exactness on either side.** -/
theorem IsFlatSpot.isCubeExact_bump (h : IsFlatSpot X τ lev s₀ up n m)
    (hroom : ∀ v ∈ cubeVertices (bumpCubes s₀ up), ∀ o, IsBoxCube lo hi (Lattice.octantCube v o))
    (ε : ℤˣ) {neg neg' : Square → Bool} (hneg : ∀ s ∈ X, neg s = s.negSide (ε * τ s))
    (hneg' : ∀ s ∈ cubeMove X lev m (bumpCubes s₀ up),
      neg' s = s.negSide (ε * moveSign X τ (bumpCubes s₀ up) (decide (up = n)) s))
    (hexact : IsCubeExact lo hi (X : Set Square) neg) :
    IsCubeExact lo hi (cubeMove X lev m (bumpCubes s₀ up) : Set Square) neg' := by
  set p := firstAxis s₀.plane with hp
  set q := secondAxis s₀.plane with hq
  set f := frameCube s₀.base p q true up with hf
  have hmap := isPatchMap_frame s₀.base (firstAxis_ne s₀.plane) true up
  set a : Bool := decide (up = n) with ha
  set β : Bool := decide (ε = 1) with hβ
  -- the colour on the negative sides, for either sign
  have hsign : ∀ (col : Vertex → Bool) (s : Square) (t : ℤˣ),
      col (s.cubeOn true) ≠ col (s.cubeOn false) → col (s.cubeOn (s.negSide t)) = true →
        col (s.cubeOn (s.negSide (ε * t))) = β := by
    intro col s t hne ht
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa [β] using ht
    · rw [neg_one_mul, negSide_neg]
      revert hne ht
      cases s.negSide t <;> cases hT : col (s.cubeOn true) <;> cases hF : col (s.cubeOn false) <;>
        simp [β, hT, hF]
  have hold : ∀ z, flatSide s₀ n (f z) = (decide (z.z < 0) != a) := fun z => by
    simp only [flatSide, hf, hp, hq, planeCoords_frameCube]
    cases up <;> cases n <;> by_cases h0 : z.z < 0 <;> simp [a, h0] <;> omega
  have hnew : ∀ z, bumpedSide s₀.plane up n (relativeTo s₀.base (f z)) =
      ((decide (z.z < 0) || blockModel.contains z) != a) := fun z => by
    rw [bumpedSide_relativeTo, hold, List.contains_eq_mem]
    by_cases hz : z ∈ blockModel
    · have h0 : ¬ z.z < 0 := by
        simp [blockModel, Vertex.ext_iff] at hz
        omega
      simp [hf, hp, hq, frameCube_mem_bumpCubes, hz, h0]
    · simp [hf, hp, hq, frameCube_mem_bumpCubes, hz]
  -- the vertices of the patch are corners of the block
  have hcorner : ∀ v : Vertex, 0 ≤ v.x → v.x ≤ 2 → 0 ≤ v.y → v.y ≤ 2 → 0 ≤ v.z → v.z ≤ 1 →
      frameVertex s₀.base p q true up v ∈ cubeVertices (bumpCubes s₀ up) := by
    rintro ⟨i, j, k⟩ h₁ h₂ h₃ h₄ h₅ h₆
    have hmem : ∀ {t : ℤ} {N : ℕ}, 0 ≤ t → t < N → t ∈ intervalList 0 N := fun {t N} h₁ h₂ => by
      simp only [intervalList, List.mem_map, List.mem_range]
      exact ⟨t.toNat, by omega, by omega⟩
    obtain ⟨c, hc, hv⟩ := blockModel_corners i (hmem h₁ (by simp at h₂ ⊢; omega)) j
      (hmem h₃ (by simp at h₄ ⊢; omega)) k (hmem h₅ (by simp at h₆ ⊢; omega))
    exact mem_cubeVertices_of_hasCorner (frameCube_mem_bumpCubes.2 hc)
      ((hmap.hasCorner c _).2 (mem_cornerList.1 hv))
  have hnear : ∀ {x y : Vertex}, inPatch ⟨2, 2, 1⟩ x → inPatch ⟨2, 2, 1⟩ y → y ∈ nextCubes x →
      ∀ {s : Square} {σ : Bool}, s.cubeOn σ = f y → s.cubeOn (!σ) = f x →
        ∃ v ∈ cubeVertices (bumpCubes s₀ up), v ∈ squareVertices s := by
    intro x y hx hy hxy s σ h₁ h₂
    obtain ⟨v, hxv, hyv, i₁, i₂, i₃, i₄, i₅, i₆⟩ :=
      exists_common_corner (size := ⟨2, 2, 1⟩) (by simp) hx hy hxy
    refine ⟨_, hcorner v i₁ i₂ i₃ i₄ i₅ i₆, mem_squareVertices.2 ?_⟩
    have hy' : HasCorner (s.cubeOn σ) (frameVertex s₀.base p q true up v) :=
      h₁ ▸ (hmap.hasCorner y v).2 hyv
    have hx' : HasCorner (s.cubeOn (!σ)) (frameVertex s₀.base p q true up v) :=
      h₂ ▸ (hmap.hasCorner x v).2 hxv
    cases σ
    exacts [s.vertex_of_hasCorner hx' hy', s.vertex_of_hasCorner hy' hx']
  have hpar : s₀.base.level % 2 = 0 ∨ s₀.base.level % 2 = 1 := Int.emod_two_eq _
  have hpatch := (bump_table (s₀.base.level % 2) (by simpa using hpar) (β != a)).congr_level
    (e' := s₀.base.level) (Int.emod_emod_of_dvd _ (dvd_refl 2))
  refine isCubeExact_of_patch (size := ⟨2, 2, 1⟩) hmap (by simp) hpatch
    (fun v h₁ h₂ h₃ h₄ h₅ h₆ x hxv => ?_) (fun x y hx hy hxy s σ hsy hsx => ?_)
    (fun x y hx hy hxy s σ hsy hsx => ?_) (fun s _ hC => ?_) hexact
  · obtain ⟨o, ho⟩ := Lattice.exists_eq_octantCube
      (c := f x) (v := frameVertex s₀.base p q true up v) fun r => by
        obtain ⟨g₁, g₂, g₃⟩ : HasCorner (f x) (frameVertex s₀.base p q true up v) :=
          (hmap.hasCorner x v).2 hxv
        cases r <;> simp only [Lattice.normalCoord] <;> omega
    show IsBoxCube lo hi (f x)
    rw [ho]
    exact hroom _ (hcorner v h₁ h₂ h₃ h₄ h₅ h₆) o
  · have hv := hnear hx hy hxy hsy hsx
    obtain ⟨g₁, g₂⟩ := h.flatSide_iff hv
    refine colourSides_spec (col := flatSide s₀ n) hold hsy hsx g₁ fun hs => ?_
    rw [hneg s hs]
    refine hsign _ s _ (g₁.1 hs) ?_
    rw [((h s hv).2 hs).2]
    exact g₂ hs
  · have hv := hnear hx hy hxy hsy hsx
    refine colourSides_spec (col := fun d => bumpedSide s₀.plane up n (relativeTo s₀.base d)) hnew
      hsy hsx (h.mem_cubeMove_iff hv) fun hs => ?_
    rw [hneg' s hs]
    exact hsign (fun d => bumpedSide s₀.plane up n (relativeTo s₀.base d)) s _
      ((h.mem_cubeMove_iff hv).1 hs) (h.bumpedSide_negSide hv hs)
  · have hno : s ∉ outerFaces (bumpCubes s₀ up) := fun hf' => by
      obtain ⟨σ, hσ⟩ : ∃ σ, s.cubeOn σ ∈ bumpCubes s₀ up := by
        by_contra hn
        push Not at hn
        exact mem_outerFaces.1 hf' (iff_of_false (hn true) (hn false))
      obtain ⟨c, hc⟩ := hmap.surjective (s.cubeOn σ)
      obtain ⟨d, hd⟩ := hmap.surjective (s.cubeOn (!σ))
      obtain ⟨hM₁, hM₂⟩ := hpatch.2.1 c (frameCube_mem_bumpCubes.1 (hc ▸ hσ))
      rcases (hmap.adjacent c d).1 ⟨s, σ, hc.symm, hd.symm⟩ with hh | hh
      · exact hC ⟨(c, d), hM₁ d hh, !σ, hd.symm, by rw [Bool.not_not]; exact hc.symm⟩
      · refine hC ⟨(d, c), hM₂ d ?_, σ, hc.symm, hd.symm⟩
        obtain ⟨i, j, k⟩ := c
        obtain ⟨x, y, z⟩ := d
        simp [nextCubes, prevCubes, Vertex.ext_iff] at hh ⊢
        omega
    refine ⟨mem_cubeMove_of_notMem hno, fun hs => ?_⟩
    rw [hneg' s ((mem_cubeMove_of_notMem hno).2 hs), hneg s hs, moveSign,
      if_pos (by simpa using hs)]

open Classical in
/-- **A bump keeps a chain sampled**, exactness included. -/
theorem IsSampledChain.bump_of_flat {S : Finset Vertex} {next : Equiv.Perm Vertex}
    (h : IsSampledChain lo hi S next (Subtype.val : X → Square) (fun t => τ t.1) fun t => lev t.1)
    (hflat : IsFlatSpot X τ lev s₀ up n m)
    (hS : ∀ v ∈ cubeVertices (bumpCubes s₀ up), v ∉ S)
    (hroom : ∀ v ∈ cubeVertices (bumpCubes s₀ up), ∀ o,
      IsBoxCube lo hi (Lattice.octantCube v o)) :
    IsSampledChain lo hi S next
      (Subtype.val : cubeMove X lev m (bumpCubes s₀ up) → Square)
      (fun t => moveSign X τ (bumpCubes s₀ up) (decide (up = n)) t.1)
      fun t => moveLevel X lev m t.1 := by
  refine h.bump hflat hS hroom fun ε neg hneg => ?_
  have hrange : ∀ Y : Finset Square, Set.range (Subtype.val : Y → Square) = (Y : Set Square) :=
    fun Y => Subtype.range_coe
  rw [hrange]
  refine hflat.isCubeExact_bump hroom ε (neg := fun s => s.negSide (ε * τ s)) (fun _ _ => rfl)
    (fun s hs => hneg ⟨s, hs⟩) ?_
  have := h.exact ε (fun s => s.negSide (ε * τ s)) fun _ => rfl
  rw [hrange] at this
  exact this

end FloerLinks.Detection
