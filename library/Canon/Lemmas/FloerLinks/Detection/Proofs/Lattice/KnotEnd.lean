/-
From a sampled start and completions of the hierarchy to a sampled chain.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SampledChain
import Canon.Lemmas.FloerLinks.Detection.NegativePart.Exactness
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Model
import Canon.Lemmas.FloerLinks.Detection.Tongue.ExtensionClass

/-!
# The end of the hierarchy

A sampled start for a piece is a regular balanced layout, sampled when all regions but one are
closed, with these finished and the piece modelled in the one left.  A completion of the piece
closes that region as well.  If finished regions are exact and stay finished when the others are
refined, the completed layout is a sampled chain, and its curve stays in the class
of the link.

## Main definitions

* `FloerLinks.Lattice.Layout.IsExactRegion`, `FloerLinks.Lattice.FinishedRegionsExact`,
  `FloerLinks.Lattice.FinishedRegionsPersist`
* `FloerLinks.Lattice.IsSampledStart`, `FloerLinks.Lattice.HasSampledStart`
* `FloerLinks.Lattice.HasSampledChain`

## Main results

* `FloerLinks.Lattice.hasSampledChain_of_hasCompletion`
* `FloerLinks.Lattice.hasSampledChain_of_hierarchy`: pieces with connected edge.
-/

noncomputable section

open Set Metric Canon.Sutured Grid Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff
open FloerLinks.Detection (squareVertices IsSampledChain SeenIn HasCurveClass)

namespace FloerLinks.Lattice

/-- In every box with margin round the squares the region of the cube is exact for both signs. -/
def Layout.IsExactRegion (L : Layout) (c : Vertex) : Prop :=
  ∀ lo hi : Vertex, (∀ s ∈ L.squares, s.IsInner lo hi) →
    (∀ s ∈ L.squares, ∀ v ∈ squareVertices s, ∀ o, IsBoxCube lo hi (octantCube v o)) →
    ∀ b : Bool, ∀ A : Square → ℚ,
      (∀ v : Vertex, v.level % 2 = 1 → ∃ u : Vertex → ℚ,
        IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A u fun s => s.IsRowEnd v) →
      ∃ G, IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A G
        (SeenIn L.sheets (fun s => L.neg s == b) {d | SameRegion L.sheets c d})

/-- Finished regions of regular layouts are exact. -/
def FinishedRegionsExact : Prop :=
  ∀ (N : ℕ) (L : Layout) (c : Vertex), 0 < N → L.IsRegular → IsFinishedRegion N L c →
    L.IsExactRegion c

/-- Finished regions stay finished when sheets are added in another region. -/
def FinishedRegionsPersist : Prop :=
  ∀ (N M : ℕ) (L L' : Layout) (c₀ c : Vertex), 0 < N → L.IsRegular → L.IsExtension L' M c₀ →
    L'.IsRegular → ¬SameRegion L.sheets c₀ (coarseCube M c) →
      IsFinishedRegion N L (coarseCube M c) → IsFinishedRegion (N * M) L' c

/-- A layout from which the hierarchy of the piece starts: the piece is modelled in the region of
`c₀`, the other regions are finished and with these closed the layout is sampled. -/
structure IsSampledStart (N : ℕ) (L : Layout) (c₀ : Vertex) (P : Piece SphereThree) : Prop where
  /-- The mesh. -/
  pos : 0 < N
  /-- The layout is regular. -/
  regular : L.IsRegular
  /-- The layout is balanced. -/
  balanced : L.IsBalanced
  /-- There are squares. -/
  nonempty : L.squares.Nonempty
  /-- The piece is modelled in the open region. -/
  model : ∃ κ e, IsModel N κ L c₀ P e
  /-- With the other regions closed the layout is sampled. -/
  sampled : L.IsSampled {c | ¬SameRegion L.sheets c₀ c}
  /-- The other regions are finished. -/
  finished : ∀ c, ¬SameRegion L.sheets c₀ c → IsFinishedRegion N L c

variable {l : ℕ} (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l)

/-- The lattice curve is in the class of a link of space that gives the link in the sphere. -/
def IsCurveOf (S : Finset Vertex) (next : Equiv.Perm Vertex) : Prop :=
  ∃ L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l,
    L₀.toSphere.IsotopicB K ∧ HasCurveClass S next L₀

/-- The piece has a sampled start whose first level is bounded by a curve of the link. -/
def HasSampledStart (P : Piece SphereThree) : Prop :=
  ∃ N L c₀ S next, IsSampledStart N L c₀ P ∧ IsCurve S next ∧
    (∀ u v, ∑ s ∈ L.squares.filter (fun s => L.level s = 0),
      (L.orientation s : ℤ) * s.boundary u v = curveChain S next u v) ∧
    IsCurveOf K S next

/-- A sampled chain in some box on a nonempty curve of the link. -/
def HasSampledChain : Prop :=
  ∃ (L : Layout) (lo hi : Vertex) (S : Finset Vertex) (next : Equiv.Perm Vertex), S.Nonempty ∧
    IsSampledChain lo hi S next (fun t : L.squares => (t : Square)) (fun t => L.orientation t)
      (fun t => L.level t) ∧ IsCurveOf K S next

/-- Exact regions make a layout exact. -/
theorem Layout.exists_isCubeCoboundary_of_isExactRegion {L : Layout}
    (h : ∀ c, L.IsExactRegion c) {lo hi : Vertex} (hin : ∀ s ∈ L.squares, s.IsInner lo hi)
    (hmargin : ∀ s ∈ L.squares, ∀ v ∈ squareVertices s, ∀ o, IsBoxCube lo hi (octantCube v o))
    (b : Bool) (A : Square → ℚ)
    (hA : ∀ v : Vertex, v.level % 2 = 1 → ∃ u : Vertex → ℚ,
      IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A u fun s => s.IsRowEnd v) :
    ∃ G, IsCubeCoboundary lo hi L.sheets (fun s => L.neg s == b) A G fun _ => True := by
  refine Detection.exists_isCubeCoboundary_of_labels (fun c => {d | SameRegion L.sheets c d})
    (fun s hs _ => ?_) fun R => ?_
  · have hstep : SameRegion L.sheets (s.cubeOn false) (s.cubeOn true) :=
      .single ⟨s, hs, false, rfl, rfl⟩
    exact Set.ext fun d => ⟨hstep.symm.trans, hstep.trans⟩
  by_cases hR : ∃ c, {d | SameRegion L.sheets c d} = R
  · obtain ⟨c, rfl⟩ := hR
    obtain ⟨G, hG⟩ := h c lo hi hin hmargin b A hA
    refine ⟨G, Detection.isCubeCoboundary_seenIn_mono hG fun d hd => ?_⟩
    have hd' : {e | SameRegion L.sheets d e} = {e | SameRegion L.sheets c e} := hd
    exact (hd'.le (.refl : SameRegion L.sheets d d))
  · refine ⟨0, fun s _ hs => ?_⟩
    exfalso
    by_cases hm : s ∈ L.sheets
    · exact hR ⟨_, hs.1 hm⟩
    · exact hR ⟨_, hs.2 hm true⟩

variable {K}

omit K in
/-- **A completion of a sampled start extends it to a sampled chain**, granted exact and
persisting finished regions. -/
theorem IsSampledStart.exists_isExtension_isSampledChain (hexact : FinishedRegionsExact)
    (hkeep : FinishedRegionsPersist) {N : ℕ} {L : Layout} {c₀ : Vertex} {P : Piece SphereThree}
    (hs : IsSampledStart N L c₀ P) (hP : HasCompletion P) :
    ∃ (M : ℕ) (L' : Layout) (lo hi : Vertex) (S : Finset Vertex) (next : Equiv.Perm Vertex),
      L.IsExtension L' M c₀ ∧ S.Nonempty ∧
      IsSampledChain lo hi S next (fun t : L'.squares => (t : Square))
        (fun t => L'.orientation t) (fun t => L'.level t) ∧
      ∀ u v, ∑ s ∈ L'.squares.filter (fun s => L'.level s = 0),
        (L'.orientation s : ℤ) * s.boundary u v = curveChain S next u v := by
  obtain ⟨κ, e, hm⟩ := hs.model
  obtain ⟨M, L', hext, hreg, hbal, hsam, hfin⟩ := hP N κ L c₀ e hs.pos hs.regular hm
  have hregion : ∀ c, IsFinishedRegion (N * M) L' c := fun c => by
    by_cases hc : SameRegion L.sheets c₀ (coarseCube M c)
    · exact hfin c hc
    · exact hkeep N M L L' c₀ c hs.pos hs.regular hext hreg hc (hs.finished _ hc)
  have hne : L'.squares.Nonempty := by
    obtain ⟨s, hs₀⟩ := hs.nonempty
    obtain ⟨s', hs'⟩ := exists_isSubsquare hext.pos s
    exact ⟨s', (hext.keep s hs₀ s' hs').1⟩
  obtain ⟨lo, hi, S, next, hS, hchain, -⟩ :=
    (hsam _ (by exact fun h => h .refl) hs.sampled).exists_isSampledChain hreg (hbal hs.balanced)
      hne fun lo hi hin hmargin b A hA =>
        L'.exists_isCubeCoboundary_of_isExactRegion
          (fun c => hexact (N * M) L' c (Nat.mul_pos hs.pos hext.pos) hreg (hregion c))
          hin hmargin b A hA
  refine ⟨M, L', lo, hi, S, next, hext, hS, hchain, fun u v => ?_⟩
  classical
  rw [← hchain.boundary u v, Finset.sum_filter, Finset.sum_filter]
  exact (Finset.sum_coe_sort L'.squares fun s =>
    if L'.level s = 0 then (L'.orientation s : ℤ) * s.boundary u v else 0).symm

/-- **A completed sampled start is a sampled chain.** -/
theorem hasSampledChain_of_hasCompletion (hexact : FinishedRegionsExact)
    (hkeep : FinishedRegionsPersist) {P : Piece SphereThree} (hP : HasCompletion P)
    (hstart : HasSampledStart K P) : HasSampledChain K := by
  obtain ⟨N, L, c₀, S₀, next₀, hs, hcv₀, hb₀, L₀, hiso, hclass⟩ := hstart
  obtain ⟨M, L', lo, hi, S, next, hext, hS, hchain, hb'⟩ :=
    hs.exists_isExtension_isSampledChain hexact hkeep hP
  exact ⟨L', lo, hi, S, next, hS, hchain, L₀, hiso,
    hclass.of_isExtension hext hs.nonempty hcv₀ hb₀ hchain.curve hb'⟩

/-- **A taut piece with connected edge and a sampled start gives a sampled chain**, granted
completions along the hierarchy and exact finished regions. -/
theorem hasSampledChain_of_hierarchy (hpass : PassesToParents) (hexact : FinishedRegionsExact)
    (hkeep : FinishedRegionsPersist) {P : Piece SphereThree} (ht : P.IsTaut)
    (hE : IsConnected P.edge) (hne : P.sutures.Nonempty) (hf : P.filled = ∅)
    (hstart : HasSampledStart K P) : HasSampledChain K :=
  hasSampledChain_of_hasCompletion hexact hkeep (hasCompletion_of_hierarchy hpass ht hE hne hf)
    hstart

end FloerLinks.Lattice

end
