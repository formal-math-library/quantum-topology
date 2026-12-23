/-
Lemmas only: the split by a slab inserts squares in a sampled layout.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.SampledInsertion
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegions
import Canon.Lemmas.FloerLinks.Detection.Lattice.SplitRegular

/-!
# The split of a sampled layout

Of the four cubes round a fine edge a slab separates two runs.  Where no old square is at the edge
this gives two new squares, which are opposite as the sheet has one side in the sector.  Where old
squares are and the slab changes, the edge lies in one coarse plane: then the old squares are two
halves of one coarse square, each on the region, and the change is on one side, as an old square
has a closed side; so no new square meets the curve.  Hence a slab admissible as for regularity
gives the edges of a rim (`FloerLinks.Lattice.Layout.exists_rim_pair`), the junctions
(`FloerLinks.Lattice.Layout.exists_new_pair`) and with them all local fields of an insertion
except those at vertices (`FloerLinks.Lattice.Layout.isSampledInsertion_split`).
-/

open Grid.Cubical
open FloerLinks.Detection (backStep sidePlane edgeSquare edgeCube edgeSign IsSoleFreeAt
  SeesOneSign squareVertices coboundary boundary_swap exists_edgeSquare exists_axis_of_adjacent
  adjacent_of_boundary_ne_zero edgeSquare_injective cubeOn_edgeSquare mem_outerFaces outerFaces
  orientation_mul_boundary_edgeSquare)

namespace FloerLinks.Lattice

variable {P : Plane} {a : Vertex}

/-- The four octants round an edge at its first end. -/
def roundOctant (P : Plane) (i j : Bool) : Octant :=
  (if i then (fun o => Octant.flip o (sidePlane P true)) else id)
    ((if j then (fun o => Octant.flip o (sidePlane P false)) else id) (true, true, true))

/-- Their cubes are those round the edge. -/
theorem octantCube_roundOctant (P : Plane) (a : Vertex) (i j : Bool) :
    octantCube a (roundOctant P i j) = edgeCube P a i j := by
  cases P <;> cases i <;> cases j <;>
    simp [roundOctant, edgeCube, octantCube, sidePlane, backStep, Octant.flip, Plane.normal]

/-- A step round an edge. -/
theorem roundOctant_flip (P : Plane) (i j : Bool) :
    (roundOctant P i j).flip (sidePlane P true) = roundOctant P (!i) j ∧
      (roundOctant P i j).flip (sidePlane P false) = roundOctant P i (!j) := by
  cases P <;> cases i <;> cases j <;> exact ⟨rfl, rfl⟩

/-- The squares at an edge between them. -/
theorem edgeSquare_eq_face (P : Plane) (a : Vertex) (i j : Bool) :
    edgeSquare P a true j = octantFace a (roundOctant P i j) (sidePlane P true) ∧
      edgeSquare P a false i = octantFace a (roundOctant P i j) (sidePlane P false) := by
  cases P <;> cases i <;> cases j <;>
    simp [edgeSquare, roundOctant, sidePlane, backStep, octantFace, Octant.flip, Plane.normal]

/-- The cubes round an edge, the first index across the plane of `q`. -/
def sideCube (P : Plane) (a : Vertex) (q i j : Bool) : Vertex :=
  if q then edgeCube P a i j else edgeCube P a j i

/-- The cubes of the squares at an edge. -/
theorem cubeOn_edgeSquare_eq (P : Plane) (a : Vertex) (q b up : Bool) :
    (edgeSquare P a q b).cubeOn up = sideCube P a q (!up) b :=
  cubeOn_edgeSquare P a q b up

/-- Seen across the other plane the indices change places. -/
theorem sideCube_not (P : Plane) (a : Vertex) (q i j : Bool) :
    sideCube P a (!q) i j = sideCube P a q j i := by
  cases q <;> rfl

/-- The two planes at an edge differ. -/
theorem sidePlane_true_ne_false (P : Plane) : sidePlane P true ≠ sidePlane P false := by
  cases P <;> decide

/-- The value that a square at an edge has from heights of the four cubes. -/
def runValue (φ : Bool → Bool → ℤ) (q b : Bool) : ℤ :=
  (if q = b then 1 else -1) *
    ((if q then φ false b else φ b false) - if q then φ true b else φ b true)

/-- The height of two classes of cubes: `0` on the first. -/
def classHeight (s : Bool → Bool → Bool) (i j : Bool) : ℤ := if s i j then 0 else 1

/-- The squares with a value are those between the two classes. -/
theorem runValue_ne_zero_iff (s : Bool → Bool → Bool) (q b : Bool) :
    runValue (classHeight s) q b ≠ 0 ↔
      (if q then s false b else s b false) ≠ if q then s true b else s b true := by
  cases q <;> cases b <;> simp only [runValue, classHeight, ↓reduceIte, Bool.false_eq_true] <;>
    cases s false false <;> cases s false true <;> cases s true false <;> cases s true true <;>
      decide

/-- Round an edge two classes of cubes, not in a checkerboard, change twice, in opposite senses. -/
theorem exists_opposite_change (s : Bool → Bool → Bool) (q b : Bool)
    (hs : ¬(s false false = s true true ∧ s false true = s true false ∧
      s false false ≠ s false true)) (h : runValue (classHeight s) q b ≠ 0) :
    ∃ q' b', runValue (classHeight s) q' b' = -runValue (classHeight s) q b ∧
      ∀ x y, runValue (classHeight s) x y ≠ 0 → (x = q ∧ y = b) ∨ (x = q' ∧ y = b') := by
  have key : ∀ a₀ a₁ a₂ a₃ q b : Bool, ¬(a₀ = a₃ ∧ a₁ = a₂ ∧ a₀ ≠ a₁) →
      let φ := classHeight fun i j => if i then (if j then a₃ else a₂) else if j then a₁ else a₀
      runValue φ q b ≠ 0 → ∃ q' b', runValue φ q' b' = -runValue φ q b ∧
        ∀ x y, runValue φ x y ≠ 0 → (x = q ∧ y = b) ∨ (x = q' ∧ y = b') := by decide
  have e : s = fun i j => if i then (if j then s true true else s true false)
      else if j then s false true else s false false := by
    funext i j
    cases i <;> cases j <;> rfl
  rw [e] at h ⊢
  exact key _ _ _ _ q b hs h

namespace Layout

variable {L : Layout} {M : ℕ} {slab : Finset Vertex} {above : Vertex → Bool} {c₁ : Vertex}
  {K : Set Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}

/-- Where the fine edge is in one coarse plane its two squares there are old together. -/
theorem edgeSquare_mem_refined_iff (hM : 0 < M) {q : Bool}
    (hoff : ¬OnCoarse M a (sidePlane P !q)) (b b' : Bool) :
    edgeSquare P a q b ∈ (L.refined M).sheets ↔ edgeSquare P a q b' ∈ (L.refined M).sheets := by
  simp [mem_refined hM, isSubsquare_edgeSquare_iff hM, hoff]

/-- A square off a coarse plane is not old. -/
theorem edgeSquare_notMem_refined (hM : 0 < M) {q : Bool}
    (hoff : ¬OnCoarse M a (sidePlane P q)) (b : Bool) :
    edgeSquare P a q b ∉ (L.refined M).sheets := by
  simp [mem_refined hM, isSubsquare_edgeSquare_iff hM, hoff]

/-- Across a square that is no sheet the cubes are in one region. -/
theorem sameRegion_cubeOn {sheets : Set Square} {s : Square} (hs : s ∉ sheets) (up up' : Bool) :
    SameRegion sheets (s.cubeOn up) (s.cubeOn up') := by
  rcases Bool.eq_or_eq_not up' up with rfl | rfl
  exacts [.refl, .single ⟨s, hs, up, rfl, rfl⟩]

open Classical in
/-- **Where the slab changes next to an old square**, the edge is in one coarse plane, the old
squares there touch the region, and one of the two others is new. -/
theorem exists_plane_of_old (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    {qn bn qt bt : Bool} (hn : edgeSquare P a qn bn ∈ (L.split M slab above).sheets)
    (hn' : edgeSquare P a qn bn ∉ (L.refined M).sheets)
    (ht : edgeSquare P a qt bt ∈ (L.refined M).sheets) :
    qn = !qt ∧ (∀ b, edgeSquare P a qt b ∈ (L.refined M).sheets) ∧
      ¬OnCoarse M a (sidePlane P qn) ∧
      edgeSquare P a qn (!bn) ∉ (L.split M slab above).sheets ∧
      ∀ b, ∃ up, SameRegion (L.refined M).sheets c₁ ((edgeSquare P a qt b).cubeOn up) := by
  set old := (L.refined M).sheets
  have hchange := (mem_split.1 hn).resolve_left hn'
  simp only [ne_eq, decide_eq_decide, cubeOn_edgeSquare_eq] at hchange
  have hreg : ∀ i, SameRegion old c₁ (sideCube P a qn i bn) := fun i => by
    obtain ⟨u, hu⟩ : ∃ u, sideCube P a qn u bn ∈ slab := by
      by_contra hno
      push Not at hno
      exact hchange (iff_of_false (hno _) (hno _))
    have := sameRegion_cubeOn hn' (!u) (!i)
    simp only [cubeOn_edgeSquare_eq, Bool.not_not] at this
    exact (hslab _ hu).trans this
  have hexp : ∀ i j,
      (IsExposed old a (roundOctant P i j) (sidePlane P true) ↔ edgeSquare P a true j ∈ old) ∧
      (IsExposed old a (roundOctant P i j) (sidePlane P false) ↔
        edgeSquare P a false i ∈ old) := fun i j => by
    simp only [IsExposed, ← (edgeSquare_eq_face P a i j).1, ← (edgeSquare_eq_face P a i j).2,
      and_self]
  have hnot : ¬(OnCoarse M a (sidePlane P true) ∧ OnCoarse M a (sidePlane P false)) := by
    rintro ⟨hon₁, hon₂⟩
    -- every octant round the edge is in a sector that reaches an old square
    have good : ∀ i j, ∃ e o, IsExposed old a o e ∧ SameSector old a o (roundOctant P i j) := by
      intro i j
      by_cases h₁ : edgeSquare P a true j ∈ old
      · exact ⟨_, _, (hexp i j).1.2 h₁, .refl⟩
      by_cases h₂ : edgeSquare P a false i ∈ old
      · exact ⟨_, _, (hexp i j).2.2 h₂, .refl⟩
      have s₁ : SameSector old a (roundOctant P i j) (roundOctant P (!i) j) := by
        rw [← (roundOctant_flip P i j).1]
        exact SameSector.flip fun h => h₁ ((hexp i j).1.1 h)
      have s₂ : SameSector old a (roundOctant P i j) (roundOctant P i (!j)) := by
        rw [← (roundOctant_flip P i j).2]
        exact SameSector.flip fun h => h₂ ((hexp i j).2.1 h)
      by_cases h₃ : edgeSquare P a false (!i) ∈ old
      · exact ⟨_, _, (hexp (!i) j).2.2 h₃, s₁.symm⟩
      refine ⟨_, _, (hexp i (!j)).1.2 ?_, s₂.symm⟩
      cases qt <;> cases bt <;> cases i <;> cases j <;> first | exact ht | exact absurd ht ‹_›
    apply hchange
    cases qn
    · obtain ⟨e, o, he, ho⟩ := good bn false
      have := hline a o e _ _ _ he ho (sidePlane_true_ne_false P).symm hon₂ hon₁
        fun h => hn' ((hexp bn false).2.1 h)
      rw [(roundOctant_flip P bn false).2, octantCube_roundOctant, octantCube_roundOctant] at this
      exact this.symm
    · obtain ⟨e, o, he, ho⟩ := good false bn
      have := hline a o e _ _ _ he ho (sidePlane_true_ne_false P) hon₁ hon₂
        fun h => hn' ((hexp false bn).1.1 h)
      rw [(roundOctant_flip P false bn).1, octantCube_roundOctant, octantCube_roundOctant] at this
      exact this.symm
  have honT : OnCoarse M a (sidePlane P qt) := by
    by_contra hoff
    exact edgeSquare_notMem_refined hM hoff bt ht
  have hoff : ¬OnCoarse M a (sidePlane P !qt) := fun h => by
    cases qt
    exacts [hnot ⟨h, honT⟩, hnot ⟨honT, h⟩]
  have hall : ∀ b, edgeSquare P a qt b ∈ old := fun b =>
    (edgeSquare_mem_refined_iff hM hoff bt b).1 ht
  have hqn : qn = !qt := by
    by_contra hne
    exact hn' ((Bool.eq_or_eq_not qn qt).resolve_right hne ▸ hall bn)
  subst hqn
  simp only [sideCube_not] at hreg
  refine ⟨rfl, hall, hoff, fun hn₂ => ?_, fun b => ⟨!bn, ?_⟩⟩
  · have hchange₂ := (mem_split.1 hn₂).resolve_left (edgeSquare_notMem_refined hM hoff _)
    simp only [ne_eq, decide_eq_decide, cubeOn_edgeSquare_eq, sideCube_not] at hchange₂
    obtain ⟨j, hj⟩ : ∃ j, sideCube P a qt (!bn) j ∈ slab := by
      by_contra hno
      push Not at hno
      exact hchange₂ (iff_of_false (hno _) (hno _))
    obtain ⟨up, hK⟩ := h.side ⟨_, hall j⟩
    refine hc₁ (h.regions _ _ (SameRegion.symm ?_) hK)
    show SameRegion old c₁ ((edgeSquare P a qt j).cubeOn up)
    rw [cubeOn_edgeSquare_eq]
    rcases Bool.eq_or_eq_not (!up) bn with e | e <;> rw [e]
    exacts [hreg j, hslab _ hj]
  · rw [cubeOn_edgeSquare_eq, Bool.not_not]
    exact hreg b

open Classical in
/-- **Where no old square is at the edge** the slab has two changes, of opposite values. -/
theorem exists_opposite_of_new
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hfree : ∀ q b, edgeSquare P a q b ∉ (L.refined M).sheets) {q b : Bool}
    (hn : edgeSquare P a q b ∈ (L.split M slab above).sheets) :
    ∃ q' b', edgeSquare P a q' b' ∈ (L.split M slab above).sheets ∧
      ((L.split M slab above).orientation (edgeSquare P a q' b') : ℤ) *
          (edgeSquare P a q' b').boundary a (P.normal.translate a) =
        -(((L.split M slab above).orientation (edgeSquare P a q b) : ℤ) *
          (edgeSquare P a q b).boundary a (P.normal.translate a)) ∧
      ∀ x y, edgeSquare P a x y ∈ (L.split M slab above).sheets →
        (x = q ∧ y = b) ∨ (x = q' ∧ y = b') := by
  set old := (L.refined M).sheets with hold
  -- all four octants are in one sector
  have hsec : ∀ i j i' j', SameSector old a (roundOctant P i j) (roundOctant P i' j') := by
    have s₁ : ∀ i j, SameSector old a (roundOctant P i j) (roundOctant P (!i) j) := fun i j => by
      rw [← (roundOctant_flip P i j).1]
      exact SameSector.flip fun h => hfree true j ((edgeSquare_eq_face P a i j).1 ▸ h)
    have s₂ : ∀ i j, SameSector old a (roundOctant P i j) (roundOctant P i (!j)) := fun i j => by
      rw [← (roundOctant_flip P i j).2]
      exact SameSector.flip fun h => hfree false i ((edgeSquare_eq_face P a i j).2 ▸ h)
    intro i j i' j'
    cases i <;> cases i' <;> cases j <;> cases j' <;>
      first
        | exact .refl
        | exact s₁ _ _
        | exact s₂ _ _
        | exact (s₁ _ _).trans (s₂ _ _)
  -- no checkerboard
  have hcheck : ¬∃ i j, edgeCube P a i j ∈ slab ∧ edgeCube P a (!i) (!j) ∈ slab ∧
      edgeCube P a (!i) j ∉ slab ∧ edgeCube P a i (!j) ∉ slab := by
    rintro ⟨i, j, h₁, h₂, h₃, h₄⟩
    obtain ⟨Q, hQ, hQs⟩ := hunate a (roundOctant P i j)
    have hmem : ∀ i' j', edgeCube P a i' j' ∈ slab ↔
        octantCube a (roundOctant P i' j') ∈ Q := fun i' j' =>
      octantCube_roundOctant P a i' j' ▸ hQs _ (hsec i j i' j')
    rw [hmem] at h₁ h₂ h₃ h₄
    have := side_eq_of_isUnateAt hQ (a := roundOctant P i j) (b := roundOctant P (!i) (!j))
      (p := sidePlane P true) h₁ (by rw [(roundOctant_flip P i j).1]; exact h₃) h₂
      (by rw [(roundOctant_flip P (!i) (!j)).1, Bool.not_not]; exact h₄)
    revert this
    cases P <;> cases i <;> cases j <;> decide
  -- the cubes off the slab are above together
  obtain ⟨w, hw⟩ : ∃ w, ∀ i j, edgeCube P a i j ∉ slab →
      slabHeight slab above (edgeCube P a i j) = w ∧ (w = 1 ∨ w = -1) := by
    by_cases hex : ∃ i j i' j', edgeCube P a i j ∈ slab ∧ edgeCube P a i' j' ∉ slab
    · obtain ⟨i₀, j₀, i₁, j₁, h₀, h₁⟩ := hex
      refine ⟨slabHeight slab above (edgeCube P a i₁ j₁), fun i j hij => ⟨?_, ?_⟩⟩
      · have := hside a (roundOctant P i j) (roundOctant P i₁ j₁) (roundOctant P i₀ j₀)
          (hsec _ _ _ _) (hsec _ _ _ _)
        simp only [octantCube_roundOctant] at this
        simp [slabHeight, hij, h₁, this h₀ hij h₁]
      · simp only [slabHeight, if_neg h₁]
        split_ifs <;> simp
    · push Not at hex
      exfalso
      have hch := (mem_split.1 hn).resolve_left (hfree q b)
      simp only [ne_eq, decide_eq_decide, cubeOn_edgeSquare] at hch
      apply hch
      cases q <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
        exact ⟨fun h => hex _ _ _ _ h, fun h => hex _ _ _ _ h⟩
  have hmemIff : ∀ x y, edgeSquare P a x y ∈ (L.split M slab above).sheets ↔
      decide ((edgeSquare P a x y).cubeOn true ∈ slab) ≠
        decide ((edgeSquare P a x y).cubeOn false ∈ slab) := fun x y =>
    mem_split.trans (or_iff_right (hfree x y))
  have hval : ∀ x y, edgeSquare P a x y ∈ (L.split M slab above).sheets →
      ((L.split M slab above).orientation (edgeSquare P a x y) : ℤ) *
          (edgeSquare P a x y).boundary a (P.normal.translate a) =
        (if x = y then 1 else -1) * (slabHeight slab above ((edgeSquare P a x y).cubeOn true) -
          slabHeight slab above ((edgeSquare P a x y).cubeOn false)) := fun x y hxy => by
    have hout : edgeSquare P a x y ∈ outerFaces slab := mem_outerFaces.2
      fun h => (hmemIff x y).1 hxy (decide_eq_decide.2 h)
    rw [orientation_split (hfree x y) hout, ← orientation_mul_boundary_edgeSquare P a x y,
      coboundary]
    ring
  have hh : ∀ i j, slabHeight slab above (edgeCube P a i j) =
      if edgeCube P a i j ∈ slab then 0 else w := fun i j => by
    split_ifs with h
    exacts [if_pos h, (hw i j h).1]
  have hw' : ∀ i j, edgeCube P a i j ∉ slab → slabHeight slab above (edgeCube P a i j) = w :=
    fun i j h => (hw i j h).1
  let sl : Bool → Bool → Bool := fun i j => decide (edgeCube P a i j ∈ slab)
  let φ : Bool → Bool → ℤ := classHeight sl
  have hφ : ∀ i j, slabHeight slab above (edgeCube P a i j) = w * φ i j := fun i j => by
    rw [hh]
    by_cases h : edgeCube P a i j ∈ slab <;> simp [φ, classHeight, sl, h]
  have hrun : ∀ x y, runValue φ x y ≠ 0 ↔ edgeSquare P a x y ∈ (L.split M slab above).sheets :=
    fun x y => by
      rw [hmemIff, runValue_ne_zero_iff, cubeOn_edgeSquare, cubeOn_edgeSquare]
      cases x <;> rfl
  have hpat : ¬(sl false false = sl true true ∧ sl false true = sl true false ∧
      sl false false ≠ sl false true) := fun ⟨e₁, e₂, e₃⟩ => hcheck <| by
    cases h₀ : sl false false <;> cases h₁ : sl false true <;> simp only [h₀, h₁] at e₁ e₂ e₃
    · exact absurd rfl e₃
    · exact ⟨false, true, of_decide_eq_true h₁, of_decide_eq_true e₂.symm,
        of_decide_eq_false e₁.symm, of_decide_eq_false h₀⟩
    · exact ⟨false, false, of_decide_eq_true h₀, of_decide_eq_true e₁.symm,
        of_decide_eq_false e₂.symm, of_decide_eq_false h₁⟩
    · exact absurd rfl e₃
  obtain ⟨q', b', hopp, huniq⟩ := exists_opposite_change sl q b hpat ((hrun q b).2 hn)
  have hmem₂ := (hrun q' b').1 (hopp.trans_ne (neg_ne_zero.2 ((hrun q b).2 hn)))
  have hv : ∀ x y, edgeSquare P a x y ∈ (L.split M slab above).sheets →
      ((L.split M slab above).orientation (edgeSquare P a x y) : ℤ) *
          (edgeSquare P a x y).boundary a (P.normal.translate a) = w * runValue φ x y :=
    fun x y hxy => by
      rw [hval x y hxy, cubeOn_edgeSquare, cubeOn_edgeSquare]
      cases x <;>
        simp only [hφ, runValue, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;>
        ring
  exact ⟨q', b', hmem₂, by rw [hv _ _ hmem₂, hv _ _ hn, ← mul_neg]; exact congrArg _ hopp,
    fun x y hxy => huniq x y ((hrun x y).2 hxy)⟩

open Classical in
/-- **At a rim** an old square has one opposite old square beside it and the new one, no more. -/
theorem exists_rim_pair (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab)) :
    ∀ (n t : (L.split M slab above).squares) (u v : Vertex),
    (n : Square) ∉ (L.refined M).squares → (t : Square) ∈ (L.refined M).squares →
    (L.split M slab above).edgeValue n u v ≠ 0 → (L.split M slab above).edgeValue t u v ≠ 0 →
    (L.refined M).Touches c₁ (t : Square) ∧ ∃ t' : (L.split M slab above).squares,
      (t' : Square) ∈ (L.refined M).squares ∧ t' ≠ t ∧
      (L.split M slab above).edgeValue t' u v = -(L.split M slab above).edgeValue t u v ∧
      ∀ x, (L.split M slab above).edgeValue x u v ≠ 0 → x = t ∨ x = t' ∨ x = n := by
  set L₁ := L.refined M with hL₁
  set L' := L.split M slab above with hL'
  intro n t u v hn htm hnv htv
  have hnb : ∀ {s : L'.squares} {u v : Vertex}, L'.edgeValue s u v ≠ 0 →
      (s : Square).boundary u v ≠ 0 := fun hs e => hs (by simp [edgeValue, edgeSign, e])
  have hswap : ∀ (s : L'.squares) (u v : Vertex), L'.edgeValue s v u = -L'.edgeValue s u v :=
    fun s u v => by simp [edgeValue, edgeSign, boundary_swap _ u v]
  -- the statement at an edge along an axis
  have hrim : ∀ (n t : L'.squares) (P : Plane) (a : Vertex), (n : Square) ∉ L₁.squares →
      (t : Square) ∈ L₁.squares → L'.edgeValue n a (P.normal.translate a) ≠ 0 →
      L'.edgeValue t a (P.normal.translate a) ≠ 0 →
      L₁.Touches c₁ (t : Square) ∧ ∃ t' : L'.squares, (t' : Square) ∈ L₁.squares ∧ t' ≠ t ∧
        L'.edgeValue t' a (P.normal.translate a) = -L'.edgeValue t a (P.normal.translate a) ∧
        ∀ x, L'.edgeValue x a (P.normal.translate a) ≠ 0 → x = t ∨ x = t' ∨ x = n := by
    intro n t P a hn htm hnv htv
    obtain ⟨qn, bn, en⟩ := exists_edgeSquare (hnb hnv)
    obtain ⟨qt, bt, et⟩ := exists_edgeSquare (hnb htv)
    have key := exists_plane_of_old hM hslab hc₁ h hline (qn := qn) (bn := bn) (qt := qt) (bt := bt)
      (P := P) (a := a) (above := above) (by rw [en]; exact n.2) (by rw [en]; exact hn)
      (by rw [et]; exact htm)
    obtain ⟨rfl, hall, hoff, hone, htouch⟩ := key
    refine ⟨et ▸ htouch bt,
      ⟨edgeSquare P a qt !bt, Finset.mem_union_left _ (hall _)⟩, hall _, fun e => ?_, ?_, ?_⟩
    · have := congrArg Subtype.val e
      rw [← et] at this
      simpa using edgeSquare_injective (a₁ := (qt, !bt)) (a₂ := (qt, bt)) this
    · have hpos : ∀ b, L'.orientation (edgeSquare P a qt b) =
          L'.orientation (edgeSquare P a qt bt) := fun b => by
        have hb : ∀ b, L'.neg (edgeSquare P a qt b) =
            L.neg (coarseSquare M (edgeSquare P a qt b)) := fun b => by
          rw [hL', split_neg_of_mem (hall b)]; rfl
        have hcs : coarseSquare M (edgeSquare P a qt b) =
            coarseSquare M (edgeSquare P a qt bt) := by
          obtain ⟨s, -, hs⟩ := (mem_refined hM _).1 (hall b)
          obtain ⟨s', -, hs'⟩ := (mem_refined hM _).1 (hall bt)
          rw [hs.coarseSquare_eq hM, hs'.coarseSquare_eq hM]
          have e := ((isSubsquare_edgeSquare_iff hM s qt b).1 hs).2
          have e' := ((isSubsquare_edgeSquare_iff hM s' qt bt).1 hs').2
          rw [e, e']
          simp [hoff]
        have hneg : ∀ b, (edgeSquare P a qt b).negSide 1 = (edgeSquare P a qt bt).negSide 1 :=
          fun b => by simp [Square.negSide, edgeSquare]
        simp only [orientation, hb, hcs, hneg b]
      simp only [edgeValue, edgeSign]
      rw [← et, hpos, boundary_edgeSquare, boundary_edgeSquare]
      cases qt <;> cases bt <;> simp
    · intro x hx
      obtain ⟨qx, bx, ex⟩ := exists_edgeSquare (hnb hx)
      rcases Bool.eq_or_eq_not qx qt with rfl | rfl
      · rcases Bool.eq_or_eq_not bx bt with rfl | rfl
        · exact .inl (Subtype.ext (ex ▸ et))
        · exact .inr (.inl (Subtype.ext ex.symm))
      · rcases Bool.eq_or_eq_not bx bn with rfl | rfl
        · exact .inr (.inr (Subtype.ext (ex ▸ en)))
        · exact absurd (show edgeSquare P a (!qt) (!bn) ∈ L'.sheets from ex.symm ▸ x.2) hone
  -- an edge with a square has an axis
  have haxis : ∀ {n : L'.squares} {u v : Vertex}, L'.edgeValue n u v ≠ 0 →
      ∃ (P : Plane) (a : Vertex), (u = a ∧ v = P.normal.translate a) ∨
        (v = a ∧ u = P.normal.translate a) := fun hn => by
    obtain ⟨P, e | e⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero (hnb hn))
    exacts [⟨P, _, .inl ⟨rfl, e⟩⟩, ⟨P, _, .inr ⟨rfl, e⟩⟩]
  obtain ⟨P, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := haxis hnv
  · exact hrim n t P _ hn htm hnv htv
  · rw [hswap, ne_eq, neg_eq_zero] at hnv htv
    obtain ⟨hR, t', hm', hne, hopp, hall⟩ := hrim n t P _ hn htm hnv htv
    exact ⟨hR, t', hm', hne, by rw [hswap t' v, hopp, hswap t v], fun x hx => hall x (by
      rwa [hswap, ne_eq, neg_eq_zero] at hx)⟩

open Classical in
/-- **At an edge of new squares only** there are two, opposite. -/
theorem exists_new_pair
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b)) :
    ∀ (n : (L.split M slab above).squares) (u v : Vertex),
    (n : Square) ∉ (L.refined M).squares → (L.split M slab above).edgeValue n u v ≠ 0 →
    (∀ x : (L.split M slab above).squares, (L.split M slab above).edgeValue x u v ≠ 0 →
      (x : Square) ∉ (L.refined M).squares) →
    ∃ n' : (L.split M slab above).squares, (n' : Square) ∉ (L.refined M).squares ∧
      (L.split M slab above).edgeValue n' u v = -(L.split M slab above).edgeValue n u v ∧
      ∀ x, (L.split M slab above).edgeValue x u v ≠ 0 → x = n ∨ x = n' := by
  set L₁ := L.refined M with hL₁
  set L' := L.split M slab above with hL'
  intro n u v hn hnv hnew'
  have hnb : ∀ {s : L'.squares} {u v : Vertex}, L'.edgeValue s u v ≠ 0 →
      (s : Square).boundary u v ≠ 0 := fun hs e => hs (by simp [edgeValue, edgeSign, e])
  have hswap : ∀ (s : L'.squares) (u v : Vertex), L'.edgeValue s v u = -L'.edgeValue s u v :=
    fun s u v => by simp [edgeValue, edgeSign, boundary_swap _ u v]
  -- the statement at an edge along an axis
  have haxis : ∀ {n : L'.squares} {u v : Vertex}, L'.edgeValue n u v ≠ 0 →
      ∃ (P : Plane) (a : Vertex), (u = a ∧ v = P.normal.translate a) ∨
        (v = a ∧ u = P.normal.translate a) := fun hn => by
    obtain ⟨P, e | e⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero (hnb hn))
    exacts [⟨P, _, .inl ⟨rfl, e⟩⟩, ⟨P, _, .inr ⟨rfl, e⟩⟩]
  have hjun : ∀ (n : L'.squares) (P : Plane) (a : Vertex), (n : Square) ∉ L₁.squares →
      L'.edgeValue n a (P.normal.translate a) ≠ 0 →
      (∀ x : L'.squares, L'.edgeValue x a (P.normal.translate a) ≠ 0 →
        (x : Square) ∉ L₁.squares) →
      ∃ n' : L'.squares, (n' : Square) ∉ L₁.squares ∧
        L'.edgeValue n' a (P.normal.translate a) = -L'.edgeValue n a (P.normal.translate a) ∧
        ∀ x, L'.edgeValue x a (P.normal.translate a) ≠ 0 → x = n ∨ x = n' := by
    intro n P a hn hnv hnew'
    have hold : ∀ q b, edgeSquare P a q b ∉ L₁.sheets := fun q b hm => by
      refine hnew' ⟨edgeSquare P a q b, Finset.mem_union_left _ hm⟩ ?_ hm
      simp only [edgeValue, edgeSign, boundary_edgeSquare]
      refine mul_ne_zero (Units.ne_zero _) (mul_ne_zero ?_ ?_)
      · cases sidePlane P q <;> simp [Plane.orientation]
      · split_ifs <;> simp
    obtain ⟨qn, bn, en⟩ := exists_edgeSquare (hnb hnv)
    obtain ⟨q', b', hmem, hopp, huniq⟩ := exists_opposite_of_new hunate hside hold
      (above := above) (q := qn) (b := bn) (en.symm ▸ n.2)
    refine ⟨⟨edgeSquare P a q' b', hmem⟩, hold q' b', ?_, fun x hx => ?_⟩
    · simp only [edgeValue, edgeSign]
      rw [hopp, en]
    · obtain ⟨qx, bx, ex⟩ := exists_edgeSquare (hnb hx)
      rcases huniq qx bx (ex.symm ▸ x.2) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl (Subtype.ext (ex.symm.trans en)), .inr (Subtype.ext ex.symm)]
  obtain ⟨P, a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := haxis hnv
  · exact hjun n P _ hn hnv hnew'
  · rw [hswap, ne_eq, neg_eq_zero] at hnv
    obtain ⟨n', hn', hopp, hall⟩ := hjun n P _ hn hnv fun x hx => hnew' x (by
      rwa [hswap, ne_eq, neg_eq_zero])
    exact ⟨n', hn', by rw [hswap n' v, hopp, hswap n v], fun x hx => hall x (by
      rwa [hswap, ne_eq, neg_eq_zero] at hx)⟩

/-- The old squares at an edge of a rim lie in one plane. -/
theorem plane_eq_of_rim (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    {n t t' : (L.split M slab above).squares} {u v : Vertex}
    (hn : (n : Square) ∉ (L.refined M).squares) (ht : (t : Square) ∈ (L.refined M).squares)
    (hnv : (L.split M slab above).edgeValue n u v ≠ 0)
    (htv : (L.split M slab above).edgeValue t u v ≠ 0)
    (ht' : (t' : Square) ∈ (L.refined M).squares)
    (htv' : (L.split M slab above).edgeValue t' u v ≠ 0) :
    (t' : Square).plane = (t : Square).plane := by
  have key : ∀ (P : Plane) (a : Vertex), (n : Square).boundary a (P.normal.translate a) ≠ 0 →
      (t : Square).boundary a (P.normal.translate a) ≠ 0 →
      (t' : Square).boundary a (P.normal.translate a) ≠ 0 →
        (t' : Square).plane = (t : Square).plane := by
    intro P a hna hta hta'
    obtain ⟨qn, bn, en⟩ := exists_edgeSquare hna
    obtain ⟨qt, bt, et⟩ := exists_edgeSquare hta
    obtain ⟨qt', bt', et'⟩ := exists_edgeSquare hta'
    obtain ⟨e₁, -⟩ := exists_plane_of_old hM hslab hc₁ h hline (qn := qn) (bn := bn) (qt := qt)
      (bt := bt) (P := P) (a := a) (above := above) (by rw [en]; exact n.2) (by rw [en]; exact hn)
      (by rw [et]; exact ht)
    obtain ⟨e₂, -⟩ := exists_plane_of_old hM hslab hc₁ h hline (qn := qn) (bn := bn) (qt := qt')
      (bt := bt') (P := P) (a := a) (above := above) (by rw [en]; exact n.2)
      (by rw [en]; exact hn) (by rw [et']; exact ht')
    obtain rfl : qt' = qt := Bool.not_inj (e₂.symm.trans e₁)
    rw [← et, ← et']
    rfl
  have hnb := right_ne_zero_of_mul hnv
  have htb := right_ne_zero_of_mul htv
  have htb' := right_ne_zero_of_mul htv'
  obtain ⟨P, rfl | rfl⟩ := exists_axis_of_adjacent (adjacent_of_boundary_ne_zero htb)
  · exact key P u hnb htb htb'
  · rw [boundary_swap _ v (P.normal.translate v), neg_ne_zero] at hnb htb htb'
    exact key P v hnb htb htb'

open Classical in
/-- **A split is an insertion** with the slab closed, if the slab is admissible as for regularity
and the fields at vertices and the entries hold. -/
theorem isSampledInsertion_split (hM : 0 < M)
    (hslab : ∀ c ∈ slab, SameRegion (L.refined M).sheets c₁ c) (hc₁ : c₁ ∉ K)
    (h : (L.refined M).IsSampledAt K S next)
    (hunate : ∀ v o, ∃ P : Set Vertex, IsUnateAt P v ∧ ∀ a,
      SameSector (L.refined M).sheets v o a → (octantCube v a ∈ slab ↔ octantCube v a ∈ P))
    (hside : ∀ v a b c, SameSector (L.refined M).sheets v c a →
      SameSector (L.refined M).sheets v c b → octantCube v c ∈ slab → octantCube v a ∉ slab →
        octantCube v b ∉ slab → above (octantCube v a) = above (octantCube v b))
    (hline : ∀ v o e a p q, IsExposed (L.refined M).sheets v o e →
      SameSector (L.refined M).sheets v o a → p ≠ q → OnCoarse M v p → OnCoarse M v q →
        ¬IsExposed (L.refined M).sheets v a p →
          (octantCube v (a.flip p) ∈ slab ↔ octantCube v a ∈ slab))
    (hfree : ∀ n : (L.split M slab above).squares, (n : Square) ∉ (L.refined M).squares →
      ∀ v ∈ squareVertices (n : Square), v ∉ S → ∃ r : (L.split M slab above).squares,
        IsSoleFreeAt (fun t : (L.split M slab above).squares => (t : Square))
          (fun t => (L.split M slab above).orientation t) r v)
    (honCurve : ∀ n : (L.split M slab above).squares, (n : Square) ∉ (L.refined M).squares →
      ∀ v ∈ squareVertices (n : Square), v ∈ S → ∀ o p,
        IsExposed (L.split M slab above).sheets v o p →
          ¬SeesOneSign (fun t : (L.split M slab above).squares => (t : Square))
            (fun t => (L.split M slab above).orientation t) v o)
    (hzone : ∀ t : (L.split M slab above).squares, (L.refined M).Touches c₁ (t : Square) →
      (L.refined M).IsEnteredWithin (L.split M slab above) S next c₁ t) :
    (L.refined M).IsSampledInsertion (L.split M slab above) S next c₁ ↑slab := by
  set L₁ := L.refined M with hL₁
  set L' := L.split M slab above with hL'
  have hlev : ∀ n ∉ L₁.squares, L'.level n = L.nextLevel := fun n hn => if_neg hn
  have hnew : ∀ n ∈ L'.squares, n ∉ L₁.squares →
      ∃ up, n.cubeOn up ∈ slab := fun n hn hn' => by
    have := (mem_split.1 (hn : n ∈ L'.sheets)).resolve_left hn'
    simp only [ne_eq, decide_eq_decide] at this
    by_contra hno
    push Not at hno
    exact this (iff_of_false (hno true) (hno false))
  exact
  { sub := fun s hs => Finset.mem_union_left _ hs
    neg_eq := fun s hs => if_pos hs
    level_eq := fun s hs => if_pos hs
    level_lt := fun n _ hn t ht => by
      rw [hlev n hn, show L'.level t = L₁.level t from if_pos ht]
      obtain ⟨s, hs, hsub⟩ := (mem_refined hM t).1 ht
      rw [hL₁, (refined_keep hM hsub).2]
      exact level_lt_nextLevel hs
    level_ne := fun n _ hn => by rw [hlev n hn, nextLevel]; omega
    mem_region := fun n hn hn' up => by
      obtain ⟨u, hu⟩ := hnew n hn hn'
      exact (hslab _ hu).trans (sameRegion_cubeOn hn' u up)
    side := hnew
    regions := fun c c' hcc' hc => isRegion_slab.mem_of_sameRegion hcc' hc
    off_curve := fun n hn u v hc => by
      by_contra hnv
      obtain ⟨t₀, t₁, -, -, e₀, e₁, hall⟩ := h.knot u v hc
      have key : ∀ t : L₁.squares,
          L'.edgeValue ⟨t, Finset.mem_union_left _ t.2⟩ u v = L₁.edgeValue t u v := fun t => by
        have hneg : L'.neg t = L₁.neg t := if_pos t.2
        simp [edgeValue, edgeSign, orientation, hneg]
      obtain ⟨-, t', hm', -, hopp, -⟩ := exists_rim_pair hM hslab hc₁ h hline n
        ⟨t₀, Finset.mem_union_left _ t₀.2⟩ u v hn t₀.2
        hnv ((key t₀).trans_ne (e₀.trans_ne hc))
      have hv' := (key ⟨t', hm'⟩).symm.trans (hopp.trans (congrArg Neg.neg ((key t₀).trans e₀)))
      rcases hall ⟨t', hm'⟩ (hv'.trans_ne (neg_ne_zero.2 hc)) with e | e <;> rw [e] at hv' <;>
        omega
    rim := fun n t u v hn htm hnv htv => by
      obtain ⟨hR, t', hm', hne, hopp, hall⟩ :=
        exists_rim_pair hM hslab hc₁ h hline n t u v hn htm hnv htv
      exact ⟨hR, t', hm', hne, hopp.trans_ne (neg_ne_zero.2 htv),
        plane_eq_of_rim hM hslab hc₁ h hline hn htm hnv htv hm'
          (hopp.trans_ne (neg_ne_zero.2 htv)), hall⟩
    junction := fun n u v hn hnv hnew' => by
      obtain ⟨n', hn', hopp, hall⟩ := exists_new_pair hunate hside n u v hn hnv hnew'
      exact ⟨n, n', (hlev n hn).trans (hlev n' hn').symm, hnv, hopp,
        fun e he hen hen' => absurd (hall e he) (not_or.2 ⟨hen, hen'⟩)⟩
    free := hfree
    onCurve := honCurve
    zone := hzone }

end Layout

end FloerLinks.Lattice
