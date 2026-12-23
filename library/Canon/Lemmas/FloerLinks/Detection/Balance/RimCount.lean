/-
Lemmas only: a rim shift keeps the count of the first level.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.RimMove

/-!
# The first level at a rim shift

If the lower sheet of a rim spot is of the first level, the shift changes the squares and the
vertices of that level by the same number.  The corners in the window are counted square by square
and vertex by vertex: in the coordinates of the spot this is a finite check
(`FloerLinks.Detection.lowerCount_rimPattern`).  So the count of the first level is kept
(`FloerLinks.Detection.IsRimSpot.firstLevelCount_recolour`).
-/

open Grid.Cubical Finset

namespace FloerLinks.Detection

open FloerLinks.Lattice (octantFace)

/-- The views of the parts other than `β`. -/
def lowerViews (g : Lattice.Octant → Fin 3) (β : Fin 3) : List (Lattice.Octant × Plane) :=
  Lattice.allFaces.filter fun b => decide (IsShown g b ∧ viewPart g b ≠ β)

/-- **Eight times the change of the points that see a lower part is the change of the views.** -/
theorem lowerCount_rimPattern : ∀ low mixed, ∀ β : Fin 3, β ≠ 1 →
    8 * (rimPoints.countP fun v => !(lowerViews (rimPattern low mixed true v) β).isEmpty) +
        (rimPoints.map fun v => (lowerViews (rimPattern low mixed false v) β).length).sum =
      8 * (rimPoints.countP fun v => !(lowerViews (rimPattern low mixed false v) β).isEmpty) +
        (rimPoints.map fun v => (lowerViews (rimPattern low mixed true v) β).length).sum := by
  decide +kernel

/-- The listed views are those of the definition. -/
theorem mem_lowerViews {g : Lattice.Octant → Fin 3} {β : Fin 3} {b : Lattice.Octant × Plane} :
    b ∈ lowerViews g β ↔ IsShown g b ∧ viewPart g b ≠ β := by
  simp [lowerViews, Lattice.mem_allFaces]

/-- The views are listed once. -/
theorem nodup_lowerViews (g : Lattice.Octant → Fin 3) (β : Fin 3) : (lowerViews g β).Nodup :=
  List.Nodup.filter _ (by decide)

/-- A change of axes keeps the number of views of a part. -/
theorem IsAxisChange.length_lowerViews {ψ : Lattice.Octant → Lattice.Octant} {π : Plane → Plane}
    (h : IsAxisChange ψ π) (g : Lattice.Octant → Fin 3) (β : Fin 3) :
    (lowerViews (g ∘ ψ) β).length = (lowerViews g β).length := by
  rw [← List.toFinset_card_of_nodup (nodup_lowerViews _ _),
    ← List.toFinset_card_of_nodup (nodup_lowerViews _ _)]
  refine card_bij (fun b _ => (ψ b.1, π b.2)) (fun b hb => ?_) (fun b _ b' _ e => ?_)
    fun b hb => ?_
  · simp only [List.mem_toFinset, mem_lowerViews] at hb ⊢
    rwa [← h.isShown_iff, ← h.viewPart_eq]
  · rw [Prod.mk.injEq] at e
    exact Prod.ext (h.bijective.1 e.1) (h.bijectiveAxis.1 e.2)
  · obtain ⟨o, ho⟩ := h.bijective.2 b.1
    obtain ⟨p, hp⟩ := h.bijectiveAxis.2 b.2
    refine ⟨(o, p), ?_, Prod.ext ho hp⟩
    simp only [List.mem_toFinset, mem_lowerViews, h.isShown_iff, h.viewPart_eq, ho, hp] at hb ⊢
    exact hb

/-- A square has four vertices. -/
theorem card_squareVertices (s : Square) : (squareVertices s).card = 4 := by
  obtain ⟨⟨x, y, z⟩, p⟩ := s
  cases p <;> simp [squareVertices, Square.middle₁, Square.middle₂, Square.top, Vertex.ext_iff]

variable {X Y : Finset Square} {W : Finset Vertex}

/-- **Two families alike off a window differ in squares as in corners there.** -/
theorem sum_card_at_window (hsame : ∀ s, ¬ squareVertices s ⊆ W → (s ∈ Y ↔ s ∈ X)) :
    (∑ v ∈ W, (Y.filter fun s => v ∈ squareVertices s).card) + 4 * X.card =
      (∑ v ∈ W, (X.filter fun s => v ∈ squareVertices s).card) + 4 * Y.card := by
  have key : ∀ Z : Finset Square, ∑ v ∈ W, (Z.filter fun s => v ∈ squareVertices s).card =
      (∑ s ∈ Z.filter (fun s => ¬ squareVertices s ⊆ W), (W ∩ squareVertices s).card) +
        4 * (Z.filter fun s => squareVertices s ⊆ W).card := fun Z => by
    have hswap : ∑ v ∈ W, (Z.filter fun s => v ∈ squareVertices s).card =
        ∑ s ∈ Z, (W ∩ squareVertices s).card := by
      simp only [card_filter, ← filter_mem_eq_inter]
      exact sum_comm
    rw [hswap, ← sum_filter_not_add_sum_filter Z fun s => squareVertices s ⊆ W]
    congr 1
    rw [sum_congr rfl fun s hs => by
      rw [inter_eq_right.2 (mem_filter.1 hs).2, card_squareVertices], sum_const, smul_eq_mul,
      mul_comm]
  have e : Y.filter (fun s => ¬ squareVertices s ⊆ W) =
      X.filter fun s => ¬ squareVertices s ⊆ W := by
    ext s
    simp only [mem_filter]
    exact ⟨fun h => ⟨(hsame s h.2).1 h.1, h.2⟩, fun h => ⟨(hsame s h.2).2 h.1, h.2⟩⟩
  have h₁ := card_filter_add_card_filter_not (s := X) fun s => squareVertices s ⊆ W
  have h₂ := card_filter_add_card_filter_not (s := Y) fun s => squareVertices s ⊆ W
  rw [key, key, e]
  rw [e] at h₂
  omega

variable {τ : Square → ℤˣ} {lev : Square → ℕ} {lv : Fin 3 → ℕ} {colour : Vertex → Fin 3}
  {β : Fin 3}

open Classical in
/-- At a vertex of the window the squares of the first level are those seen in the lower parts. -/
theorem IsStackNear.card_firstLevel (h : IsStackNear X τ lev lv colour W)
    (hlv : ∀ P, lv P = 0 ↔ P ≠ β) {v : Vertex} (hv : v ∈ W) :
    2 * ((X.filter fun s => lev s = 0).filter fun s => v ∈ squareVertices s).card =
      (lowerViews (fun o => colour (Lattice.octantCube v o)) β).length := by
  set g := fun o => colour (Lattice.octantCube v o) with hg
  rw [← List.toFinset_card_of_nodup (nodup_lowerViews g β)]
  have hmem : ∀ (o : Lattice.Octant) (p : Plane),
      (octantFace v o p ∈ X ∧ lev (octantFace v o p) = 0) ↔ (o, p) ∈ lowerViews g β :=
    fun o p => by
      obtain ⟨h₁, h₂⟩ := h.isStackAt hv o p
      rw [mem_lowerViews]
      refine ⟨fun ⟨hX, hl⟩ => ⟨h₁.1 hX, (hlv _).1 ((h₂ hX).2.symm.trans hl)⟩,
        fun ⟨hs, hP⟩ => ⟨h₁.2 hs, (h₂ (h₁.2 hs)).2.trans ((hlv _).2 hP)⟩⟩
  have hmaps : ∀ b ∈ (lowerViews g β).toFinset, octantFace v b.1 b.2 ∈
      ((X.filter fun s => lev s = 0).filter fun s => v ∈ squareVertices s) := fun b hb => by
    obtain ⟨hX, hl⟩ := (hmem b.1 b.2).2 (List.mem_toFinset.1 hb)
    exact mem_filter.2 ⟨mem_filter.2 ⟨hX, hl⟩, squareVertices_octantFace v b.1 b.2⟩
  rw [card_eq_sum_card_fiberwise hmaps, mul_comm, sum_const_nat]
  intro s hs
  simp only [mem_filter] at hs
  obtain ⟨b, rfl, -⟩ := exists_view_of_mem colour hs.2
  have hb := (hmem b.1 b.2).1 hs.1
  have e : (lowerViews g β).toFinset.filter (fun a => octantFace v a.1 a.2 = octantFace v b.1 b.2) =
      {(b.1, b.2), (b.1.flip b.2, b.2)} := by
    ext ⟨o, p⟩
    simp only [mem_filter, List.mem_toFinset, mem_insert, mem_singleton, Prod.mk.injEq,
      octantFace_eq_iff]
    constructor
    · rintro ⟨-, rfl, e | e⟩
      exacts [.inl ⟨e.symm, rfl⟩, .inr ⟨by rw [e, Lattice.Octant.flip_flip], rfl⟩]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hb, rfl, .inl rfl⟩
      · refine ⟨(hmem _ _).1 ?_, rfl, .inr (Lattice.Octant.flip_flip _ _).symm⟩
        rw [Lattice.octantFace_flip]
        exact hs.1
  rw [e, card_pair]
  intro h'
  have := congrArg (fun a : Lattice.Octant × Plane => a.1.side b.2) h'
  simp at this

open Classical in
/-- At a vertex of the window the first level is met just when a lower part is seen. -/
theorem IsStackNear.mem_firstLevel_iff (h : IsStackNear X τ lev lv colour W)
    (hlv : ∀ P, lv P = 0 ↔ P ≠ β) {v : Vertex} (hv : v ∈ W) :
    v ∈ (X.filter fun s => lev s = 0).biUnion squareVertices ↔
      lowerViews (fun o => colour (Lattice.octantCube v o)) β ≠ [] := by
  rw [← List.length_pos_iff, ← h.card_firstLevel hlv hv, Nat.mul_pos_iff_of_pos_left two_pos,
    card_pos]
  simp [Finset.Nonempty, and_assoc]

variable {m m' : ℕ} {F : RimSpot}

open Classical in
/-- **A rim shift keeps the count of the first level.** -/
theorem IsRimSpot.firstLevelCount_recolour (h : IsRimSpot X τ lev F m m') (hm : m' ≠ 0)
    (S : Finset Vertex) :
    firstLevelCount S
        (Subtype.val : recolouredSquares X F.movedColour (cubeVertices F.cubes) → Square)
        (fun t => recolouredLevel lev (F.partLevel m m') F.movedColour (cubeVertices F.cubes)
          t.1) =
      firstLevelCount S (Subtype.val : X → Square) fun t => lev t.1 := by
  have hval : ∀ (Z : Finset Square) (l : Square → ℕ),
      firstLevelCount S (Subtype.val : Z → Square) (fun t => l t.1) =
        (((Z.filter fun s => l s = 0).biUnion squareVertices).card : ℚ) -
          (Z.filter fun s => l s = 0).card - (S.card : ℚ) / 2 := fun Z l => by
    have e : Z.filter (fun s => l s = 0) = (univ.filter fun t : Z => l t.1 = 0).map
        (Function.Embedding.subtype _) := by
      ext s
      simp [and_comm]
    rw [e, card_map, map_eq_image, image_biUnion]
    rfl
  rw [hval, hval]
  set W := cubeVertices F.cubes with hW
  set lev' := recolouredLevel lev (F.partLevel m m') F.movedColour W with hlev'
  set X' := recolouredSquares X F.movedColour W with hX'
  set X₀ := X.filter fun s => lev s = 0 with hX₀
  set X₁ := X'.filter fun s => lev' s = 0 with hX₁
  have hoff : ∀ s, ¬ squareVertices s ⊆ W → (s ∈ X₁ ↔ s ∈ X₀) := fun s hs => by
    simp only [hX₁, hX', hX₀, hlev', mem_filter, mem_recolouredSquares, recolouredLevel, if_neg hs]
  have hnone : m ≠ 0 → ∀ {Z : Finset Square} {σ : Square → ℤˣ} {l : Square → ℕ}
      {col : Vertex → Fin 3}, IsStackNear Z σ l (F.partLevel m m') col W →
      ∀ s, squareVertices s ⊆ W → s ∉ Z.filter fun s => l s = 0 := by
    intro hm0 Z σ l col hZ s hs hmem
    obtain ⟨hsZ, hl⟩ := mem_filter.1 hmem
    have hv : s.base ∈ squareVertices s := mem_squareVertices.2 (.inl rfl)
    rw [((hZ s ⟨_, hs hv, hv⟩).2 hsZ).2, RimSpot.partLevel] at hl
    split_ifs at hl
    exacts [hm hl, hm0 hl]
  rcases eq_or_ne m 0 with rfl | hm0
  swap
  · have e : X₁ = X₀ := by
      ext s
      by_cases hs : squareVertices s ⊆ W
      · exact iff_of_false (hnone hm0 h.recolour s hs) (hnone hm0 h s hs)
      · exact hoff s hs
    rw [e]
  have hlv : ∀ P, F.partLevel 0 m' P = 0 ↔ P ≠ F.upperPart := fun P => by
    by_cases hP : P = F.upperPart <;> simp [RimSpot.partLevel, hP, hm]
  have hcorners := sum_card_at_window hoff
  -- the vertices off the window are kept
  have hverts : ∀ v ∉ W, v ∈ X₁.biUnion squareVertices ↔ v ∈ X₀.biUnion squareVertices :=
    fun v hv => by
    simp only [mem_biUnion]
    exact ⟨fun ⟨s, hs, hvs⟩ => ⟨s, (hoff s fun hsub => hv (hsub hvs)).1 hs, hvs⟩,
      fun ⟨s, hs, hvs⟩ => ⟨s, (hoff s fun hsub => hv (hsub hvs)).2 hs, hvs⟩⟩
  have hsplit : ∀ Z : Finset Square, (Z.biUnion squareVertices).card =
      (W.filter fun v => v ∈ Z.biUnion squareVertices).card +
        ((Z.biUnion squareVertices).filter fun v => v ∉ W).card := fun Z => by
    rw [← card_filter_add_card_filter_not (s := Z.biUnion squareVertices) fun v => v ∈ W]
    congr 2
    ext v
    simp [and_comm]
  have hrest : (X₁.biUnion squareVertices).filter (fun v => v ∉ W) =
      (X₀.biUnion squareVertices).filter fun v => v ∉ W := by
    ext v
    simp only [mem_filter]
    exact ⟨fun h' => ⟨(hverts v h'.2).1 h'.1, h'.2⟩, fun h' => ⟨(hverts v h'.2).2 h'.1, h'.2⟩⟩
  -- the window in the coordinates of the spot
  have hWimage : W = rimPoints.toFinset.image F.point := Finset.ext fun v => by
    simp [hW, F.mem_cubeVertices_cubes]
  have hnd : rimPoints.Nodup := by decide
  have hcount : ∀ {Z : Finset Square} {σ : Square → ℤˣ} {l : Square → ℕ}
      {col : Vertex → Fin 3} {moved : Bool}, IsStackNear Z σ l (F.partLevel 0 m') col W →
      (∀ x, (fun o => col (Lattice.octantCube (F.point x) o)) =
        rimPattern F.low F.mixed moved x ∘ F.frame) →
      2 * (∑ v ∈ W, ((Z.filter fun s => l s = 0).filter fun s => v ∈ squareVertices s).card) =
          (rimPoints.map fun x =>
            (lowerViews (rimPattern F.low F.mixed moved x) F.upperPart).length).sum ∧
        (W.filter fun v => v ∈ (Z.filter fun s => l s = 0).biUnion squareVertices).card =
          rimPoints.countP fun x =>
            !(lowerViews (rimPattern F.low F.mixed moved x) F.upperPart).isEmpty := by
    intro Z σ l col moved hZ hcol
    have hlen : ∀ x, (lowerViews (fun o => col (Lattice.octantCube (F.point x) o))
        F.upperPart).length =
          (lowerViews (rimPattern F.low F.mixed moved x) F.upperPart).length := fun x => by
      rw [hcol, F.isAxisChange.length_lowerViews]
    constructor
    · rw [mul_sum, sum_congr rfl fun v hv => hZ.card_firstLevel hlv hv, hWimage,
        sum_image F.point_injective.injOn, List.sum_toFinset _ hnd]
      simp only [hlen]
    · rw [filter_congr fun v hv => hZ.mem_firstLevel_iff hlv hv, hWimage, filter_image,
        card_image_of_injective _ F.point_injective, List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter]
      refine congrArg Finset.card (filter_congr fun x _ => ?_)
      rw [← List.length_pos_iff, hlen, List.length_pos_iff, Bool.not_eq_true',
        ← Bool.not_eq_true, List.isEmpty_iff]
  obtain ⟨a₁, b₁⟩ := hcount h.recolour fun x => (F.colours_eq x).2
  obtain ⟨a₀, b₀⟩ := hcount h fun x => (F.colours_eq x).1
  have hone : F.upperPart ≠ 1 := by cases hb : F.bottomLow <;> simp [RimSpot.upperPart, hb]
  have htable := lowerCount_rimPattern F.low F.mixed F.upperPart hone
  rw [hsplit X₁, hsplit X₀, hrest]
  rw [← hX₁] at a₁ b₁
  rw [← hX₀] at a₀ b₀
  have hkey : (W.filter fun v => v ∈ X₁.biUnion squareVertices).card + X₀.card =
      (W.filter fun v => v ∈ X₀.biUnion squareVertices).card + X₁.card := by omega
  have hkey' : ((W.filter fun v => v ∈ X₁.biUnion squareVertices).card : ℚ) + X₀.card =
      (W.filter fun v => v ∈ X₀.biUnion squareVertices).card + X₁.card := by exact_mod_cast hkey
  push_cast
  linarith

end FloerLinks.Detection
