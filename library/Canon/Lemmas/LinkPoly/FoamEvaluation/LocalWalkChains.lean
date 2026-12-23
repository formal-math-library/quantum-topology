/-
Slab foams of programs of local walks.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexStoreys
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelArcs
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkTables
import Canon.Lemmas.LinkPoly.FoamEvaluation.LevelParity

/-!
# Chains of steps round local walks

Where the arcs between some crossings are those of a table, a program of local walks gives cycle
steps between webs on the pieces, stacked with the later ones on top.  A colouring of the stack is
a history of pigments on the pieces.  Its surfaces are those of the tables and its circles run
along the arcs on the levels that the history parts.

* `GlFoam.DrawnDiagram.IsArcFrame`: crossings with their arcs.
* `GlFoam.DrawnDiagram.IsChainFoam`: the stack, with `GlFoam.DrawnDiagram.exists_chainFoam`.
* `GlFoam.DrawnDiagram.IsPigmentHistory`: histories, with their tables.
* `GlFoam.DrawnDiagram.IsChainFoam.exists_history`,
  `GlFoam.DrawnDiagram.IsChainFoam.exists_colouring`,
  `GlFoam.DrawnDiagram.IsChainFoam.colouring_ext`: the colourings.
-/

namespace GlFoam

open Triangulation LocalStep ChainStep

namespace DrawnDiagram

variable {D : DrawnDiagram} {N : ℕ} {ι : Type*} (c : ι → Fin D.numCrossings)

/-- Crossings of strands of colour one whose arcs to each other are those of a table. -/
structure IsArcFrame (next : ι × Bool → ι × Bool) (inner : List (ι × Bool)) : Prop where
  /-- All components have the colour one. -/
  uncoloured : D.IsUncoloured
  /-- The crossings are different. -/
  injective : Function.Injective c
  /-- The listed arcs end where the table says. -/
  arcEnd_eq : ∀ p ∈ inner, D.arcEnd (c p.1, p.2) = Prod.map c id (next p)

/-- The thicknesses of the pieces after the first `l` walks of a program. -/
noncomputable def chainThickness : (D.Piece → ℕ) → List (ChainStep ι) → ℕ → D.Piece → ℕ
  | g, _, 0 => g
  | g, [], _ + 1 => g
  | g, s :: P, l + 1 => chainThickness (D.shiftThickness g 1 (D.localWalk c s.walk)) P l

/-- Pigments on the pieces at the levels of a program, a colouring at each and changed by one
pigment from each to the next. -/
structure IsPigmentHistory (g : D.Piece → ℕ) (P : List (ChainStep ι)) (A : List (Fin N))
    (κ : ℕ → D.Piece → Finset (Fin N)) : Prop where
  /-- One pigment for each walk. -/
  length_eq : A.length = P.length
  /-- A colouring at each level. -/
  colouring : ∀ l ≤ P.length, D.IsPieceColouring (chainThickness c g P l) (κ l)
  /-- A change from each level to the next. -/
  change : ∀ l, ∀ a ∈ A[l]?, D.IsPigmentChange a (chainThickness c g P l)
    (chainThickness c g P (l + 1)) (κ l) (κ (l + 1))

/-- Two pigments part at a point of a level. -/
def IsPartedPoint (κ : ℕ → D.Piece → Finset (Fin N)) (i j : Fin N) (l : ℕ) (p : ℝ × ℝ) : Prop :=
  Parted (D.piecesAt (κ l) p) i j

/-- Two pigments part along a step of a program from one point to another. -/
def IsPartedSide (P : List (ChainStep ι)) (A : List (Fin N)) (κ : ℕ → D.Piece → Finset (Fin N))
    (i j : Fin N) (l : ℕ) (p q : ℝ × ℝ) : Prop :=
  ∃ s ∈ P[l]?, ∃ a ∈ A[l]?, ∃ u ∈ D.localWalk c s.walk,
    s(D.pieceTail u.1, D.pieceHead u.1) = s(p, q) ∧
      PartedList [κ l u.1, κ (l + 1) u.1, {a}] i j

/-- The stacks of the steps of a program, the later ones on top. -/
inductive IsChainFoam : ∀ {r r' : D.State} {g g' : D.Piece → ℕ} (hg : D.IsThinning r g)
    (hg' : D.IsThinning r' g'), List (ChainStep ι) →
      SlabFoam (D.pieceWeb hg) (D.pieceWeb hg') → Prop
  | single {r r' : D.State} {g : D.Piece → ℕ} {hg : D.IsThinning r g} (s : ChainStep ι)
      [NeZero (D.localWalk c s.walk).length]
      {hg' : D.IsThinning r' (D.shiftThickness g 1 (D.localWalk c s.walk))}
      (hs : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1
        (fun j => D.stepStart ((D.localWalk c s.walk).get j)) s.left) :
      IsChainFoam hg hg' [s] (hs.slab 1)
  | cons {r r₁ r₂ : D.State} {g g₂ : D.Piece → ℕ} {hg : D.IsThinning r g} (s : ChainStep ι)
      [NeZero (D.localWalk c s.walk).length]
      {hg₁ : D.IsThinning r₁ (D.shiftThickness g 1 (D.localWalk c s.walk))}
      {hg₂ : D.IsThinning r₂ g₂}
      (hs : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg₁) 1
        (fun j => D.stepStart ((D.localWalk c s.walk).get j)) s.left)
      {P : List (ChainStep ι)} {W : SlabFoam (D.pieceWeb hg₁) (D.pieceWeb hg₂)}
      (hW : IsChainFoam hg₁ hg₂ P W) : IsChainFoam hg hg₂ (s :: P) ((hs.slab 1).stack W)

variable {c} [DecidableEq ι] {next : ι × Bool → ι × Bool} {inner : List (ι × Bool)}
  {θ : ι → Fin 8 → ℕ} {r : D.State} {g : D.Piece → ℕ} {s : ChainStep ι} {P : List (ChainStep ι)}

omit [DecidableEq ι] in
/-- The pieces of a walk can be present. -/
theorem isValidPiece_of_mem_localWalk {L : List (LocalStep ι)} {u : D.Piece × Bool}
    (hu : u ∈ D.localWalk c L) : D.IsValidPiece u.1 := by
  obtain ⟨t, -, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨-, hu | hu⟩ := mem_localBlock.1 hu
  · rw [hu]
    exact fun f hf => (Sum.inr_ne_inl hf).elim
  · obtain ⟨e, he, hp⟩ := plain_of_mem_localRun hu
    rw [he]
    exact fun f hf => Sum.inl_injective hf ▸ hp

omit [DecidableEq ι] in
/-- A piece in no walk keeps its thickness. -/
theorem chainThickness_of_notMem :
    ∀ {P : List (ChainStep ι)} {g : D.Piece → ℕ} {x : D.Piece},
      (∀ s ∈ P, ∀ u ∈ D.localWalk c s.walk, u.1 ≠ x) → ∀ l, chainThickness c g P l x = g x
  | [], _, _, _, l => by cases l <;> rfl
  | _ :: _, _, _, _, 0 => rfl
  | s :: P, g, x, hx, l + 1 => by
    rw [chainThickness, chainThickness_of_notMem (fun t ht => hx t (List.mem_cons_of_mem s ht)) l,
      shiftThickness, D.walkFlow_of_notMem fun j e =>
        hx s List.mem_cons_self _ (List.get_mem _ j) e]
    simp

omit [DecidableEq ι] in
/-- The arcs that a walk of a program uses. -/
theorem IsArcFrame.next_eq (hF : IsArcFrame c next inner)
    (h : ∀ t ∈ s.walk, ∀ l ∈ exitSide t.piece, (t.crossing, l) ∈ inner) :
    ∀ t ∈ s.walk, ∀ l, exitSide t.piece = some l →
      D.arcEnd (c t.crossing, l) = Prod.map c id (next (t.crossing, l)) :=
  fun t ht l hl => hF.arcEnd_eq _ (h t ht l hl)

/-- A walk of a program gives new thicknesses of a web, those of its table at the crossings. -/
theorem IsArcFrame.exists_step (hF : IsArcFrame c next inner)
    (hP : IsProgram next inner (s :: P) θ) (hg : D.IsThinning r g)
    (hθ : ∀ i k, g (.inr (c i, k)) = θ i k) :
    ∃ r', D.IsThinning r' (D.shiftThickness g 1 (D.localWalk c s.walk)) ∧
      ∀ i k, D.shiftThickness g 1 (D.localWalk c s.walk) (.inr (c i, k)) =
        nextThickness s.walk θ i k := by
  classical
  obtain ⟨⟨hL, hne, hexit, hstate⟩, -⟩ := hP
  have hval : ∀ i k, D.shiftThickness g 1 (D.localWalk c s.walk) (.inr (c i, k)) =
      nextThickness s.walk θ i k := fun i k => by
    rw [shiftThickness_local hF.injective hL hθ, nextThickness, Nat.cast_one, one_mul]
  have hb : ∀ d (b : Bool), b.toNat < min (D.leftColour d) (D.rightColour d) + 1 := fun d b => by
    rw [show D.leftColour d = 1 from hF.uncoloured _, show D.rightColour d = 1 from hF.uncoloured _]
    cases b <;> decide
  let r' : D.State := fun d =>
    if h : ∃ i, c i = d then ⟨(s.state h.choose).toNat, hb d _⟩ else r d
  obtain ⟨t, L, hw⟩ := List.exists_cons_of_ne_nil hne
  have : NeZero (D.localWalk c s.walk).length := by rw [hw]; infer_instance
  refine ⟨r', isThinning_localWalk hF.injective hL hg hθ (hF.next_eq hexit) (fun d hd => ?_)
    (fun i k hk => ?_), hval⟩
  · exact dif_neg fun ⟨i, hi⟩ => hd i hi
  · have h : ∃ i', c i' = c i := ⟨i, rfl⟩
    have e : (r' (c i) : ℕ) = (s.state i).toNat := by
      simp only [r', dif_pos h]
      exact congrArg (fun j => (s.state j).toNat) (hF.injective h.choose_spec)
    rw [hF.uncoloured.pieceThickness_inr, e]
    exact hstate i k (by simpa [nextThickness] using hk)

/-- The levels of a program are webs, with the thicknesses of the tables at the crossings. -/
theorem IsArcFrame.exists_isThinning (hF : IsArcFrame c next inner) :
    ∀ {P : List (ChainStep ι)} {θ : ι → Fin 8 → ℕ} {r : D.State} {g : D.Piece → ℕ},
      IsProgram next inner P θ → D.IsThinning r g → (∀ i k, g (.inr (c i, k)) = θ i k) →
      ∀ l, ∃ r', D.IsThinning r' (chainThickness c g P l) ∧
        ∀ i k, chainThickness c g P l (.inr (c i, k)) = thicknessAt P θ l i k
  | [], θ, r, g, _, hg, hθ, l => by cases l <;> exact ⟨r, hg, hθ⟩
  | _ :: _, θ, r, g, _, hg, hθ, 0 => ⟨r, hg, hθ⟩
  | _ :: _, θ, r, g, hP, hg, hθ, l + 1 => by
    obtain ⟨r₁, hg₁, hθ₁⟩ := hF.exists_step hP hg hθ
    exact hF.exists_isThinning hP.2 hg₁ hθ₁ l

/-- **The stack of a program exists.** -/
theorem exists_chainFoam (hF : IsArcFrame c next inner) :
    ∀ {P : List (ChainStep ι)} {θ : ι → Fin 8 → ℕ} {r : D.State} {g : D.Piece → ℕ},
      IsProgram next inner P θ → (hg : D.IsThinning r g) → (∀ i k, g (.inr (c i, k)) = θ i k) →
      P ≠ [] → ∃ r', ∃ hg' : D.IsThinning r' (chainThickness c g P P.length),
        ∃ W, IsChainFoam c hg hg' P W
  | [], _, _, _, _, _, _, h => absurd rfl h
  | s :: P, θ, r, g, hP, hg, hθ, _ => by
    obtain ⟨r₁, hg₁, hθ₁⟩ := hF.exists_step hP hg hθ
    obtain ⟨⟨hL, hne, hexit, -⟩, hP'⟩ := hP
    obtain ⟨t, L, hw⟩ := List.exists_cons_of_ne_nil hne
    have : NeZero (D.localWalk c s.walk).length := by rw [hw]; infer_instance
    have hs := isCycleStep_localWalk hF.injective hL hg hθ (hF.next_eq hexit) hg₁
    cases P with
    | nil => exact ⟨r₁, hg₁, _, .single s hs⟩
    | cons s' P =>
      obtain ⟨r₂, hg₂, W, hW⟩ := exists_chainFoam hF hP' hg₁ hθ₁ (List.cons_ne_nil _ _)
      exact ⟨r₂, hg₂, _, .cons s hs hW⟩

/-- **The last web of a program between resolutions.** -/
theorem IsArcFrame.chainThickness_eq_pieceThickness (hF : IsArcFrame c next inner)
    (hP : IsProgram next inner P θ) (hθ : ∀ i k, D.pieceThickness r (.inr (c i, k)) = θ i k)
    {rT : D.State} (hT : ∀ d, (∀ i, c i ≠ d) → rT d = r d) {b : ι → Bool}
    (hend : ∀ i k, thicknessAt P θ P.length i k = stateTable (b i) k)
    (hb : ∀ i, (rT (c i) : ℕ) = (b i).toNat) :
    chainThickness c (D.pieceThickness r) P P.length = D.pieceThickness rT := by
  obtain ⟨r', hg', hloc⟩ := hF.exists_isThinning hP (D.isThinning_pieceThickness r) hθ P.length
  funext x
  rcases x with e | ⟨d, k⟩
  · have hinl : D.pieceThickness r (.inl e) = D.pieceThickness rT (.inl e) :=
      (D.pieceThickness_inl r e).trans (D.pieceThickness_inl rT e).symm
    by_cases hx : ∀ s ∈ P, ∀ u ∈ D.localWalk c s.walk, u.1 ≠ .inl e
    · rw [chainThickness_of_notMem hx, hinl]
    · simp only [not_forall, not_not] at hx
      obtain ⟨s, -, u, hu, hue⟩ := hx
      obtain ⟨t, -, hu⟩ := List.mem_flatMap.1 hu
      obtain ⟨-, hu | hu⟩ := mem_localBlock.1 hu
      · exact absurd (hu.symm.trans hue) Sum.inr_ne_inl
      rw [hue] at hu
      obtain ⟨l, hl, hz⟩ := of_mem_localRun hu
      obtain ⟨f, hf, hp⟩ := plain_of_mem_localRun hu
      rw [hg'.eq_of_mem_plainRun hz, exitPiece_of_exitSide hl, hloc, hend, Sum.inl_injective hf]
      simp only [pieceThickness, Sum.elim_inl, if_pos hp, hF.uncoloured f, stateTable]
      revert hl
      generalize t.piece = k
      fin_cases k <;> simp [exitSide]
  · by_cases hd : ∀ i, c i ≠ d
    · have hx : ∀ s ∈ P, ∀ u ∈ D.localWalk c s.walk, u.1 ≠ .inr (d, k) := fun s _ u hu e =>
        inr_notMem_localWalk hd k u.2 (by rw [← e]; exact hu : (Sum.inr (d, k), u.2) ∈
          D.localWalk c s.walk)
      rw [chainThickness_of_notMem hx,
        D.pieceThickness_congr (r := r) (r' := rT) fun d' k' hk => ?_]
      simp only [Sum.inr.injEq, Prod.mk.injEq] at hk
      rw [← hk.1, hT d hd]
    · simp only [not_forall, not_not] at hd
      obtain ⟨i, rfl⟩ := hd
      rw [hloc, hend, hF.uncoloured.pieceThickness_inr, hb, stateTable]

section History

variable {A : List (Fin N)} {a : Fin N} {κ : ℕ → D.Piece → Finset (Fin N)}

omit [DecidableEq ι] in
/-- The history after the first walk. -/
theorem IsPigmentHistory.tail (h : IsPigmentHistory c g (s :: P) (a :: A) κ) :
    IsPigmentHistory c (D.shiftThickness g 1 (D.localWalk c s.walk)) P A fun l => κ (l + 1) where
  length_eq := Nat.succ.inj h.length_eq
  colouring l hl := h.colouring (l + 1) (Nat.succ_le_succ hl)
  change l b hb := h.change (l + 1) b hb

omit [DecidableEq ι] in
/-- One more walk before a history. -/
theorem IsPigmentHistory.cons {κ' : D.Piece → Finset (Fin N)}
    (h : IsPigmentHistory c (D.shiftThickness g 1 (D.localWalk c s.walk)) P A κ)
    (hκ : D.IsPieceColouring g κ')
    (ha : D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c s.walk)) κ' (κ 0)) :
    IsPigmentHistory c g (s :: P) (a :: A) fun l => l.casesOn κ' κ where
  length_eq := congrArg Nat.succ h.length_eq
  colouring
    | 0, _ => hκ
    | l + 1, hl => h.colouring l (Nat.le_of_succ_le_succ hl)
  change
    | 0, b, hb => by
      obtain rfl : a = b := by simpa using hb
      cases P <;> exact ha
    | l + 1, b, hb => h.change l b hb

/-- **A history follows the tables.** -/
theorem IsPigmentHistory.colourAt_eq (hF : IsArcFrame c next inner) :
    ∀ {P : List (ChainStep ι)} {A : List (Fin N)} {θ : ι → Fin 8 → ℕ} {r : D.State}
      {g : D.Piece → ℕ} {κ : ℕ → D.Piece → Finset (Fin N)},
      IsPigmentHistory c g P A κ → IsProgram next inner P θ → D.IsThinning r g →
      (∀ i k, g (.inr (c i, k)) = θ i k) →
      CanShiftAll P A (fun i k => κ 0 (.inr (c i, k))) ∧
        ∀ l ≤ P.length, (fun i k => κ l (.inr (c i, k))) =
          colourAt P A (fun i k => κ 0 (.inr (c i, k))) l
  | [], [], _, _, _, _, _, _, _, _ => ⟨trivial, fun l hl => by
      obtain rfl : l = 0 := by simpa using hl
      rfl⟩
  | [], _ :: _, _, _, _, _, h, _, _, _ => absurd h.length_eq (by simp)
  | _ :: _, [], _, _, _, _, h, _, _, _ => absurd h.length_eq (by simp)
  | s :: P, a :: A, θ, r, g, κ, h, hP, hg, hθ => by
    obtain ⟨r₁, hg₁, hθ₁⟩ := hF.exists_step hP hg hθ
    have h₀ : D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c s.walk)) (κ 0) (κ 1) := by
      have := h.change 0 a (by simp)
      cases P <;> exact this
    have hloc := fun i k => h₀.eq_shiftTable hF.injective hP.1.1 hg hθ i k
    obtain ⟨hs, hat⟩ := h.tail.colourAt_eq hF hP.2 hg₁ hθ₁
    have e : (fun i k => κ 1 (.inr (c i, k))) =
        shiftTable s.walk a fun i k => κ 0 (.inr (c i, k)) :=
      funext fun i => funext fun k => (hloc i k).1
    rw [e] at hs hat
    refine ⟨⟨fun i k => (hloc i k).2, hs⟩, fun l hl => ?_⟩
    cases l with
    | zero => rfl
    | succ l => exact hat l (Nat.le_of_succ_le_succ hl)

/-- **Pigments that the tables let move give a history.** -/
theorem exists_history_of_canShiftAll (hF : IsArcFrame c next inner) :
    ∀ {P : List (ChainStep ι)} {A : List (Fin N)} {θ : ι → Fin 8 → ℕ} {r : D.State}
      {g : D.Piece → ℕ} {κ₀ : D.Piece → Finset (Fin N)},
      IsProgram next inner P θ → D.IsThinning r g → (∀ i k, g (.inr (c i, k)) = θ i k) →
      D.IsPieceColouring g κ₀ → CanShiftAll P A (fun i k => κ₀ (.inr (c i, k))) →
      ∃ κ, IsPigmentHistory c g P A κ ∧ κ 0 = κ₀
  | [], [], _, _, _, κ₀, _, _, _, hκ, _ => ⟨fun _ => κ₀, ⟨rfl, fun l hl => by
      obtain rfl : l = 0 := by simpa using hl
      exact hκ, fun l b hb => absurd hb (by simp)⟩, rfl⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, h => h.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, h => h.elim
  | s :: P, a :: A, θ, r, g, κ₀, hP, hg, hθ, hκ, ⟨hc, hcs⟩ => by
    obtain ⟨r₁, hg₁, hθ₁⟩ := hF.exists_step hP hg hθ
    obtain ⟨κ₁, hκ₁, ha⟩ := exists_change_of_canShift hF.injective hP.1.1 hg hθ hg₁ hκ hc
    have e : (fun i k => κ₁ (.inr (c i, k))) =
        shiftTable s.walk a fun i k => κ₀ (.inr (c i, k)) :=
      funext fun i => funext fun k => (ha.eq_shiftTable hF.injective hP.1.1 hg hθ i k).1
    obtain ⟨κ, hκ', rfl⟩ := exists_history_of_canShiftAll hF hP.2 hg₁ hθ₁ hκ₁ (e ▸ hcs)
    exact ⟨_, hκ'.cons hκ ha, rfl⟩

end History

omit [DecidableEq ι] in
/-- Parting at a point of a web on pieces is parting of the pigments on the pieces there. -/
theorem parted_coloursAt_pieceWeb (hg : D.IsThinning r g)
    (γ : Fin (D.pieceWeb hg).numEdges → Finset (Fin N)) (p : ℝ × ℝ) (i j : Fin N) :
    Parted ((D.pieceWeb hg).coloursAt γ p) i j ↔ Parted (D.piecesAt (D.webColour g γ) p) i j := by
  have h₁ : ∀ s ∈ (D.pieceWeb hg).coloursAt γ p, s ∈ D.piecesAt (D.webColour g γ) p := by
    rintro _ ⟨e, he, rfl⟩
    exact ⟨D.supportAt g e, he, webColour_supportAt γ e⟩
  have h₂ : ∀ s ∈ D.piecesAt (D.webColour g γ) p, s.Nonempty →
      s ∈ (D.pieceWeb hg).coloursAt γ p := by
    rintro _ ⟨x, hx, rfl⟩ hs
    obtain ⟨e, rfl⟩ := exists_supportAt (g := g) (x := x) fun h0 => by
      simp [webColour_of_absent (g := g) γ h0] at hs
    exact ⟨e, hx, (webColour_supportAt γ e).symm⟩
  constructor <;> rintro ⟨⟨s, hs, hi⟩, t, ht, hj⟩
  exacts [⟨⟨s, h₁ s hs, hi⟩, t, h₁ t ht, hj⟩,
    ⟨⟨s, h₂ s hs ⟨i, hi.1⟩, hi⟩, t, h₂ t ht ⟨j, hj.1⟩, hj⟩]

open Classical in
/-- **The pigment, the surfaces and the arcs of a coloured step of a program.** -/
theorem exists_slab_data (hF : IsArcFrame c next inner) (hP : IsProgram next inner (s :: P) θ)
    {r' : D.State} (hg : D.IsThinning r g) (hθ : ∀ i k, g (.inr (c i, k)) = θ i k)
    [NeZero (D.localWalk c s.walk).length]
    (hg' : D.IsThinning r' (D.shiftThickness g 1 (D.localWalk c s.walk)))
    (hs : IsCycleStep (D.pieceWeb hg) (D.pieceWeb hg') 1
      (fun j => D.stepStart ((D.localWalk c s.walk).get j)) s.left)
    (y : Colouring N (hs.slab 1).toFoam) :
    let κ := D.webColour g ((hs.slab 1).bottomPigments y)
    let κ' := D.webColour (D.shiftThickness g 1 (D.localWalk c s.walk))
      ((hs.slab 1).topPigments y)
    ∃ a, D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c s.walk)) κ κ' ∧
      (∀ i, 2 * eulerChar (hs.slab 1).vertex (y.monochrome i) = if i = a then
        2 - (cyclicChanges (s.walk.map (pigmentTurn (fun i k => κ (.inr (c i, k))) i)) : ℤ)
        else 0) ∧
      (∀ i j, 2 * eulerChar (hs.slab 1).vertex (y.bichrome i j) = if i = a ↔ j = a then 0 else
        2 - (cyclicChanges (s.walk.map fun t =>
          pigmentTurn (fun i k => κ (.inr (c i, k))) i t -
            pigmentTurn (fun i k => κ (.inr (c i, k))) j t) : ℤ)) ∧
      ∀ i j, SlabFoam.HasArcs y i j (SlabFoam.StepArc (fun p => Parted (D.piecesAt κ p) i j)
        (fun p => Parted (D.piecesAt κ' p) i j)
        fun p q => ∃ u ∈ D.localWalk c s.walk, s(D.pieceTail u.1, D.pieceHead u.1) = s(p, q) ∧
          PartedList [κ u.1, κ' u.1, {a}] i j) := by
  intro κ κ'
  obtain ⟨⟨hL, -, hexit, -⟩, -⟩ := hP
  have hnext := hF.next_eq hexit
  obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (hs.card_membrane y)
  have hchange : D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c s.walk)) κ κ' := by
    have := hs.isPigmentStep 1 y
    rw [ha] at this
    exact (isPigmentStep_iff hg hg' hs _ _).1 this
  refine ⟨a, hchange, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
  · refine (two_mul_eulerChar_monochrome_localWalk hF.injective hL hg hθ hnext hg' hs 1 y i).trans
      (if_congr ?_ rfl rfl)
    rw [ha, Finset.mem_singleton]
  · refine (two_mul_eulerChar_bichrome_localWalk hF.injective hL hg hθ hnext hg' hs 1 y i j).trans
      (if_congr ?_ rfl rfl)
    rw [ha, Finset.mem_singleton, Finset.mem_singleton]
  have hA := SlabFoam.hasArcs_cycleStep (W := hs.slab 1) (Equiv.refl _) (fun _ => rfl)
    hs.flowStep.isFanTriangulation y (fun t => congrFun (hs.pigments_eq 1 y) t) i j
  convert hA using 1
  have hvalid : ∀ z, g z ≠ 0 ∨ D.shiftThickness g 1 (D.localWalk c s.walk) z ≠ 0 →
      D.IsValidPiece z := fun z hz =>
    hz.elim (fun h0 => D.isValidPiece_of_present fun e => h0 (hg.vanish z e))
      fun h0 => D.isValidPiece_of_present fun e => h0 (hg'.vanish z e)
  have hclosed : ∀ k, D.stepStart ((D.localWalk c s.walk).get (k + 1)) =
      D.stepEnd ((D.localWalk c s.walk).get k) := fun k =>
    (isClearCorner_localWalk hF.injective hL hθ hnext hvalid k).1.symm
  have hends : ∀ k, s(D.stepStart ((D.localWalk c s.walk).get k),
      D.stepStart ((D.localWalk c s.walk).get (k + 1))) =
        s(D.pieceTail ((D.localWalk c s.walk).get k).1,
          D.pieceHead ((D.localWalk c s.walk).get k).1) := fun k => by
    rw [hclosed, D.stepEnds]
  have key : ∀ (k : Fin (D.localWalk c s.walk).length) (p q : ℝ × ℝ),
      s(D.pieceTail ((D.localWalk c s.walk).get k).1,
        D.pieceHead ((D.localWalk c s.walk).get k).1) = s(p, q) →
      (Parted (rimColours (fun j => D.stepStart ((D.localWalk c s.walk).get j))
          ((hs.slab 1).bottomPigments y) ((hs.slab 1).topPigments y) {a} p q) i j ↔
        PartedList [κ ((D.localWalk c s.walk).get k).1, κ' ((D.localWalk c s.walk).get k).1, {a}]
          i j) := by
    intro k p q he
    have hx := isValidPiece_of_mem_localWalk (List.get_mem (D.localWalk c s.walk) k)
    have hseg : ∀ {r₀ : D.State} {g₀ : D.Piece → ℕ} (hg₀ : D.IsThinning r₀ g₀)
        (γ : Fin (D.pieceWeb hg₀).numEdges → Finset (Fin N)) (t : Finset (Fin N)), t.Nonempty →
        ((∃ e, s((D.pieceWeb hg₀).tail e, (D.pieceWeb hg₀).head e) = s(p, q) ∧ γ e = t) ↔
          D.webColour g₀ γ ((D.localWalk c s.walk).get k).1 = t) := by
      intro r₀ g₀ hg₀ γ t ht
      constructor
      · rintro ⟨e, hee, rfl⟩
        rw [← D.piece_eq_of_ends (D.isValidPiece_of_present fun h0 =>
            thickness_supportAt e (hg₀.vanish _ h0)) hx (hee.trans he.symm)]
        exact webColour_supportAt γ e
      · rintro rfl
        obtain ⟨e, hee⟩ := exists_supportAt (g := g₀) (x := ((D.localWalk c s.walk).get k).1)
          fun h0 => ht.ne_empty (webColour_of_absent (g := g₀) γ h0)
        refine ⟨e, ?_, ?_⟩
        · show s(D.pieceTail (D.supportAt g₀ e), D.pieceHead (D.supportAt g₀ e)) = _
          rw [hee, he]
        · rw [← hee]
          exact (webColour_supportAt γ e).symm
    refine parted_iff_partedList (fun t ht hne => ?_) (fun t ht hne => ?_) i j
    · rcases ht with h | h | ⟨-, rfl⟩
      · exact List.mem_cons.2 (Or.inl ((hseg hg _ t hne).1 h).symm)
      · exact List.mem_cons_of_mem _ (List.mem_cons.2 (Or.inl ((hseg hg' _ t hne).1 h).symm))
      · simp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with h | h | rfl
      · exact Or.inl ((hseg hg _ t hne).2 h.symm)
      · exact Or.inr (Or.inl ((hseg hg' _ t hne).2 h.symm))
      · exact Or.inr (Or.inr ⟨⟨k, (hends k).trans he⟩, rfl⟩)
  congr 1
  · exact funext fun p => propext (parted_coloursAt_pieceWeb hg _ p i j).symm
  · exact funext fun p => propext (parted_coloursAt_pieceWeb hg' _ p i j).symm
  funext p q
  rw [ha]
  refine propext ⟨?_, fun hpq => ?_⟩
  · rintro ⟨u, hu, he, hp⟩
    obtain ⟨k, rfl⟩ := List.get_of_mem hu
    exact (key k p q he).2 hp
  · have hstep := hs.isPigmentStep 1 y
    rw [ha] at hstep
    obtain ⟨k, hk⟩ := exists_corner_of_parted_rimColours hstep hpq
    have he := (hends k).symm.trans hk
    exact ⟨_, List.get_mem _ k, he, (key k p q he).1 hpq⟩

namespace IsChainFoam

variable {r' : D.State} {g' : D.Piece → ℕ} {hg : D.IsThinning r g} {hg' : D.IsThinning r' g'}
  {W : SlabFoam (D.pieceWeb hg) (D.pieceWeb hg')}

omit [DecidableEq ι] in
/-- A stack has a step. -/
theorem exists_eq_cons (hW : IsChainFoam c hg hg' P W) : ∃ s P', P = s :: P' := by
  cases hW <;> exact ⟨_, _, rfl⟩

open Classical in
/-- **The colourings of a stack are histories.**  Their surfaces are those of the tables and their
circles run along the parted arcs on the levels. -/
theorem exists_history (hF : IsArcFrame c next inner) (hW : IsChainFoam c hg hg' P W) :
    ∀ {θ : ι → Fin 8 → ℕ}, IsProgram next inner P θ → (∀ i k, g (.inr (c i, k)) = θ i k) →
    ∀ y : Colouring N W.toFoam, ∃ A κ, IsPigmentHistory c g P A κ ∧
      κ 0 = D.webColour g (W.bottomPigments y) ∧ κ P.length = D.webColour g' (W.topPigments y) ∧
      (∀ i, 2 * eulerChar W.vertex (y.monochrome i) =
        monoSum P A (fun i k => κ 0 (.inr (c i, k))) i) ∧
      (∀ i j, 2 * eulerChar W.vertex (y.bichrome i j) =
        biSum P A (fun i k => κ 0 (.inr (c i, k))) i j) ∧
      ∀ i j, SlabFoam.HasArcs y i j (Relation.Map
        (SlabFoam.LevelArc (IsPartedPoint κ i j) (IsPartedSide c P A κ i j) P.length)
        (SlabFoam.levelPoint (P.length - 1)) (SlabFoam.levelPoint (P.length - 1))) := by
  induction hW with
  | @single r r' g hg s _ hg' hs =>
    intro θ hP hθ y
    obtain ⟨a, ha, hmono, hbi, harcs⟩ := exists_slab_data hF hP hg hθ hg' hs y
    let κ₀ := D.webColour g ((hs.slab 1).bottomPigments y)
    let κ₁ := D.webColour (D.shiftThickness g 1 (D.localWalk c s.walk))
      ((hs.slab 1).topPigments y)
    refine ⟨[a], fun l => l.casesOn κ₀ fun _ => κ₁, IsPigmentHistory.cons (κ := fun _ => κ₁) ?_
      ((isPieceColouring_webColour_iff hg).2 ((hs.slab 1).isColouring_bottomPigments y)) ha,
      rfl, rfl, fun i => ?_, fun i j => ?_, fun i j => ?_⟩
    · exact ⟨rfl, fun l hl => by
        obtain rfl : l = 0 := by simpa using hl
        exact (isPieceColouring_webColour_iff hg').2 ((hs.slab 1).isColouring_topPigments y),
        fun l b hb => absurd hb (by simp)⟩
    · rw [hmono i]
      simp [monoSum, κ₀]
    · rw [hbi i j]
      simp [biSum, κ₀]
    · have h := harcs i j
      rw [show [s].length - 1 = 0 from rfl, show [s].length = 1 from rfl,
        ← SlabFoam.stepArc_levelArc]
      convert h using 1
      congr 1
      funext p q
      simp [IsPartedSide, κ₀, κ₁]
  | @cons r r₁ r₂ g g₂ hg s _ hg₁ hg₂ hs P W hW ih =>
    intro θ hP hθ y
    obtain ⟨a, ha, hmono, hbi, harcs⟩ :=
      exists_slab_data hF hP hg hθ hg₁ hs ((hs.slab 1).lowerColouring W y)
    obtain ⟨A, κ, hκ, h₀, h₁, imono, ibi, iarcs⟩ := ih hP.2
      (fun i k => by
        rw [shiftThickness_local hF.injective hP.1.1 hθ, nextThickness, Nat.cast_one, one_mul])
      ((hs.slab 1).upperColouring W y)
    let κ₀ := D.webColour g ((hs.slab 1).bottomPigments ((hs.slab 1).lowerColouring W y))
    have hmid : D.webColour (D.shiftThickness g 1 (D.localWalk c s.walk))
        ((hs.slab 1).topPigments ((hs.slab 1).lowerColouring W y)) = κ 0 := by
      rw [h₀]
      exact congrArg (D.webColour _) ((hs.slab 1).topPigments_lowerColouring W y)
    simp only [hmid] at ha harcs
    have hcol : D.IsPieceColouring g κ₀ := (isPieceColouring_webColour_iff hg).2
      ((hs.slab 1).isColouring_bottomPigments _)
    have hT : (fun i k => κ 0 (.inr (c i, k))) =
        shiftTable s.walk a fun i k => κ₀ (.inr (c i, k)) :=
      funext fun i => funext fun k =>
        (ha.eq_shiftTable hF.injective hP.1.1 hg hθ i k).1
    refine ⟨a :: A, fun l => l.casesOn κ₀ κ, hκ.cons hcol ha, ?_, ?_, fun i => ?_, fun i j => ?_,
      fun i j => ?_⟩
    · rw [SlabFoam.bottomPigments_stack]
      rfl
    · rw [SlabFoam.topPigments_stack]
      exact h₁
    · have he := PlaneWeb.IsColouring.eulerOf_monochrome
        ((hs.slab 1).isColouring_topPigments ((hs.slab 1).lowerColouring W y)) i
      rw [SlabFoam.eulerChar_monochrome_stack, he, sub_zero, mul_add, hmono, imono, hT]
      rfl
    · have he := PlaneWeb.eulerOf_bichrome
        ((hs.slab 1).isColouring_topPigments ((hs.slab 1).lowerColouring W y)) i j
      rw [SlabFoam.eulerChar_bichrome_stack, he, sub_zero, mul_add, hbi, ibi, hT]
      rfl
    · obtain ⟨t, P', rfl⟩ := hW.exists_eq_cons
      have h := SlabFoam.HasArcs.stack (hs.slab 1) W y (harcs i j) (iarcs i j)
      show SlabFoam.HasArcs y i j (Relation.Map (SlabFoam.LevelArc
        (IsPartedPoint (fun l => l.casesOn κ₀ κ) i j)
        (IsPartedSide c (s :: t :: P') (a :: A) (fun l => l.casesOn κ₀ κ) i j) (P'.length + 2))
        (SlabFoam.levelPoint (P'.length + 1)) (SlabFoam.levelPoint (P'.length + 1)))
      rw [← SlabFoam.stackArc_levelArc]
      convert h using 2
      · congr 1
        funext p q
        simp [IsPartedSide, κ₀]
      · rfl

/-- **Histories are coloured.** -/
theorem exists_colouring (hF : IsArcFrame c next inner) (hW : IsChainFoam c hg hg' P W) :
    ∀ {θ : ι → Fin 8 → ℕ}, IsProgram next inner P θ → (∀ i k, g (.inr (c i, k)) = θ i k) →
    ∀ {A : List (Fin N)} {κ : ℕ → D.Piece → Finset (Fin N)}, IsPigmentHistory c g P A κ →
      ∃ y : Colouring N W.toFoam, D.webColour g (W.bottomPigments y) = κ 0 ∧
        D.webColour g' (W.topPigments y) = κ P.length := by
  induction hW with
  | @single r r' g hg s _ hg' hs =>
    intro θ hP hθ A κ h
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 h.length_eq
    obtain ⟨γ, hγ, e⟩ := IsPieceColouring.exists_colouring (g := g) (h.colouring 0 (by simp)) hg
    obtain ⟨γ', hγ', e'⟩ := IsPieceColouring.exists_colouring (g := D.shiftThickness g 1
      (D.localWalk c s.walk)) (h.colouring 1 (by simp)) hg'
    obtain ⟨y, hb, ht⟩ := (isPieceStep_slab hg hg' hs).exists_colouring γ γ' hγ hγ' a
      (by
        have := h.change 0 a (by simp)
        rw [← e, ← e'] at this
        exact this)
    exact ⟨y, by rw [hb, ← e], by rw [ht]; exact e'⟩
  | @cons r r₁ r₂ g g₂ hg s _ hg₁ hg₂ hs P W hW ih =>
    intro θ hP hθ A κ h
    obtain ⟨a, A, rfl⟩ : ∃ a A', A = a :: A' :=
      List.exists_cons_of_ne_nil fun e => by simpa [e] using h.length_eq
    obtain ⟨z, zb, zt⟩ := ih hP.2
      (fun i k => by
        rw [shiftThickness_local hF.injective hP.1.1 hθ, nextThickness, Nat.cast_one, one_mul])
      h.tail
    obtain ⟨γ, hγ, e⟩ :=
      IsPieceColouring.exists_colouring (g := g) (h.colouring 0 (Nat.zero_le _)) hg
    obtain ⟨x, xb, xt⟩ := (isPieceStep_slab hg hg₁ hs).exists_colouring γ (W.bottomPigments z) hγ
      (W.isColouring_bottomPigments z) a (by
        have h' : D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c s.walk)) (κ 0)
            (κ (0 + 1)) := by
          have := h.change 0 a (by simp)
          cases P <;> exact this
        rw [← e, ← zb] at h'
        exact h')
    refine ⟨(hs.slab 1).glueColouring W x z xt, ?_, ?_⟩
    · rw [SlabFoam.bottomPigments_stack, (SlabFoam.restrict_glueColouring _ W x z xt).1, xb]
      exact e
    · rw [SlabFoam.topPigments_stack, (SlabFoam.restrict_glueColouring _ W x z xt).2]
      exact zt

/-- **Colourings with the same ends are equal where the ends give the pigments of the walks.** -/
theorem colouring_ext (hF : IsArcFrame c next inner) (hW : IsChainFoam c hg hg' P W) :
    ∀ {θ : ι → Fin 8 → ℕ}, IsProgram next inner P θ → (∀ i k, g (.inr (c i, k)) = θ i k) →
    ∀ {y y' : Colouring N W.toFoam}, W.bottomPigments y = W.bottomPigments y' →
      W.topPigments y = W.topPigments y' →
      (∀ A A' κ κ', IsPigmentHistory c g P A κ → IsPigmentHistory c g P A' κ' →
        κ 0 = D.webColour g (W.bottomPigments y) → κ' 0 = κ 0 →
        κ P.length = D.webColour g' (W.topPigments y) → κ' P.length = κ P.length → A = A') →
      y = y' := by
  induction hW with
  | @single r r' g hg s _ hg' hs =>
    intro θ hP hθ y y' hb ht _
    exact (isPieceStep_slab hg hg' hs).ext y y' hb ht
  | @cons r r₁ r₂ g g₂ hg s _ hg₁ hg₂ hs P W hW ih =>
    intro θ hP hθ y y' hb ht huniq
    have hθ₁ : ∀ i k, D.shiftThickness g 1 (D.localWalk c s.walk) (.inr (c i, k)) =
        nextThickness s.walk θ i k := fun i k => by
      rw [shiftThickness_local hF.injective hP.1.1 hθ, nextThickness, Nat.cast_one, one_mul]
    rw [SlabFoam.bottomPigments_stack, SlabFoam.bottomPigments_stack] at hb
    rw [SlabFoam.topPigments_stack, SlabFoam.topPigments_stack] at ht
    have hdata : ∀ z : Colouring N ((hs.slab 1).stack W).toFoam, ∃ a A κ,
        D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c s.walk))
          (D.webColour g ((hs.slab 1).bottomPigments ((hs.slab 1).lowerColouring W z)))
          (D.webColour _ ((hs.slab 1).topPigments ((hs.slab 1).lowerColouring W z))) ∧
        IsPigmentHistory c g (s :: P) (a :: A) κ ∧
          κ 0 = D.webColour g ((hs.slab 1).bottomPigments ((hs.slab 1).lowerColouring W z)) ∧
          κ (s :: P).length = D.webColour g₂ (W.topPigments ((hs.slab 1).upperColouring W z)) := by
      intro z
      obtain ⟨a, ha, -⟩ := exists_slab_data hF hP hg hθ hg₁ hs ((hs.slab 1).lowerColouring W z)
      obtain ⟨A, κ, hκ, h₀, h₁, -⟩ :=
        hW.exists_history hF hP.2 hθ₁ ((hs.slab 1).upperColouring W z)
      refine ⟨a, A, _, ha, hκ.cons ((isPieceColouring_webColour_iff hg).2
        ((hs.slab 1).isColouring_bottomPigments _)) ?_, rfl, h₁⟩
      rw [h₀, ← (hs.slab 1).topPigments_lowerColouring W z]
      exact ha
    obtain ⟨a, A, κ, ha, hκ, h₀, h₁⟩ := hdata y
    obtain ⟨a', A', κ', ha', hκ', h₀', h₁'⟩ := hdata y'
    obtain ⟨rfl, -⟩ := List.cons.inj (huniq _ _ κ κ' hκ hκ'
      (by rw [h₀, SlabFoam.bottomPigments_stack]) (by rw [h₀', h₀, hb])
      (by rw [h₁, SlabFoam.topPigments_stack]) (by rw [h₁', h₁, ht]))
    rw [← hb] at ha'
    have hlow : (hs.slab 1).lowerColouring W y = (hs.slab 1).lowerColouring W y' :=
      (isPieceStep_slab hg hg₁ hs).ext _ _ hb (webColour_injective (funext fun x =>
        Finset.ext fun i => by
          have e := (ha x i).trans (ha' x i).symm
          constructor <;> intro hi <;> by_contra hi' <;> rw [if_pos hi, if_neg hi'] at e <;>
            exact absurd e (by decide)))
    have hup : (hs.slab 1).upperColouring W y = (hs.slab 1).upperColouring W y' := by
      have hmid : W.bottomPigments ((hs.slab 1).upperColouring W y) =
          W.bottomPigments ((hs.slab 1).upperColouring W y') := by
        rw [← (hs.slab 1).topPigments_lowerColouring W y,
          ← (hs.slab 1).topPigments_lowerColouring W y', hlow]
      refine ih hP.2 hθ₁ hmid ht fun B B' μ μ' hμ hμ' e₀ e₀' e₁ e₁' => ?_
      have hc := (isPieceColouring_webColour_iff hg).2
        ((hs.slab 1).isColouring_bottomPigments ((hs.slab 1).lowerColouring W y))
      have hstep : D.IsPigmentChange a g (D.shiftThickness g 1 (D.localWalk c s.walk))
          (D.webColour g ((hs.slab 1).bottomPigments ((hs.slab 1).lowerColouring W y))) (μ 0) := by
        rw [e₀, ← (hs.slab 1).topPigments_lowerColouring W y]
        exact ha
      exact (List.cons.inj (huniq _ _ _ _ (hμ.cons hc hstep) (hμ'.cons hc (e₀' ▸ hstep))
        (by rw [SlabFoam.bottomPigments_stack]; rfl) rfl
        (by rw [SlabFoam.topPigments_stack]; exact e₁) e₁')).2
    refine ((hs.slab 1).stackColouringEquiv W).injective (Subtype.ext (Prod.ext ?_ ?_))
    exacts [hlow, hup]

end IsChainFoam

end DrawnDiagram

end GlFoam
