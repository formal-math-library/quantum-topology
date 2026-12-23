/-
Endomorphisms of degree two of the corners of the mirrored third move.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ClosedWebMaps
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdExterior

/-!
# Endomorphisms of degree two of the mirrored third move

At the corners with one thick edge the mirrored third move has one bigon between two thick edges and
one more circle, and at the corner without thick edges it has three circles.  So an endomorphism of
degree two of such a corner, diagonal on colourings, is zero if it vanishes where certain pigments
at the rim of the disc agree.

* `FloerLinks.ThirdMove.hasDigonLabels_crossed`,
  `FloerLinks.ThirdMove.hasThreadLabels_crossed`: the bigon and the circles.
* `FloerLinks.ThirdMove.mapEntries_eq_zero_of_rim`: **endomorphisms that are zero.**
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat
open KhovanovStudies.LasagnaBraid FloerLinks.Sweep

noncomputable section

namespace FloerLinks.ThirdMove

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

set_option maxSynthPendingDepth 3

variable {N : ℕ} {x : BraidCorner} {v : ℝ × ℝ → Fin N}

/-- A corner in the crossed diagram, with the mirrored choices outside. -/
abbrev crossedState (x : BraidCorner) : crossed.State :=
  placedState crossedPlaced true (mirrorChoice x) x

/-- The choices at its crossings. -/
def crossedChoice (x : BraidCorner) : Fin crossedPlaces.length → ℕ :=
  fun c : Fin 8 => (![x.mask 2, x.mask 1, x.mask 0, x.mask 0, x.mask 1, x.mask 2, 0, 0] :
    Fin 8 → Fin 2) c

/-- They are those of the state. -/
theorem val_crossedState (x : BraidCorner) (c : Fin crossedPlaces.length) :
    (crossedState x c : ℕ) = crossedChoice x c := by
  obtain ⟨c | c, rfl⟩ := crossedPlaced.split.surjective c
  · refine ((val_placedState crossedPlaced true _ _).1 c).trans ?_
    change Fin 3 at c
    fin_cases c <;> rfl
  · refine (val_inner _ x c).trans ?_
    fin_cases c <;> rfl

/-- Labels of lattice points, as labels of points. -/
def pointLabel {k : ℕ} [NeZero k] (l : ℤ × ℤ → Fin k) : ℝ × ℝ → Fin k :=
  Function.extend intPoint l 0

/-- The label of a lattice point. -/
theorem pointLabel_intPoint {k : ℕ} [NeZero k] (l : ℤ × ℤ → Fin k) (z : ℤ × ℤ) :
    pointLabel l (intPoint z) = l z :=
  intPoint_injective.extend_apply _ _ _

/-- Pigments that fit are known from where the labels begin. -/
theorem eq_of_starts (h : FitsJoints (crossedState x) v) {k : ℕ} [NeZero k] {l : ℤ × ℤ → Fin k}
    {A : List (ℤ × ℤ)} (hl : ∀ t ∈ Lattice.segments crossedPlaces crossedLinks,
      wayBack (passages crossedPlaces.get crossedLinks (crossedChoice x)) A 30 t.1 =
        A.getD (l t.1) 0) :
    jointPigments (crossedState x) v = jointPigments (crossedState x)
      ((fun i : Fin k => v (intPoint (A.getD i 0))) ∘ pointLabel l) := by
  refine jointPigments_eq_iff.2 fun e => ?_
  show v (intPoint (Lattice.seg crossedPlaces crossedLinks e).1) = v (intPoint (A.getD
    (pointLabel l (intPoint (Lattice.seg crossedPlaces crossedLinks e).1)) 0))
  rw [pointLabel_intPoint, ← hl (Lattice.seg crossedPlaces crossedLinks e) (List.get_mem _ _)]
  obtain ⟨h₁, h₂⟩ := (Lattice.fitsJoints_diagram (u := v ∘ intPoint) fun _ => rfl).1 h
  refine (wayBack_eq (u := v ∘ intPoint) (eq_of_passage (u := v ∘ intPoint) h₁ fun c hc => ?_)
    _ _ _).symm
  exact (h₂ c).2.resolve_right fun h =>
    absurd (h.1.symm.trans ((val_crossedState x c).trans hc)) one_ne_zero

/-- Pigments given by labels fit if they do at the lattice points. -/
theorem fitsJoints_comp {k : ℕ} [NeZero k] {l : ℤ × ℤ → Fin k} {w : Fin k → Fin N} :
    FitsJoints (crossedState x) (w ∘ pointLabel l) ↔
      (∀ t ∈ crossedLinks, w (l t.2) = w (l t.1)) ∧ ∀ c : Fin crossedPlaces.length,
        let a := fun k => w (l (Lattice.innerNode (crossedPlaces.get c) k))
        (crossedChoice x c = 1 → a 0 ≠ a 1) ∧
          (a 2 = a 1 ∧ a 3 = a 0 ∨ crossedChoice x c = 1 ∧ a 2 = a 0 ∧ a 3 = a 1) := by
  simp only [← val_crossedState]
  exact Lattice.fitsJoints_diagram (u := fun z => w (l z)) fun z =>
    congrArg w (pointLabel_intPoint l z)

/-- The corners with one thick edge. -/
def digonCorner (s : Fin 2) : BraidCorner :=
  ![.a, .b] s

/-- The labels of the joints at these corners: on the two strands with thick edges, the middle one
first, they depend on whether the joint is between these. -/
def digonLabel (s : Fin 2) (z : ℤ × ℤ) : Fin 5 :=
  let u := if ![4, 9] s ≤ z.2 ∧ z.2 ≤ ![40, 35] s then 1 else 0
  ![![![1, 0, 4], ![3, 2, 4]], ![![4, 0, 1], ![4, 2, 3]]] s u (strandOf z)

/-- Where the joints with each label begin. -/
def digonStarts (s : Fin 2) : List (ℤ × ℤ) :=
  ![[(4, 44), (0, 44), (4, 4), (0, 4), (9, 0)], [(4, 39), (8, 39), (4, 9), (8, 9), (-1, 0)]] s

/-- Four labels at a thick edge, from the left before it. -/
def AtThick (a b c d : Fin 5) : Prop :=
  a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 3 ∨ a = 3 ∧ b = 2 ∧ c = 0 ∧ d = 1 ∨
    a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2 ∨ a = 2 ∧ b = 3 ∧ c = 1 ∧ d = 0

instance {a b c d : Fin 5} : Decidable (AtThick a b c d) := inferInstanceAs (Decidable (_ ∨ _))

/-- The pigments of these labels fit if those below and above the thick edges do. -/
theorem AtThick.iff {a b c d : Fin 5} (h : AtThick a b c d) (w : Fin 5 → Fin N) :
    (w 0 ≠ w 1 ∧ (w 2 = w 0 ∧ w 3 = w 1 ∨ w 2 = w 1 ∧ w 3 = w 0)) ↔
      w a ≠ w b ∧ (w c = w b ∧ w d = w a ∨ w c = w a ∧ w d = w b) := by
  obtain ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ := h <;> grind

/-- The last label is not among them. -/
theorem AtThick.ne {a b c d : Fin 5} (h : AtThick a b c d) : a ≠ 4 ∧ b ≠ 4 := by
  obtain ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ := h <;> decide

/-- **The labels at the corners with one thick edge.** -/
theorem hasDigonLabels_crossed (s : Fin 2) :
    HasDigonLabels (crossedState (digonCorner s)) (pointLabel (digonLabel s)) := by
  have table : (∀ s : Fin 2, ∀ t ∈ crossedLinks, digonLabel s t.2 = digonLabel s t.1) ∧
      (∀ (s : Fin 2) (c : Fin crossedPlaces.length),
        let l := digonLabel s ∘ Lattice.innerNode (crossedPlaces.get c)
        crossedChoice (digonCorner s) c = 0 ∧ l 2 = l 1 ∧ l 3 = l 0 ∨
          crossedChoice (digonCorner s) c = 1 ∧ AtThick (l 0) (l 1) (l 2) (l 3)) ∧
      (∀ s : Fin 2, ∃ c : Fin crossedPlaces.length, crossedChoice (digonCorner s) c = 1) ∧
      ∀ s : Fin 2, ∀ t ∈ Lattice.segments crossedPlaces crossedLinks,
        wayBack (passages crossedPlaces.get crossedLinks (crossedChoice (digonCorner s)))
          (digonStarts s) 30 t.1 = (digonStarts s).getD (digonLabel s t.1) 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨hl, hc, hs, hw⟩ := table
  refine ⟨fun {N} w => fitsJoints_comp.trans ⟨fun h => ?_, fun h =>
    ⟨fun t ht => congrArg w (hl s t ht), fun c => ?_⟩⟩, fun hv => ⟨_, eq_of_starts hv (hw s)⟩,
    fun c h => ?_⟩
  · obtain ⟨c, h₁⟩ := hs s
    obtain ⟨h₀, -⟩ | ⟨-, h₂⟩ := hc s c
    · exact absurd (h₁.symm.trans h₀) one_ne_zero
    · have := h.2 c
      exact (h₂.iff w).2 ⟨this.1 h₁, this.2.imp_right And.right⟩
  · obtain ⟨h₀, h₁, h₂⟩ | ⟨h₁, h₂⟩ := hc s c
    · exact ⟨fun e => absurd (e.symm.trans h₀) one_ne_zero, .inl ⟨congrArg w h₁, congrArg w h₂⟩⟩
    · have := (h₂.iff w).1 h
      exact ⟨fun _ => this.1, this.2.imp_right fun e => ⟨h₁, e⟩⟩
  · obtain ⟨h₀, -⟩ | ⟨-, h₂⟩ := hc s c
    · exact absurd ((val_crossedState _ c).trans h₀) h
    · have node : ∀ k, pointLabel (digonLabel s) (crossed.node c k) =
          digonLabel s (Lattice.innerNode (crossedPlaces.get c) k) := fun k => by
        rw [Lattice.node_diagram, pointLabel_intPoint]
      rw [node, node]
      exact h₂.ne

/-- **The labels at the corner without thick edges.** -/
theorem hasThreadLabels_crossed : HasThreadLabels (crossedState .none) (pointLabel strandOf) := by
  have table : (∀ t ∈ crossedLinks, strandOf t.2 = strandOf t.1) ∧
      (∀ c : Fin crossedPlaces.length, crossedChoice .none c = 0 ∧
        let l := strandOf ∘ Lattice.innerNode (crossedPlaces.get c)
        l 2 = l 1 ∧ l 3 = l 0) ∧
      ∀ t ∈ Lattice.segments crossedPlaces crossedLinks,
        wayBack (passages crossedPlaces.get crossedLinks (crossedChoice .none))
          [(-1, 0), (4, -1), (9, 0)] 30 t.1 =
            [(-1, 0), (4, -1), (9, 0)].getD (strandOf t.1) 0 := by
    refine ⟨?_, ?_, ?_⟩ <;> decide +kernel
  obtain ⟨hl, hc, hw⟩ := table
  refine ⟨fun c => (val_crossedState _ c).trans (hc c).1, fun w => fitsJoints_comp.2
    ⟨fun t ht => congrArg w (hl t ht), fun c => ⟨fun e => ?_, .inl ?_⟩⟩,
    fun hv => ⟨_, eq_of_starts hv hw⟩⟩
  · exact absurd (e.symm.trans (hc c).1) one_ne_zero
  · exact ⟨congrArg w (hc c).2.1, congrArg w (hc c).2.2⟩

/-- Where one thick edge joins two strands, the middle one has the pigment of the third strand at
the rim; where there is none, it has that of another strand. -/
def MeetsAtRim (v : ℝ × ℝ → Fin N) : BraidCorner → Prop
  | .a => v (intPoint (4, -1)) = v (intPoint (9, 0)) ∨ v (intPoint (4, 25)) = v (intPoint (9, 24))
  | .b => v (intPoint (-1, 0)) = v (intPoint (4, -1)) ∨
      v (intPoint (-1, 24)) = v (intPoint (4, 25))
  | .none => v (intPoint (-1, 0)) = v (intPoint (4, -1)) ∨
      v (intPoint (4, -1)) = v (intPoint (9, 0))
  | _ => True

/-- **An endomorphism of degree two of a corner of the crossed diagram is zero** if it is diagonal
on colourings and has no entries where pigments meet at the rim. -/
theorem mapEntries_eq_zero_of_rim (hN : 0 < N)
    {φ : StateSpace N ℤ (crossedPlaced.E.resolution (crossedState x)) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (crossedPlaced.E.resolution (crossedState x))}
    (h : ∀ γ γ', mapEntries φ γ γ' ≠ 0 → γ = γ')
    (hdeg : ∀ j, ∀ p ∈ StateSpace.part N ℤ (crossedPlaced.E.resolution (crossedState x)) j,
      φ p ∈ StateSpace.part N ℤ (crossedPlaced.E.resolution (crossedState x)) (j + 2))
    (hz : ∀ γ v, pigments (⟨_, γ⟩ : Coloured N crossedPlaced.E) = jointPigments (crossedState x) v →
      MeetsAtRim v x → mapEntries φ γ γ = 0) (γ γ') : mapEntries φ γ γ' = 0 := by
  have rim : ∀ {k : ℕ} [NeZero k] (l : ℤ × ℤ → Fin k) (w : Fin k → Fin N) z,
      (w ∘ pointLabel l) (intPoint z) = w (l z) := fun l w z => congrArg w (pointLabel_intPoint l z)
  cases x
  case a =>
    refine (hasDigonLabels_crossed 0).eq_zero crossedPlaced.uncoloured hN h hdeg
      (fun w hw γ e => hz γ _ e ?_) γ γ'
    simp only [MeetsAtRim, rim]
    exact hw
  case b =>
    refine (hasDigonLabels_crossed 1).eq_zero crossedPlaced.uncoloured hN h hdeg
      (fun w hw γ e => hz γ _ e ?_) γ γ'
    simp only [MeetsAtRim, rim]
    exact hw.imp Eq.symm Eq.symm
  case none =>
    refine hasThreadLabels_crossed.eq_zero crossedPlaced.uncoloured hN h hdeg
      (fun w hw γ e => hz γ _ e ?_) γ γ'
    simp only [MeetsAtRim, rim]
    exact hw
  all_goals
    by_contra hne
    obtain rfl := h γ γ' hne
    obtain ⟨v, -, e⟩ := exists_jointPigments hN crossedPlaced.uncoloured ⟨_, γ⟩
    exact hne (hz γ v e trivial)

end FloerLinks.ThirdMove

end
