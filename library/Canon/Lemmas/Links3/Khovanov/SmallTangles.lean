/-
Small crossingless matchings and tangle diagrams, as examples.
-/
import Canon.Khovanov.ArcAlgebra.Compose

/-!
# Small matchings and tangle diagrams

Examples for the tests of the notions around Khovanov's arc algebras: the two crossingless matchings
of four points, the diagrams of the unknot with one crossing, a crossing between the two middle ones
of four strands, and three caps above three cups whose contraction along a matching of the middle
points has a surface of genus one.

## Main results

* `Published3.Khovanov.SmallTangles.composeMap_genus_one`: the value of that contraction.
-/

namespace Published3.Khovanov.SmallTangles

open TangleB KhovanovArc

/-- The matching of four points by two arcs side by side. -/
abbrev sideMatching : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 1, Sum.inr 0, Sum.inr 3, Sum.inr 2], by decide⟩

/-- The matching of four points by two nested arcs. -/
abbrev nestMatching : Matching 2 :=
  ⟨Sum.elim (fun i => i.elim0) ![Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- The matching of six points by three nested arcs. -/
abbrev rainbowMatching : Matching 3 :=
  ⟨Sum.elim (fun i => i.elim0)
    ![Sum.inr 5, Sum.inr 4, Sum.inr 3, Sum.inr 2, Sum.inr 1, Sum.inr 0], by decide⟩

/-- The diagrams of the unknot with one crossing: the crossing is positive for `true` and negative
for `false`. -/
def kink (t : Bool) : PD (2 * 0) (2 * 0) where
  numCrossings := 1
  edge := Sum.map (fun x => (x.1, if x.2 = 0 ∨ x.2 = 2 then x.2 + 1 else x.2 - 1)) id
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => t
  loops := 0

/-- An orientation of these diagrams. -/
def kinkOrientation (t : Bool) : (kink t).Orientation where
  out := Sum.elim (fun x => x.2 == 1 || x.2 == 2) (Sum.elim Fin.elim0 Fin.elim0)
  out_edge := by revert t; decide
  out_opp := by revert t; decide
  loopDir l := l.elim0

/-- Four strands with a crossing between the second and the third one, where the strand to the
upper right is in front. -/
def middleCrossing : PD (2 * 2) (2 * 2) where
  numCrossings := 1
  edge := Sum.elim
    (fun x => Sum.inr (![Sum.inl 1, Sum.inl 2, Sum.inr 2, Sum.inr 1] x.2))
    (Sum.elim ![Sum.inr (Sum.inr 0), Sum.inl (0, 0), Sum.inl (0, 1), Sum.inr (Sum.inr 3)]
      ![Sum.inr (Sum.inl 0), Sum.inl (0, 3), Sum.inl (0, 2), Sum.inr (Sum.inl 3)])
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun _ => false
  loops := 0
  planar := by decide +kernel

/-- The resolution of a diagram without crossings. -/
def emptyState {a b : ℕ} (D : PD a b) (h : D.numCrossings = 0) : D.State :=
  fun k => (Fin.cast h k).elim0

theorem append_emptyState {a b c : ℕ} (D₂ : PD b c) (D₁ : PD a b) (h₂ : D₂.numCrossings = 0)
    (h₁ : D₁.numCrossings = 0) (h : (D₂.stack D₁).numCrossings = 0) :
    emptyState (D₂.stack D₁) h = Fin.append (emptyState D₂ h₂) (emptyState D₁ h₁) :=
  funext fun k => (Fin.cast h k).elim0

/-- On two basis vectors the contraction has the coefficients of the surface as values. -/
theorem composeMap_single {k m n : ℕ} {D₂ : PD (2 * m) (2 * k)} {D₁ : PD (2 * n) (2 * m)}
    {s₂ : D₂.State} {s₁ : D₁.State} {s : (D₂.stack D₁).State} (hs : s = Fin.append s₂ s₁)
    (v : Generator D₂ s₂) (w : Generator D₁ s₁) (u : Generator (D₂.stack D₁) s) :
    composeMap hs (Pi.single v 1) (Pi.single w 1) u = composeCoeff hs v w u := by
  change ∑ p, ∑ q, (Pi.single v (1 : ℤ) : Generator D₂ s₂ → ℤ) p *
    (Pi.single w (1 : ℤ) : Generator D₁ s₁ → ℤ) q * composeCoeff hs p q u = _
  rw [Finset.sum_eq_single v (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp),
    Finset.sum_eq_single w (fun q _ hq => by simp [Pi.single_eq_of_ne hq]) (by simp)]
  simp

/-- Three caps, which join six points in the pairs `03`, `12`, `45`. -/
def threeCaps : PD (2 * 3) (2 * 0) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun j => Sum.inr (Sum.inl (![3, 2, 1, 0, 5, 4] j))) fun i => i.elim0)
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0
  planar := by decide +kernel

/-- Three cups, which join six points in the pairs `05`, `14`, `23`. -/
def threeCups : PD (2 * 0) (2 * 3) where
  numCrossings := 0
  edge := Sum.elim (fun x => x.1.elim0)
    (Sum.elim (fun i => i.elim0) fun j => Sum.inr (Sum.inr (![5, 4, 3, 2, 1, 0] j)))
  edge_edge := by decide
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0
  planar := by decide +kernel

/-- The matching of no points. -/
def noMatching : Matching 0 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => j.elim0, by decide⟩

/-- The matching of six points in the pairs `01`, `25`, `34`. -/
def middleMatching : Matching 3 :=
  ⟨Sum.elim (fun i => i.elim0) fun j => Sum.inr (![1, 0, 5, 4, 3, 2] j), by decide⟩

/-- Contracted along this matching, with which they form one circle each, the three caps and the
three cups give a surface of genus one, so `1 ⊗ 1` goes to `2 X`. -/
theorem composeMap_genus_one :
    composeMap (append_emptyState threeCaps threeCups rfl rfl rfl)
      (Pi.single (⟨(middleMatching, noMatching), fun _ => false⟩ : Generator threeCaps _) 1)
      (Pi.single (⟨(noMatching, middleMatching), fun _ => false⟩ : Generator threeCups _) 1)
      ⟨(noMatching, noMatching), fun _ => true⟩ = 2 := by
  refine (composeMap_single _ _ _ _).trans ?_
  decide +kernel

end Published3.Khovanov.SmallTangles
