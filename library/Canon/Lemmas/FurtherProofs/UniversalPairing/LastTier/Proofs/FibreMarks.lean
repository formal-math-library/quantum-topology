/-
The exceptional fibres of the Seifert vertices of a manifold over a surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.InnerMarks
import Canon.Lemmas.FurtherProofs.UniversalPairing.LastTier.Proofs.SidePieces
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.FramedTree
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.Proofs.OuterSides
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.SeifertVertices
import Canon.Lemmas.FurtherProofs.UniversalPairing.TorusCount.Proofs.SurfaceTori
import Canon.Lemmas.FurtherProofs.UniversalPairing.VisibleTorus.Proofs.Side

/-!
# The exceptional fibres of a manifold over a surface

A manifold with boundary `S` is cut along tori.  The exceptional fibres of its Seifert pieces off
the boundary do not move into `S`.  So they are the exceptional fibres inside the manifold that see
the mark of the piece.

## Main results

* `UniversalPairing.exists_innerFibre`: the exceptional fibres inside the manifold.
* `UniversalPairing.IsTorusSide.smul_ne_of_centralizer_le`: exceptional fibres are not in `S`.
* `UniversalPairing.IsTorusSide.isSeifertMarking`: the marks of the Seifert pieces.
-/

noncomputable section

open Set Function MulAction BordismB FieldTheoryResults.UniversalPairing
open Path.Homotopic.Quotient renaming mk → qmk
open Canon (Piece TwoSidedCut)

namespace UniversalPairing

/-- **An exceptional fibre** of a vertex off the boundary does not move into the surface. -/
theorem IsTorusSide.smul_ne_of_centralizer_le {S : ClosedOrientedManifold 2} [Nonempty S.carrier]
    {A : SigmaManifold S} [ConnectedSpace A.carrier] {C : TwoSidedCut A.carrier} {a : A.carrier}
    {ι : Type*} {s : ι → S.carrier} {g : ∀ k, Path a (boundaryInclusion A (s k))}
    (h : IsTorusSide C g) {v : Piece a C.surfaceᶜ ⊕ Piece a (torusBoundary A.carrier)}
    (hv : v ∈ h.inner) {x : FundamentalGroup A.carrier a} (hxv : x • v = v)
    (hx : Subgroup.centralizer {x} ≤ Subgroup.zpowers x)
    (e : Piece a (range (boundaryInclusion A))) : x • e ≠ e := fun he => by
  obtain ⟨y, hy, q, rfl⟩ := e.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨p, rfl⟩ := id hy
  exact hv.1 (eq_of_smul_eq h.isTorusTree.isCommutativeTree
    (fun _ _ hab => (isTorusGroup_of_mulEquiv (h.isTorusTree.edge hab).some).not_isCyclic)
    (fun k _ hk => hx (Subgroup.mem_centralizer_singleton_iff.2 hk.eq)) hxv
    (h.smul_boundaryVertex hy he) ▸ h.boundaryVertex_mem (h.range_subset_compl hy) q)

variable {S : ClosedOrientedManifold 2} {A : Bool → SigmaManifold S} {a : ∀ x, (A x).carrier}
  {x : Bool}

/-- The mark of a fibre class is determined by each of its members. -/
theorem MarksAgree.eq_of_isFibre (hA : MarksAgree A) {v w : sideMarks a x}
    {y : FundamentalGroup (A x).carrier (a x)} (hv : v.1.IsFibre y) (hw : w.1.IsFibre y) :
    v = w := by
  obtain ⟨X, a', b', i, j, h⟩ := SigmaManifold.exists_isUnion (A x) (A x)
  refine Subtype.ext ?_
  rw [← footprint_sideMark hA (isPart_left h), Mark.isFibre_footprint] at hv hw
  obtain ⟨_, hv⟩ := hv
  obtain ⟨_, hw⟩ := hw
  rw [← footprint_sideMark hA (isPart_left h) v, ← footprint_sideMark hA (isPart_left h) w, hv, hw]

variable {g : ∀ x (k : ConnectedComponents S.carrier),
    Path (a x) (boundaryInclusion (A x) (Quotient.out k))} {hA : MarksAgree A}
  {hinj : ∀ x s, Injective (FundamentalGroup.map (boundaryInclusion (A x)) s)}
  {hfin : ∀ x, Finite (orbitRel.Quotient (FundamentalGroup (A x).carrier (a x)) (sideMarks a x))}
  {R : Type} {s t : R → ConnectedComponents S.carrier}
  {outer : ∀ x, R → FundamentalGroup (A x).carrier (a x)}

/-- **The exceptional fibres inside a part** are the elements of the fibre classes that generate
their centralisers and avoid the boundary. -/
theorem exists_innerFibre {F : FreePieces (basedMarks g hA hinj hfin (s := s) (t := t) outer x) Bool
      (Multiplicative ℤ)} (hF : F = innerFibres g hA hinj hfin s t outer x) :
    Injective (F.val (.ofAdd 1)) ∧
      (∀ p, (show sideMarks a x from F.op false p).1.IsFibre (F.val (.ofAdd 1) p) ∧
        Subgroup.centralizer {F.val (.ofAdd 1) p} ≤ Subgroup.zpowers (F.val (.ofAdd 1) p)) ∧
      ∀ (t : sideMarks a x) (y : FundamentalGroup (A x).carrier (a x)), t.1.IsFibre y →
        Subgroup.centralizer {y} ≤ Subgroup.zpowers y →
        (∀ e : Piece (a x) (range (boundaryInclusion (A x))), y • e ≠ e) →
          ∃ p, F.op false p = t ∧ F.val (.ofAdd 1) p = y := by
  subst hF
  refine ⟨fun p q (e : p.1.1 (.ofAdd 1) = q.1.1 (.ofAdd 1)) => ?_, fun p => ⟨p.2.2.1, fun k hk =>
    mem_zpowers_of_mem_range (p.2.1.1.centralizer_eq.le hk)⟩, fun t y hy hc he => ?_⟩
  · refine Subtype.ext (Prod.ext (MonoidHom.ext_mint e) (funext fun o => ?_))
    cases o
    exacts [hA.eq_of_isFibre p.2.2.1 (e ▸ q.2.2.1), hA.eq_of_isFibre p.2.2.2 (e ▸ q.2.2.2)]
  · let θ : Multiplicative ℤ →* FundamentalGroup (A x).carrier (a x) := zpowersHom _ y
    have hθ : θ (.ofAdd 1) = y := zpow_one y
    have hθc : Subgroup.centralizer {θ (.ofAdd 1)} = θ.range := by
      refine (range_le_centralizer _).antisymm' ?_
      rw [hθ]
      exact hc.trans (Subgroup.zpowers_le.2 ⟨_, hθ⟩)
    exact ⟨⟨(θ, fun _ => t), ⟨⟨trivial, hθc⟩, fun e h => he e (h ⟨_, hθ⟩)⟩, hθ.symm ▸ hy,
      hθ.symm ▸ hy⟩, rfl, hθ⟩

variable [Nonempty S.carrier] [ConnectedSpace (A x).carrier] {C : TwoSidedCut (A x).carrier}

/-- The marks of the Seifert pieces are known when the pieces of one kind are the elements of the
fibre classes that generate their centralisers and avoid the boundary. -/
theorem IsTorusSide.isSeifertMarking_of_exists (h : IsTorusSide C (g x)) (w : sideMarks a x)
    {Λ : Type*} {O Q P : Λ → Type} [∀ l, MulAction (FundamentalGroup (A x).carrier (a x)) (P l)]
    {U : PieceMarking O Q (Fin 3) (FundamentalGroup (A x).carrier (a x)) (sideMarks a x) P}
    (hU : ∀ t, U.col t = t.1.colour) {κ : Λ} {o : O κ} {r : Q κ} (hr : Injective (U.val κ r))
    (hp : ∀ p, (U.op κ o p).1.IsFibre (U.val κ r p) ∧
      Subgroup.centralizer {U.val κ r p} ≤ Subgroup.zpowers (U.val κ r p))
    (hex : ∀ (t : sideMarks a x) y, t.1.IsFibre y → Subgroup.centralizer {y} ≤ Subgroup.zpowers y →
      (∀ e : Piece (a x) (range (boundaryInclusion (A x))), y • e ≠ e) →
        ∃ p, U.op κ o p = t ∧ U.val κ r p = y) :
    IsSeifertMarking U 0 o r h.tree h.inner (h.innerMark w) where
  isVertexMark := h.isVertexMark_innerMark w
  col_eq_iff {v} hv := by
    rw [hU, h.coe_innerMark w hv]
    refine ⟨fun h0 => (h.isLatticeVertex_or hv).resolve_left fun hl => ?_, fun ⟨t, ht⟩ => ?_⟩
    · rw [h.pieceFootprint_of_isLatticeVertex hl] at h0
      exact one_ne_zero h0
    · rw [h.pieceFootprint_of_isSeifertVertex ht]
  smul_eq {v t y} hv ht hy := by
    rw [← (h.isVertexMark_innerMark w).map_smul y hv,
      mem_stabilizer_iff.1 ((h.stabilizer_mk ht).le hy)]
  exists_piece {v t y} hv ht hy hc := by
    refine hex _ y ?_ hc (h.smul_ne_of_centralizer_le hv ?_ hc)
    · rw [h.coe_innerMark w hv, h.pieceFootprint_of_isSeifertVertex ht]
      exact ⟨rfl, hy⟩
    · refine mem_stabilizer_iff.1 ((h.stabilizer_mk ht).le ?_)
      rw [← hy, mem_stabilizer_iff, PowerClass.smul_mk, mul_inv_cancel_right]
  mk_val {v t p} hv ht hpv := by
    obtain ⟨⟨-, h1⟩, h2⟩ := hp p
    rw [hpv, h.coe_innerMark w hv, h.pieceFootprint_of_isSeifertVertex ht] at h1
    exact ⟨h1, h2⟩
  injective := hr

/-- **The marks of the Seifert pieces**: the exceptional fibres of a Seifert piece off the boundary
are those inside the manifold that see the mark of the piece. -/
theorem IsTorusSide.isSeifertMarking
    (h : IsTorusSide C (basedMarks g hA hinj hfin (s := s) (t := t) outer x).arc)
    (w : sideMarks a x)
    {F : ∀ k : PieceKind, FreePieces (basedMarks g hA hinj hfin (s := s) (t := t) outer x) Bool
      k.Index} (hF : F .fibre = innerFibres g hA hinj hfin s t outer x) :
    IsSeifertMarking (FreePieces.marking F) 0 (κ := .fibre) false
      (Multiplicative.ofAdd (1 : ℤ) : PieceKind.fibre.Index) h.tree h.inner
        (h.innerMark (a := a) w) := by
  let _ (k : PieceKind) : MulAction (FundamentalGroup (A x).carrier (a x)) (F k).Pt := (F k).action
  obtain ⟨h1, h2, h3⟩ := exists_innerFibre hF
  exact IsTorusSide.isSeifertMarking_of_exists (g := g) h w (U := FreePieces.marking F)
    (fun _ => rfl) h1 h2 h3

end UniversalPairing
