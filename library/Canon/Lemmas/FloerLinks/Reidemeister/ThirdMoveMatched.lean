/-
The maps of the matched cubes of a placed third move, as pieces in the disc.
-/
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeMaps
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveCubeTerms
import Canon.Lemmas.FloerLinks.Reidemeister.ThirdMoveRenaming
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelTriple

/-!
# The matched cubes of a placed diagram

In every placed diagram the two cubes match through the triple edges and the turns.  The maps
across the cubes that the matching gives have for components between two corners pieces in the
disc, one list for all placed diagrams.

* `FloerLinks.ThirdMove.Placed.matched`: the matching.
* `FloerLinks.ThirdMove.hasTerms_crossEntry`: the components are pieces.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel FoamCat

namespace FloerLinks.ThirdMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ}

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- **The two cubes of a placed diagram match.** -/
noncomputable def Placed.matched (P : Placed) (N : ℕ) (o : Fin P.m → Fin 2) :
    BraidCube.Match ((P.splitting N true).cube o) ((P.splitting N false).cube o) where
  top := BraidCube.topMap (P.trip N o true) (P.trip N o false)
    (P.word.tripleEdge P.uncoloured N o)
  topInv := BraidCube.topMap (P.trip N o false) (P.trip N o true)
    (P.word.tripleEdge P.uncoloured N o).symm
  ab := (P.turns N).ab (hD := P.uncoloured) o
  bc := PairTurns.bc P.uncoloured P.split N ℤ o
  b := (P.turns N).b (hD := P.uncoloured) o
  c := PairTurns.c P.uncoloured P.split N ℤ o
  none := PairTurns.none P.uncoloured P.split N ℤ o
  top_spec := ⟨BraidCube.topPart_topMap _ _ _, BraidCube.topPart_topMap _ _ _,
    BraidCube.topMap_topMap _ _ _,
    fun x => BraidCube.topMap_topMap (P.trip N o false) (P.trip N o true)
      (P.word.tripleEdge P.uncoloured N o).symm x⟩
  top_step := (P.word.stepsAgree_topPair P.uncoloured N P.isPositive_three).top_step o
  ab_step := (P.turns N).ab_step o (P.splitting N true) (P.splitting N false)
    (cubeSplitting_G (P.isPositive_three true) (P.word.triangle true) o)
  bc_step := (P.turns N).bc_step o (P.splitting N true) (P.splitting N false)
    (cubeSplitting_G (P.isPositive_three false) (P.word.triangle false) o)
  bot_step := (P.turns N).bot_step o (P.splitting N true) (P.splitting N false)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
/-- The matching is natural. -/
theorem Placed.isNatural_matched (P : Placed) (N : ℕ) :
    BraidCube.Match.IsNatural (cubeFamily P.uncoloured P.split (braidThree true) N ℤ)
      (cubeFamily P.uncoloured P.split (braidThree false) N ℤ)
      (cubeStep P.uncoloured P.split (braidThree true) N ℤ)
      (cubeStep P.uncoloured P.split (braidThree false) N ℤ) (P.matched N) where
  top := (P.word.topPair P.uncoloured N P.isPositive_three).isNaturalPart_top
    (isNaturalPart_cubeMap N ℤ (P.isPositive_three true) (by decide))
    (P.splitting N true).natural.2
    (isNaturalPart_cubeMap N ℤ (P.isPositive_three false) (by decide))
    (P.splitting N false).natural.2
  pairs := (P.turns N).isNatural_pairs
  singles := (P.turns N).isNatural_singles
  symm_part := (P.turns N).symm_part

variable {l l' : Bool}
  {top : ∀ (P : Placed) o,
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .abc →ₗ[SymPoly N ℤ]
    CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .abc}
  {ab : ∀ (P : Placed) o,
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .ab →ₗ[SymPoly N ℤ]
    CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .bc}
  {bc : ∀ (P : Placed) o,
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .bc →ₗ[SymPoly N ℤ]
    CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .ab}
  {b : ∀ (P : Placed) o,
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .b →ₗ[SymPoly N ℤ]
    CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .c}
  {c : ∀ (P : Placed) o,
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .c →ₗ[SymPoly N ℤ]
    CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .b}
  {none : ∀ (P : Placed) o,
    CornerSpace P.uncoloured P.split (braidThree l) N ℤ o .none →ₗ[SymPoly N ℤ]
    CornerSpace P.uncoloured P.split (braidThree l') N ℤ o .none}

set_option maxHeartbeats 4000000 in
/-- **The components across two cubes have terms** when the maps of the matching and those of
the cubes that they go through have. -/
theorem hasTerms_crossEntry
    {K : ∀ (P : Placed) (o : Fin P.m → Fin 2), BraidCube.Over (SymPoly N ℤ)
      (CornerSpace P.uncoloured P.split (braidThree l) N ℤ) o}
    {L : ∀ (P : Placed) (o : Fin P.m → Fin 2), BraidCube.Over (SymPoly N ℤ)
      (CornerSpace P.uncoloured P.split (braidThree l') N ℤ) o}
    (kA : HasTerms fun P o => (K P o).abcA) (kC : HasTerms fun P o => (K P o).abcC)
    (kac : HasTerms fun P o => (K P o).acA) (kG : HasTerms fun P o => (K P o).G)
    (kH : HasTerms fun P o => (K P o).H) (lB : HasTerms fun P o => (L P o).abB)
    (lG : HasTerms fun P o => (L P o).G)
    (ht : HasTerms top) (hab : HasTerms ab) (hbc : HasTerms bc)
    (hb : HasTerms b) (hc : HasTerms c) (hn : HasTerms none) (x y : BraidCorner) :
    HasTerms fun P o => crossEntry (S := fun x => CornerSpace P.uncoloured P.split (braidThree l)
        N ℤ o x) (S' := fun x => CornerSpace P.uncoloured P.split (braidThree l') N ℤ o x)
      (K P o) (L P o) (top P o) (ab P o) (bc P o) (b P o) (c P o) (none P o) x y := by
  cases x <;> cases y <;> dsimp only [crossEntry]
  case abc.abc => exact ht
  case bc.ab => exact hbc
  case ac.ab => exact hbc.comp (kA.comp kH)
  case bc.ac => exact (lG.comp (lB.comp hbc)).neg
  case ac.ac => exact (lG.comp (lB.comp (hbc.comp (kA.comp kH)))).neg
  case ab.bc => exact hab
  case ac.bc => exact hab.comp (kC.comp kH)
  case c.b => exact hc
  case a.b => exact hc.comp (kac.comp kG)
  case b.c => exact hb
  case none.none => exact hn
  all_goals exact hasTerms_zero (isPlacedWeb_corner l _) (isPlacedWeb_corner l' _)

end FloerLinks.ThirdMove
