/-
The hypotheses of the map of one half of a slide of lower circles.
-/
import Canon.Lemmas.FloerApplications.Based.HS.PairData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Lower.Map
import Canon.Lemmas.FloerAnalysis.HS.Proofs.TranslateRegion
import Canon.Lemmas.FloerAnalysis.HS.TriangleJumps

/-!
# What the map of a half slide needs

Two disjoint places of a half hold closed neighbourhoods of the cores, with the meetings of the two
families in them.  In these places the generators split, the discs of the selected families have
the indices of a middle pair and of nice left pieces, and each numbered pair has regions of small
translates with test points outside them that detect the left classes of index at most zero.  Only
numbered pairs reach numbered pairs.

## Main definitions

* `FloerTheory.BorderedUniqueness.Lower.pieceGlue`: a pair of tuples as one tuple.
* `FloerTheory.BorderedUniqueness.Lower.IsLowerPlaces`: the places.
* `FloerTheory.BorderedUniqueness.Lower.IsSplitDiscs`, `IsSplitTriangles`: split discs, triangles.
* `FloerTheory.BorderedUniqueness.Lower.HasLeftTests`: test points of left regions.
* `FloerTheory.BorderedUniqueness.Lower.HasLeftRegions`: the regions of a numbered pair.
* `FloerTheory.BorderedUniqueness.Lower.IsLowerPairData`: discs and triangles of the pieces.
* `FloerTheory.BorderedUniqueness.Lower.IsLowerMapData`: the hypotheses of the map.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Function HeegaardFloer BorderedFloer BorderedFloer.Gluing
open FloerAnalysis hiding MultiDiagram MultiAnalyticData
open Manifold3 (circleSet)
open FarFloer.Based
open FloerTheory.BorderedUniqueness.Cap
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness.Lower

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- A tuple of a capped piece and one of the piece left to it as a tuple of the glued diagram. -/
abbrev pieceGlue (R : SymmetricProductSpace (GluedSurface L H) H.genus)
    (Lt : SymmetricProductSpace (GluedSurface L H) L.genus) :
    SymmetricProductSpace (GluedSurface L H) (gluedBased L H).d :=
  castTuple (add_comm H.genus L.genus)
    (gluePair (OpenPartialHomeomorph.refl (GluedSurface L H)) (R, Lt))

variable {b b' : Fin (L.genus + H.genus) → Circle → GluedSurface L H}

/-- **The places of a half**: for each capped piece two disjoint open sets off the basepoint with
closed neighbourhoods of the cores, which hold the upper circles inside and the meetings of the
two families. -/
structure IsLowerPlaces (_h : IsLowerTriple b b')
    (U V Kl Kr : Fin 2 → Set (GluedSurface L H)) : Prop where
  /-- The left place is open. -/
  isOpen_left : ∀ i, IsOpen (U i)
  /-- The right place is open. -/
  isOpen_right : ∀ i, IsOpen (V i)
  /-- They are disjoint. -/
  disjoint : ∀ i, Disjoint (U i) (V i)
  /-- They miss the basepoint. -/
  basepoint : ∀ i, gluedBasepoint L H ∉ U i ∪ V i
  /-- The left set is closed. -/
  isClosed_left : ∀ i, IsClosed (Kl i)
  /-- The right set is closed. -/
  isClosed_right : ∀ i, IsClosed (Kr i)
  /-- The left set is in the left place. -/
  left_subset : ∀ i, Kl i ⊆ U i
  /-- The right set is in the right place. -/
  right_subset : ∀ i, Kr i ⊆ V i
  /-- It holds the left core. -/
  leftCore_subset : ∀ i, leftCore L H ⊆ Kl i
  /-- It holds the right core. -/
  rightCore_subset : ∀ i, rightCore L H ⊆ Kr i
  /-- The upper circles are inside. -/
  upper_subset : ∀ i, circleSet (gluedBased L H).upper ⊆ interior (Kl i ∪ Kr i)
  /-- So are the meetings of the two families. -/
  inter_subset : ∀ i, circleSet b ∩ circleSet b' ⊆ Kl i ∪ Kr i
  /-- Those of the selected families are on the right. -/
  capped_inter : ∀ i, circleSet (cappedSelect b i) ∩ circleSet (cappedSelect b' i) ⊆ Kr i

/-- **Split discs**: a non-constant disc of `c` and the upper circles at `P` that avoids `w`, from
a pair in the places, ends in one and has a left disc of at most its index, at least one, with its
multiplicities off the right place and at `w`. -/
def IsSplitDiscs (j : Fin 2) (c : Fin (L.genus + H.genus) → Circle → GluedSurface L H)
    (U V : Set (GluedSurface L H)) {m : ℕ} (w : Fin m → GluedSurface L H)
    (P : EndomorphismPath 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) : Prop :=
  ∀ (gR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
    (gL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
    (g g' : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)
    (φ : WhitneyClass (torus (range ∘ c)) (torus (range ∘ (gluedBased L H).upper)) g g'),
    gR ∈ torus (range ∘ cappedSelect c j) ∩ torus (range ∘ (cappedBased L H j).upper) →
    gL ∈ torus (range ∘ leftSelect c j) ∩ torus (range ∘ leftUpper L H) →
    (∀ a ∈ points gR, a ∈ V) → (∀ a ∈ points gL, a ∈ U) → g = pieceGlue gR gL →
    g ∈ torus (range ∘ c) ∩ torus (range ∘ (gluedBased L H).upper) →
    g' ∈ torus (range ∘ c) ∩ torus (range ∘ (gluedBased L H).upper) →
    IsWFree (range ∘ c) (range ∘ (gluedBased L H).upper) w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) P
      (torus (range ∘ c)) (torus (range ∘ (gluedBased L H).upper)) g g' φ, (∃ z z', u z ≠ u z') →
    ∃ (g'R : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (g'L : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (φL : WhitneyClass (torus (range ∘ leftSelect c j)) (torus (range ∘ leftUpper L H)) gL g'L)
      (ν μ : ℤ),
      g'R ∈ torus (range ∘ cappedSelect c j) ∩ torus (range ∘ (cappedBased L H j).upper) ∧
      g'L ∈ torus (range ∘ leftSelect c j) ∩ torus (range ∘ leftUpper L H) ∧
      (∀ a ∈ points g'R, a ∈ V) ∧ (∀ a ∈ points g'L, a ∈ U) ∧ g' = pieceGlue g'R g'L ∧
      (∃ uL, uL ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ leftSelect c j)) (torus (range ∘ leftUpper L H)) gL g'L φL) ∧
      IsMaslovIndex (range ∘ c) (range ∘ (gluedBased L H).upper) φ μ ∧
      IsMaslovIndex (range ∘ leftSelect c j) (range ∘ leftUpper L H) φL ν ∧ ν ≤ μ ∧ 1 ≤ μ ∧
      ∀ q : GluedSurface L H, q ∉ V ∨ q ∈ range w →
        q ∉ circleSet c ∪ circleSet (gluedBased L H).upper → ∀ k,
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ c)
          (range ∘ (gluedBased L H).upper) q φ k →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ leftSelect c j)
          (range ∘ leftUpper L H) q φL k

/-- **Split triangles**: a triangle of a half in the family `F` that avoids `w`, from pairs of side
`i` in the places, ends in one and has a left triangle of at most its index, with its
multiplicities off the right place and at `w`. -/
def IsSplitTriangles (_h : IsLowerTriple b b') (i : Fin 2) (U V : Set (GluedSurface L H))
    {m : ℕ} (w : Fin m → GluedSurface L H)
    (F : EndomorphismFamily 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)) : Prop :=
  ∀ (xR yR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
    (xL yL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
    (x y v : SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d)
    (c : TriangleClass (torus (range ∘ b)) (torus (range ∘ b'))
      (torus (range ∘ (gluedBased L H).upper)) x y v),
    xR ∈ torus (range ∘ cappedSelect b i) ∩ torus (range ∘ cappedSelect b' i) →
    yR ∈ torus (range ∘ cappedSelect b' i) ∩ torus (range ∘ (cappedBased L H i).upper) →
    xL ∈ torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftSelect b' i) →
    yL ∈ torus (range ∘ leftSelect b' i) ∩ torus (range ∘ leftUpper L H) →
    (∀ a ∈ points xR, a ∈ V) → (∀ a ∈ points yR, a ∈ V) →
    (∀ a ∈ points xL, a ∈ U) → (∀ a ∈ points yL, a ∈ U) →
    x = pieceGlue xR xL → y = pieceGlue yR yL → IsWFreeTriangle w c →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin (gluedBased L H).d → ℂ) F c,
    ∃ (vR : SymmetricProductSpace (gluedBased L H).Surface H.genus)
      (vL : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (χ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
        (torus (range ∘ leftUpper L H)) xL yL vL),
      vR ∈ torus (range ∘ cappedSelect b i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
      vL ∈ torus (range ∘ leftSelect b i) ∩ torus (range ∘ leftUpper L H) ∧
      (∀ a ∈ points vR, a ∈ V) ∧ (∀ a ∈ points vL, a ∈ U) ∧ v = pieceGlue vR vL ∧
      (∀ q : GluedSurface L H, q ∉ V ∨ q ∈ range w →
        q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper → ∀ k,
        IsTriangleMultiplicity q c k → IsTriangleMultiplicity q χ k) ∧
      ∀ μ ν, IsTriangleIndex (range ∘ b) (range ∘ b') (range ∘ (gluedBased L H).upper) c μ →
        IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
          (range ∘ leftUpper L H) χ ν → ν ≤ μ

/-- **Test points of left regions** `S` in `U` with first vertices `xL`, `yL`: off any given thin
set, where left classes of index at most zero from these vertices that are non-negative there and
zero off `K` are zero in `U` off the regions, and left discs zero there and off `K` are
constant. -/
def HasLeftTests (_h : IsLowerTriple b b') (i : Fin 2) (U K : Set (GluedSurface L H))
    (S : Fin L.genus → Set (GluedSurface L H))
    (xL yL : Fin L.genus → GluedSurface L H) : Prop :=
  ∀ X : Set (GluedSurface L H), interior X = ∅ →
  ∃ O : Set (GluedSurface L H), O.Finite ∧ O ⊆ U ∧ (∀ l, Disjoint (S l) O) ∧
    Disjoint O (X ∪ (circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper)) ∧
    (∀ (v : SymmetricProductSpace (GluedSurface L H) L.genus)
      (χ : TriangleClass (torus (range ∘ leftSelect b i)) (torus (range ∘ leftSelect b' i))
        (torus (range ∘ leftUpper L H)) (SymmetricProductSpace.mk xL)
        (SymmetricProductSpace.mk yL) v) (ν : ℤ),
      IsTriangleIndex (range ∘ leftSelect b i) (range ∘ leftSelect b' i)
        (range ∘ leftUpper L H) χ ν → ν ≤ 0 →
      (∀ q ∈ O, ∀ n, IsTriangleMultiplicity q χ n → 0 ≤ n) →
      (∀ q : GluedSurface L H, q ∉ K →
        q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        IsTriangleMultiplicity q χ 0) →
      ∀ q ∈ U, (∀ l, q ∉ S l) →
        q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
        IsTriangleMultiplicity q χ 0) ∧
    ∀ (k : Fin 3) (P P' : Fin L.genus → Circle → GluedSurface L H),
      (P, P') = (![(leftSelect b i, leftSelect b' i), (leftSelect b' i, leftUpper L H),
        (leftSelect b i, leftUpper L H)] k :
        (Fin L.genus → Circle → GluedSurface L H) × _) →
      ∀ g g', g ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
        g' ∈ torus (range ∘ P) ∩ torus (range ∘ P') →
      ∀ φ : WhitneyClass (torus (range ∘ P)) (torus (range ∘ P')) g g',
        (∀ q : GluedSurface L H, q ∈ O ∨ q ∉ K →
          q ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper →
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ P) (range ∘ P') q φ 0) →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
          (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
          (torus (range ∘ P)) (torus (range ∘ P')) g g' φ, ∀ z z', u z = u z'

/-- **The regions of a pair** of side `i`: disjoint regions of small translates in `K` from the
left part of `θ` through `yL` to `vL`, with test points. -/
def HasLeftRegions (h : IsLowerTriple b b') (θ : Fin (L.genus + H.genus) → GluedSurface L H)
    (i : Fin 2) (U Kl Kr : Set (GluedSurface L H))
    (yL vL : Fin L.genus → GluedSurface L H) : Prop :=
  ∃ (σ : Equiv.Perm (Fin L.genus)) (S E : Fin L.genus → Set (GluedSurface L H))
    (Φ : Fin L.genus → GluedSurface L H → ℂ) (Ψ : Fin L.genus → ℂ → GluedSurface L H)
    (φ : Fin L.genus → OpenPartialHomeomorph (GluedSurface L H) ℂ),
    (∀ l, HS.IsTranslateRegion (circleSet (leftUpper L H)) (leftUpper L H (σ l))
      (leftSelect b i l) (leftSelect b' i l) (S l) (E l) (Φ l) (Ψ l) (φ l)) ∧
    Pairwise (onFun Disjoint S) ∧ (∀ l, S l ⊆ Kl) ∧
    (∀ l, ∀ p ∈ S l, p ∈ circleSet (leftSelect b i) ∪ circleSet (leftSelect b' i) →
      p ∈ range (leftSelect b i l) ∪ range (leftSelect b' i l)) ∧
    (∀ l, Ψ l (-1) = leftSelect θ i l) ∧ (∀ l, Ψ l Complex.I = yL l) ∧
    (∀ l, Ψ l (-Complex.I) = vL l) ∧
    HasLeftTests h i U (Kl ∪ Kr) S (leftSelect θ i) yL

/-- **The discs and triangles of the pieces of a half** through `θ` for right sets `Kr`: discs of
the pairs away from the left upper circles and at the first vertex have their indices, the pair at
the first vertex has no differential, and piece triangles stay in the right sets. -/
structure IsLowerPairData (h : IsLowerTriple b b')
    (θ : Fin (L.genus + H.genus) → GluedSurface L H) (Kr : Fin 2 → Set (GluedSurface L H)) :
    Prop where
  /-- The point at the first vertex is on both families. -/
  theta_mem : ∀ k, θ k ∈ range (b k) ∩ range (b' k)
  /-- The generators with the upper circles split in the cores. -/
  split : ∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
    ∀ z ∈ torus (range ∘ c) ∩ torus (range ∘ (gluedBased L H).upper),
      ∃ (i : Fin 2) (gR : SymmetricProductSpace (GluedSurface L H) H.genus)
        (gL : SymmetricProductSpace (GluedSurface L H) L.genus),
        gR ∈ torus (range ∘ cappedSelect c i) ∩ torus (range ∘ (cappedBased L H i).upper) ∧
        gL ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) ∧
        (∀ a ∈ points gR, a ∈ interior (rightCore L H)) ∧
        (∀ a ∈ points gL, a ∈ interior (leftCore L H)) ∧
        z = pieceGlue gR gL
  /-- Outside a compact set in the left core the left regions reach the basepoint. -/
  left_base : ∃ C : Set (GluedSurface L H), IsCompact C ∧ C ⊆ interior (leftCore L H) ∧
    circleSet (leftUpper L H) ⊆ interior C ∧
    ∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
    ∀ (i : Fin 2) (p : GluedSurface L H), p ∉ interior C →
      ∀ᶠ q in 𝓝 p, q ∉ circleSet (leftSelect c i) ∪ circleSet (leftUpper L H) →
        gluedBasepoint L H ∈
          connectedComponentIn (circleSet (leftSelect c i) ∪ circleSet (leftUpper L H))ᶜ q
  /-- The left discs with the upper circles have positive index. -/
  left_index : ∀ c ∈ ({b, b'} : Set (Fin (L.genus + H.genus) → Circle → GluedSurface L H)),
    ∀ (i : Fin 2) (g g' : SymmetricProductSpace (gluedBased L H).Surface L.genus)
      (φ : WhitneyClass (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g'),
      g ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
      g' ∈ torus (range ∘ leftSelect c i) ∩ torus (range ∘ leftUpper L H) →
      IsWFree (range ∘ leftSelect c i) (range ∘ leftUpper L H)
        (fun _ : Fin 1 => gluedBasepoint L H) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin L.genus → ℂ)
        (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface L.genus))
        (torus (range ∘ leftSelect c i)) (torus (range ∘ leftUpper L H)) g g' φ,
        (∃ z z', u z ≠ u z') →
        ∃ ν, 1 ≤ ν ∧ IsMaslovIndex (range ∘ leftSelect c i) (range ∘ leftUpper L H) φ ν
  /-- Discs of a middle pair at the complex structure have index at least zero. -/
  piece_index : ∀ (i : Fin 2) (g g' : (h.piece i).Generator 0 1) (φ : (h.piece i).DiscClass g g'),
    IsWFree (range ∘ cappedSelect b i) (range ∘ cappedSelect b' i) (h.piece i).w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin H.genus → ℂ)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface H.genus))
      (torus (range ∘ cappedSelect b i)) (torus (range ∘ cappedSelect b' i)) g.1 g'.1 φ,
    ∃ ν, 0 ≤ ν ∧ IsMaslovIndex (range ∘ cappedSelect b i) (range ∘ cappedSelect b' i) φ ν
  /-- So have those of the glued pair, at least one from `θ` if they are not constant. -/
  glued_index : ∀ (g g' : h.glued.Generator 0 1) (φ : h.glued.DiscClass g g'),
    IsWFree (S := (gluedBased L H).Surface) (range ∘ b) (range ∘ b') h.glued.w φ →
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin (gluedBased L H).d → ℂ)
      (complexStructurePath (SymmetricProductSpace (gluedBased L H).Surface (gluedBased L H).d))
      (torus (range ∘ b)) (torus (range ∘ b')) g.1 g'.1 φ, (∃ z z', u z ≠ u z') →
    ∃ ν, 0 ≤ ν ∧ (g.1 = SymmetricProductSpace.mk θ → 1 ≤ ν) ∧
      IsMaslovIndex (S := (gluedBased L H).Surface) (range ∘ b) (range ∘ b') φ ν
  /-- The pair has no differential modulo two. -/
  cycle : ∀ A : AnalyticData (h.glued.pair 0 1 (by decide)),
    A.HoldsForGenericPath fun J => hatMatrix (h.glued.pair 0 1 (by decide)) J = 0
  /-- Piece triangles from `θ` free at the basepoint vanish off the right set. -/
  piece_free : ∀ (i : Fin 2) (y v : SymmetricProductSpace (GluedSurface L H) H.genus)
    (f : GluedSurface L H → ℤ),
    y ∈ torus (range ∘ (cappedBased L H i).upper) →
    v ∈ torus (range ∘ (cappedBased L H i).upper) →
    FloerAnalysis.HS.IsTriangleDomain (cappedSelect b i) (cappedSelect b' i)
      (cappedBased L H i).upper (SymmetricProductSpace.mk (cappedSelect θ i)) y v f →
    f (gluedBasepoint L H) = 0 →
    (∀ q ∉ circleSet (cappedSelect b i) ∪ circleSet (cappedSelect b' i) ∪
      circleSet (cappedBased L H i).upper, 0 ≤ f q) →
    ∀ q ∉ Kr i, q ∉ circleSet (cappedSelect b i) ∪ circleSet (cappedSelect b' i) ∪
      circleSet (cappedBased L H i).upper → f q = 0

/-- **The hypotheses of the map of a half** through `θ`, from the pairs numbered by `e` over `r`
to those numbered by `e'` over `r'`, at given places. -/
structure IsLowerMapData (h : IsLowerTriple b b')
    (θ : Fin (L.genus + H.genus) → GluedSurface L H) {A : Type} (eL : A → L.Generator)
    {Y Y' : Type} (t : Y → ZMod 2) (t' : Y' → ZMod 2)
    (r : Y → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (r' : Y' → Fin 2 × SymmetricProductSpace (GluedSurface L H) H.genus)
    (e : {p : A × Y // chosenIdem L eL p.1 = t p.2} → h.source.Generator)
    (e' : {p : A × Y' // chosenIdem L eL p.1 = t' p.2} → h.target.Generator)
    (U V Kl Kr : Fin 2 → Set (GluedSurface L H)) : Prop extends IsLowerPairData h θ Kr where
  /-- The places. -/
  places : IsLowerPlaces h U V Kl Kr
  /-- The glued triple is admissible. -/
  admissible : h.glued.IsAdmissible
  /-- So are those of the capped pieces. -/
  admissible_piece : ∀ i, (h.piece i).IsAdmissible
  /-- And those left to them. -/
  admissible_left : ∀ i, (h.left i).IsAdmissible
  /-- The sources are generators of the capped pieces. -/
  source_mem : ∀ y, (r y).2 ∈ torus (range ∘ cappedSelect b' (r y).1) ∩
    torus (range ∘ (cappedBased L H (r y).1).upper)
  /-- So are the targets. -/
  target_mem : ∀ y, (r' y).2 ∈ torus (range ∘ cappedSelect b (r' y).1) ∩
    torus (range ∘ (cappedBased L H (r' y).1).upper)
  /-- Targets on one piece have the idempotent of the sources. -/
  idem : ∀ y y', (r y).1 = (r' y').1 → t y = t' y'
  /-- Each target pair is glued. -/
  target_glue : ∀ q, ∃ gL : SymmetricProductSpace (GluedSurface L H) L.genus,
    gL ∈ torus (range ∘ leftSelect b (r' q.1.2).1) ∩ torus (range ∘ leftUpper L H) ∧
    (∀ a ∈ points gL, a ∈ interior (leftCore L H)) ∧
    (e' q).1 = pieceGlue (r' q.1.2).2 gL
  /-- The target pairs are told apart. -/
  injective : Injective e'
  /-- The regions of a source pair. -/
  regions : ∀ p, ∃ yL vL : Fin L.genus → GluedSurface L H,
    HasLeftRegions h θ (r p.1.2).1 (U (r p.1.2).1) (Kl (r p.1.2).1) (Kr (r p.1.2).1) yL vL ∧
    (e p).1 = pieceGlue (r p.1.2).2 (SymmetricProductSpace.mk yL) ∧
    ∀ q, (r' q.1.2).1 = (r p.1.2).1 → q.1.1 = p.1.1 →
      (e' q).1 = pieceGlue (r' q.1.2).2 (SymmetricProductSpace.mk vL)
  /-- Only numbered pairs reach numbered pairs, by triangles in the places. -/
  threshold : ∀ (x : h.source.Generator) (q : {p : A × Y' // chosenIdem L eL p.1 = t' p.2})
    (f : GluedSurface L H → ℤ),
    FloerAnalysis.HS.IsTriangleDomain (S := (gluedBased L H).Surface) b b'
      (gluedBased L H).upper (SymmetricProductSpace.mk θ) x.1 (e' q).1 f →
    (∀ a ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper, 0 ≤ f a) →
    f (gluedBasepoint L H) = 0 →
    x ∈ range e ∧ ∀ p, x = e p → ∀ a ∉ Kl (r p.1.2).1 ∪ Kr (r p.1.2).1,
      a ∉ circleSet b ∪ circleSet b' ∪ circleSet (gluedBased L H).upper → f a = 0

end FloerTheory.BorderedUniqueness.Lower

end
