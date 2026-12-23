import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.ClassMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Images.PairMaps
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Thom.RaiseMoves

/-!
# The map of a positive letter where all strands are divided

The map of a positive letter can be computed on the open cell where the eliminated columns have
invertible minors. We take inverse images from the quotient stack where all strands are divided, and
state the conditions there.

## Main results

* `FurtherNotions.WebsterWilliamson.pullClosed_comp_thomMap`: the inverse image of a product with a Thom
  class on a closed substack.
* `WebsterWilliamson.Web.Move.raise_sumClass_eq_of_flags`: the map of a positive letter.
-/

open CategoryTheory WebsterWilliamson QuotientStack _root_.StatementNotions.WebsterWilliamson
open scoped DirectSum

universe w

noncomputable section

/-- The complement of the zeros of an inverse image of coordinates. -/
theorem WebsterWilliamson.QuotientStack.OpenPart.Coordinates.IsOff.comp {k : Type} [CommRing k]
    {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth) {V W : OpenPart T} {r : ℕ}
    {D : W.Coordinates r} (h : D.IsOff V) :
    (D.comp hφ).IsOff (FurtherNotions.WebsterWilliamson.openPreimage φ V) :=
  isOff_iff.2 fun A _ _ x ↦ isOff_iff.1 h A (φ.onPoints x)

namespace FurtherNotions.WebsterWilliamson

open Charts

/-- The inverse image of a union of open substacks. -/
theorem isUnion_openPreimage {k : Type} [Field k] {S T : QuotientStack k} (φ : Map S T)
    {V₀ V V' : OpenPart T} (h : IsUnion V₀ V V') :
    IsUnion (openPreimage φ V₀) (openPreimage φ V) (openPreimage φ V') where
  left_le A _ _ _ hx := h.left_le A _ _ hx
  right_le A _ _ _ hx := h.right_le A _ _ hx
  mem_or_mem L _ _ _ hx := h.mem_or_mem L _ hx

section Pull

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {S T : QuotientStack k} {φ : Map S T} (hφ : φ.IsSmooth)
  {V₀ V V' W : OpenPart T} (h : IsUnion V₀ V V') {r : ℕ} {D : W.Coordinates r} (hD : D.IsOff V')
  {s b b' : ℤ} (hb : b + r = b')

/-- The inverse image of a product with a Thom class on a closed substack. -/
theorem pullClosed_comp_thomMap
    (z : regularShift F ℓ T s ⟶ (closedPart F ℤ_[ℓ] V₀ false).obj (constantTwist F ℓ T b)) :
    pullClosed F ℓ s b' hφ (respectsClosed_openPreimage φ V)
        (z ≫ h.closedPair F ℤ_[ℓ] (constantTwist F ℓ T b) ≫
          (closedPart F ℤ_[ℓ] V false).map (thomMap c D hD.mem_iff hb)) =
      pullClosed F ℓ s b hφ (respectsClosed_openPreimage φ V₀) z ≫
        (isUnion_openPreimage φ h).closedPair F ℤ_[ℓ] (constantTwist F ℓ S b) ≫
          (closedPart F ℤ_[ℓ] (openPreimage φ V) false).map
            (thomMap c (D.comp hφ) (hD.comp hφ).mem_iff hb) := by
  refine classPull_naturality hφ z ?_
  have h₁ := map_thomMap c D hD.mem_iff hb (D.comp hφ) hφ (β := .id D.base) Map.isSmooth_id
    (fun _ ↦ rfl) rfl (hD.comp hφ).mem_iff (respectsClosed_openPreimage φ V')
  have h₂ := map_comp_mapClosed hφ h₁ (respectsClosed_openPreimage φ V)
  have h₃ := h.map_closedPair hφ (isUnion_openPreimage φ h) (respectsClosed_openPreimage φ V)
    (respectsClosed_openPreimage φ V') (fun _ _ _ _ ↦ .rfl) (twistIso (constantIso F hφ ℓ) b).hom
  rw [Functor.map_comp, Category.assoc, h₂, reassoc_of% h₃]

/-- If a product with a Thom class on a closed substack is a combination of powers of a Chern class,
then so is its inverse image. -/
theorem pullClosed_comp_closedPair_eq {n : ℕ} {d : Fin n → ℤ} (hd : ∀ i, d i + (i : ℕ) = b')
    {χ : Character T} {χ' : Character S} (hχ : χ.pullback φ = χ')
    {z : regularShift F ℓ T s ⟶ (closedPart F ℤ_[ℓ] V₀ false).obj (constantTwist F ℓ T b)}
    {z' : ∀ i, regularShift F ℓ T s ⟶
      (closedPart F ℤ_[ℓ] V false).obj (constantTwist F ℓ T (d i))}
    {y : ∀ i, regularShift F ℓ S s ⟶ constantTwist F ℓ S (d i)}
    (H : z ≫ h.closedPair F ℤ_[ℓ] (constantTwist F ℓ T b) ≫
        (closedPart F ℤ_[ℓ] V false).map (thomMap c D hD.mem_iff hb) =
      ∑ i, z' i ≫ (closedPart F ℤ_[ℓ] V false).map (chernPow c χ i (hd i)))
    {U : OpenPart S} (hU : openPreimage φ V = U)
    (h' : IsUnion (openPreimage φ V₀) U (openPreimage φ V')) {hφU : φ.RespectsClosed U V}
    (hy : ∀ i, pullClosed F ℓ s (d i) hφ hφU (z' i) =
      y i ≫ (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S (d i))) :
    pullClosed F ℓ s b hφ (respectsClosed_openPreimage φ V₀) z ≫
        h'.closedPair F ℤ_[ℓ] (constantTwist F ℓ S b) ≫ (closedPart F ℤ_[ℓ] U false).map
          (thomMap c (D.comp hφ) (hD.comp hφ).mem_iff hb) =
      (∑ i, y i ≫ chernPow c χ' i (hd i)) ≫
        (toClosed F ℤ_[ℓ] U).app (constantTwist F ℓ S b') := by
  subst hU
  refine (pullClosed_comp_thomMap c hφ h hD hb z).symm.trans ((congrArg (pullClosed F ℓ s b' hφ
    (respectsClosed_openPreimage φ V)) H).trans ((map_sum ..).trans ?_))
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) (Preadditive.sum_comp ..).symm
  refine (classPull_naturality hφ _ (map_comp_mapClosed hφ (map_chernPow c χ hφ hχ (hd i))
    (respectsClosed_openPreimage φ V))).trans ((congrArg (· ≫ _) (hy i)).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans (congrArg (_ ≫ ·) ?_) (Category.assoc _ _ _).symm)
  exact ((toClosed F ℤ_[ℓ] (openPreimage φ V)).naturality (chernPow c χ' i (hd i))).symm

end Pull

end FurtherNotions.WebsterWilliamson

namespace WebsterWilliamson.Web.Move

open QuotientStack Charts FurtherNotions.WebsterWilliamson

variable {N : ℕ} {V W W' : Web N} (m : W.Move W') {D : V.Vertex → Set (Fin N)}
  {h : V.flags.IsCut D} {g : h.web.Hom W} [Fintype V.Vertex] {k : Type} [Field k]
  {E : V.Vertex → Set (Fin N × Fin N)} (hE : V.flags.IsBlockUnion E) {R : V.Vertex → Set (Fin N)}
  (hR : ∀ a, Disjoint (R a) (D a)) (hER : ∀ a i j, (i, j) ∈ E a ↔ i ∈ R a ∧ j ∈ D a)
  (hg : g.IsFlag) [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {s b : ℤ} {ε : ℕ} (hε : ε ≤ 1) (hs : s + ε = 2 * b)
  [Finite W.Vertex] [Finite W.Edge]

include hg hR hER in
/-- **The map of a positive letter where all strands are divided.** Let the product of a class on a
closed substack and the Thom class of a column be a combination of powers of the Chern class of this
column. Then the map of a positive letter takes the class to the last coefficient, up to a sign. -/
theorem raise_sumClass_eq_of_flags {S : Finset (Fin N)}
    (hS : ∀ i, i ∈ S ↔ i ≠ m.index ∧ W.edge m.leftEdge i = W.edge m.leftEdge m.index)
    {r : ℕ} {ρ : Fin r → Fin N} {U : OpenPart (V.flags.stack k)}
    (he : IsEntryFamily (V := V.flags) fun t ↦ ((m.cutPivot g).vertex, ρ t, m.index))
    (hρ : ∀ i, i ∈ m.flagPivot.rows ↔ (∃ t, ρ t = i) ∨ i ∈ S) (hρS : ∀ t, ρ t ∉ S)
    (hρR : ∀ t, ρ t ∈ R (m.cutPivot g).vertex) (hq : m.index ∉ D (m.cutPivot g).vertex)
    (hU : ∀ (L : Type) [Field L] [Algebra k L] (x : (V.flags.stack k).Points L),
      (∀ t, (V.flags.points L x (m.cutPivot g).vertex).1.1 (ρ t) m.index = 0) → x ∈ U.1 L)
    {V₀ V' : OpenPart (V.flags.stack k)} (hV' : (he.coordinates k hU).IsOff V')
    (hV₀ : IsUnion V₀ (nonzeroPart hE k) V')
    (hs' : ((g.map k).comp (h.elimination k)).IsSmooth) {a a' : ℤ} (ha : a + r = a')
    {n : ℕ} (hn : m.leftWeb.strandSize m.rightEdge m.index = n + 1) {d : Fin (n + 1) → ℤ}
    (hd : ∀ i, d i + (i : ℕ) = a')
    {x : regularShift F ℓ (V.flags.stack k) s ⟶
      (Charts.closedPart F ℤ_[ℓ] V₀ false).obj (constantTwist F ℓ (V.flags.stack k) a)}
    {y : regularShift F ℓ (W'.stack k) s ⟶ constantTwist F ℓ (W'.stack k) a}
    {hθ : (m.ofOverlap g k).IsSmooth} {hθ' : (m.ofOverlap g k).RespectsClosed
      (openPreimage (m.overlap g k).inclusion (openPreimage (h.entry k).openPart.inclusion V₀)) V₀}
    (hxy : pullClosed F ℓ s a @hθ hθ' x =
      classPull (m.isSmooth_toTarget_comp_fromOverlap hg)
        (twistIso (constantIso F (m.isSmooth_toTarget_comp_fromOverlap hg) ℓ) a).hom y ≫
          (toClosed F ℤ_[ℓ] (openPreimage (m.overlap g k).inclusion
            (openPreimage (h.entry k).openPart.inclusion V₀))).app
              (constantTwist F ℓ (Weil.openSubstack (m.overlap g k)) a))
    {x' : ∀ i, regularShift F ℓ (V.flags.stack k) s ⟶ (Charts.closedPart F ℤ_[ℓ]
      (nonzeroPart hE k) false).obj (constantTwist F ℓ (V.flags.stack k) (d i))}
    {z : ∀ i, regularShift F ℓ (W.stack k) s ⟶ constantTwist F ℓ (W.stack k) (d i)}
    {hι : (h.entry k).openPart.inclusion.RespectsClosed (h.equations hE k).openPart
      (nonzeroPart hE k)}
    (hz : ∀ i, pullClosed (X := h.cell k) F ℓ s (d i) (h.entry k).openPart.isSmooth_inclusion hι
      (x' i) = classPull hs' (twistIso (constantIso F hs' ℓ) (d i)).hom (z i) ≫
        (toClosed F ℤ_[ℓ] (h.equations hE k).openPart).app (constantTwist F ℓ (h.cell k) (d i)))
    (H : x ≫ hV₀.closedPair F ℤ_[ℓ] (constantTwist F ℓ (V.flags.stack k) a) ≫
      (Charts.closedPart F ℤ_[ℓ] (nonzeroPart hE k) false).map
        (thomMap c (he.coordinates k hU) hV'.mem_iff ha) = ∑ i, x' i ≫
          (Charts.closedPart F ℤ_[ℓ] (nonzeroPart hE k) false).map (chernPow c
            (V.flags.strandCharacter k (V.right (m.cutPivot g).vertex) m.index fun _ ↦ id) i
              (hd i))) :
    m.raise (c.coordinateImage b hε).pivotImage (sumClass hs a y) =
      (-1 : ℤ_[ℓ]) ^ S.card • sumClass hs (d (Fin.last n)) (z (Fin.last n)) := by
  have hι₀ : Map.IsSmooth (S := h.cell k) (h.entry k).openPart.inclusion :=
    (h.entry k).openPart.isSmooth_inclusion
  have hι' : (m.overlap g k).inclusion.IsSmooth := (m.overlap g k).isSmooth_inclusion
  have hE₁ : IsUnion (openPreimage (S := h.cell k) (h.entry k).openPart.inclusion V₀)
      (h.equations hE k).openPart
      (openPreimage (S := h.cell k) (h.entry k).openPart.inclusion V') :=
    isUnion_openPreimage (S := h.cell k) (h.entry k).openPart.inclusion hV₀
  have hχ : (V.flags.strandCharacter k (V.right (m.cutPivot g).vertex) m.index fun _ ↦ id).pullback
      (S := h.cell k) (h.entry k).openPart.inclusion = m.cutCharacter g k none :=
    Character.ext fun _ _ _ _ ↦ rfl
  refine m.raise_sumClass_eq hE hR hER hg c hε hs hS he hρ hρS hρR hq hU (hV'.comp hι₀) hE₁ hs' ha
    hn hd (x := pullClosed (X := h.cell k) F ℓ s a hι₀ (respectsClosed_openPreimage _ V₀) x) ?_ ?_
      (Fin.last n) rfl
  · exact (pullClosed_pullClosed hι₀ (respectsClosed_openPreimage _ V₀) hι' @hθ rfl
      (respectsClosed_openPreimage _ _) hθ' x).trans hxy
  · exact pullClosed_comp_closedPair_eq (S := h.cell k) c hι₀ hV₀ hV' ha hd hχ H
      (U := (h.equations hE k).openPart) rfl hE₁ hz

end WebsterWilliamson.Web.Move
