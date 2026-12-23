import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.LowerClasses
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Pages.RaiseClasses
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.AdicImages
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingOpen

/-!
# The map of a positive letter from classes on cells

Let a strand move across a vertex of a web, and let other strands of the vertex be eliminated on an
open cell, where all strands are divided. There the map of a positive letter is a direct image for
the column of the strand. We compute the map from a combination of powers of the Chern class of the
strand that agrees with the direct image on a closed part of the cell.

## Main definitions

* `WebsterWilliamson.Web.Move.cutCoordinates`: the column as coordinates on the cell.
* `WebsterWilliamson.Web.Move.cutCharacter`: the characters of the strands on the cell.

## Main results

* `WebsterWilliamson.Web.Move.pull_push_flagPivot`: the direct image on the cell.
* `WebsterWilliamson.Web.Move.raise_eq_of_mem_vanishing`: the map of a positive letter.
-/

open CategoryTheory Abelian MvPolynomial FurtherNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson
open scoped DirectSum

noncomputable section

universe w

namespace WebsterWilliamson.Web

open QuotientStack Charts

section Cut

open StatementNotions.EtaleCohomology

variable {N : ℕ} {V : Web N} {D : V.Vertex → Set (Fin N)} (h : V.IsCut D) [Fintype V.Vertex]
  {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))] {b : ℤ}
  {ε : ℕ} (hE : V.IsBlockUnion fun a ↦ {p | p.1 ∉ D a ∧ p.2 ∈ D a})

include hE in
/-- A class of the web after the elimination is zero, if it vanishes on block triangular
matrices. -/
theorem IsCut.eq_zero_of_mem_vanishing {U : OpenPart (h.cell k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A, x.1 ∈ (nonzeroPart hE k).1 A)
    {y : ⨁ n, Piece F ℓ (h.web.stack k) b ε n}
    (hy : pullSum F ℓ h.isAffineBundle_elimination.isSmooth b ε y ∈
      QuotientStack.vanishing F ℓ b ε U) :
    y = 0 := by
  let V' : OpenPart (h.cell k) := openPreimage (h.entry k).openPart.inclusion (nonzeroPart hE k)
  have hV (A : Type) [CommRing A] [Algebra k A] : U.1 A ≤ V'.1 A := fun x hx ↦ hU A x hx
  have hz := vanishing_mono hV hy
  have hs (n : ℕ) := isOpenQuotient_toClosedPart (openSubstack_of_hom F V')
    (constantSheaf F ℓ ∅ (b + n))
  refine DFinsupp.ext fun n ↦ ?_
  refine (h.bijective_mapExactFunctor_comp (R := fun a ↦ (D a)ᶜ) (fun a ↦ disjoint_compl_left) hE
    (b + n) (hs n) (regularSheaf _ F ℓ) _).1 ?_
  refine ((extMap_comp_eq_zero_iff ℤ_[ℓ] (y n)).1 (hz n)).trans (Eq.symm ?_)
  exact (congrArg (Ext.comp · _ _) (Ext.mapExactFunctor_zero ..)).trans (Ext.zero_comp ..)

end Cut

namespace Move

variable {N : ℕ} {V W W' : Web N} (m : W.Move W') {D : V.Vertex → Set (Fin N)}
  {h : V.flags.IsCut D} (g : h.web.Hom W)

/-- The strands merge, except for the index that is moved and the strands on the left. -/
@[simps]
def toFlagWeb : h.web.Hom m.flagWeb where
  vertex := g.vertex
  edge := g.edge
  left_vertex := g.left_vertex
  right_vertex := g.right_vertex
  vertex_eq := g.vertex_eq
  edge_eq x _ _ := congrArg (m.flagWeb.edge x)

/-- The strands on the left of the vertex are divided. -/
theorem injective_edge_cutPivot :
    Function.Injective (h.web.edge (h.web.left (m.cutPivot g).vertex)) :=
  Function.injective_id

variable [Fintype V.Vertex] (k : Type) [Field k] {J : Finset (Fin N)} (hJ : J = (m.cutPivot g).rows)

/-- The column of the index that is moved, on the open substack for the first web. -/
def cutCoordinates : (m.overlap g k).Coordinates J.card :=
  (Pivot.coordinates (p := m.cutPivot g) (m.injective_edge_cutPivot g) k hJ).comp
    h.isAffineBundle_elimination.isSmooth

variable {k} {R : Type} [CommRing R] {T : FlagTheory.{w} k R} (I : T.CoordinateImage) {g}
  (hg : g.IsFlag)

include hg in
omit [Fintype V.Vertex] in
/-- The rows of the column on the cell. -/
theorem rows_flagPivot : m.flagPivot.rows = (m.cutPivot g).rows :=
  m.flagPivot.rows_pullback (m.toFlagWeb g) hg.vertex_eq

/-- The inverse image of the direct image on the cell. -/
theorem pull_push_flagPivot (hs : (((m.toFlagWeb g).map k).comp (h.elimination k)).IsSmooth)
    (y : T.H (W'.stack k)) : T.pull hs (I.pivotImage.push m.flagPivot m.injective_edge_flagPivot
      (T.pull m.isSmooth_flagTarget y)) =
        I.push (m.cutCoordinates g k (m.rows_flagPivot hg))
          (T.pull (m.isSmooth_toTarget_comp_fromOverlap hg) y) := by
  let p := m.cutPivot g
  have hf : ((m.toFlagWeb g).map k).IsSmooth :=
    (m.toFlagWeb g).isSmooth_map k hg.bijective_vertex.1 hg.vertex_eq
  have hθ : ((Pivot.pullbackCell (m.toFlagWeb g) m.flagPivot k).comp
      (openMap (h.elimination k) (p.entry k).openPart)).IsSmooth :=
    Map.IsSmooth.comp (Map.IsSmooth.restrict hf _) (h.isAffineBundle_elimination.openMap _).isSmooth
  have he : (m.flagPivot.elimination k).IsSmooth :=
    (m.flagPivot.isAffineBundle_elimination k).isSmooth
  refine (I.pull_push (Pivot.coordinates m.injective_edge_flagPivot k rfl)
    (m.cutCoordinates g k (m.rows_flagPivot hg)) hs hθ
      (Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ _ ↦ rfl) (Pivot.isSmooth_edgesMap (m.toFlagWeb g) k)
        (fun i ↦ Pivot.pullback_weight k m.injective_edge_flagPivot _)
          (congrArg (Map.comp · (h.elimination k)) (Pivot.map_comp_column k
            m.injective_edge_flagPivot)) _).trans (congrArg _ ?_)
  have h₁ := Pivot.elimination_comp_pullbackCell m.flagPivot k (f := m.toFlagWeb g)
    hg.bijective_vertex.1
  have h₂ : (m.flagTarget.map k).comp ((m.flagPivot.elimination k).comp
      ((Pivot.pullbackCell (m.toFlagWeb g) m.flagPivot k).comp
        (openMap (h.elimination k) (p.entry k).openPart))) =
      ((m.overlapWeb hg).map k).comp (m.overlapMap g k) :=
    Map.ext (fun _ _ _ _ ↦ rfl) fun _ _ _ x ↦ congrArg (m.flagTarget.map k).onPoints
      congr(($h₁).onPoints ((openMap (h.elimination k) _).onPoints x))
  have h₃ : ((m.flagPivot.elimination k).comp ((Pivot.pullbackCell (m.toFlagWeb g)
      m.flagPivot k).comp (openMap (h.elimination k) (p.entry k).openPart))).IsSmooth := he.comp hθ
  exact (T.pull_pull he hθ _).trans (T.pull_pull_of_eq m.isSmooth_flagTarget h₃ _
    (h₂.trans (m.toTarget_comp_fromOverlap hg).symm) y)

variable (g k) in
/-- The characters of the strands on the left of the vertex, and of the index on the right. -/
def cutCharacter (i : Option (Fin N)) : Character (h.cell k) :=
  (Pivot.coordinate (m.injective_edge_cutPivot g) k i).pullback (h.elimination k)

section Cohomology

variable [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F]
  {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  (c : ChernClasses.{w} k F ℓ) {b : ℤ} {ε : ℕ} (hε : ε ≤ 1) [Finite W.Vertex] [Finite W.Edge]
  (hE : V.flags.IsBlockUnion fun a ↦ {p | p.1 ∉ D a ∧ p.2 ∈ D a})

include hg hE in
/-- **The map of a positive letter from classes on cells.** Where the columns that are eliminated
vanish in the other rows, let the direct image of a class be the product of a combination of powers
of the Chern class of the index that is moved and the differences to the strands on the left. Then
the map of the letter gives the last coefficient, up to a sign. -/
theorem raise_eq_of_mem_vanishing {U : OpenPart (h.cell k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A], ∀ x ∈ U.1 A, x.1 ∈ (nonzeroPart hE k).1 A)
    {S : Finset (Fin N)}
    (hS : ∀ i, i ∈ S ↔ i ≠ m.index ∧ W.edge m.leftEdge i = W.edge m.leftEdge m.index)
    (hs : ((g.map k).comp (h.elimination k)).IsSmooth) {y : ⨁ n, Piece F ℓ (W'.stack k) b ε n}
    {z : Fin (m.leftWeb.strandSize m.rightEdge m.index) → ⨁ n, Piece F ℓ (W.stack k) b ε n}
    {u : ⨁ n, Piece F ℓ (h.cell k) b ε n}
    (hu : u = (c.flagTheory b hε).eval (m.cutCharacter g k) (∏ i ∈ S, (X (some i) - X none))
      (∑ i : Fin _, (c.mulSum (m.cutCharacter g k none) ^ (i : ℕ)) (pullSum F ℓ hs b ε (z i))))
    (H : c.gysinSum (m.cutCoordinates g k (m.rows_flagPivot hg)) b ε
      (pullSum F ℓ (m.isSmooth_toTarget_comp_fromOverlap hg) b ε y) - u ∈
        QuotientStack.vanishing F ℓ b ε U) :
    m.raise (c.coordinateImage b hε).pivotImage y = (-1 : ℤ_[ℓ]) ^ S.card •
      z ⟨_, Nat.sub_lt (m.leftWeb.strandSize_pos m.rightEdge m.index) one_pos⟩ := by
  let T := c.flagTheory (F := F) (ℓ := ℓ) b hε
  have : Finite m.flagWeb.Vertex := inferInstanceAs (Finite W.Vertex)
  have : Fintype m.flagWeb.Edge := @Fintype.ofFinite W.Edge _
  have hf : (m.toFlagWeb g).IsFlag :=
    ⟨hg.bijective_vertex, hg.bijective_edge, hg.vertex_eq, fun _ ↦ Function.injective_id⟩
  have h₁ : (h.elimination k).IsSmooth := h.isAffineBundle_elimination.isSmooth
  have h₂ : (((m.toFlagWeb g).map k).comp (h.elimination k)).IsSmooth := hf.isSmooth.comp h₁
  have h₀ : m.flagSource.comp (m.toFlagWeb g) = g := rfl
  have h₃ (p : MvPolynomial (Option (Fin N)) ℤ_[ℓ]) (x : T.H (m.flagWeb.stack k)) :
      T.pull h₂ (T.eval (Pivot.coordinate m.injective_edge_flagPivot k) p x) =
        T.eval (m.cutCharacter g k) p (T.pull h₂ x) := by
    have h := T.pull_eval h₂ (χ := m.cutCharacter g k)
      (χ' := Pivot.coordinate m.injective_edge_flagPivot k) (σ := id) ?_ p x
    · rwa [rename_id_apply] at h
    · have key {x x' : h.web.Edge} (hx : x = x') (i : Fin N) (e e') :
          h.web.strandCharacter k x i e = h.web.strandCharacter k x' i e' := by
        subst hx
        rfl
      rintro (_ | i) A _ _ t
      · exact congr(($(key (g.right_vertex _).symm m.index (fun _ ↦ id)
          (m.cutPivot g).eq_of_right)).value A ((h.elimination k).onGroup A t))
      · exact congr(($(key (g.left_vertex _).symm i (fun _ ↦ id)
          fun _ ↦ id)).value A ((h.elimination k).onGroup A t))
  have h₄ : T.pull h₂ (T.eval (Pivot.coordinate m.injective_edge_flagPivot k)
      (∏ i ∈ S, (X (some i) - X none)) (∑ i : Fin _,
        T.eval (Pivot.coordinate m.injective_edge_flagPivot k) (X none ^ (i : ℕ))
          (T.pull m.isSmooth_flagSource (z i)))) = u := by
    rw [h₃, map_sum, hu]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [h₃, map_pow, T.eval_X]
    exact congrArg _ (T.pull_pull_of_eq m.isSmooth_flagSource h₂ hs (congrArg
      (Map.comp · (h.elimination k)) ((Hom.map_comp ..).trans (congrArg (Hom.map k) h₀))) (z i))
  refine m.raise_eq_of_push_eq (c.coordinateImage b hε).pivotImage hS (sub_eq_zero.1
    ((map_eq_zero_iff _ (T.injective_pull hf)).1 (h.eq_zero_of_mem_vanishing hE hU
      (Eq.subst (motive := (· ∈ QuotientStack.vanishing F ℓ b ε U)) ?_ H))))
  refine Eq.trans ?_ (T.pull_pull hf.isSmooth h₁ _).symm
  refine Eq.trans ?_ (map_sub (T.pull h₂) _ _).symm
  exact congrArg₂ (· - ·) (m.pull_push_flagPivot (c.coordinateImage b hε) hg h₂ y).symm h₄.symm

end Cohomology

end Move

end WebsterWilliamson.Web
