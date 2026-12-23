import Canon.Lemmas.HigherCat.SquareLoops
import Canon.Lemmas.InfinityCat.CospanLegs

/-!
# Relative loops at the end of a rigidified cospan

A diagram on a small thin category with two legs of a cospan, a least object, and a vertex `star`
common to the legs at which a point `x` of a left fibration `F` is fixed. If `F` is local along
the legs and its relative fibres on the legs are contractible, the relative fibre on a part with
the least object has as path components those of the loops of the relative fibre on a part in
the meet, at the restriction of a point of the relative fibre of the whole diagram, which goes to
the constant loop. The bijection is natural in `F` and in maps of such diagrams.

## Main definitions and results

* `InfinityCat.CospanShape`, `InfinityCat.CospanShape.pieceFibre`.
* `InfinityCat.CospanShape.loopsEquiv`, `InfinityCat.CospanShape.loopsEquiv_mk`,
  `InfinityCat.CospanShape.loopsEquiv_map`, `InfinityCat.CospanShape.loopsEquiv_restrict`.
* `InfinityCat.CospanShape.isWeakEquivalence_evalTo_of_hom`: legs with an invertible edge to
  `star`.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

/-- Legs of a cospan with a least object, a rigidifying object in both legs, a part containing
the least object and a part of the meet containing its least object. -/
structure CospanShape (I : Type) [SmallCategory I] extends CospanLegs I where
  /-- The least object. -/
  apex : I
  /-- The object at which values are fixed. -/
  star : I
  /-- The part at the apex. -/
  A : Set I
  /-- The part at the end. -/
  E : Set I
  apex_le : ∀ i, Nonempty (apex ⟶ i)
  star_mem : star ∈ P ∩ Q
  apex_mem_A : apex ∈ A
  star_mem_A : star ∈ A
  mid_mem_E : mid ∈ E
  star_mem_E : star ∈ E
  E_subset : E ⊆ P ∩ Q

namespace CospanShape

variable {I : Type} [SmallCategory I] (c : CospanShape I) {B : SSet.{u}}
  {d : nerve (AsSmall.{u} I) ⟶ B} {b : B _⦋0⦌}
  (hb : d.app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c.star)) = b) {F F' : Over B}
  (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b))

/-- The relative fibre on a part of the diagram. -/
abbrev pieceFibre {S : Set I} (hS : c.star ∈ S) (F : Over B)
    (x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)) : SSet.{u} :=
  relFibre (p := (objectSubcomplex.{u} S).ι ≫ d) (v := objectVertex hS) hb F x

/-- Restriction of the relative fibre to a part. -/
abbrev toPiece {S : Set I} (hS : c.star ∈ S) : relFibre hb F x ⟶ c.pieceFibre hb hS F x :=
  relFibre.restrict hb x (objectSubcomplex.{u} S).ι rfl rfl hb

/-- Restriction of relative fibres to a smaller part. -/
abbrev pieceIncl {S T : Set I} (hS : c.star ∈ S) (h : S ⊆ T) :
    c.pieceFibre hb (h hS) F x ⟶ c.pieceFibre hb hS F x :=
  relFibre.restrict (p := (objectSubcomplex.{u} T).ι ≫ d) (v := objectVertex (h hS)) hb x
    (Subcomplex.homOfLE (objectSubcomplex_mono h)) rfl rfl hb

/-- Restrictions to parts compose. -/
theorem toPiece_pieceIncl {S T : Set I} (hS : c.star ∈ S) (h : S ⊆ T) :
    c.toPiece hb x (h hS) ≫ c.pieceIncl hb x hS h = c.toPiece hb x hS := by
  exact (relFibre.restrict_restrict _ x _ _ _ _ _ _ _ _).trans (relFibre.restrict_congr rfl)

/-- The square of restrictions to the legs and the end commutes. -/
theorem square_w :
    c.toPiece hb x c.star_mem.1 ≫
        c.pieceIncl hb x c.star_mem_E (fun _ hi => (c.E_subset hi).1) =
      c.toPiece hb x (F := F) c.star_mem.2 ≫
        c.pieceIncl hb x c.star_mem_E (fun _ hi => (c.E_subset hi).2) :=
  (c.toPiece_pieceIncl hb x c.star_mem_E _).trans (c.toPiece_pieceIncl hb x c.star_mem_E _).symm

variable [Quiver.IsThin I] (hF : SSet.leftFibrations F.hom) (hc : c.toCospanLegs.IsLocal d F)

/-- A leg whose least object leads to `star` by an invertible edge has contractible relative
fibres. -/
theorem isWeakEquivalence_evalTo_of_hom [Quasicategory B] (hF : SSet.leftFibrations F.hom)
    {S : Set I} (hS : c.star ∈ S) {i : I} (hi : i ∈ S) (hle : ∀ j ∈ S, Nonempty (i ⟶ j))
    (f : i ⟶ c.star)
    (hf : InfinityCat.IsInvertibleEdge
      ((nerve.edgeMk ((AsSmall.up : I ⥤ AsSmall.{u} I).map f)).map d)) :
    HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom (p := (objectSubcomplex.{u} S).ι ≫ d)
      (v := objectVertex hS) hb) :=
  mapOver.isWeakEquivalence_evalTo_of_isInvertibleEdge hF _ (objectEdge f hi hS)
    (leftAnodyne_const_objectVertex hi hle)
    (InfinityCat.isInvertibleEdge_of_edge_eq rfl hf)

include hF hc

/-- The relative fibre of the diagram is the homotopy fibre product of those of the legs over
that of the end. -/
theorem isWeakEquivalence_lift :
    HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift (c.square_w hb x (F := F))) := by
  let hU : c.star ∈ c.P ∪ c.Q := Or.inl c.star_mem.1
  have kan : ∀ {S : Set I} (hS : c.star ∈ S), KanComplex (c.pieceFibre hb hS F x) := fun hS =>
    relFibre.kanComplex _ x hF
  have := kan c.star_mem.1
  have := kan c.star_mem.2
  have := kan c.star_mem
  have := kan c.star_mem_E
  have sq : IsPullback (c.pieceIncl hb x c.star_mem.1 Set.subset_union_left)
      (c.pieceIncl hb x (F := F) c.star_mem.2 Set.subset_union_right)
      (c.pieceIncl hb x c.star_mem Set.inter_subset_left)
      (c.pieceIncl hb x c.star_mem Set.inter_subset_right) :=
    relFibre.isPullback_restrict (p := (objectSubcomplex.{u} (c.P ∪ c.Q)).ι ≫ d)
      (pL := (objectSubcomplex.{u} c.P).ι ≫ d) (pR := (objectSubcomplex.{u} c.Q).ι ≫ d)
      (pM := (objectSubcomplex.{u} (c.P ∩ c.Q)).ι ≫ d)
      (gL := Subcomplex.homOfLE (objectSubcomplex_mono Set.subset_union_left))
      (gR := Subcomplex.homOfLE (objectSubcomplex_mono Set.subset_union_right))
      (eL := Subcomplex.homOfLE (objectSubcomplex_mono Set.inter_subset_left))
      (eR := Subcomplex.homOfLE (objectSubcomplex_mono Set.inter_subset_right))
      (vU := objectVertex hU) (vL := objectVertex c.star_mem.1) (vR := objectVertex c.star_mem.2)
      (vM := objectVertex c.star_mem) (hU := hb) (hL := hb) (hR := hb) (hM := hb)
      rfl rfl rfl rfl rfl
      (LeftLocalization.isPullback_precomp_union d c.toCospanLegs.bicartSq)
  have : Fibration (c.pieceIncl hb x (F := F) c.star_mem
      (Set.inter_subset_left : c.P ∩ c.Q ⊆ c.P)) :=
    relFibre.fibration_restrict hF _ _ _
  have hM : HigherCat.IsWeakEquivalence (c.pieceIncl hb x (F := F) c.star_mem_E c.E_subset) :=
    relFibre.isWeakEquivalence_restrict _ x hF _ _ _ _
      (mapOver.isWeakEquivalence_precomp_of_vertex hF _ _
        (v' := objectVertex c.mid_mem_E) (v := objectVertex c.mid_mem) rfl
        (leftAnodyne_const_objectVertex c.mid_mem c.mid_le)
        (leftAnodyne_const_objectVertex c.mid_mem_E fun i hi => c.mid_le i (c.E_subset hi)))
  have hU' : HigherCat.IsWeakEquivalence (c.toPiece hb x (F := F) hU) :=
    relFibre.isWeakEquivalence_restrict _ x hF _ _ _ _ hc
  have w₀ : c.toPiece hb x c.star_mem.1 ≫
        c.pieceIncl hb x c.star_mem Set.inter_subset_left =
      c.toPiece hb x (F := F) c.star_mem.2 ≫
        c.pieceIncl hb x c.star_mem Set.inter_subset_right :=
    (c.toPiece_pieceIncl hb x c.star_mem _).trans (c.toPiece_pieceIncl hb x c.star_mem _).symm
  have hlift : HigherCat.IsWeakEquivalence (HigherCat.hoPullback.lift w₀) := by
    refine (congrArg HigherCat.IsWeakEquivalence ?_).mp
      (hU'.comp (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst sq))
    rw [HigherCat.hoPullback.comp_lift]
    exact HigherCat.hoPullback.lift_congr _ (c.toPiece_pieceIncl hb x _ _)
      (c.toPiece_pieceIncl hb x _ _)
  have e : ∀ {T : Set I} (h : c.P ∩ c.Q ⊆ T),
      c.pieceIncl hb x (F := F) c.star_mem h ≫ c.pieceIncl hb x c.star_mem_E c.E_subset =
        c.pieceIncl hb x c.star_mem_E (c.E_subset.trans h) := fun h =>
    (relFibre.restrict_restrict _ x _ _ _ _ _ _ _ _).trans (relFibre.restrict_congr rfl)
  have key := (HigherCat.isWeakEquivalence_hoPullback_lift_comp_iff
    (HigherCat.isWeakEquivalence_id (c.pieceFibre hb c.star_mem.1 F x))
    (HigherCat.isWeakEquivalence_id (c.pieceFibre hb c.star_mem.2 F x)) hM
    ((e Set.inter_subset_left).trans (Category.id_comp _).symm)
    ((e Set.inter_subset_right).trans (Category.id_comp _).symm) w₀
    (by simpa only [Category.comp_id] using c.square_w hb x)).2 hlift
  refine (congrArg HigherCat.IsWeakEquivalence ?_).mp key
  exact HigherCat.hoPullback.lift_congr _ (Category.comp_id _) (Category.comp_id _)

omit hc in
/-- Restriction to the part at the apex is a weak equivalence. -/
theorem isWeakEquivalence_toPiece_A :
    HigherCat.IsWeakEquivalence (c.toPiece hb x (F := F) c.star_mem_A) :=
  relFibre.isWeakEquivalence_restrict _ x hF _ _ _ _
    (mapOver.isWeakEquivalence_precomp_of_vertex hF _ _ (v' := objectVertex c.apex_mem_A) rfl
      (leftAnodyne_const_mk₀ c.apex_le)
      (leftAnodyne_const_objectVertex c.apex_mem_A fun i _ => c.apex_le i))

variable
  (hl : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c.P).ι ≫ d) (v := objectVertex c.star_mem.1) hb))
  (hr : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
    (p := (objectSubcomplex.{u} c.Q).ι ≫ d) (v := objectVertex c.star_mem.2) hb))
include hl hr

/-- **The relative fibre at the apex has the components of the loops of that at the end.** -/
def loopsEquiv (z : Δ[0] ⟶ relFibre hb F x) :
    π₀ (c.pieceFibre hb c.star_mem_A F x) ≃
      π₀ (HigherCat.hoPullback (z ≫ c.toPiece hb x c.star_mem_E)
        (z ≫ c.toPiece hb x c.star_mem_E)) :=
  haveI : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  haveI : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  haveI : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  (Equiv.ofBijective _ (c.isWeakEquivalence_toPiece_A hb x hF).bijective_mapπ₀).symm.trans
    (HigherCat.squareLoopsEquiv (c.square_w hb x) (c.isWeakEquivalence_lift hb x hF hc)
      (relFibre.isWeakEquivalence_toUnit _ x hF hl) (relFibre.isWeakEquivalence_toUnit _ x hF hr)
      z (congrArg (z ≫ ·) (c.toPiece_pieceIncl hb x c.star_mem_E _)))

/-- What the bijection is on restrictions of points of the relative fibre of the diagram. -/
theorem loopsEquiv_toPiece (z : Δ[0] ⟶ relFibre hb F x)
    [KanComplex (c.pieceFibre hb c.star_mem.1 F x)]
    [KanComplex (c.pieceFibre hb c.star_mem.2 F x)]
    [KanComplex (c.pieceFibre hb c.star_mem_E F x)] (m : π₀ (relFibre hb F x)) :
    c.loopsEquiv hb x hF hc hl hr z (mapπ₀ (c.toPiece hb x c.star_mem_A) m) =
      HigherCat.squareLoopsEquiv (c.square_w hb x) (c.isWeakEquivalence_lift hb x hF hc)
        (relFibre.isWeakEquivalence_toUnit _ x hF hl) (relFibre.isWeakEquivalence_toUnit _ x hF hr)
        z (congrArg (z ≫ ·) (c.toPiece_pieceIncl hb x c.star_mem_E _)) m := by
  rw [loopsEquiv, Equiv.trans_apply]
  exact congrArg _ ((Equiv.ofBijective _
    (c.isWeakEquivalence_toPiece_A hb x hF).bijective_mapπ₀).symm_apply_apply m)

/-- **The restriction of the point goes to the constant loop.** -/
theorem loopsEquiv_mk (z : Δ[0] ⟶ relFibre hb F x) :
    c.loopsEquiv hb x hF hc hl hr z
        (π₀.mk (yonedaEquiv (z ≫ c.toPiece hb x c.star_mem_A))) =
      π₀.mk (HigherCat.constLoop (z ≫ c.toPiece hb x c.star_mem_E)) := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  rw [yonedaEquiv_comp, ← mapπ₀_mk, loopsEquiv_toPiece]
  exact HigherCat.squareLoopsEquiv_mk _ _ _ _ z _

/-- **The bijection is natural in the left fibration.** -/
theorem loopsEquiv_map (hF' : SSet.leftFibrations F'.hom) (hc' : c.toCospanLegs.IsLocal d F')
    (hl' : HigherCat.IsWeakEquivalence (mapOver.evalTo F'.hom
      (p := (objectSubcomplex.{u} c.P).ι ≫ d) (v := objectVertex c.star_mem.1) hb))
    (hr' : HigherCat.IsWeakEquivalence (mapOver.evalTo F'.hom
      (p := (objectSubcomplex.{u} c.Q).ι ≫ d) (v := objectVertex c.star_mem.2) hb))
    (f : F ⟶ F') (z : Δ[0] ⟶ relFibre hb F x) (m : π₀ (c.pieceFibre hb c.star_mem_A F x))
    (h : (z ≫ c.toPiece hb x c.star_mem_E) ≫ relFibre.map
        (p := (objectSubcomplex.{u} c.E).ι ≫ d) (v := objectVertex c.star_mem_E) hb x f =
      𝟙 _ ≫ (z ≫ relFibre.map hb x f) ≫
        c.toPiece hb (x ≫ overFibreMap f b) c.star_mem_E := by
      simp only [Category.assoc, Category.id_comp, relFibre.map_restrict]) :
    c.loopsEquiv hb (x ≫ overFibreMap f b) hF' hc' hl' hr' (z ≫ relFibre.map hb x f)
        (mapπ₀ (relFibre.map (p := (objectSubcomplex.{u} c.A).ι ≫ d)
          (v := objectVertex c.star_mem_A) hb x f) m) =
      mapπ₀ (HigherCat.hoPullback.map (𝟙 _) (𝟙 _) (relFibre.map
          (p := (objectSubcomplex.{u} c.E).ι ≫ d) (v := objectVertex c.star_mem_E) hb x f) h h)
        (c.loopsEquiv hb x hF hc hl hr z m) := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F' (x ≫ overFibreMap f b)) :=
    relFibre.kanComplex _ _ hF'
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F' (x ≫ overFibreMap f b)) :=
    relFibre.kanComplex _ _ hF'
  have : KanComplex (c.pieceFibre hb c.star_mem_E F' (x ≫ overFibreMap f b)) :=
    relFibre.kanComplex _ _ hF'
  obtain ⟨m, rfl⟩ := (c.isWeakEquivalence_toPiece_A hb x hF).bijective_mapπ₀.2 m
  have e : c.toPiece hb x c.star_mem_A ≫ relFibre.map (p := (objectSubcomplex.{u} c.A).ι ≫ d)
      (v := objectVertex c.star_mem_A) hb x f =
      relFibre.map hb x f ≫ c.toPiece hb (x ≫ overFibreMap f b) c.star_mem_A :=
    (relFibre.map_restrict hb x f _ _ _ _).symm
  rw [← mapπ₀_comp_apply, e, mapπ₀_comp_apply, loopsEquiv_toPiece, loopsEquiv_toPiece]
  exact HigherCat.squareLoopsEquiv_map _ _ _ _ _ _ _ _
    (relFibre.map_restrict hb x f _ _ _ _) (relFibre.map_restrict hb x f _ _ _ _)
    (relFibre.map_restrict _ x f _ _ _ _).symm (relFibre.map_restrict _ x f _ _ _ _).symm
    z _ _ rfl _ h m

variable {J : Type} [SmallCategory J] [Quiver.IsThin J] (c' : CospanShape J) (φ : J ⥤ I)
  (hstar : φ.obj c'.star = c.star)

omit hF hc hl hr [Quiver.IsThin I] [Quiver.IsThin J] in
include hstar in
/-- A functor takes the rigidifying vertex to the rigidifying vertex. -/
theorem smallMap_star :
    (smallMap.{u} φ).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj c'.star)) =
      ComposableArrows.mk₀ (AsSmall.up.obj c.star) := by
  rw [smallMap_mk₀, hstar]

variable (hb' : (smallMap.{u} φ ≫ d).app (op ⦋0⦌)
  (ComposableArrows.mk₀ (AsSmall.up.obj c'.star)) = b)

omit hF hc hl hr [Quiver.IsThin I] [Quiver.IsThin J] in
/-- Restriction of the relative fibres of parts along a functor. -/
abbrev pieceRestrict {S : Set I} {T : Set J} (hS : c.star ∈ S) (hT : c'.star ∈ T)
    (h : ∀ j ∈ T, φ.obj j ∈ S) :
    c.pieceFibre hb hS F x ⟶ c'.pieceFibre hb' hT F x :=
  relFibre.restrict (p := (objectSubcomplex.{u} S).ι ≫ d) (v := objectVertex hS) hb x
    (p' := (objectSubcomplex.{u} T).ι ≫ smallMap φ ≫ d) (v' := objectVertex hT)
    (pieceMap.{u} φ h) (pieceMap_ι_assoc φ h d)
    (Subtype.ext (smallMap_star c c' φ hstar)) hb'

omit hF hc hl hr [Quiver.IsThin I] [Quiver.IsThin J] in
/-- Restrictions along a functor commute with restrictions to parts. -/
theorem toPiece_pieceRestrict {S : Set I} {T : Set J} (hS : c.star ∈ S) (hT : c'.star ∈ T)
    (h : ∀ j ∈ T, φ.obj j ∈ S) :
    relFibre.restrict hb x (smallMap.{u} φ) rfl (smallMap_star c c' φ hstar) hb' ≫
        c'.toPiece hb' x (F := F) hT =
      c.toPiece hb x hS ≫ c.pieceRestrict hb x c' φ hstar hb' hS hT h := by
  exact (relFibre.restrict_restrict _ x _ _ _ _ _ _ _ _).trans
    ((relFibre.restrict_congr (pieceMap_ι φ h).symm).trans
      (relFibre.restrict_restrict _ x _ _ _ _ _ _ _ _).symm)

omit hF hc hl hr [Quiver.IsThin I] [Quiver.IsThin J] in
/-- Restrictions along a functor commute with restrictions to smaller parts. -/
theorem pieceIncl_pieceRestrict {S S' : Set I} {T T' : Set J} (hS : c.star ∈ S)
    (hT : c'.star ∈ T) (hSS : S ⊆ S') (hTT : T ⊆ T') (h : ∀ j ∈ T, φ.obj j ∈ S)
    (h' : ∀ j ∈ T', φ.obj j ∈ S') :
    c.pieceIncl hb x hS hSS ≫ c.pieceRestrict hb x c' φ hstar hb' hS hT h =
      c.pieceRestrict hb x c' φ hstar hb' (hSS hS) (hTT hT) h' ≫
        c'.pieceIncl hb' x (F := F) hT hTT := by
  exact (relFibre.restrict_restrict _ x _ _ _ _ _ _ _ _).trans
    ((relFibre.restrict_congr ((cancel_mono (objectSubcomplex.{u} S').ι).1 (by
      simp only [Category.assoc, Subcomplex.homOfLE_ι, pieceMap_ι,
        Subcomplex.homOfLE_ι_assoc]))).trans
      (relFibre.restrict_restrict _ x _ _ _ _ _ _ _ _).symm)

/-- **The bijection is natural in maps of diagrams.** -/
theorem loopsEquiv_restrict (hc' : c'.toCospanLegs.IsLocal (smallMap φ ≫ d) F)
    (hl' : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
      (p := (objectSubcomplex.{u} c'.P).ι ≫ smallMap φ ≫ d)
      (v := objectVertex c'.star_mem.1) hb'))
    (hr' : HigherCat.IsWeakEquivalence (mapOver.evalTo F.hom
      (p := (objectSubcomplex.{u} c'.Q).ι ≫ smallMap φ ≫ d)
      (v := objectVertex c'.star_mem.2) hb'))
    (hP : ∀ j ∈ c'.P, φ.obj j ∈ c.P) (hQ : ∀ j ∈ c'.Q, φ.obj j ∈ c.Q)
    (hA : ∀ j ∈ c'.A, φ.obj j ∈ c.A) (hE : ∀ j ∈ c'.E, φ.obj j ∈ c.E)
    (z : Δ[0] ⟶ relFibre hb F x) (m : π₀ (c.pieceFibre hb c.star_mem_A F x))
    (h : (z ≫ c.toPiece hb x c.star_mem_E) ≫
        c.pieceRestrict hb x c' φ hstar hb' c.star_mem_E c'.star_mem_E hE =
      𝟙 _ ≫ (z ≫ relFibre.restrict hb x (smallMap.{u} φ) rfl
        (smallMap_star c c' φ hstar) hb') ≫ c'.toPiece hb' x c'.star_mem_E := by
      simp only [Category.assoc, Category.id_comp, toPiece_pieceRestrict]) :
    c'.loopsEquiv hb' x hF hc' hl' hr'
        (z ≫ relFibre.restrict hb x (smallMap.{u} φ) rfl (smallMap_star c c' φ hstar) hb')
        (mapπ₀ (c.pieceRestrict hb x c' φ hstar hb' c.star_mem_A c'.star_mem_A hA) m) =
      mapπ₀ (HigherCat.hoPullback.map (𝟙 _) (𝟙 _)
          (c.pieceRestrict hb x c' φ hstar hb' c.star_mem_E c'.star_mem_E hE) h h)
        (c.loopsEquiv hb x hF hc hl hr z m) := by
  have : KanComplex (c.pieceFibre hb c.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c.pieceFibre hb c.star_mem_E F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem.1 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem.2 F x) := relFibre.kanComplex _ x hF
  have : KanComplex (c'.pieceFibre hb' c'.star_mem_E F x) := relFibre.kanComplex _ x hF
  obtain ⟨m, rfl⟩ := (c.isWeakEquivalence_toPiece_A hb x hF).bijective_mapπ₀.2 m
  rw [← mapπ₀_comp_apply, ← toPiece_pieceRestrict, mapπ₀_comp_apply, loopsEquiv_toPiece,
    loopsEquiv_toPiece]
  exact HigherCat.squareLoopsEquiv_map _ _ _ _ _ _ _ _
    (c.toPiece_pieceRestrict hb x c' φ hstar hb' c.star_mem.1 c'.star_mem.1 hP)
    (c.toPiece_pieceRestrict hb x c' φ hstar hb' c.star_mem.2 c'.star_mem.2 hQ)
    (c.pieceIncl_pieceRestrict hb x c' φ hstar hb' _ _ _ _ hE hP)
    (c.pieceIncl_pieceRestrict hb x c' φ hstar hb' _ _ _ _ hE hQ)
    z _ _ rfl _ h m

end CospanShape

end InfinityCat

end
