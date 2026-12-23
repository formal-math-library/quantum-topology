import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionDescent
import Canon.Lemmas.InfinityCat.RelativeFibre

/-!
# Pieces of diagrams on the nerve of a small thin category

Full subsets of the nerve of a thin category by sets of objects, their maps along functors, their
unions, and the fibre products of relative fibres over them.

## Main definitions and results

* `InfinityCat.smallMap`, `InfinityCat.pieceMap`: maps of nerves and of their pieces.
* `InfinityCat.objectEdge`: an arrow in a piece.
* `InfinityCat.bicartSq_objectSubcomplex`: unions of pieces.
* `InfinityCat.relFibre.isPullback_restrict`: relative fibres over a union.
-/

universe u

open CategoryTheory SSet MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat

variable {I J : Type} [SmallCategory I] [SmallCategory J]

/-- The map of nerves of a functor of small categories, in any universe. -/
abbrev smallMap (φ : J ⥤ I) : nerve (AsSmall.{u} J) ⟶ nerve (AsSmall.{u} I) :=
  nerveMap (AsSmall.down ⋙ φ ⋙ AsSmall.up)

/-- A vertex under the map of nerves. -/
theorem smallMap_mk₀ (φ : J ⥤ I) (j : J) :
    (smallMap.{u} φ).app (op ⦋0⦌) (ComposableArrows.mk₀ (AsSmall.up.obj j)) =
      ComposableArrows.mk₀ (AsSmall.up.obj (φ.obj j)) :=
  nerveMap_app_mk₀ _ _

/-- A larger set of objects gives a larger piece. -/
theorem objectSubcomplex_mono {P Q : Set I} (h : P ⊆ Q) :
    objectSubcomplex.{u} P ≤ objectSubcomplex Q :=
  fun _ x hx => (mem_objectSubcomplex_iff x).2 fun i => h ((mem_objectSubcomplex_iff x).1 hx i)

/-- The map of pieces of a functor carrying one set of objects into the other. -/
def pieceMap (φ : J ⥤ I) {P : Set J} {Q : Set I} (h : ∀ j ∈ P, φ.obj j ∈ Q) :
    (objectSubcomplex.{u} P : SSet.{u}) ⟶ (objectSubcomplex.{u} Q : SSet.{u}) :=
  Subcomplex.lift ((objectSubcomplex P).ι ≫ smallMap φ) fun d _ hy => by
    obtain ⟨y, rfl⟩ := hy
    exact (mem_objectSubcomplex_iff _).2 fun i => h _ ((mem_objectSubcomplex_iff y.1).1 y.2 i)

/-- The map of pieces lies over the map of nerves. -/
@[reassoc (attr := simp)]
theorem pieceMap_ι (φ : J ⥤ I) {P : Set J} {Q : Set I} (h : ∀ j ∈ P, φ.obj j ∈ Q) :
    pieceMap.{u} φ h ≫ (objectSubcomplex Q).ι = (objectSubcomplex P).ι ≫ smallMap φ :=
  Subcomplex.lift_ι _ _

/-- The vertices under the map of pieces. -/
theorem pieceMap_objectVertex (φ : J ⥤ I) {P : Set J} {Q : Set I} (h : ∀ j ∈ P, φ.obj j ∈ Q)
    {j : J} (hj : j ∈ P) :
    (pieceMap.{u} φ h).app _ (objectVertex hj) = objectVertex (h j hj) :=
  Subtype.ext (smallMap_mk₀ φ j)

/-- An arrow between objects of a piece, as an edge. -/
def objectEdge {P : Set I} {i j : I} (f : i ⟶ j) (hi : i ∈ P) (hj : j ∈ P) :
    Edge (objectVertex.{u} hi) (objectVertex.{u} hj) :=
  Edge.mk ⟨(nerve.edgeMk (AsSmall.up.map f)).edge, (mem_objectSubcomplex_iff _).2 fun k => by
      match k with
      | 0 => exact hi
      | 1 => exact hj⟩
    (Subtype.ext (nerve.edgeMk (AsSmall.up.map f)).src_eq)
    (Subtype.ext (nerve.edgeMk (AsSmall.up.map f)).tgt_eq)

/-- Two pieces with no arrows between the objects outside their meet cover their union. -/
theorem bicartSq_objectSubcomplex {P Q : Set I}
    (h : ∀ i ∈ P, ∀ j ∈ Q, Nonempty (i ⟶ j) → i ∈ Q ∨ j ∈ P)
    (h' : ∀ i ∈ P, ∀ j ∈ Q, Nonempty (j ⟶ i) → i ∈ Q ∨ j ∈ P) :
    SSet.Subcomplex.BicartSq (objectSubcomplex.{u} (P ∩ Q)) (objectSubcomplex P)
      (objectSubcomplex Q) (objectSubcomplex (P ∪ Q)) where
  inf_eq := objectSubcomplex_inf P Q
  sup_eq := by
    refine le_antisymm (sup_le (objectSubcomplex_mono Set.subset_union_left)
      (objectSubcomplex_mono Set.subset_union_right)) fun d x hx => ?_
    change x ∈ (objectSubcomplex.{u} P).obj d ∨ x ∈ (objectSubcomplex.{u} Q).obj d
    simp only [mem_objectSubcomplex_iff] at hx ⊢
    have g : ∀ i j, i ≤ j → Nonempty
        (AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj i) ⟶
          AsSmall.down.obj ((x : ComposableArrows _ d.unop.len).obj j)) := fun i j hij =>
      ⟨AsSmall.down.map ((x : ComposableArrows _ d.unop.len).map (homOfLE hij))⟩
    by_contra hc
    push Not at hc
    obtain ⟨⟨i, hi⟩, j, hj⟩ := hc
    have hiQ := (hx i).resolve_left hi
    have hjP := (hx j).resolve_right hj
    rcases le_total j i with hij | hij
    · exact (h _ hjP _ hiQ (g j i hij)).elim hj hi
    · exact (h' _ hjP _ hiQ (g i j hij)).elim hj hi

/-- An object that maps to all objects is a left anodyne vertex of the nerve. -/
theorem leftAnodyne_const_mk₀ [Quiver.IsThin I] {i : I} (h : ∀ j, Nonempty (i ⟶ j)) :
    SSet.leftAnodyne (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj i)) :
      (Δ[0] : SSet.{u}) ⟶ nerve (AsSmall.{u} I)) := by
  obtain ⟨v, hv, ha⟩ := SSet.leftAnodyne_const_of_eq.{u} (P := Set.univ) rfl (Set.mem_univ i)
    fun j _ => h j
  intro X T q hq
  have := ha q hq
  have : IsIso (objectSubcomplex.{u} (Set.univ : Set I)).ι := by
    have e : objectSubcomplex.{u} (Set.univ : Set I) = ⊤ :=
      top_unique fun _ x _ => (mem_objectSubcomplex_iff x).2 fun _ => trivial
    rw [e]
    infer_instance
  rw [← hv, show SSet.const (X := Δ[0]) v.1 = SSet.const v ≫ (objectSubcomplex _).ι from
    (SSet.const_comp v (objectSubcomplex.{u} (Set.univ : Set I)).ι).symm]
  infer_instance

/-- The vertex of an object of a piece that maps to all its objects is left anodyne. -/
theorem leftAnodyne_const_objectVertex [Quiver.IsThin I] {P : Set I} {i : I} (hi : i ∈ P)
    (h : ∀ j ∈ P, Nonempty (i ⟶ j)) :
    SSet.leftAnodyne (SSet.const (objectVertex.{u} hi) :
      (Δ[0] : SSet.{u}) ⟶ (objectSubcomplex P : SSet.{u})) := by
  rw [← SSet.yonedaEquiv_symm_zero]
  exact leftAnodyne_objectSubcomplex hi h

namespace relFibre

variable {B U L R M : SSet.{u}} {p : U ⟶ B} {pL : L ⟶ B} {pR : R ⟶ B} {pM : M ⟶ B}
  {vU : U _⦋0⦌} {vL : L _⦋0⦌} {vR : R _⦋0⦌} {vM : M _⦋0⦌} {b : B _⦋0⦌}
  {hU : p.app _ vU = b} {hL : pL.app _ vL = b} {hR : pR.app _ vR = b} {hM : pM.app _ vM = b}
  {F : Over B} {x : Δ[0] ⟶ pullback F.hom (SSet.const (X := Δ[0]) b)}

/-- Restrictions along equal maps are equal. -/
theorem restrict_congr {g g' : L ⟶ U} {hg : g ≫ p = pL} {hgv : g.app _ vL = vU}
    {hg' : g' ≫ p = pL} {hgv' : g'.app _ vL = vU} (h : g = g') :
    restrict hU x (F := F) g hg hgv hL = restrict hU x g' hg' hgv' hL := by
  subst h
  rfl

/-- A restriction is the base change of the restriction of all maps. -/
theorem isPullback_restrict_fst {eL : M ⟶ L} (hel : eL ≫ pL = pM) (hev : eL.app _ vM = vL) :
    IsPullback (pullback.fst (mapOver.evalTo F.hom hL) x) (restrict hL x eL hel hev hM)
      (mapOver.precomp eL hel F.hom) (pullback.fst (mapOver.evalTo F.hom hM) x) := by
  refine IsPullback.of_bot ?_ (restrict_fst hL x eL hel hev hM).symm
    (IsPullback.of_hasPullback (mapOver.evalTo F.hom hM) x)
  rw [mapOver.precomp_evalTo F.hom eL hel hev hL hM, show restrict hL x eL hel hev hM ≫
    pullback.snd _ _ = pullback.snd _ _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
  exact IsPullback.of_hasPullback _ _

/-- Restriction of relative fibres along a monomorphism is a Kan fibration. -/
theorem fibration_restrict (hF : SSet.leftFibrations F.hom) (eL : M ⟶ L) [Mono eL]
    (hel : eL ≫ pL = pM) (hev : eL.app _ vM = vL) :
    Fibration (restrict hL x (F := F) eL hel hev hM) := by
  have := hF.fibration_precomp eL hel
  exact HigherCat.fibration_of_isPullback (isPullback_restrict_fst hel hev)

/-- A fibre product of spaces of maps gives one of relative fibres. -/
theorem isPullback_restrict {gL : L ⟶ U} {gR : R ⟶ U} {eL : M ⟶ L} {eR : M ⟶ R}
    {hgL : gL ≫ p = pL} {hgR : gR ≫ p = pR} {hel : eL ≫ pL = pM} {her : eR ≫ pR = pM}
    (vl : gL.app _ vL = vU) (vr : gR.app _ vR = vU) (el : eL.app _ vM = vL)
    (er : eR.app _ vM = vR) (he : eL ≫ gL = eR ≫ gR)
    (sq : IsPullback (mapOver.precomp gL hgL F.hom) (mapOver.precomp gR hgR F.hom)
      (mapOver.precomp eL hel F.hom) (mapOver.precomp eR her F.hom)) :
    IsPullback (restrict hU x gL hgL vl hL) (restrict hU x gR hgR vr hR)
      (restrict hL x eL hel el hM) (restrict hR x eR her er hM) := by
  refine IsPullback.mk' ?_ (fun Z a a' h₁ h₂ => ?_) fun Z a a' w => ?_
  · rw [restrict_restrict, restrict_restrict]
    exact restrict_congr he
  · refine pullback.hom_ext (sq.hom_ext ?_ ?_) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simpa using congrArg (· ≫ pullback.fst _ _) h₁
    · simpa using congrArg (· ≫ pullback.fst _ _) h₂
  · have w' := congrArg (· ≫ pullback.fst _ _) w
    simp only [Category.assoc, restrict_fst] at w'
    let l : Z ⟶ mapOver p F.hom := sq.lift (a ≫ pullback.fst _ _) (a' ≫ pullback.fst _ _)
      (by simpa only [Category.assoc] using w')
    refine ⟨pullback.lift l (a ≫ pullback.snd _ _) ?_, ?_, ?_⟩
    · rw [← mapOver.precomp_evalTo F.hom gL hgL vl hU hL, IsPullback.lift_fst_assoc,
        Category.assoc, Category.assoc, pullback.condition]
    · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, restrict_fst, pullback.lift_fst_assoc]
      simp [l]
    · refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, restrict_fst, pullback.lift_fst_assoc]
      simp [l]

end relFibre

end InfinityCat

end
