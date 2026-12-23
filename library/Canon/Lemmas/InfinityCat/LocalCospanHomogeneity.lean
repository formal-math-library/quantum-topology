import Canon.Lemmas.HigherCat.LoopsOfPathsMap
import Canon.Lemmas.InfinityCat.LocalCospanTransports
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap

/-!
# Maps at the apex of a cospan with contractible components at the feet

Let `X` and `Y` be left fibrations, local along a cone over a cospan, and `σ` a section over the
diagram.  A map `X ⟶ Y` which is a weak equivalence at the apex and injective on the components at
the feet restricts to a weak equivalence of the points that lead to the components of `σ`.  If
these components are weakly contractible at the feet, a map is a weak equivalence on the loops at
all these points over the apex as soon as it is one on those at a single one of them: they form a
space of loops of the common end.

## Main results

* `SSet.IsLocalAlong.isWeakEquivalence_pathsMap_apex`: homogeneity over contractible feet.
* `SSet.isWeakEquivalence_restrictFull_fibreComponents`: the restriction of a weak equivalence.
* `SSet.isWeakEquivalence_pathsMap_fibreComponents`: homogeneity at the components.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.mapOver InfinityCat.LeftLocalization HomotopicalAlgebra
open HigherCat (restrictFull liftFull pathsMap)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

/-- A connected Kan complex with weakly contractible loops at a point is weakly contractible. -/
theorem isWeakEquivalence_toUnit_of_connected_of_loops {K : SSet.{u}} [SSet.KanComplex K]
    [Subsingleton (SSet.π₀ K)] (x : Δ[0] ⟶ K)
    (h : IsWeakEquivalence (toUnit (hoPullback x x))) : IsWeakEquivalence (toUnit K) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := subsingleton_π₀_stdSimplex_zero.{u}
  let p : K ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from K
  have hp : IsWeakEquivalence p := by
    refine isWeakEquivalence_of_connected_of_loops p (x := x) ?_
    refine IsWeakEquivalence.of_comp_right ((isWeakEquivalence_toUnit_iff
      (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id Δ[0])
        (isWeakEquivalence_id Δ[0]) (isWeakEquivalence_id Δ[0])
        (f := x ≫ p) (g := x ≫ p) (f' := 𝟙 _) (g' := 𝟙 _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
        (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _))).2 ((isWeakEquivalence_toUnit_iff
          (isWeakEquivalence_hoPullback_lift_of_fibration_fst
            (IsPullback.of_vert_isIso ⟨rfl⟩ :
              IsPullback (𝟙 (Δ[0] : SSet.{u})) (𝟙 _) (𝟙 _) (𝟙 _)))).1
            isWeakEquivalence_toUnit_stdSimplex_zero)) ?_
    rwa [show pathsMap p x x ≫ toUnit _ = toUnit (hoPullback x x) from toUnit_unique _ _]
  exact (isWeakEquivalence_toUnit_iff hp).2 isWeakEquivalence_toUnit_stdSimplex_zero

end HigherCat

namespace SSet

section Contractible

variable {B : SSet.{u}} {T' : Over B} {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ B}
  {j : Over.mk D ⟶ T'} {t' : T'.left _⦋0⦌} {W W' : Over B}

/-- **Homogeneity at the apex.** A map of left fibrations local along a cone on a cospan with
contractible feet is a weak equivalence on the loops at every point over the apex as soon as it
is one on those at a single point. -/
theorem IsLocalAlong.isWeakEquivalence_pathsMap_apex (hW : leftFibrations W.hom)
    (hW' : leftFibrations W'.hom) (hj : IsLocalAlong j W) (hj' : IsLocalAlong j W')
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ T'.left)) (f : W ⟶ W')
    (hl : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (cospanVertex WalkingCospan.left))))))
    (hr : HigherCat.IsWeakEquivalence (toUnit (pullback W.hom (SSet.const (X := Δ[0])
      (D.app _ (cospanVertex WalkingCospan.right))))))
    (hl' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0])
      (D.app _ (cospanVertex WalkingCospan.left))))))
    (hr' : HigherCat.IsWeakEquivalence (toUnit (pullback W'.hom (SSet.const (X := Δ[0])
      (D.app _ (cospanVertex WalkingCospan.right))))))
    {y : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t'))}
    (h : HigherCat.IsWeakEquivalence (pathsMap (overFibreMap f (T'.hom.app _ t')) y y))
    (y' : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t'))) :
    HigherCat.IsWeakEquivalence (pathsMap (overFibreMap f (T'.hom.app _ t')) y' y') := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW.kanComplex_mapOver g
  have := fun {A : SSet.{u}} (g : A ⟶ B) => hW'.kanComplex_mapOver g
  have := kanComplex_fibre_of_leftFibration hW (T'.hom.app _ t')
  have := kanComplex_fibre_of_leftFibration hW' (T'.hom.app _ t')
  obtain ⟨sq, hE₁, hE₂⟩ := exists_cospanParts hW hl hr
  obtain ⟨sq', hE₁', hE₂'⟩ := exists_cospanParts hW' hl' hr'
  have := hW.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  have := hW'.fibration_precomp (Subcomplex.homOfLE (inf_le_left : leftLeg.{u} ⊓ rightLeg ≤ _))
    (by rw [← Category.assoc, Subcomplex.homOfLE_ι] : _ ≫ leftLeg.ι ≫ D = _)
  rw [isLocalAlong_iff_isEquivalence_precomp, isEquivalence_iff_isWeakEquivalence] at hj hj'
  have he := isWeakEquivalence_evalFibre T'.hom W.hom hW t' ht'
  have he' := isWeakEquivalence_evalFibre T'.hom W'.hom hW' t' ht'
  have toEnd : ∀ z : Δ[0] ⟶ pullback W.hom (SSet.const (X := Δ[0]) (T'.hom.app _ t')),
      ∃ m : Δ[0] ⟶ mapOver D W.hom,
        HigherCat.IsWeakEquivalence (pathsMap (overFibreMap f (T'.hom.app _ t')) z z) ↔
          HigherCat.IsWeakEquivalence (pathsMap (postcomp D f.left (Over.w f)) m m) := fun z => by
    obtain ⟨n, hn⟩ := he.bijective_mapπ₀.2 (π₀.mk (SSet.yonedaEquiv z))
    obtain ⟨n, rfl⟩ := π₀.mk_surjective n
    rw [mapπ₀_mk] at hn
    refine ⟨(SSet.const n : Δ[0] ⟶ _) ≫ precomp j.left (Over.w j) W.hom, ?_⟩
    refine Iff.trans ?_ (HigherCat.isWeakEquivalence_pathsMap_iff_of_comm hj hj'
      (postcomp_precomp j.left (Over.w j) f.left (Over.w f)).symm (SSet.const n))
    refine Iff.trans ?_ (HigherCat.isWeakEquivalence_pathsMap_iff_of_comm he he'
      (postcomp_evalFibre T'.hom W.hom t' f.left (Over.w f)).symm (SSet.const n)).symm
    refine HigherCat.isWeakEquivalence_pathsMap_self_iff _ ?_
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    exact hn.symm
  obtain ⟨m, hm⟩ := toEnd y
  obtain ⟨m', hm'⟩ := toEnd y'
  exact hm'.2 (HigherCat.isWeakEquivalence_pathsMap_fibreProduct sq hE₁ hE₂ sq' hE₁' hE₂'
    (postcomp_precomp _ _ _ _) (postcomp_precomp _ _ _ _) (postcomp_precomp _ _ _ _).symm
    (postcomp_precomp _ _ _ _).symm (hm.1 h) m')

end Contractible

variable {B : SSet.{u}} [Quasicategory B] {C : Type u} [SmallCategory C] [Quiver.IsThin C]
  {X Y : Over B} {d : nerve C ⟶ B} {σ : Over.mk d ⟶ X} (hX : leftFibrations X.hom)
  (hY : leftFibrations Y.hom) (f : X ⟶ Y)

include hX hY in
/-- **A weak equivalence of fibres restricts to the components of a section** when it is
injective on components over vertices that lead to all those of the image. -/
theorem isWeakEquivalence_restrictFull_fibreComponents {K : SSet.{u}} {i : K ⟶ nerve C}
    {v : (nerve C) _⦋0⦌} (hf : HigherCat.IsWeakEquivalence (overFibreMap f (d.app _ v)))
    (h : ∀ l : K _⦋0⦌, ∃ l₀ : K _⦋0⦌, Nonempty (Edge (i.app _ l₀) (i.app _ l)) ∧
      Nonempty (Edge v (i.app _ l₀)) ∧
        Function.Injective (mapπ₀ (overFibreMap f (d.app _ (i.app _ l₀))))) :
    HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f (d.app _ v))
      (fibreComponents_map (i := i) (s := alongDiagramSection d σ) hX hY f v)) := by
  have := kanComplex_fibre_of_leftFibration hX (d.app _ v)
  have := kanComplex_fibre_of_leftFibration hY (d.app _ v)
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  refine HigherCat.isWeakEquivalence_restrictFull _ _ (fun x _ x' _ e ↦ hf.bijective_mapπ₀.1 e)
    (fun y hy ↦ ?_) fun x _ ↦ HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) hf _ _
  rw [alongDiagramSection_comp] at hy
  obtain ⟨x, hx⟩ := hf.bijective_mapπ₀.2 (π₀.mk y)
  obtain ⟨x, rfl⟩ := π₀.mk_surjective x
  refine ⟨x, mem_fibreComponents_of_transports hX fun l ↦ ?_, hx⟩
  obtain ⟨l₀, hl, ⟨a⟩, hinj⟩ := h l
  refine ⟨l₀, hl, a, ?_⟩
  obtain ⟨z, hz⟩ := Transports.exists_right hX (edgeClass (a.map d)) x
  have hy' := ((transports_of_mem_fibreComponents hY hy l₀ a).congr hY hx.symm rfl).π₀_mk_eq hY
    (hz.map f)
  refine hz.congr hX rfl (hinj ?_)
  rw [mapπ₀_mk, mapπ₀_mk]
  refine hy'.symm.trans (congrArg π₀.mk ?_)
  rw [← yonedaEquiv_comp]
  refine congrArg yonedaEquiv ?_
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, InfinityCat.pathFibreProduct.overFibreMap_comp_fst,
    pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
  rfl

omit [Quasicategory B] in
include hX hY in
/-- Over the image a weak equivalence of fibres restricts to one of the components. -/
theorem isWeakEquivalence_restrictFull_fibreComponents_image {K : SSet.{u}} {i : K ⟶ nerve C}
    (l : K _⦋0⦌)
    (hf : HigherCat.IsWeakEquivalence (overFibreMap f (d.app _ (i.app _ l)))) :
    HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f (d.app _ (i.app _ l)))
      (fibreComponents_map (i := i) (s := alongDiagramSection d σ) hX hY f (i.app _ l))) := by
  have := kanComplex_fibre_of_leftFibration hX (d.app _ (i.app _ l))
  have := kanComplex_fibre_of_leftFibration hY (d.app _ (i.app _ l))
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  refine HigherCat.isWeakEquivalence_restrictFull _ _ (fun x _ x' _ e ↦ hf.bijective_mapπ₀.1 e)
    (fun y hy ↦ ?_) fun x _ ↦ HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
      (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) hf _ _
  rw [alongDiagramSection_comp, mem_fibreComponents_iff hY] at hy
  refine ⟨_, sectionPoint_mem_fibreComponents hX l, ?_⟩
  rw [hy, ← yonedaEquiv_comp]
  refine congrArg (fun g ↦ π₀.mk (yonedaEquiv g)) ?_
  refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, InfinityCat.pathFibreProduct.overFibreMap_comp_fst,
    pullback.lift_fst_assoc, pullback.lift_fst, Category.assoc]
  rfl

omit [Quasicategory B] [Quiver.IsThin C] in
/-- The values of a section are transported to each other along the edges of the diagram. -/
theorem transports_sectionPoint (σ : Over.mk d ⟶ X) {v w : (nerve C) _⦋0⦌} (a : Edge v w) :
    Transports (edgeClass (a.map d)) (yonedaEquiv (sectionPoint d σ v))
      (yonedaEquiv (sectionPoint d σ w)) := by
  have h : ∀ z, σ.left.app _ z = (pullback.fst _ _ : _ ⟶ X.left).app _
      (yonedaEquiv (sectionPoint d σ z)) := fun z ↦ by
    rw [← yonedaEquiv_comp, pullback.lift_fst, SSet.const_comp, yonedaEquiv_const]
  refine Transports.of_edge _ ((a.map σ.left).ofEq (h v) (h w)) ?_
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w σ) (op ⦋1⦌)) a.edge

omit [Quasicategory B] [Quiver.IsThin C] in
include hX in
/-- A point over a vertex that generates the diagram is the value of a section there. -/
theorem exists_section_of_leftAnodyne {v : (nerve C) _⦋0⦌}
    (hv : leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve C))
    (x : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v))) _⦋0⦌) :
    ∃ τ : Over.mk d ⟶ X, yonedaEquiv (sectionPoint d τ v) = x := by
  have := hv X.hom hX
  have sq : CommSq (SSet.const (X := Δ[0]) ((pullback.fst _ _ : _ ⟶ X.left).app _ x))
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ nerve C) X.hom d :=
    ⟨by rw [SSet.const_comp, SSet.const_comp, hom_app_fst]⟩
  refine ⟨Over.homMk sq.lift sq.fac_right, fibre_point_ext ?_⟩
  rw [← yonedaEquiv_comp, pullback.lift_fst]
  exact (congrArg yonedaEquiv sq.fac_left).trans (yonedaEquiv_const _)

omit [Quasicategory B] in
include hX in
/-- Where the loops are weakly contractible, the component of the section is. -/
theorem isWeakEquivalence_toUnit_componentFibre {K : SSet.{u}} (i : K ⟶ nerve C) (l : K _⦋0⦌)
    (h : ∀ x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) (d.app _ (i.app _ l))),
      HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x))) :
    HigherCat.IsWeakEquivalence (toUnit (pullback
      (componentFibration i (alongDiagramSection d σ)).hom
      (SSet.const (X := Δ[0]) (i.app _ l)))) := by
  have hW := leftFibrations_alongDiagram (d := d) hX
  have := kanComplex_fibre_of_leftFibration
    (leftFibrations_componentPoints hW (i := i) (σ := alongDiagramSection d σ)) (i.app _ l)
  have := kanComplex_fibre_of_leftFibration hX (d.app _ (i.app _ l))
  let S := fibreComponents d i (alongDiagramSection d σ) (i.app _ l)
  let ι' := (InfinityCat.fullSubcomplex
    (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ (i.app _ l)))) S).ι
  have := InfinityCat.kanComplex_fullSubcomplex
    (X := pullback X.hom (SSet.const (X := Δ[0]) (d.app _ (i.app _ l)))) S
  let e := componentFibreIso d i (alongDiagramSection d σ) (i.app _ l)
  have : Subsingleton (π₀ (InfinityCat.fullSubcomplex
      (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ (i.app _ l)))) S : SSet.{u})) := by
    have : Subsingleton (π₀ (pullback (componentFibration i (alongDiagramSection d σ)).hom
        (SSet.const (X := Δ[0]) (i.app _ l)))) := subsingleton_π₀_componentPoints hW l
    exact (HigherCat.isWeakEquivalence_of_isIso e.hom).bijective_mapπ₀.2.subsingleton
  refine (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso e.hom)).2
    (HigherCat.isWeakEquivalence_toUnit_of_connected_of_loops
      (SSet.const ⟨_, (vertex_mem_fullSubcomplex_iff _).2
        (sectionPoint_mem_fibreComponents hX l)⟩) ?_)
  exact (HigherCat.isWeakEquivalence_toUnit_iff (HigherCat.isWeakEquivalence_of_isIso
    (HigherCat.hoPullback.map (f' := _ ≫ ι') (g' := _ ≫ ι') (𝟙 _) (𝟙 _) ι'
      (Category.id_comp _).symm (Category.id_comp _).symm))).2 (h _)

variable {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ nerve C} [Mono D] {t' : (nerve C) _⦋0⦌}

omit [Quasicategory B] in
include hX hY in
/-- **Homogeneity at the components.** For left fibrations local along the cone, with weakly
contractible loops over the feet, a map is a weak equivalence on the loops at all points over the
apex leading to the components of a section as soon as it is one on those at one of them. -/
theorem isWeakEquivalence_pathsMap_fibreComponents
    (hjX : IsLocalAlong (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d) X)
    (hjY : IsLocalAlong (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d) Y)
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ nerve C))
    (hlX : ∀ c ∈ ({WalkingCospan.left, WalkingCospan.right} : Set WalkingCospan),
      ∀ x : Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) (d.app _ (D.app _ (cospanVertex c)))),
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x)))
    (hlY : ∀ c ∈ ({WalkingCospan.left, WalkingCospan.right} : Set WalkingCospan),
      ∀ x : Δ[0] ⟶ pullback Y.hom (SSet.const (X := Δ[0]) (d.app _ (D.app _ (cospanVertex c)))),
        HigherCat.IsWeakEquivalence (toUnit (HigherCat.hoPullback x x)))
    {y y' : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ t'))) _⦋0⦌}
    (hy : y ∈ fibreComponents d D (alongDiagramSection d σ) t')
    (hy' : y' ∈ fibreComponents d D (alongDiagramSection d σ) t')
    (h : HigherCat.IsWeakEquivalence
      (pathsMap (overFibreMap f (d.app _ t')) (SSet.const y) (SSet.const y))) :
    HigherCat.IsWeakEquivalence
      (pathsMap (overFibreMap f (d.app _ t')) (SSet.const y') (SSet.const y')) := by
  have hW := leftFibrations_alongDiagram (d := d) hX
  have hW' := leftFibrations_alongDiagram (d := d) hY
  let s := alongDiagramSection d σ
  let g := componentMap D s hW hW' (alongDiagramMap d f)
  have hP := leftFibrations_componentPoints hW (i := D) (σ := s)
  have hP' := leftFibrations_componentPoints hW' (i := D) (σ := s ≫ alongDiagramMap d f)
  have hs : s ≫ alongDiagramMap d f = alongDiagramSection d (σ ≫ f) :=
    alongDiagramSection_comp _ _ _
  have h₁ := (restricts_iff_isLocalAlong (W := componentFibration D s) hP (cospanToIndex D)).1
    (restricts_componentFibration_of_isLocalAlong hX hjX)
  have h₁' : IsLocalAlong (cospanToIndex D)
      (componentFibration D (s ≫ alongDiagramMap d f)) := by
    rw [hs]
    exact (restricts_iff_isLocalAlong (leftFibrations_componentPoints hW') _).1
      (restricts_componentFibration_of_isLocalAlong hY hjY)
  have hf' : ∀ c ∈ ({WalkingCospan.left, WalkingCospan.right} : Set WalkingCospan),
      HigherCat.IsWeakEquivalence (toUnit (pullback
        (componentFibration D (s ≫ alongDiagramMap d f)).hom
        (SSet.const (X := Δ[0]) (D.app _ (cospanVertex c))))) := fun c hc => by
    rw [hs]
    exact isWeakEquivalence_toUnit_componentFibre hY D (cospanVertex c) (hlY c hc)
  have hf := fun c hc => isWeakEquivalence_toUnit_componentFibre (σ := σ) hX D (cospanVertex c)
    (hlX c hc)
  have : KanComplex (pullback (componentFibration D s).hom (SSet.const (X := Δ[0]) t')) :=
    kanComplex_fibre_of_leftFibration hP t'
  have : KanComplex (pullback (componentFibration D (s ≫ alongDiagramMap d f)).hom
      (SSet.const (X := Δ[0]) t')) :=
    kanComplex_fibre_of_leftFibration hP' t'
  have := kanComplex_fibre_of_leftFibration hX (d.app _ t')
  have := kanComplex_fibre_of_leftFibration hY (d.app _ t')
  let e := componentFibreIso d D s t'
  let e' := componentFibreIso d D (s ≫ alongDiagramMap d f) t'
  have := InfinityCat.kanComplex_fullSubcomplex
    (X := pullback X.hom (SSet.const (X := Δ[0]) (d.app _ t'))) (fibreComponents d D s t')
  have := InfinityCat.kanComplex_fullSubcomplex
    (X := pullback Y.hom (SSet.const (X := Δ[0]) (d.app _ t')))
    (fibreComponents d D (s ≫ alongDiagramMap d f) t')
  -- the loops at a chosen point, in the component points
  have tr : ∀ {z} (hz : z ∈ fibreComponents d D s t'),
      ∃ w, HigherCat.IsWeakEquivalence
          (pathsMap (overFibreMap f (d.app _ t')) (SSet.const z) (SSet.const z)) ↔
        HigherCat.IsWeakEquivalence (pathsMap (overFibreMap g t') w w) := fun {z} hz => by
    let a : Δ[0] ⟶ (InfinityCat.fullSubcomplex _ (fibreComponents d D s t') : SSet.{u}) :=
      SSet.const ⟨z, (vertex_mem_fullSubcomplex_iff _).2 hz⟩
    refine ⟨a ≫ e.inv, ?_⟩
    rw [HigherCat.isWeakEquivalence_pathsMap_iff_of_comm
        (HigherCat.isWeakEquivalence_of_isIso e.hom) (HigherCat.isWeakEquivalence_of_isIso e'.hom)
        (componentFibreIso_map hX hY f t').symm (a ≫ e.inv),
      show (a ≫ e.inv) ≫ e.hom = a by simp,
      HigherCat.isWeakEquivalence_pathsMap_restrictFull_iff]
    rfl
  obtain ⟨w, hw⟩ := tr hy
  obtain ⟨w', hw'⟩ := tr hy'
  exact hw'.2 (IsLocalAlong.isWeakEquivalence_pathsMap_apex
    (T' := Over.mk (𝟙 (nerve C))) hP hP' h₁ h₁' ht' g (hf _ (by simp)) (hf _ (by simp))
    (hf' _ (by simp)) (hf' _ (by simp)) (hw.1 h) w')

end SSet

end
