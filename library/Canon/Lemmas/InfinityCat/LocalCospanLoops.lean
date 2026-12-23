import Canon.Lemmas.DerivedGeometry.MappingPrestack.SieveTransport
import Canon.Lemmas.HigherCat.FullSubcomplexLoops
import Canon.Lemmas.InfinityCat.LocalCospanComponents

/-!
# Loops at the end of a cospan

Let `X` and `Y` be left fibrations over `B`, `Y` local along a cone over a cospan inside a diagram
`d` on the nerve of a thin category and `X` at the components of a section `σ` over `d`.  A map
`X ⟶ Y`
which is a weak equivalence on the points of the fibres that lead to the components of `σ` over
the feet and over the apex is one on the loops at `σ` over the end of the cospan.

## Main definitions and results

* `SSet.fibreComponents`: the points of a fibre that lead to the components of a section.
* `SSet.mem_fibreComponents_iff`, `SSet.mem_fibreComponents_of_edges`: what they are.
* `SSet.restricts_componentFibration_of_subset`: locality at the components.
* `SSet.componentFibreIso_map`: the fibres of the component points are natural in the map.
* `SSet.isWeakEquivalence_pathsMap_cospanEnd`: the loops at the end.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open InfinityCat InfinityCat.LeftLocalization
open HigherCat (restrictFull liftFull)

noncomputable section

namespace SSet

variable {B : SSet.{u}} {C : Type u} [SmallCategory C] {X Y : Over B}
  (d : nerve C ⟶ B) (σ : Over.mk d ⟶ X)

/-- The base change of a family along a diagram. -/
abbrev alongDiagram (X : Over B) : Over (nerve C) :=
  Over.mk (pullback.snd X.hom d)

/-- The base change of a map along a diagram. -/
abbrev alongDiagramMap (f : X ⟶ Y) : alongDiagram d X ⟶ alongDiagram d Y :=
  Over.homMk (pullbackFibreMap f.left (Over.w f) d) (pullbackFibreMap_snd _ _ _)

/-- A section over a diagram, as a section of the base change. -/
abbrev alongDiagramSection : Over.mk (𝟙 (nerve C)) ⟶ alongDiagram d X :=
  Over.homMk (pullback.lift σ.left (𝟙 _) ((Over.w σ).trans (Category.id_comp d).symm))
    (pullback.lift_snd _ _ _)

/-- A point of a fibre over the diagram, as a point of the base change. -/
abbrev fibreToAlong (X : Over B) (v : (nerve C) _⦋0⦌) :
    pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v)) ⟶ (alongDiagram d X).left :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ SSet.const v) (by
    rw [pullback.condition, Category.assoc, SSet.const_comp])

/-- The value of the section at a point of the diagram, in the fibre. -/
abbrev sectionPoint (v : (nerve C) _⦋0⦌) :
    Δ[0] ⟶ pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v)) :=
  pullback.lift (SSet.const v ≫ σ.left) (𝟙 _) (by
    rw [Category.assoc, Category.id_comp]
    exact (congrArg (SSet.const v ≫ ·) (Over.w σ)).trans (SSet.const_comp _ _))

/-- The value of the section is the point of the base change. -/
theorem sectionPoint_fibreToAlong (v : (nerve C) _⦋0⦌) :
    sectionPoint d σ v ≫ fibreToAlong d X v = SSet.const v ≫ (alongDiagramSection d σ).left := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp only [Category.assoc, Over.homMk_left, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.id_comp]
  rfl

/-- The image in the base of a point of a fibre. -/
theorem hom_app_fibreToAlong (v : (nerve C) _⦋0⦌)
    (x : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v))) _⦋0⦌) :
    (alongDiagram d X).hom.app _ ((fibreToAlong d X v).app _ x) = v := by
  change (fibreToAlong d X v ≫ pullback.snd X.hom d).app _ x = v
  rw [pullback.lift_snd, SSet.comp_const, HigherCat.const_app_vertex]

/-- Base change of maps and points of the fibres agree. -/
theorem fibreToAlong_map (f : X ⟶ Y) (v : (nerve C) _⦋0⦌) :
    fibreToAlong d X v ≫ (alongDiagramMap d f).left =
      overFibreMap f (d.app _ v) ≫ fibreToAlong d Y v := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp only [Category.assoc, Over.homMk_left, pullbackFibreMap, overFibreMap, pullback.map,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd,
      pullback.lift_snd_assoc, Category.comp_id]

/-- Base change of a composite section. -/
theorem alongDiagramSection_comp (f : X ⟶ Y) :
    alongDiagramSection d σ ≫ alongDiagramMap d f = alongDiagramSection d (σ ≫ f) := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ?_) <;>
    simp only [Category.assoc, Over.homMk_left, Over.comp_left, pullbackFibreMap, pullback.map,
      pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_snd]
  exact (congrArg (_ ≫ ·) (Category.comp_id _)).trans (pullback.lift_snd _ _ _)

variable [Quiver.IsThin C] {K : SSet.{u}} (i : K ⟶ nerve C)
  (s : Over.mk (𝟙 (nerve C)) ⟶ alongDiagram d X)

/-- The points of a fibre all whose edges to the image of `i` end in the component of the
section. -/
def fibreComponents (v : (nerve C) _⦋0⦌) :
    Set ((pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v))) _⦋0⦌) :=
  {x | (fibreToAlong d X v).app _ x ∈ componentPoints i s}

variable {d σ i s} (hX : leftFibrations X.hom) (hY : leftFibrations Y.hom)

omit [Quiver.IsThin C] in
/-- The base change of a left fibration. -/
theorem leftFibrations_alongDiagram {X : Over B} (hX : leftFibrations X.hom) :
    leftFibrations (alongDiagram d X).hom :=
  MorphismProperty.pullback_snd (P := leftHornInclusions.{u}.rlp) _ _ hX

include hX hY in
/-- A map takes the chosen points to the chosen points of the image section. -/
theorem fibreComponents_map (f : X ⟶ Y) (v : (nerve C) _⦋0⦌) :
    ∀ x ∈ fibreComponents d i s v,
      (overFibreMap f (d.app _ v)).app _ x ∈ fibreComponents d i (s ≫ alongDiagramMap d f) v :=
    fun x hx ↦ by
  have h := componentPoints_map (leftFibrations_alongDiagram hX) (leftFibrations_alongDiagram hY)
    (alongDiagramMap d f) hx
  change (fibreToAlong d Y v).app _ _ ∈ componentPoints _ _
  exact Set.mem_of_eq_of_mem
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreToAlong_map d f v) (op ⦋0⦌)) x).symm h

variable (d i s) in
/-- The fibre of the component points, in the fibre. -/
abbrev componentToFibre (v : (nerve C) _⦋0⦌) :
    pullback (componentFibration i s).hom (SSet.const (X := Δ[0]) v) ⟶
      pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v)) :=
  pullback.lift
    (pullback.fst _ _ ≫ (fullSubcomplex (alongDiagram d X).left
      (componentPoints i s)).ι ≫ pullback.fst X.hom d)
    (pullback.snd _ _) (by
      simp only [Category.assoc, pullback.condition]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (SSet.const_comp v d))
      rw [← pullback.condition_assoc]
      simp only [Over.mk_hom, Category.assoc])

variable (d i s) in
omit [Quiver.IsThin C] in
/-- In the base change it is the inclusion. -/
theorem componentToFibre_fibreToAlong (v : (nerve C) _⦋0⦌) :
    componentToFibre d i s v ≫ fibreToAlong d X v =
      pullback.fst _ _ ≫ (fullSubcomplex (alongDiagram d X).left
        (componentPoints i s)).ι := by
  refine pullback.hom_ext ?_ ?_
  · simp only [Category.assoc, pullback.lift_fst]
  · simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← pullback.condition]
    rfl

variable (d i s) in
/-- The fibre of the component points is that of the chosen points of the fibre. -/
def componentFibreIso (v : (nerve C) _⦋0⦌) :
    pullback (componentFibration i s).hom (SSet.const (X := Δ[0]) v) ≅
      (InfinityCat.fullSubcomplex _ (fibreComponents d i s v) : SSet.{u}) where
  hom := liftFull (componentToFibre d i s v) fun x ↦ by
    change (componentToFibre d i s v ≫ fibreToAlong d X v).app _ x ∈ componentPoints i s
    rw [componentToFibre_fibreToAlong]
    exact (vertex_mem_fullSubcomplex_iff (P := componentPoints i s) _).1
      ((pullback.fst (componentFibration i s).hom (SSet.const (X := Δ[0]) v)).app _ x).2
  inv := pullback.lift
    (Subcomplex.lift ((InfinityCat.fullSubcomplex _ _).ι ≫ fibreToAlong d X v)
      (range_le_fullSubcomplex (P := componentPoints i s)
        ((InfinityCat.fullSubcomplex _ (fibreComponents d i s v)).ι ≫ fibreToAlong d X v) fun x ↦
        (vertex_mem_fullSubcomplex_iff (P := fibreComponents d i s v) _).1 x.2))
    ((InfinityCat.fullSubcomplex _ (fibreComponents d i s v)).ι ≫ pullback.snd _ _) (by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd X.hom d)
      (Subcomplex.lift_ι _ _)).trans ?_)
    simp only [Category.assoc, pullback.lift_snd])
  hom_inv_id := by
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
    refine (cancel_mono (fullSubcomplex (alongDiagram d X).left
      (componentPoints i s)).ι).1 ?_
    refine Eq.trans ?_ (componentToFibre_fibreToAlong d i s v)
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    exact (Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ fibreToAlong d X v) (Subcomplex.lift_ι _ _))
  inv_hom_id := by
    refine (cancel_mono (InfinityCat.fullSubcomplex _ (fibreComponents d i s v)).ι).1 ?_
    rw [Category.assoc, Category.id_comp]
    refine (congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_
    refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst X.hom d)
      (Subcomplex.lift_ι _ _)).trans ?_)
    simp only [Category.assoc, pullback.lift_fst]

variable (d i s) in
omit [Quiver.IsThin C] in
/-- The identification lies in the fibre. -/
theorem componentFibreIso_hom_ι (v : (nerve C) _⦋0⦌) :
    (componentFibreIso d i s v).hom ≫
      (InfinityCat.fullSubcomplex _ (fibreComponents d i s v)).ι = componentToFibre d i s v :=
  rfl

include hX hY in
/-- The identifications are natural in the map. -/
theorem componentFibreIso_map (f : X ⟶ Y) (v : (nerve C) _⦋0⦌) :
    overFibreMap (componentMap i s (leftFibrations_alongDiagram hX)
        (leftFibrations_alongDiagram hY) (alongDiagramMap d f)) v ≫
        (componentFibreIso d i (s ≫ alongDiagramMap d f) v).hom =
      (componentFibreIso d i s v).hom ≫ restrictFull (overFibreMap f (d.app _ v))
        (fibreComponents_map (i := i) (s := s) hX hY f v) := by
  refine (cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 ?_
  rw [Category.assoc, Category.assoc, HigherCat.restrictFull_ι]
  rw [componentFibreIso_hom_ι, ← Category.assoc (componentFibreIso d i s v).hom,
    componentFibreIso_hom_ι]
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  simp only [Category.assoc, overFibreMap, pullback.map, pullback.lift_fst,
    pullback.lift_fst_assoc]
  have hc : (componentMap i s (leftFibrations_alongDiagram hX) (leftFibrations_alongDiagram hY)
      (alongDiagramMap d f)).left ≫ (fullSubcomplex (alongDiagram d Y).left
        (componentPoints i (s ≫ alongDiagramMap d f))).ι =
      (fullSubcomplex (alongDiagram d X).left (componentPoints i s)).ι ≫
        (alongDiagramMap d f).left := rfl
  rw [reassoc_of% hc]
  simp only [Over.homMk_left, pullbackFibreMap_fst]

include hX hY in
/-- On the fibres of the component points the base change is the restricted map. -/
theorem isWeakEquivalence_componentMap_iff (f : X ⟶ Y) (v : (nerve C) _⦋0⦌) :
    HigherCat.IsWeakEquivalence
        (overFibreMap (componentMap i s (leftFibrations_alongDiagram hX)
          (leftFibrations_alongDiagram hY) (alongDiagramMap d f)) v) ↔
      HigherCat.IsWeakEquivalence
        (restrictFull (overFibreMap f (d.app _ v))
          (fibreComponents_map (i := i) (s := s) hX hY f v)) := by
  let e := componentFibreIso d i s v
  let e' := componentFibreIso d i (s ≫ alongDiagramMap d f) v
  have h := componentFibreIso_map (i := i) (s := s) hX hY f v
  have he : HigherCat.IsWeakEquivalence e.hom := HigherCat.isWeakEquivalence_of_isIso _
  have he' : HigherCat.IsWeakEquivalence e'.hom := HigherCat.isWeakEquivalence_of_isIso _
  exact ⟨fun hh ↦ he.of_comp_left (h ▸ hh.comp he'),
    fun hh ↦ he'.of_comp_right (h.symm ▸ he.comp hh)⟩

include hX in
/-- The value of the section is one of the chosen points over the image of `i`. -/
theorem sectionPoint_mem_fibreComponents (k : K _⦋0⦌) :
    yonedaEquiv (sectionPoint d σ (i.app _ k)) ∈
      fibreComponents d i (alongDiagramSection d σ) (i.app _ k) := by
  change (fibreToAlong d X _).app _ (yonedaEquiv _) ∈ componentPoints i _
  rw [← yonedaEquiv_comp, sectionPoint_fibreToAlong, SSet.const_comp, yonedaEquiv_const]
  exact (mem_componentPoints_iff (leftFibrations_alongDiagram hX) (hom_app_section _)).2
    ⟨Edge.id _⟩

include hX in
/-- **Over the image of `i` the chosen points are the component of the section.** -/
theorem mem_fibreComponents_iff {k : K _⦋0⦌}
    {x : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ (i.app _ k)))) _⦋0⦌} :
    x ∈ fibreComponents d i (alongDiagramSection d σ) (i.app _ k) ↔
      π₀.mk x = π₀.mk (yonedaEquiv (sectionPoint d σ (i.app _ k))) := by
  have hW := leftFibrations_alongDiagram (d := d) hX
  constructor
  · intro hx
    have : Subsingleton (π₀ (pullback (componentFibration i (alongDiagramSection d σ)).hom
        (SSet.const (X := Δ[0]) (i.app _ k)))) := subsingleton_π₀_componentPoints hW k
    let e := componentFibreIso d i (alongDiagramSection d σ) (i.app _ k)
    let x' : (InfinityCat.fullSubcomplex _ (fibreComponents d i (alongDiagramSection d σ)
        (i.app _ k)) : SSet.{u}) _⦋0⦌ := ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hx⟩
    let s' : (InfinityCat.fullSubcomplex _ (fibreComponents d i (alongDiagramSection d σ)
        (i.app _ k)) : SSet.{u}) _⦋0⦌ :=
      ⟨_, (vertex_mem_fullSubcomplex_iff _).2 (sectionPoint_mem_fibreComponents hX k)⟩
    have h : π₀.mk x' = π₀.mk s' := by
      have := (HigherCat.isWeakEquivalence_of_isIso e.hom).bijective_mapπ₀.2.subsingleton
      exact Subsingleton.elim _ _
    exact congrArg (mapπ₀ (InfinityCat.fullSubcomplex _ _).ι) h
  · intro h
    have := InfinityCat.kanComplex_fibre_of_leftFibration hX (d.app _ (i.app _ k))
    obtain ⟨e⟩ := HigherCat.nonempty_edge_of_π₀_mk_eq _ h
    change (fibreToAlong d X _).app _ x ∈ componentPoints i _
    refine (mem_componentPoints_iff hW (k := k) (hom_app_fibreToAlong d _ x)).2
      ⟨Edge.ofEq (e.map (fibreToAlong d X _)) rfl ?_⟩
    rw [← yonedaEquiv_comp, sectionPoint_fibreToAlong, SSet.const_comp, yonedaEquiv_const]

include hX in
/-- A point is chosen as soon as it leads to the section over vertices that lead to all those of
the image of `i`. -/
theorem mem_fibreComponents_of_edges {v : (nerve C) _⦋0⦌}
    {x : (pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v))) _⦋0⦌}
    (h : ∀ k : K _⦋0⦌, ∃ k₀ : K _⦋0⦌, Nonempty (Edge (i.app _ k₀) (i.app _ k)) ∧
      ∃ (a : Edge v (i.app _ k₀)) (e : Edge ((pullback.fst _ _ : _ ⟶ X.left).app _ x)
        (σ.left.app _ (i.app _ k₀))), X.hom.app _ e.edge = d.app _ a.edge) :
    x ∈ fibreComponents d i (alongDiagramSection d σ) v := by
  refine mem_componentPoints_of_legs (leftFibrations_alongDiagram (d := d) hX) fun k ↦ ?_
  obtain ⟨k₀, hk, a, e, he⟩ := h k
  refine ⟨k₀, hk, ?_⟩
  let q : Δ[1] ⟶ pullback X.hom d := pullback.lift (yonedaEquiv.symm e.edge)
    (yonedaEquiv.symm a.edge) (by
      rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, he])
  have hq₁ : (pullback.fst X.hom d).app _ (yonedaEquiv q) = e.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hq₂ : (pullback.snd X.hom d).app _ (yonedaEquiv q) = a.edge := by
    rw [← yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have ext : ∀ {z z' : (pullback X.hom d) _⦋0⦌},
      (pullback.fst X.hom d).app _ z = (pullback.fst X.hom d).app _ z' →
      (pullback.snd X.hom d).app _ z = (pullback.snd X.hom d).app _ z' → z = z' := fun h₁ h₂ ↦
    yonedaEquiv.symm.injective (pullback.hom_ext
      ((yonedaEquiv_symm_comp _ _).trans ((congrArg _ h₁).trans (yonedaEquiv_symm_comp _ _).symm))
      ((yonedaEquiv_symm_comp _ _).trans ((congrArg _ h₂).trans (yonedaEquiv_symm_comp _ _).symm)))
  refine ⟨Edge.mk (yonedaEquiv q) (ext ?_ ?_) (ext ?_ ?_)⟩
  · refine (δ_naturality_apply _ _ _).trans ?_
    rw [hq₁, e.src_eq]
    change _ = (fibreToAlong d X v ≫ pullback.fst X.hom d).app _ x
    rw [pullback.lift_fst]
  · refine (δ_naturality_apply _ _ _).trans ?_
    rw [hq₂, a.src_eq]
    exact (hom_app_fibreToAlong d v x).symm
  · refine (δ_naturality_apply _ _ _).trans ?_
    rw [hq₁, e.tgt_eq]
    change _ = ((alongDiagramSection d σ).left ≫ pullback.fst X.hom d).app _ _
    rw [show (alongDiagramSection d σ).left ≫ pullback.fst X.hom d = σ.left from
      pullback.lift_fst _ _ _]
  · refine (δ_naturality_apply _ _ _).trans ?_
    rw [hq₂, a.tgt_eq]
    exact (hom_app_section (σ := alongDiagramSection d σ) _).symm

variable {D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ nerve C} [Mono D]

omit [Mono D] in
/-- The inclusion of the cospan, over the diagrams. -/
abbrev cospanToIndex (D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ nerve C) :
    Over.mk D ⟶ Over.mk (𝟙 (nerve C)) :=
  Over.homMk D (Category.comp_id _)

omit [Mono D] in
include hX in
/-- **The components are local when a set of points holding them is.** -/
theorem restricts_componentFibration_of_subset (S : Set (X.left _⦋0⦌))
    (hS : Restricts (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d)
      (Over.mk ((fullSubcomplex X.left S).ι ≫ X.hom)))
    (hsub : ∀ w ∈ componentPoints D (alongDiagramSection d σ),
      (pullback.fst X.hom d).app _ w ∈ S) :
    Restricts (cospanToIndex D) (componentFibration D (alongDiagramSection d σ)) := by
  let P := componentPoints D (alongDiagramSection d σ)
  let ι' : (fullSubcomplex (alongDiagram d X).left P : SSet.{u}) ⟶ (alongDiagram d X).left :=
    (fullSubcomplex (alongDiagram d X).left P).ι
  let q : (fullSubcomplex (alongDiagram d X).left P : SSet.{u}) ⟶
      (fullSubcomplex X.left S : SSet.{u}) :=
    Subcomplex.lift (ι' ≫ pullback.fst X.hom d) (range_le_fullSubcomplex _ fun a ↦
      hsub _ ((vertex_mem_fullSubcomplex_iff _).1 a.2))
  have hq : q ≫ (fullSubcomplex X.left S).ι = ι' ≫ pullback.fst X.hom d := Subcomplex.lift_ι _ _
  intro A B' a ha
  refine hasLiftingProperty_restr _ _ _ fun u v hu hv huv ↦ ?_
  change u ≫ ι' ≫ pullback.snd X.hom d = fst _ _ ≫ 𝟙 _ at hu
  change v ≫ ι' ≫ pullback.snd X.hom d = fst _ _ ≫ D at hv
  obtain ⟨w, hw, hwu, hwv⟩ := exists_extension (hS a ha) (u ≫ q) (v ≫ q)
    (show (u ≫ q) ≫ (fullSubcomplex X.left S).ι ≫ X.hom = fst _ _ ≫ d by
      rw [Category.assoc, reassoc_of% hq, pullback.condition, reassoc_of% hu]
      rfl)
    (show (v ≫ q) ≫ (fullSubcomplex X.left S).ι ≫ X.hom = fst _ _ ≫ D ≫ d by
      rw [Category.assoc, reassoc_of% hq, pullback.condition, reassoc_of% hv])
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ q) huv).trans (Category.assoc _ _ _)))
  change D ▷ B' ≫ w = v ≫ q at hwv
  change nerve C ◁ a ≫ w = u ≫ q at hwu
  let w' : (nerve C) ⊗ B' ⟶ (alongDiagram d X).left :=
    pullback.lift (w ≫ (fullSubcomplex X.left S).ι) (fst _ _) ((Category.assoc _ _ _).trans hw)
  have hw'v : D ▷ B' ≫ w' = v ≫ ι' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ← hq, reassoc_of% hwv]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hv]
      exact whiskerRight_fst _ _
  have hw'u : nerve C ◁ a ≫ w' = u ≫ ι' := by
    refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, Category.assoc, ← hq, reassoc_of% hwu]
    · rw [Category.assoc, pullback.lift_snd, Category.assoc, hu, Category.comp_id]
      exact whiskerLeft_fst _ _
  have hmem : ∀ x, w'.app _ x ∈ P := fun ⟨c, p⟩ ↦ by
    let b : Over.mk (𝟙 (nerve C)) ⟶ alongDiagram d X :=
      Over.homMk (lift (𝟙 _) (SSet.const p) ≫ w') ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (lift_fst _ _)))
    have hb : ∀ c : (nerve C) _⦋0⦌, b.left.app _ c = w'.app _ (c, p) := fun c ↦
      congrArg (fun z : B' _⦋0⦌ ↦ w'.app (op ⦋0⦌) (c, z)) (SSet.const_app_vertex p c)
    refine hb c ▸ componentPoints_of_section (leftFibrations_alongDiagram hX) b (fun l ↦ ?_) c
    rw [hb]
    exact Set.mem_of_eq_of_mem
      (congrArg (fun f ↦ f.app (op ⦋0⦌) (l, p)) hw'v)
      ((vertex_mem_fullSubcomplex_iff _).1 (v.app (op ⦋0⦌) (l, p)).2)
  exact ⟨Subcomplex.lift w' (range_le_fullSubcomplex _ hmem),
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd X.hom d)
      (Subcomplex.lift_ι _ _)).trans ((pullback.lift_snd _ _ _).trans (Category.comp_id _).symm))),
    (cancel_mono ι').1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans hw'u)),
    (cancel_mono ι').1 ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans hw'v))⟩

include hX in
/-- The components are local when the left fibration is. -/
theorem restricts_componentFibration_of_isLocalAlong
    (hj : IsLocalAlong (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d) X) :
    Restricts (cospanToIndex D) (componentFibration D (alongDiagramSection d σ)) :=
  restricts_componentFibration_of_subset hX Set.univ
    (restricts_fullSubcomplex _ _ ((restricts_iff_isLocalAlong hX _).2 hj)
      fun _ _ _ ↦ Set.mem_univ _) fun _ _ ↦ Set.mem_univ _

include hX hY in
/-- **Loops at the end of a cospan.** -/
theorem isWeakEquivalence_pathsMap_cospanEnd (f : X ⟶ Y)
    (hj : Restricts (cospanToIndex D) (componentFibration D (alongDiagramSection d σ)))
    (hj' : IsLocalAlong (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d) Y) {t' : (nerve C) _⦋0⦌}
    (ht' : leftAnodyne (SSet.const t' : (Δ[0] : SSet.{u}) ⟶ nerve C))
    (h : ∀ v ∈ ({D.app _ (cospanVertex WalkingCospan.left),
        D.app _ (cospanVertex WalkingCospan.right), t'} : Set _),
      HigherCat.IsWeakEquivalence (restrictFull (overFibreMap f (d.app _ v))
        (fibreComponents_map (i := D) (s := alongDiagramSection d σ) hX hY f v))) :
    HigherCat.IsWeakEquivalence (HigherCat.pathsMap
      (overFibreMap f (d.app _ (D.app _ (cospanVertex WalkingCospan.one))))
      (sectionPoint d σ _) (sectionPoint d σ _)) := by
  let j : Over.mk D ⟶ Over.mk (𝟙 (nerve C)) := cospanToIndex D
  have hres : ∀ {Z : Over B}, leftFibrations Z.hom →
      IsLocalAlong (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d) Z →
      Restricts j (alongDiagram d Z) := fun {Z} hZ hl ↦ by
    have := (restricts_iff_isLocalAlong hZ (Over.homMk D : Over.mk (D ≫ d) ⟶ Over.mk d)).2 hl
    rw [restricts_over_pullback_iff]
    exact Restricts.of_arrowIso (Arrow.isoMk (Over.isoMk (Iso.refl _)) (Over.isoMk (Iso.refl _)
      (by simp)) (Over.OverMorphism.ext (by simp [j]))) this
  let v := D.app _ (cospanVertex WalkingCospan.one)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hX (d.app _ v)
  have := InfinityCat.kanComplex_fibre_of_leftFibration hY (d.app _ v)
  have hW := leftFibrations_alongDiagram (d := d) hX
  have hW' := leftFibrations_alongDiagram (d := d) hY
  have key := (isWeakEquivalence_componentMap_iff (i := D) (s := alongDiagramSection d σ) hX hY f
    (D.app _ (cospanVertex WalkingCospan.one))).1
      (isWeakEquivalence_componentMap_foot hW hW' (alongDiagramMap d f)
        (alongDiagramSection d σ) j hj (hres hY hj') ht'
        ((isWeakEquivalence_componentMap_iff hX hY f _).2 (h _ (by simp)))
        ((isWeakEquivalence_componentMap_iff hX hY f _).2 (h _ (by simp)))
        ((isWeakEquivalence_componentMap_iff hX hY f _).2 (h _ (by simp))))
  have := kanComplex_fullSubcomplex (X := pullback X.hom (SSet.const (X := Δ[0]) (d.app _ v)))
    (fibreComponents d D (alongDiagramSection d σ) v)
  have := kanComplex_fullSubcomplex (X := pullback Y.hom (SSet.const (X := Δ[0]) (d.app _ v)))
    (fibreComponents d D (alongDiagramSection d σ ≫ alongDiagramMap d f) v)
  have := HigherCat.kanComplex_stdSimplex_zero.{u}
  let a : Δ[0] ⟶ (InfinityCat.fullSubcomplex _ (fibreComponents d D (alongDiagramSection d σ) v) :
      SSet.{u}) := liftFull (sectionPoint d σ v) fun x ↦ by
    change (sectionPoint d σ v ≫ fibreToAlong d X v).app _ x ∈ componentPoints D _
    rw [sectionPoint_fibreToAlong, SSet.const_comp, HigherCat.const_app_vertex]
    exact (mem_componentPoints_iff hW (hom_app_section _)).2 ⟨Edge.id _⟩
  have ha := (HigherCat.isWeakEquivalence_pathsMap_restrictFull_iff _
    (fibreComponents_map (i := D) (s := alongDiagramSection d σ) hX hY f v) a a).1
      (HigherCat.isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
        (HigherCat.isWeakEquivalence_id _) (HigherCat.isWeakEquivalence_id _) key
        (Category.id_comp _).symm (Category.id_comp _).symm)
  exact ha

end SSet

end
