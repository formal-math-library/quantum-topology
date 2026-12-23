import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.Operators.Evaluation
import Canon.Lemmas.InfinityCat.Operators.OperatorMapComp
import Canon.Lemmas.InfinityCat.Operators.PointwiseFunctors
import Canon.Lemmas.InfinityCat.Operators.Retract
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Functors as objects of the pointwise structure

A map from a simplicial set `K` to the underlying infinity-category of a symmetric monoidal
infinity-category `C` is an object over `{*, 1}` of the pointwise structure on functors out of
`K`, and homotopies of maps give all morphisms of these objects.  Restriction and constants act in
the evident way, and a morphism is invertible exactly when its values at the vertices are.

## Main definitions and results

* `InfinityCat.Operators.diagramColour`, `InfinityCat.Operators.diagramHom`: objects, morphisms.
* `InfinityCat.Operators.exists_diagramHom`: every morphism is given by a homotopy.
* `InfinityCat.Operators.nonempty_diagramColour_iso_iff`: isomorphisms are natural equivalences.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open MonoidalClosed (curry uncurry)

namespace Operators

variable {C : SymmetricMonoidalInfinityCategory.{u}} {K L Y : SSet.{u}} {n : ℕ}


/-- A family of diagrams in a fibre as a map to the pointwise structure. -/
noncomputable def diagramMap (g : K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) : Y ⟶
    (pointwise C K).total :=
  pullback.lift (curry (g ≫ (fibre C.proj (NFin.pt n)).ι)) (SSet.const (NFin.pt n)) (by
    rw [← MonoidalClosed.curry_natural_right, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd, comp_const, Category.assoc, fibre_ι_comp, comp_const])

theorem diagramMap_fst (g : K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) :
    diagramMap g ≫ pointwiseFun C K = curry (g ≫ (fibre C.proj (NFin.pt n)).ι) :=
  pullback.lift_fst _ _ _

theorem diagramMap_proj (g : K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) :
    diagramMap g ≫ (pointwise C K).proj = SSet.const (NFin.pt n) :=
  pullback.lift_snd _ _ _

theorem comp_diagramMap {Z : SSet.{u}} (f : Z ⟶ Y)
    (g : K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) :
    f ≫ diagramMap g = diagramMap ((K ◁ f) ≫ g) := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (diagramMap_fst g)).trans ?_)
    refine ((MonoidalClosed.curry_natural_left _ _).symm.trans ?_).trans (diagramMap_fst _).symm
    rw [Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (diagramMap_proj g)).trans ?_)
    exact (comp_const _ _).trans (diagramMap_proj _).symm

/-- Families of diagrams are determined by their maps. -/
theorem diagramMap_injective : Function.Injective
    (diagramMap : (K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) → _) := fun g g' h => by
  have h' : curry (g ≫ (fibre C.proj (NFin.pt n)).ι) =
      curry (g' ≫ (fibre C.proj (NFin.pt n)).ι) :=
    (diagramMap_fst g).symm.trans ((congrArg (· ≫ pointwiseFun C K) h).trans (diagramMap_fst g'))
  exact (cancel_mono (fibre C.proj (NFin.pt n)).ι).1 (MonoidalClosed.curry_injective h')

/-- Every map over `{*, 1}` is a family of diagrams. -/
theorem exists_diagramMap (f : Y ⟶ (pointwise C K).total)
    (hf : f ≫ (pointwise C K).proj = SSet.const (NFin.pt n)) :
    ∃ g : K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u}), diagramMap g = f := by
  have h : uncurry (f ≫ pointwiseFun C K) ≫ C.proj = SSet.const (NFin.pt n) := by
    rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pointwiseFun_comp,
      ← Category.assoc, hf, const_comp]
    rw [const_constVertex, MonoidalClosed.uncurry_curry]
  refine ⟨Subcomplex.lift _ (range_le_fibre C.proj _ _ h), ?_⟩
  apply pullback.hom_ext
  · refine (diagramMap_fst _).trans ?_
    rw [Subcomplex.lift_ι, MonoidalClosed.curry_uncurry]
    rfl
  · exact (diagramMap_proj _).trans hf.symm

/-- Restriction of a family of diagrams. -/
theorem diagramMap_pre (a : L ⟶ K) (g : K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) :
    diagramMap g ≫ pointwisePreMap C a = diagramMap ((a ▷ Y) ≫ g) := by
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePreMap_fst C a)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (diagramMap_fst g)).trans ?_)
    refine (Eq.trans ?_ (diagramMap_fst _).symm)
    rw [MonoidalClosed.curry_pre_app, Category.assoc]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pointwisePreMap_proj C a)).trans ?_)
    exact (diagramMap_proj g).trans (diagramMap_proj _).symm

/-- The value of a family of diagrams at a vertex. -/
theorem diagramMap_evalMap (g : K ⊗ Y ⟶ (fibre C.proj (NFin.pt n) : SSet.{u}))
    (z : K _⦋0⦌) :
    diagramMap g ≫ pointwiseEvalMap C K z =
      lift (SSet.const z) (𝟙 Y) ≫ g ≫ (fibre C.proj (NFin.pt n)).ι := by
  have e : diagramMap g ≫ lift (SSet.const z) (pointwiseFun C K) =
      lift (SSet.const z) (𝟙 Y) ≫ K ◁ curry (g ≫ (fibre C.proj (NFin.pt n)).ι) := by
    rw [lift_whiskerLeft, comp_lift, comp_const, Category.id_comp]
    exact congrArg (lift (SSet.const z)) (diagramMap_fst g)
  rw [pointwiseEvalMap, ← Category.assoc, e, Category.assoc,
    MonoidalClosed.whiskerLeft_curry_ihom_ev_app]

/-- The vertex of a map. -/
noncomputable def diagram (p : K ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) :
    (pointwise C K).total _⦋0⦌ :=
  SSet.yonedaEquiv (diagramMap (fst K Δ[0] ≫ p))

theorem proj_diagram (p : K ⟶ (fibre C.proj (NFin.pt n) : SSet.{u})) :
    (pointwise C K).proj.app _ (diagram p) = NFin.pt n :=
  (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv (diagramMap_proj _)).trans
      (const_app_vertex (X := Δ[0]) (NFin.pt n) (stdSimplex.objEquiv.symm (𝟙 _))))

/-- The object over `{*, 1}` of a map. -/
noncomputable def diagramColour (p : K ⟶ (underlying C.proj : SSet.{u})) :
    Colours (isOperatorCategory_homotopyIndex (pointwise C K)) :=
  ⟨Truncated.HomotopyCategory.mk (diagram p),
    (congrArg nerveEquiv (proj_diagram p)).trans rfl⟩

/-- The vertex of a restricted map. -/
theorem diagram_pre (a : L ⟶ K) (p : K ⟶ (underlying C.proj : SSet.{u})) :
    (pointwisePreMap C a).app _ (diagram p) = diagram (a ≫ p) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  rw [diagramMap_pre, whiskerRight_fst_assoc]

/-- Restriction carries the object of a map to that of the composite. -/
theorem colour_pre (a : L ⟶ K) (p : K ⟶ (underlying C.proj : SSet.{u})) :
    (pointwisePre C a).colour (diagramColour p) = diagramColour (a ≫ p) :=
  Subtype.ext (congrArg Truncated.HomotopyCategory.mk (diagram_pre a p))

/-- Constant diagrams are the objects of constant maps. -/
theorem diagram_const (x : (underlying C.proj : SSet.{u}) _⦋0⦌) :
    (pointwiseConstMap C K).app _ x.1 = diagram (K := K) (SSet.const x) := by
  have e : x.1 = SSet.yonedaEquiv (SSet.const x.1 : Δ[0] ⟶ C.total) :=
    (const_app_vertex (X := Δ[0]) x.1 (stdSimplex.objEquiv.symm (𝟙 _))).symm
  rw [e]
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pointwiseConstMap_fst C K)).trans ?_)
    refine Eq.trans ?_ (diagramMap_fst _).symm
    rw [← MonoidalClosed.curry_natural_left, whiskerLeft_snd, comp_const, comp_const, const_comp]
    rfl
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (pointwiseConstMap_proj C K)).trans ?_)
    refine Eq.trans ?_ (diagramMap_proj _).symm
    rw [const_comp, (vertex_mem_fibre_iff C.proj _ _).1 x.2]

/-- The edge of a homotopy. -/
noncomputable def diagramEdge {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = q) : Edge (diagram p) (diagram q) :=
  Edge.mk (SSet.yonedaEquiv (diagramMap h))
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (by
        rw [comp_diagramMap, SSet.KanHomotopy.whiskerLeft_δ_one, Category.assoc, h₀])))
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
      (by
        rw [comp_diagramMap, SSet.KanHomotopy.whiskerLeft_δ_zero, Category.assoc, h₁])))

/-- The edge of a homotopy is vertical. -/
theorem map_diagramEdge {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = q) :
    (homotopyIndex (pointwise C K).proj).map (edgeClass _ (diagramEdge h h₀ h₁)) =
      eqToHom ((diagramColour p).2.trans (diagramColour q).2.symm) := by
  refine (homotopyIndex_map_edgeClass _ _).trans ?_
  refine (homEquiv_eq_of_edge _ (Edge.id (X := nerve FinPtd.{u}) (NFin.pt 1)) ?_).trans ?_
  · refine (SSet.yonedaEquiv_comp _ _).symm.trans
      ((congrArg SSet.yonedaEquiv (diagramMap_proj _)).trans ?_)
    exact congrArg
      (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => NFin.{u}.map φ.op (NFin.pt 1))
      (Subsingleton.elim _ _)
  · exact ((congrArg (eqToHom _ ≫ ·) ((congrArg (· ≫ eqToHom _) (nerve.homEquiv_id _)).trans
      (Category.id_comp _))).trans (eqToHom_trans _ _))

/-- The morphism of a homotopy. -/
noncomputable def diagramHom {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = q) : diagramColour p ⟶ diagramColour q :=
  ⟨edgeClass _ (diagramEdge h h₀ h₁), IsHomLift.of_fac' _ _ _ (diagramColour p).2
    (diagramColour q).2 ((map_diagramEdge h h₀ h₁).trans
    (((congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)).symm))⟩

/-- Every morphism of maps is given by a homotopy. -/
theorem exists_diagramHom {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (m : diagramColour p ⟶ diagramColour q) :
    ∃ (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = q),
      diagramHom h h₀ h₁ = m := by
  let x : (fibre (pointwise C K).proj (NFin.pt 1) : SSet.{u}) _⦋0⦌ :=
    ⟨diagram p, (vertex_mem_fibre_iff _ _ _).2 (proj_diagram p)⟩
  let y : (fibre (pointwise C K).proj (NFin.pt 1) : SSet.{u}) _⦋0⦌ :=
    ⟨diagram q, (vertex_mem_fibre_iff _ _ _).2 (proj_diagram q)⟩
  obtain ⟨e, he⟩ := exists_fibre_edge (C := pointwise C K) (x := x) (y := y) m.1
    (map_colourHom m)
  obtain ⟨g, hg⟩ := exists_diagramMap (C := C) (K := K)
    (SSet.yonedaEquiv.symm e.edge ≫ (fibre (pointwise C K).proj (NFin.pt 1)).ι)
    (by rw [Category.assoc, fibre_ι_comp, comp_const])
  have hge : SSet.yonedaEquiv (diagramMap g) = e.edge.1 := by
    rw [hg, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  have h₀ : ι₀ ≫ g = p := by
    have h : (fst K Δ[0] ≫ ι₀) ≫ g = fst K Δ[0] ≫ p := by
      rw [← SSet.KanHomotopy.whiskerLeft_δ_one]
      exact diagramMap_injective ((comp_diagramMap _ _).symm.trans (SSet.yonedaEquiv.injective
        ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
          ((congrArg _ hge).trans (congrArg Subtype.val e.src_eq)))))
    simpa using congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  have h₁ : ι₁ ≫ g = q := by
    have h : (fst K Δ[0] ≫ ι₁) ≫ g = fst K Δ[0] ≫ q := by
      rw [← SSet.KanHomotopy.whiskerLeft_δ_zero]
      exact diagramMap_injective ((comp_diagramMap _ _).symm.trans (SSet.yonedaEquiv.injective
        ((stdSimplex.yonedaEquiv_δ_comp _ _).trans
          ((congrArg _ hge).trans (congrArg Subtype.val e.tgt_eq)))))
    simpa using congrArg (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ ·) h
  refine ⟨g, h₀, h₁, Subtype.ext ?_⟩
  exact (congrArg (edgeClass (pointwise C K)) (Edge.ext hge :
    diagramEdge g h₀ h₁ = e.map (fibre (pointwise C K).proj (NFin.pt 1)).ι)).trans he

/-- A morphism of objects over `{*, 1}` with invertible value is invertible. -/
theorem isIso_colourHom {E : Type*} [Category E] {P : E ⥤ FinPtd.{u}} {x y : Colour P}
    (m : x ⟶ y) [IsIso m.1] : IsIso m :=
  ⟨⟨inv m.1, IsHomLift.of_fac' P _ _ y.2 x.2 (by simp [map_colourHom])⟩,
    Subtype.ext (IsIso.hom_inv_id m.1), Subtype.ext (IsIso.inv_hom_id m.1)⟩

/-- An edge of the underlying infinity-category with invertible class in the total space is
invertible. -/
theorem isIso_homMk_of_fibreClass {x y : (underlying C.proj : SSet.{u}) _⦋0⦌} (e : Edge x y)
    (h : IsIso (fibreClass C e)) : IsIso (Truncated.HomotopyCategory.homMk e.toTruncated) := by
  have : IsIso (((underlyingToColours C).map
      (Truncated.HomotopyCategory.homMk e.toTruncated)).1) := h
  have : IsIso ((underlyingToColours C).map
      (Truncated.HomotopyCategory.homMk e.toTruncated)) := @isIso_colourHom _ _ _ _ _ _ this
  exact isIso_of_reflects_iso _ (underlyingToColours C)

/-- The value of the edge of a homotopy at a vertex is the component of the homotopy. -/
theorem evalMap_diagramEdge {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = q)
    (z : K _⦋0⦌) :
    ((diagramEdge h h₀ h₁).map (pointwiseEvalMap C K z)).edge =
      ((MapEdge.component h h₀ h₁ z).map (underlying C.proj).ι).edge :=
  (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (diagramMap_evalMap h z)).trans (SSet.yonedaEquiv_comp _ _))

/-- The class of an edge is invertible with that of an edge with the same simplex. -/
theorem isIso_edgeClass_congr (D : SymmetricMonoidalInfinityCategory.{u})
    {a b a' b' : D.total _⦋0⦌}
    {e : Edge a b} {e' : Edge a' b'} (h : e.edge = e'.edge) (he : IsIso (edgeClass D e)) :
    IsIso (edgeClass D e') := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl := SSet.Edge.ext h
  exact he

/-- A morphism of maps is invertible exactly when the components of its homotopy are. -/
theorem isIso_diagramHom_iff {p q : K ⟶ (underlying C.proj : SSet.{u})}
    (h : K ⊗ Δ[1] ⟶ (underlying C.proj : SSet.{u})) (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = q) :
    IsIso (diagramHom h h₀ h₁) ↔ IsInvertibleTransformation h := by
  rw [MapEdge.isInvertibleTransformation_iff h h₀ h₁]
  refine ⟨fun hi z => ?_, fun hi => ?_⟩
  · have h₂ : IsIso (edgeClass C ((diagramEdge h h₀ h₁).map (pointwiseEvalMap C K z))) :=
      ((Functor.Fiber.fiberInclusion (p := homotopyIndex (pointwise C K).proj) ⋙
        Truncated.mapHomotopyCategory ((truncation 2).map (pointwiseEvalMap C K z))).mapIso
          (@asIso _ _ _ _ (diagramHom h h₀ h₁) hi)).isIso_hom
    exact isIso_homMk_of_fibreClass _
      (isIso_edgeClass_congr C (evalMap_diagramEdge h h₀ h₁ z) h₂)
  · have := C.isSymmetricMonoidal.isCoCartesianFibration.1
    have hco : IsCoCartesianEdge (pointwise C K).proj (diagramEdge h h₀ h₁).edge := by
      refine isCoCartesianEdge_pointwise C K _ fun z => ?_
      let e := (MapEdge.component h h₀ h₁ z).map (underlying C.proj).ι
      have he : IsIso (edgeClass C e) := isIso_edgeClass_fibre _ _ (hi z)
      obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk e he
      refine cast (congrArg (IsCoCartesianEdge C.proj) ?_)
        (isCoCartesianEdge_of_isInvertibleEdge inferInstance e ⟨I.ofEq rfl⟩)
      refine (evalMap_diagramEdge h h₀ h₁ z).symm.trans ?_
      exact congrArg (fun s => ((ihom.ev K).app C.total).app _ (s,
        (pointwiseFun C K).app _ (diagramEdge h h₀ h₁).edge))
        (congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map φ.op z)
          (Subsingleton.elim _ _))
    have : IsIso ((homotopyIndex (pointwise C K).proj).map
        (edgeClass _ (diagramEdge h h₀ h₁))) := by
      exact (congrArg IsIso (map_diagramEdge h h₀ h₁)).mpr
        (eqToIso ((diagramColour p).2.trans (diagramColour q).2.symm)).isIso_hom
    have : IsIso (diagramHom h h₀ h₁).1 :=
      (isUniversalArrow_edgeClass (pointwise C K) hco).isIso
    exact isIso_colourHom _

/-- Maps are naturally equivalent exactly when their objects are isomorphic. -/
theorem nonempty_diagramColour_iso_iff {p q : K ⟶ (underlying C.proj : SSet.{u})} :
    Nonempty (diagramColour p ≅ diagramColour q) ↔ AreNaturallyEquivalent p q := by
  refine ⟨fun ⟨m⟩ => ?_, fun ⟨h, h₀, h₁, hh⟩ => ?_⟩
  · obtain ⟨h, h₀, h₁, e⟩ := exists_diagramHom m.hom
    refine ⟨h, h₀, h₁, (isIso_diagramHom_iff h h₀ h₁).1 ?_⟩
    rw [e]; infer_instance
  · have := (isIso_diagramHom_iff h h₀ h₁).2 hh
    exact ⟨asIso (diagramHom h h₀ h₁)⟩

end Operators

end InfinityCat
