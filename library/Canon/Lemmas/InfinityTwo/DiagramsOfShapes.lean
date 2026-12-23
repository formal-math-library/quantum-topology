import Canon.Lemmas.InfinityTwo.DiagramRestriction
import Canon.Lemmas.InfinityTwo.HomValue
import Canon.Lemmas.InfinityTwo.ShapesOfValues
import Canon.Lemmas.InfinityTwo.SimplexChains

/-!
# Diagrams and maps to the replacement

A diagram of shape `K` in a simplicial object `T` of quasicategories restricts to diagrams at the
simplices of `K`. So it gives a map from `K` to the replacement of `T`, and each such map comes from
exactly one diagram. It follows that the replacement is Reedy fibrant.

## Main results

* `AdditionalLemmas.InfinityTwo.isIso_toShapeSpace`: the maps to the replacement are the diagrams.
* `AdditionalLemmas.InfinityTwo.isReedyFibrant_replacement`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherFusion

namespace AdditionalLemmas.InfinityTwo

variable {T : SimplicialObject SSet.{u}} {K L : SSet.{u}} {q d : SimplexCategoryᵒᵖ}

/-- The value of a diagram at a chain of simplices. -/
noncomputable def diagramValue (s : ((diagrams T).obj (op K)).obj q) (f : q ⟶ d)
    (c : ComposableArrows K.Elements d.unop.len) : (totalSpace T).obj d :=
  homValue s.1.1 f c

/-- The values of a restricted diagram. -/
theorem diagramValue_map (g : K ⟶ L) (s : ((diagrams T).obj (op L)).obj q) (f : q ⟶ d)
    (c : ComposableArrows K.Elements d.unop.len) :
    diagramValue (((diagrams T).map g.op).app q s) f c =
      diagramValue s f (c ⋙ CategoryOfElements.map g) :=
  homValue_pre (simplicesMap g) s.1.1 f c

/-- Diagrams with the same values are equal. -/
theorem diagramValue_ext {s t : ((diagrams T).obj (op K)).obj q}
    (h : ∀ (d : SimplexCategoryᵒᵖ) (f : q ⟶ d) (c : ComposableArrows K.Elements d.unop.len),
      diagramValue s f c = diagramValue t f c) : s = t :=
  Subtype.ext (Prod.ext (homValue_ext h) (InfinityCat.point_obj_eq _ _))

/-- The family of maps that belongs to a diagram. -/
noncomputable def diagramFamily (s : ((diagrams T).obj (op K)).obj q) :
    nerve K.Elements ⊗ (stdSimplex.obj q.unop : SSet.{u}) ⟶ totalSpace T :=
  MonoidalClosed.uncurry
    (SSet.yonedaEquiv.symm s ≫ (InfinityCat.coCartesianSections _ _).ι ≫ fst _ _)

/-- The family consists of the values of the diagram. -/
theorem diagramFamily_app (s : ((diagrams T).obj (op K)).obj q)
    (c : ComposableArrows K.Elements d.unop.len) (z : (stdSimplex.obj q.unop : SSet.{u}).obj d) :
    (diagramFamily s).app d (c, z) = diagramValue s (stdSimplex.objEquiv z).op c :=
  (uncurry_app _ _ _).trans (homValue_map_id s.1.1 (stdSimplex.objEquiv z).op c)

/-- The family lies over the operators of the simplices. -/
theorem diagramFamily_proj (s : ((diagrams T).obj (op K)).obj q) :
    diagramFamily s ≫ totalSpace.proj T = fst _ _ ≫ simplicesProj K :=
  (InfinityCat.uncurry_coCartesianSections_comp (SSet.yonedaEquiv.symm s)).trans
    (whiskerLeft_fst_assoc _ _ _)

/-- The chain of simplices of a standard simplex that starts at the identity and lies over a chain
of simplices. -/
def initialChain {n : ℕ} (c : ComposableArrows K.Elements n) :
    ComposableArrows (Δ[(c.obj 0).1.unop.len] : SSet.{u}).Elements n :=
  chainFrom _ (c ⋙ CategoryOfElements.π K) (stdSimplex.objEquiv.symm (𝟙 _))

/-- The value glued from the diagrams at the simplices. -/
noncomputable def gluedValue (s : (shapeSpace K (replacement T)).obj q) (f : q ⟶ d)
    (c : ComposableArrows K.Elements d.unop.len) : (totalSpace T).obj d :=
  diagramValue (K := Δ[(c.obj 0).1.unop.len]) (shapeSpace.value s (c.obj 0).2) f (initialChain c)

/-- The glued values at the simplices of a simplex `y` are those of the diagram at `y`. -/
theorem gluedValue_map (s : (shapeSpace K (replacement T)).obj q) (f : q ⟶ d)
    {b : SimplexCategoryᵒᵖ} (y : K.obj b)
    (e : ComposableArrows (stdSimplex.obj b.unop : SSet.{u}).Elements d.unop.len) :
    gluedValue s f (e ⋙ CategoryOfElements.map (SSet.yonedaEquiv.symm y)) =
      diagramValue (K := stdSimplex.obj b.unop) (shapeSpace.value s y) f e := by
  let ρ : (e.obj 0).1.unop ⟶ b.unop := stdSimplex.objEquiv (e.obj 0).2
  let c := e ⋙ CategoryOfElements.map (SSet.yonedaEquiv.symm y)
  have nat : shapeSpace.value s (K.map ρ.op y) =
      ((diagrams T).map (SSet.stdSimplex.map ρ).op).app q (shapeSpace.value s y) :=
    NatTrans.naturality_apply (s : K ⟶ (replacement T).flip.obj q) ρ.op y
  have h : gluedValue s f c = diagramValue (K := stdSimplex.obj (e.obj 0).1.unop)
      (shapeSpace.value s (K.map ρ.op y)) f (initialChain c) := rfl
  refine h.trans ?_
  rw [nat]
  refine (diagramValue_map _ _ _ _).trans ?_
  refine congrArg (diagramValue (K := stdSimplex.obj b.unop) (shapeSpace.value s y) f) ?_
  refine simplexChain_ext rfl ((congrArg (CategoryOfElements.map (SSet.stdSimplex.map ρ)).obj
    (chainFrom_obj_zero _ _)).trans ?_)
  exact congrArg (Sigma.mk (e.obj 0).1) (stdSimplex.objEquiv.injective (Category.id_comp ρ))

/-- A chain of simplices is the image of the chain that starts at the identity. -/
theorem initialChain_map {n : ℕ} (c : ComposableArrows K.Elements n) :
    initialChain c ⋙ CategoryOfElements.map (SSet.yonedaEquiv.symm (c.obj 0).2) = c := by
  refine simplexChain_ext rfl ((congrArg
    (CategoryOfElements.map (SSet.yonedaEquiv.symm (c.obj 0).2)).obj
      (chainFrom_obj_zero _ _)).trans ?_)
  exact congrArg (Sigma.mk (c.obj 0).1) (SSet.yonedaEquiv.apply_symm_apply (c.obj 0).2)

/-- The glued values are those of the family at the first simplex. -/
theorem gluedValue_eq (s : (shapeSpace K (replacement T)).obj q)
    (c : ComposableArrows K.Elements d.unop.len) (z : (stdSimplex.obj q.unop : SSet.{u}).obj d) :
    gluedValue s (stdSimplex.objEquiv z).op c =
      (diagramFamily (K := Δ[(c.obj 0).1.unop.len]) (shapeSpace.value s (c.obj 0).2)).app d
        (initialChain c, z) :=
  (diagramFamily_app _ _ _).symm

/-- An operator on the chains of simplices. -/
abbrev chainMap {d' : SimplexCategoryᵒᵖ} (ψ : d ⟶ d') (c : ComposableArrows K.Elements d.unop.len) :
    ComposableArrows K.Elements d'.unop.len :=
  (nerve K.Elements).map ψ c

/-- The values of a diagram are compatible with the operators. -/
theorem diagramValue_naturality (s : ((diagrams T).obj (op K)).obj q) {d' : SimplexCategoryᵒᵖ}
    (ψ : d ⟶ d') (f : q ⟶ d) (c : ComposableArrows K.Elements d.unop.len) :
    diagramValue s (f ≫ ψ) (chainMap ψ c) = (totalSpace T).map ψ (diagramValue s f c) :=
  homValue_naturality s.1.1 ψ f c

/-- The glued values are compatible with the operators. -/
theorem gluedValue_naturality (s : (shapeSpace K (replacement T)).obj q) {d' : SimplexCategoryᵒᵖ}
    (ψ : d ⟶ d') (f : q ⟶ d) (c : ComposableArrows K.Elements d.unop.len) :
    gluedValue s (f ≫ ψ) (chainMap ψ c) = (totalSpace T).map ψ (gluedValue s f c) := by
  have h := congrArg (chainMap ψ) (initialChain_map c)
  refine (congrArg (gluedValue s (f ≫ ψ)) h.symm).trans ?_
  refine (gluedValue_map s (f ≫ ψ) (c.obj 0).2 (chainMap ψ (initialChain c))).trans ?_
  exact diagramValue_naturality _ ψ f (initialChain c)

/-- The family glued from the diagrams at the simplices. -/
noncomputable def gluedFamily (s : (shapeSpace K (replacement T)).obj q) :
    nerve K.Elements ⊗ (stdSimplex.obj q.unop : SSet.{u}) ⟶ totalSpace T where
  app _ := ↾fun p => gluedValue s (stdSimplex.objEquiv p.2).op p.1
  naturality _ _ ψ := ConcreteCategory.hom_ext _ _ fun p =>
    gluedValue_naturality s ψ (stdSimplex.objEquiv p.2).op p.1

/-- **Gluing of diagrams.** Compatible diagrams at the simplices of `K` come from a diagram of shape
`K`. -/
theorem exists_diagramValue_eq (s : (shapeSpace K (replacement T)).obj q) :
    ∃ t : ((diagrams T).obj (op K)).obj q, ∀ (d : SimplexCategoryᵒᵖ) (f : q ⟶ d)
      (c : ComposableArrows K.Elements d.unop.len), diagramValue t f c = gluedValue s f c := by
  have hp : gluedFamily s ≫ totalSpace.proj T =
      nerve K.Elements ◁ SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ fst _ Δ[0] ≫
        simplicesProj K := by
    rw [whiskerLeft_fst_assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨c, z⟩ => ?_
    refine (congrArg ((totalSpace.proj T).app d) (gluedValue_eq s c z)).trans ?_
    exact congrArg (fun φ => φ.app d (initialChain c, z)) (diagramFamily_proj (T := T)
      (K := stdSimplex.obj (c.obj 0).1.unop) (shapeSpace.value s (c.obj 0).2))
  obtain ⟨h, hh, -⟩ := InfinityCat.exists_hom_coCartesianSections (gluedFamily s) _ hp
    fun (e : ComposableArrows K.Elements 1) z => by
      refine (congrArg (InfinityCat.IsCoCartesianEdge (totalSpace.proj T)) ?_).mpr
        (InfinityCat.isCoCartesianEdge_uncurry_coCartesianSections (SSet.yonedaEquiv.symm
          (shapeSpace.value s (e.obj 0).2)) (initialChain e) z)
      exact gluedValue_eq (d := op ⦋1⦌) s e _
  refine ⟨SSet.yonedaEquiv h, fun d f c => ?_⟩
  have e : diagramFamily (SSet.yonedaEquiv h) = gluedFamily s :=
    (congrArg (fun h => MonoidalClosed.uncurry
      (h ≫ (InfinityCat.coCartesianSections _ _).ι ≫ fst _ _))
        (SSet.yonedaEquiv.symm_apply_apply h)).trans hh
  exact (diagramFamily_app (SSet.yonedaEquiv h) c (stdSimplex.objEquiv.symm f.unop)).symm.trans
    (congrArg (fun g => g.app d (c, stdSimplex.objEquiv.symm f.unop)) e)

/-- **The maps from `K` to the replacement are the diagrams of shape `K`.** -/
instance isIso_toShapeSpace : IsIso (toShapeSpace (diagrams T) K) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun q => (isIso_iff_bijective _).2 ⟨fun s t h => ?_,
    fun s => ?_⟩
  · refine diagramValue_ext fun d f c => ?_
    have e (r : ((diagrams T).obj (op K)).obj q) : diagramValue r f c =
        diagramValue (K := stdSimplex.obj (c.obj 0).1.unop)
          (shapeSpace.value ((toShapeSpace (diagrams T) K).app q r) (c.obj 0).2) f
            (initialChain c) :=
      (congrArg (diagramValue r f) (initialChain_map c).symm).trans (diagramValue_map _ _ _ _).symm
    rw [e s, e t, h]
  · obtain ⟨t, ht⟩ := exists_diagramValue_eq s
    refine ⟨t, shapeSpace.hom_ext fun a x => diagramValue_ext fun d f c => ?_⟩
    exact (diagramValue_map _ _ _ _).trans ((ht _ _ _).trans (gluedValue_map s f x c))

/-- **The replacement is Reedy fibrant.** -/
theorem isReedyFibrant_replacement (hT : ∀ a, Quasicategory (T.obj a)) :
    IsReedyFibrant (replacement T) :=
  isReedyFibrant_of_isIsofibration fun g _ => isIsofibration_diagrams_map hT g

end AdditionalLemmas.InfinityTwo
