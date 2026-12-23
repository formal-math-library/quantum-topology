/-
Fixed points of homotopy fibres over fixed vertices, compared.
-/
import Canon.Lemmas.CobordismLow.Equivariant.Target
import Canon.Lemmas.FusionFieldTheory.FixedPoints.FixedVertexFibre
import Canon.Lemmas.FusionFieldTheory.FixedPoints.Induced
import Canon.Lemmas.HigherCat.EquivariantHomotopy
import Canon.Lemmas.HigherCat.FreeEquivariantLift
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Fixed points over different fixed vertices

Let `c : Z ⟶ R` take values fixed by the group and let the composite of some map out of `R` with
the underlying point identify the homotopy fixed points of `R` with `Z`. Then homotopy fixed
points of the homotopy fibres of an equivariant map `f` over two vertices of `Z` whose images
among those of the source share a component have underlying vertices in one component of the
homotopy fibre product of `f` with `c`: the vertices of `Z` are joined by a path along which one
vertex is transported to the other.

* `FusionFieldTheory.fixedFamily`: the constant homotopy fixed points at the values of `c`.
* `FusionFieldTheory.π₀_mk_eq_of_fixedPoint_fibre`: the comparison.
* `FusionFieldTheory.smulApp_map_const_fibre`: vertices of a fibre with fixed point and path.
* `FusionFieldTheory.π₀_mk_eq_fixedVertex`: the comparison with a fixed such vertex, the images
  compared after an equivariant weak equivalence out of the source.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

open homotopyFixedPoints (universalSpace)
open CobordismLow (equivariantPostcomp)

variable {G Y R Z X : SSet.{u}} [GrpObj G] [ModObj G Y] [ModObj G R]

/-- The map of homotopy fixed points given by an equivariant map. -/
def mapFixedPoints (f : Y ⟶ R) [IsModHom G f] :
    homotopyFixedPoints G Y ⟶ homotopyFixedPoints G R :=
  equivariantPostcomp (universalSpace G) f

/-- The underlying point of an image is the image of the underlying point. -/
theorem mapFixedPoints_forget (f : Y ⟶ R) [IsModHom G f] :
    mapFixedPoints f ≫ homotopyFixedPoints.forget G R = homotopyFixedPoints.forget G Y ≫ f := by
  ext n b
  change (homotopyFixedPoints.forget G R).app n ((mapFixedPoints f).app n b) =
    f.app n ((homotopyFixedPoints.forget G Y).app n b)
  rw [homotopyFixedPoints.forget_app_apply, homotopyFixedPoints.forget_app_apply]
  rfl

variable (G) in
/-- A homotopy fixed point of a path space gives a path of homotopy fixed points. -/
def fixedPointPath (R : SSet.{u}) [ModObj G R] :
    letI := CobordismLow.pathModObj G R
    homotopyFixedPoints G (pathSpace R) ⟶ pathSpace (homotopyFixedPoints G R) :=
  letI := CobordismLow.pathModObj G R
  MonoidalClosed.curry
    { app := fun n => ↾fun x =>
        ⟨{ app := fun c b => ↾fun e =>
            (x.2.1.app c b e).app c (𝟙 c) ((Δ[1] : SSet.{u}).map b x.1)
           naturality := fun {c d} θ b => by
            ext e
            change (x.2.1.app d (b ≫ θ) ((universalSpace G).map θ e)).app d (𝟙 d)
              ((Δ[1] : SSet.{u}).map (b ≫ θ) x.1) = R.map θ _
            rw [ihom_app_map x.2.1 b θ e, Functor.map_comp_apply]
            refine Eq.trans ?_ (ihom_app_map (x.2.1.app c b e) (𝟙 c) θ _)
            change (x.2.1.app c b e).app d (θ ≫ 𝟙 d) _ = _
            rw [Category.comp_id, Category.id_comp] },
          fun c b g e => by
            refine (congrArg (fun p : (pathSpace R).obj c =>
              p.app c (𝟙 c) ((Δ[1] : SSet.{u}).map b x.1)) (x.2.2 c b g e)).trans ?_
            change smulApp G R (G.map (𝟙 c) g) _ = _
            rw [Functor.map_id_apply]
            rfl⟩
      naturality := fun n m θ => by
        ext x
        refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
        ext e
        exact congrArg ((x.2.1.app c (θ ≫ b) e).app c (𝟙 c))
          (Functor.map_comp_apply (Δ[1] : SSet.{u}) θ b x.1).symm }

/-- An end of the path is the end of the fixed point of paths. -/
theorem fixedPointPath_ev (i : Fin 2) :
    letI := CobordismLow.pathModObj G R
    haveI := CobordismLow.isModHom_pathSpace_ev G R i
    fixedPointPath G R ≫ pathSpace.ev (homotopyFixedPoints G R) i =
      mapFixedPoints (pathSpace.ev R i) := by
  let _ := CobordismLow.pathModObj G R
  have := CobordismLow.isModHom_pathSpace_ev G R i
  rw [pathSpace.comp_ev, fixedPointPath, MonoidalClosed.uncurry_curry]
  ext n a
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext e
  rfl

/-- The underlying path of a fixed point of paths is the path of the underlying points. -/
theorem fixedPointPath_forget (a : letI := CobordismLow.pathModObj G R
      (homotopyFixedPoints G (pathSpace R)) _⦋0⦌) :
    letI := CobordismLow.pathModObj G R
    (fixedPointPath G R ≫ (ihom Δ[1]).map (homotopyFixedPoints.forget G R)).app (op ⦋0⦌) a =
      (homotopyFixedPoints.forget G (pathSpace R)).app (op ⦋0⦌) a := by
  let _ := CobordismLow.pathModObj G R
  refine Eq.trans ?_ (homotopyFixedPoints.forget_app_apply G (pathSpace R) _ a).symm
  refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
  ext t
  change (homotopyFixedPoints.forget G R).app c (((fixedPointPath G R).app (op ⦋0⦌) a).app c b t)
    = _
  rw [homotopyFixedPoints.forget_app_apply]
  change (a.1.app c (b ≫ 𝟙 c) _).app c (𝟙 c) ((Δ[1] : SSet.{u}).map (𝟙 c) t) = _
  rw [Category.comp_id, Functor.map_id_apply]
  have h := ihom_app_map a.1 (𝟙 _) b (fun _ => oneApp G (op ⦋0⦌))
  rw [Category.id_comp] at h
  have e : (universalSpace G).map b (fun _ => oneApp G (op ⦋0⦌)) = fun _ => oneApp G c :=
    funext fun _ => map_oneApp G b
  rw [e] at h
  rw [h]
  change (a.1.app _ (𝟙 _) fun _ => oneApp G _).app c (b ≫ 𝟙 c) t = _
  rw [Category.comp_id]
  rfl

/-- The constant homotopy fixed points at the values of a map into the fixed simplices. -/
def fixedFamily (c : Z ⟶ R)
    (hc : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
      smulApp G R g (c.app L z) = c.app L z) :
    Z ⟶ homotopyFixedPoints G R :=
  SSet.Subcomplex.lift (c ≫ ihomConstMap (universalSpace G) R) (by
    rintro n _ ⟨z, rfl⟩ L b g p
    change R.map b (c.app n z) = smulApp G R g (R.map b (c.app n z))
    rw [← NatTrans.naturality_apply c]
    exact (hc L g _).symm)

/-- The underlying point of a constant fixed point is its value. -/
theorem fixedFamily_forget (c : Z ⟶ R)
    (hc : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
      smulApp G R g (c.app L z) = c.app L z) :
    fixedFamily c hc ≫ homotopyFixedPoints.forget G R = c := by
  ext n z
  change (homotopyFixedPoints.forget G R).app n ((fixedFamily c hc).app n z) = c.app n z
  rw [homotopyFixedPoints.forget_app_apply]
  exact R.map_id_apply _ _

/-- A vertex fixed through `c` is fixed by every simplex. -/
theorem smulApp_map_const_of_fixed {c : Z ⟶ R}
    (hc : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
      smulApp G R g (c.app L z) = c.app L z) (z : Z _⦋0⦌) (L : SimplexCategoryᵒᵖ) (g : G.obj L) :
    smulApp G R g (R.map (L.unop.const ⦋0⦌ 0).op (c.app (op ⦋0⦌) z)) =
      R.map (L.unop.const ⦋0⦌ 0).op (c.app (op ⦋0⦌) z) := by
  rw [← NatTrans.naturality_apply c]
  exact hc L g _

variable (f : Y ⟶ R)

/-- The homotopy fibre over a value of `c` in the homotopy fibre product with `c`. -/
def fibreInclusion (c : Z ⟶ R) (z : Z _⦋0⦌) :
    hoPullback f (SSet.const (c.app (op ⦋0⦌) z) : Δ[0] ⟶ R) ⟶ hoPullback f c :=
  hoPullback.map (𝟙 Y) (SSet.const z) (𝟙 R) (by simp) (by simp [SSet.const_comp])

variable [IsModHom G f]

/-- A homotopy fixed point of the fibre over a value of `c` gives a vertex of the homotopy fibre
product of the homotopy fixed points with the constant ones, over the vertex of the fibre
product underneath. -/
theorem exists_vertex_hoPullback_of_fixedPoint_fibre (c : Z ⟶ R)
    (hc : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
      smulApp G R g (c.app L z) = c.app L z) (z : Z _⦋0⦌)
    (a : letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z)
      (homotopyFixedPoints G (hoPullback f (SSet.const (c.app (op ⦋0⦌) z) : Δ[0] ⟶ R))) _⦋0⦌) :
    letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z)
    haveI := isModHom_fixedVertexFibre_fst f _ (smulApp_map_const_of_fixed hc z)
    ∃ v : (hoPullback (mapFixedPoints (G := G) f)
        (fixedFamily c hc)) _⦋0⦌,
      (hoPullback.fst _ _).app (op ⦋0⦌) v =
          (mapFixedPoints (G := G) (hoPullback.fst f _)).app (op ⦋0⦌) a ∧
        (hoPullback.map (f' := f) (g' := c) (homotopyFixedPoints.forget G Y) (𝟙 Z)
            (homotopyFixedPoints.forget G R) (mapFixedPoints_forget f)
            (by rw [fixedFamily_forget, Category.id_comp])).app (op ⦋0⦌) v =
          (fibreInclusion f c z).app (op ⦋0⦌) ((homotopyFixedPoints.forget G _).app (op ⦋0⦌) a) := by
  let r : Δ[0] ⟶ R := SSet.const (c.app (op ⦋0⦌) z)
  let hfix := smulApp_map_const_of_fixed (G := G) hc z
  let _ := pointModObj G
  have := isModHom_const_of_fixed (G := G) (c.app (op ⦋0⦌) z) hfix
  let _ := CobordismLow.pathModObj G R
  let _ := tensorModObj G Y (Δ[0] : SSet.{u})
  let _ := tensorModObj G R R
  have := CobordismLow.isModHom_cospan (G := G) f r
  have := CobordismLow.isModHom_ends (G := G) (Z := R)
  let _ := fixedVertexFibreModObj f _ hfix
  have hfst := isModHom_fixedVertexFibre_fst f _ hfix
  have hpath : IsModHom G (hoPullback.path f r) := (isModHom_iff_smulApp G _ _ _).2 fun n g x =>
    CobordismLow.snd_pullbackSmul_app (G := G) _ _ g x
  let A := homotopyFixedPoints G (hoPullback f r)
  let α : A ⟶ homotopyFixedPoints G Y := mapFixedPoints (hoPullback.fst f r)
  let π : A ⟶ pathSpace (homotopyFixedPoints G R) :=
    mapFixedPoints (hoPullback.path f r) ≫ fixedPointPath G R
  have h₀ : α ≫ mapFixedPoints f =
      π ≫ pathSpace.ev (homotopyFixedPoints G R) 0 := by
    rw [Category.assoc, fixedPointPath_ev]
    ext n b
    refine Subtype.ext (Functor.HomObj.ext (funext fun L => funext fun u => ?_))
    ext e
    exact congrArg (fun φ => φ.app L (b.1.app L u e)) (hoPullback.condition₀ (f := f) (g := r))
  have h₁ : (SSet.const z : A ⟶ Z) ≫ fixedFamily c hc =
      π ≫ pathSpace.ev (homotopyFixedPoints G R) 1 := by
    rw [Category.assoc, fixedPointPath_ev]
    ext n b
    refine Subtype.ext (Functor.HomObj.ext (funext fun L => funext fun u => ?_))
    ext e
    refine Eq.trans ?_
      (congrArg (fun φ => φ.app L (b.1.app L u e)) (hoPullback.condition₁ (f := f) (g := r)))
    change R.map u (c.app n (Z.map (n.unop.const ⦋0⦌ 0).op z)) =
      R.map (L.unop.const ⦋0⦌ 0).op (c.app (op ⦋0⦌) z)
    rw [NatTrans.naturality_apply c, ← Functor.map_comp_apply]
    exact congrArg (fun θ => R.map θ (c.app (op ⦋0⦌) z))
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  let Ψ := hoPullback.mk α (SSet.const z) π h₀ h₁
  refine ⟨Ψ.app (op ⦋0⦌) a, congrArg (fun φ => φ.app (op ⦋0⦌) a) (hoPullback.mk_fst _ _ _ h₀ h₁), ?_⟩
  let a' : Δ[0] ⟶ A := SSet.yonedaEquiv.symm a
  refine SSet.yonedaEquiv.symm.injective ?_
  rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp]
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp only [Category.assoc, hoPullback.map_fst, fibreInclusion, Category.comp_id]
    rw [← Category.assoc Ψ, hoPullback.mk_fst]
    rw [mapFixedPoints_forget]
  · simp only [Category.assoc, hoPullback.map_snd, fibreInclusion, Category.comp_id]
    rw [hoPullback.mk_snd]
    simp only [SSet.comp_const]
  · simp only [Category.assoc, hoPullback.map_path, fibreInclusion, CategoryTheory.Functor.map_id,
      Category.comp_id]
    rw [← Category.assoc Ψ, hoPullback.mk_path]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    refine (fixedPointPath_forget _).trans ((homotopyFixedPoints.forget_app_apply G _ _ _).trans ?_)
    exact congrArg ((hoPullback.path f r).app _) (homotopyFixedPoints.forget_app_apply G _ _ a).symm

/-- **Fixed points over two fixed vertices.** Let the homotopy fixed points of `R` be identified
with `Z` by a map `e` out of `R`. Homotopy fixed points of the fibres of `f` over the values of `c`
at two vertices, with images among those of the source in one component, have underlying vertices
in one component of the homotopy fibre product of `f` with `c`. -/
theorem π₀_mk_eq_of_fixedPoint_fibre [SSet.KanComplex Y] [SSet.KanComplex R] [SSet.KanComplex Z]
    [SSet.KanComplex X] (c : Z ⟶ R)
    (hc : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
      smulApp G R g (c.app L z) = c.app L z)
    (e : R ⟶ X) (he : HigherCat.IsWeakEquivalence (homotopyFixedPoints.forget G R ≫ e))
    (hce : HigherCat.IsWeakEquivalence (c ≫ e)) (z₁ z₂ : Z _⦋0⦌)
    (a₁ : letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z₁)
      (homotopyFixedPoints G (hoPullback f (SSet.const (c.app (op ⦋0⦌) z₁) : Δ[0] ⟶ R))) _⦋0⦌)
    (a₂ : letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z₂)
      (homotopyFixedPoints G (hoPullback f (SSet.const (c.app (op ⦋0⦌) z₂) : Δ[0] ⟶ R))) _⦋0⦌)
    (h : letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z₁)
      haveI := isModHom_fixedVertexFibre_fst f _ (smulApp_map_const_of_fixed hc z₁)
      letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z₂)
      haveI := isModHom_fixedVertexFibre_fst f _ (smulApp_map_const_of_fixed hc z₂)
      SSet.π₀.mk
          ((mapFixedPoints (G := G) (hoPullback.fst f
            (SSet.const (c.app (op ⦋0⦌) z₁) : Δ[0] ⟶ R))).app (op ⦋0⦌) a₁) =
        SSet.π₀.mk ((mapFixedPoints (G := G) (hoPullback.fst f
            (SSet.const (c.app (op ⦋0⦌) z₂) : Δ[0] ⟶ R))).app (op ⦋0⦌) a₂)) :
    letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z₁)
    letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z₂)
    SSet.π₀.mk ((fibreInclusion f c z₁).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget G _).app (op ⦋0⦌) a₁)) =
      SSet.π₀.mk ((fibreInclusion f c z₂).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget G _).app (op ⦋0⦌) a₂)) := by
  obtain ⟨v₁, hv₁, hw₁⟩ := exists_vertex_hoPullback_of_fixedPoint_fibre f c hc z₁ a₁
  obtain ⟨v₂, hv₂, hw₂⟩ := exists_vertex_hoPullback_of_fixedPoint_fibre f c hc z₂ a₂
  have : SSet.KanComplex (homotopyFixedPoints G Y) :=
    kanComplex_equivariantHom_of_free fun _ p => smulApp_universalSpace_injective G p
  have : SSet.KanComplex (homotopyFixedPoints G R) :=
    kanComplex_equivariantHom_of_free fun _ p => smulApp_universalSpace_injective G p
  have hc' : HigherCat.IsWeakEquivalence (fixedFamily c hc) := he.of_comp_right (by
    rw [← Category.assoc, fixedFamily_forget]
    exact hce)
  have hfst := isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence
    (mapFixedPoints (G := G) f) hc'
  have hv : SSet.π₀.mk v₁ = SSet.π₀.mk v₂ := hfst.bijective_mapπ₀.1 (by
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hv₁, hv₂]
    exact h)
  rw [← hw₁, ← hw₂, ← SSet.mapπ₀_mk, ← SSet.mapπ₀_mk, hv]

/-- **Fixed vertices of a homotopy fibre**: a vertex whose point is fixed and whose path runs
through fixed simplices is fixed. -/
theorem smulApp_map_const_fibre {r₀ : R _⦋0⦌}
    (hfix : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L),
      smulApp G R g (R.map (L.unop.const ⦋0⦌ 0).op r₀) = R.map (L.unop.const ⦋0⦌ 0).op r₀)
    (v : (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)) _⦋0⦌)
    (hv : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L),
      smulApp G Y g (Y.map (L.unop.const ⦋0⦌ 0).op ((hoPullback.fst f _).app (op ⦋0⦌) v)) =
        Y.map (L.unop.const ⦋0⦌ 0).op ((hoPullback.fst f _).app (op ⦋0⦌) v))
    (hp : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (b : op ⦋0⦌ ⟶ L) (t : (Δ[1] : SSet.{u}).obj L),
      smulApp G R g (((hoPullback.path f _).app (op ⦋0⦌) v).app L b t) =
        ((hoPullback.path f _).app (op ⦋0⦌) v).app L b t)
    (L : SimplexCategoryᵒᵖ) (g : G.obj L) :
    letI := fixedVertexFibreModObj f r₀ hfix
    smulApp G (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)) g
        ((hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)).map (L.unop.const ⦋0⦌ 0).op v) =
      (hoPullback f (SSet.const r₀ : Δ[0] ⟶ R)).map (L.unop.const ⦋0⦌ 0).op v := by
  let r : Δ[0] ⟶ R := SSet.const r₀
  let _ := pointModObj G
  have := isModHom_const_of_fixed (G := G) r₀ hfix
  let _ := CobordismLow.pathModObj G R
  let _ := tensorModObj G Y (Δ[0] : SSet.{u})
  let _ := tensorModObj G R R
  have := CobordismLow.isModHom_cospan (G := G) f r
  have := CobordismLow.isModHom_ends (G := G) (Z := R)
  refine CobordismLow.pullback_app_ext _ _ (n := L.unop) ?_ ?_
  · refine (CobordismLow.fst_pullbackSmul_app (G := G) _ _ g _).trans (Prod.ext ?_ ?_)
    · refine Eq.trans ?_ (NatTrans.naturality_apply (hoPullback.fst f r) _ v).symm
      exact (congrArg (smulApp G Y g)
        (NatTrans.naturality_apply (hoPullback.fst f r) _ v)).trans (hv L g)
    · exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  · refine (CobordismLow.snd_pullbackSmul_app (G := G) _ _ g _).trans ?_
    refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext t
    have e := congrArg (fun x : (pathSpace R).obj L => x.app c b t)
      (NatTrans.naturality_apply (hoPullback.path f r) (L.unop.const ⦋0⦌ 0).op v)
    exact (congrArg (smulApp G R (G.map b g)) e).trans
      ((hp c (G.map b g) _ t).trans e.symm)

/-- **Fixed points against fixed vertices.** Let `φ` be an equivariant weak equivalence out of
the source, `v₁` a vertex of the fibre over the value of `c` at `z₁` with fixed point and fixed
path, and `a` a homotopy fixed point of the fibre over the value at `z`. If the image of `a` after
`φ` shares a component with the constant fixed point at the image of `v₁`, then the underlying
vertices share one in the homotopy fibre product of `f` with `c`. -/
theorem π₀_mk_eq_fixedVertex [SSet.KanComplex Y] [SSet.KanComplex R] [SSet.KanComplex Z]
    [SSet.KanComplex X] {Y' : SSet.{u}} [ModObj G Y'] [SSet.KanComplex Y']
    (φ : Y ⟶ Y') [IsModHom G φ] (hφ : HigherCat.IsWeakEquivalence φ) (c : Z ⟶ R)
    (hc : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (z : Z.obj L),
      smulApp G R g (c.app L z) = c.app L z)
    (e : R ⟶ X) (he : HigherCat.IsWeakEquivalence (homotopyFixedPoints.forget G R ≫ e))
    (hce : HigherCat.IsWeakEquivalence (c ≫ e)) (z₁ z : Z _⦋0⦌)
    (v₁ : (hoPullback f (SSet.const (c.app (op ⦋0⦌) z₁) : Δ[0] ⟶ R)) _⦋0⦌)
    (hv : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L),
      smulApp G Y g (Y.map (L.unop.const ⦋0⦌ 0).op ((hoPullback.fst f _).app (op ⦋0⦌) v₁)) =
        Y.map (L.unop.const ⦋0⦌ 0).op ((hoPullback.fst f _).app (op ⦋0⦌) v₁))
    (hp : ∀ (L : SimplexCategoryᵒᵖ) (g : G.obj L) (b : op ⦋0⦌ ⟶ L) (t : (Δ[1] : SSet.{u}).obj L),
      smulApp G R g (((hoPullback.path f _).app (op ⦋0⦌) v₁).app L b t) =
        ((hoPullback.path f _).app (op ⦋0⦌) v₁).app L b t)
    (a : letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z)
      (homotopyFixedPoints G (hoPullback f (SSet.const (c.app (op ⦋0⦌) z) : Δ[0] ⟶ R))) _⦋0⦌)
    (b : (homotopyFixedPoints G Y') _⦋0⦌)
    (hb : b.1 = Functor.HomObj.ofNatTrans
      (SSet.const (φ.app (op ⦋0⦌) ((hoPullback.fst f _).app (op ⦋0⦌) v₁))))
    (h : letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z)
      haveI := isModHom_fixedVertexFibre_fst f _ (smulApp_map_const_of_fixed hc z)
      SSet.π₀.mk b = SSet.π₀.mk ((mapFixedPoints φ).app (op ⦋0⦌)
        ((mapFixedPoints (G := G) (hoPullback.fst f
          (SSet.const (c.app (op ⦋0⦌) z) : Δ[0] ⟶ R))).app (op ⦋0⦌) a))) :
    letI := fixedVertexFibreModObj f _ (smulApp_map_const_of_fixed hc z)
    SSet.π₀.mk ((fibreInclusion f c z₁).app (op ⦋0⦌) v₁) =
      SSet.π₀.mk ((fibreInclusion f c z).app (op ⦋0⦌)
        ((homotopyFixedPoints.forget G _).app (op ⦋0⦌) a)) := by
  let r : Δ[0] ⟶ R := SSet.const (c.app (op ⦋0⦌) z₁)
  let hfix := smulApp_map_const_of_fixed (G := G) hc z₁
  let _ := fixedVertexFibreModObj f _ hfix
  have := isModHom_fixedVertexFibre_fst f _ hfix
  obtain ⟨a₁, ha₁⟩ := exists_homotopyFixedPoints_eq_const G (hoPullback f r) v₁
    (smulApp_map_const_fibre f hfix v₁ hv hp) (op ⦋0⦌)
  have ha : (homotopyFixedPoints.forget G _).app (op ⦋0⦌) a₁ = v₁ := by
    refine (homotopyFixedPoints.forget_app_of_eq_const G _ _ _ a₁ ha₁).trans ?_
    rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id, Functor.map_id_apply]
  rw [← ha]
  refine π₀_mk_eq_of_fixedPoint_fibre f c hc e he hce z₁ z a₁ a ?_
  have hw : HigherCat.IsWeakEquivalence (mapFixedPoints (G := G) φ) :=
    CobordismLow.isWeakEquivalence_equivariantPostcomp (P := universalSpace G)
      (fun _ p => smulApp_universalSpace_injective G p) φ hφ
  refine hw.bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  refine (congrArg SSet.π₀.mk (Subtype.ext ?_)).trans h
  refine Eq.trans ?_ hb.symm
  refine Functor.HomObj.ext (funext fun L => funext fun u => ?_)
  ext p
  change φ.app L ((hoPullback.fst f r).app L (a₁.1.app L u p)) = _
  rw [ha₁]
  exact (congrArg (φ.app L) (NatTrans.naturality_apply (hoPullback.fst f r) _ v₁)).trans
    (NatTrans.naturality_apply φ _ _)

end FusionFieldTheory
