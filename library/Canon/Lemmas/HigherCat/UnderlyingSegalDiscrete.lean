import Canon.Lemmas.HigherCat.DiscreteFibre
import Canon.Lemmas.HigherCat.UnderlyingSegalCounit
import Canon.Lemmas.HigherCat.UnderlyingSegalTwoComplete

/-!
# The underlying 2-fold Segal space of a 2-uple simplicial space with discrete levels

Let `V` be a bisimplicial set, with discrete levels a 2-uple simplicial space.  All paths in its
levels are constant, so the underlying 2-fold Segal space keeps exactly the elements all of
whose vertices in the first direction are degenerate in the second direction: it is isomorphic
to that subfunctor with discrete levels.

## Main definitions and results

* `HigherCat.cornerSubfunctor V`: the elements with vertically degenerate vertices.
* `HigherCat.toCorners V`, with `HigherCat.isIso_toCorners`: the isomorphism, which is the
  natural map with its target restricted.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

namespace HigherCat

open NUpleSimplicialSpace

variable (V : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u)

/-- The first corner of a shape. -/
def fromZero (l : Fin 2 → SimplexCategory) : zeroIndex 2 ⟶ l :=
  fun i => SimplexCategory.const ⦋0⦌ (l i) 0

/-- The shape of a vertex in the first direction of a simplex of shape `k`. -/
abbrev cornerIndex (k : Fin 2 → SimplexCategory) : Fin 2 → SimplexCategory :=
  (consFunctor 1).obj (⦋0⦌, fun j => k j.succ)

/-- The vertex `a` in the first direction. -/
def cornerMap (k : Fin 2 → SimplexCategory) (a : Fin ((k 0).len + 1)) : cornerIndex k ⟶ k :=
  fun i => Fin.cases (SimplexCategory.const ⦋0⦌ (k 0) a) (fun _ => 𝟙 _) i

/-- The later components of a morphism, between the shapes of vertices. -/
def cornerIndexMap {k k' : Fin 2 → SimplexCategory} (f : k ⟶ k') :
    cornerIndex k ⟶ cornerIndex k' :=
  (consFunctor 1).map (Prod.mkHom (𝟙 ⦋0⦌) fun j => f j.succ)

/-- A vertex of a simplex followed by a morphism is the image of the vertex. -/
theorem cornerMap_comp {k k' : Fin 2 → SimplexCategory} (f : k ⟶ k')
    (a : Fin ((k 0).len + 1)) :
    cornerMap k a ≫ f = cornerIndexMap f ≫ cornerMap k' ((f 0).toOrderHom a) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    exact (SimplexCategory.const_comp ⦋0⦌ (f 0) a).trans (Category.id_comp _).symm
  | succ j => exact (Category.id_comp (f j.succ)).trans (Category.comp_id (f j.succ)).symm

/-- An element of a bisimplicial set has *degenerate corners* if each of its vertices in the
first direction is degenerate in the second direction. -/
def HasDegenerateCorners {k : Fin 2 → SimplexCategory} (v : V.obj (op k)) : Prop :=
  ∀ a : Fin ((k 0).len + 1), ∃ w : V.obj (op (zeroIndex 2)),
    V.map (toZero (cornerIndex k)).op w = V.map (cornerMap k a).op v

/-- Restriction keeps degenerate corners. -/
theorem HasDegenerateCorners.map {k k' : Fin 2 → SimplexCategory} (f : k ⟶ k')
    {v : V.obj (op k')} (hv : HasDegenerateCorners V v) :
    HasDegenerateCorners V (V.map f.op v) := by
  intro a
  obtain ⟨w, hw⟩ := hv ((f 0).toOrderHom a)
  refine ⟨w, ?_⟩
  rw [← Functor.map_comp_apply, ← op_comp, cornerMap_comp, op_comp, Functor.map_comp_apply, ← hw,
    ← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun φ : cornerIndex k ⟶ zeroIndex 2 => V.map φ.op w)
    (hom_zeroIndex_ext _ (cornerIndexMap f ≫ toZero (cornerIndex k')))

/-- The elements with degenerate corners. -/
def cornerSubfunctor : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type u where
  obj k := {v : V.obj k // HasDegenerateCorners V (k := k.unop) v}
  map f := ↾fun v => ⟨V.map f v.1, HasDegenerateCorners.map V f.unop v.2⟩
  map_id k := by
    ext v
    simp
  map_comp f g := by
    ext v
    simp

/-- The inclusion of the elements with degenerate corners. -/
def cornerIncl : cornerSubfunctor V ⟶ V where
  app _ := ↾fun v => v.1

section Level

variable (k : (Fin 2 → SimplexCategory)ᵒᵖ)

/-- The value of the bisimplicial set at the relabelled index. -/
abbrev relabelled : Type u :=
  V.obj (op ((consFunctor 1).obj (k.unop 0, fun j => k.unop j.succ)))

/-- The map of a level to the powers of the vertices. -/
noncomputable abbrev cornerVertices :=
  (((vertexMaps 1).app ((splitFirst 1).obj (V ⋙ discrete))).app (op (k.unop 0))).app
    (op fun j : Fin 1 => k.unop j.succ)

/-- The map of the powers of the objects to the powers of the vertices. -/
noncomputable abbrev cornerDegeneracies :=
  (vertexPower.obj (op (k.unop 0))).map
    ((((splitFirst 1).obj (V ⋙ discrete)).obj (op ⦋0⦌)).map
      (toZero fun j : Fin 1 => k.unop j.succ).op)

/-- At a level the natural map from the underlying 2-fold Segal space is the projection of the
homotopy fibre product followed by the relabelling. -/
theorem underlyingSegalCounit_two_discrete_app_app :
    ((underlyingSegalCounit 2).app (V ⋙ discrete)).app k =
      hoPullback.fst (cornerVertices V k) (cornerDegeneracies V k) ≫
        (V ⋙ discrete).map (relabelFirst 1 k.unop).op := by
  have h := (congrArg (𝟙 _ ≫ ·) (restrictObjectsι_app_app_app ((splitFirst 1).obj (V ⋙ discrete))
    (op (k.unop 0)) (op fun j : Fin 1 => k.unop j.succ))).trans (Category.id_comp _)
  exact eq_of_heq (underlyingSegalCounit_induction 0
    (P := fun _ η => (η.app (V ⋙ discrete)).app k ≍
      hoPullback.fst (cornerVertices V k) (cornerDegeneracies V k) ≫
        (V ⋙ discrete).map (relabelFirst 1 k.unop).op)
    (heq_of_eq ((stepCounit_app_app _ _ k).trans (congrArg (· ≫ _) h))))

/-- The degeneracy from the objects is injective. -/
theorem map_toZero_injective (l : Fin 2 → SimplexCategory) :
    Function.Injective (V.map (toZero l).op) := by
  refine Function.LeftInverse.injective
    (g := V.map (fromZero l).op) fun w => ?_
  rw [← Functor.map_comp_apply, ← op_comp]
  refine (congrArg (fun φ => V.map φ.op w)
    (hom_zeroIndex_ext _ (𝟙 (zeroIndex 2)))).trans ?_
  exact Functor.map_id_apply V _ w

/-- The degeneracy from the objects to the vertices, as a morphism of shapes. -/
abbrev toObjects : cornerIndex k.unop ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) :=
  (consFunctor 1).map (Prod.mkHom (𝟙 ⦋0⦌) (toZero fun j : Fin 1 => k.unop j.succ))

/-- A section of the degeneracy from the objects to the vertices. -/
abbrev fromObjects : (consFunctor 1).obj (⦋0⦌, zeroIndex 1) ⟶ cornerIndex k.unop :=
  (consFunctor 1).map (Prod.mkHom (𝟙 ⦋0⦌)
    (fun j => SimplexCategory.const ⦋0⦌ (k.unop j.succ) 0))

/-- The section followed by the degeneracy is the identity. -/
theorem fromObjects_toObjects : fromObjects k ≫ toObjects k = 𝟙 _ := by
  funext i
  induction i using Fin.cases with
  | zero => exact Category.id_comp (𝟙 ⦋0⦌)
  | succ j => exact SimplexCategory.hom_zero_zero _

/-- The vertex `a` of the relabelled shape. -/
abbrev relabelledVertex (a : Fin ((k.unop 0).len + 1)) :
    cornerIndex k.unop ⟶ (consFunctor 1).obj (k.unop 0, fun j => k.unop j.succ) :=
  (consFunctor 1).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ (k.unop 0) a)
    (𝟙 fun j : Fin 1 => k.unop j.succ))

/-- A vertex of a shape, relabelled. -/
theorem cornerMap_relabelFirst (a : Fin ((k.unop 0).len + 1)) :
    cornerMap k.unop a ≫ relabelFirst 1 k.unop = relabelledVertex k a := by
  funext i
  induction i using Fin.cases with
  | zero => exact Category.comp_id (SimplexCategory.const ⦋0⦌ (k.unop 0) a)
  | succ j => exact Category.id_comp (𝟙 (k.unop j.succ))

instance mono_cornerDegeneracies : Mono (cornerDegeneracies V k) := by
  rw [NatTrans.mono_iff_mono_app]
  intro Δ
  rw [mono_iff_injective]
  intro s t h
  funext v
  refine Function.LeftInverse.injective (g := V.map (fromObjects k).op) (fun w => ?_)
    (congrFun h v)
  show V.map (fromObjects k).op (V.map (toObjects k).op w) = w
  rw [← Functor.map_comp_apply, ← op_comp, fromObjects_toObjects]
  exact Functor.map_id_apply V _ w

/-- The powers of the vertices have only constant paths. -/
theorem hasConstantPaths_cornerVertices :
    HasConstantPaths ((vertexPower.obj (op (k.unop 0))).obj
      ((((splitFirst 1).obj (V ⋙ discrete)).obj (op ⦋0⦌)).obj
        (op fun j : Fin 1 => k.unop j.succ))) :=
  hasConstantPaths_vertexPower_obj (hasConstantPaths_discrete _) _

instance mono_fst_corner : Mono (hoPullback.fst (cornerVertices V k) (cornerDegeneracies V k)) := by
  have h : hoPullback.fst (cornerVertices V k) (cornerDegeneracies V k) =
      (pullbackIsoHoPullback (hasConstantPaths_cornerVertices V k) _ _).inv ≫ pullback.fst _ _ :=
    (pullback.lift_fst _ _ _).symm
  rw [h]
  exact @mono_comp _ _ _ _ _ _ (@IsSplitMono.mono _ _ _ _ _ (IsSplitMono.mk'
    ⟨(pullbackIsoHoPullback (hasConstantPaths_cornerVertices V k) _ _).hom, Iso.inv_hom_id _⟩)) _
    (@pullback.fst_of_mono _ _ _ _ _ _ _ _ (mono_cornerDegeneracies V k))

instance mono_underlyingSegalCounit_two :
    Mono (((underlyingSegalCounit 2).app (V ⋙ discrete)).app k) := by
  rw [underlyingSegalCounit_two_discrete_app_app]
  have : IsIso ((V ⋙ discrete).map (relabelFirst 1 k.unop).op) := Functor.map_isIso _ _
  exact @mono_comp _ _ _ _ _ _ (mono_fst_corner V k) _
    (@IsIso.mono_of_iso _ _ _ _ _ (Functor.map_isIso (V ⋙ discrete) _))

/-- The image of a vertex of the underlying 2-fold Segal space has degenerate corners. -/
theorem hasDegenerateCorners_counit
    (x : (((underlyingSegal 2).obj (V ⋙ discrete)).obj k) _⦋0⦌) :
    HasDegenerateCorners V (k := k.unop)
      ((((underlyingSegalCounit 2).app (V ⋙ discrete)).app k).app (op ⦋0⦌) x) := by
  intro a
  let e : relabelled V k :=
    (hoPullback.fst (cornerVertices V k) (cornerDegeneracies V k)).app (op ⦋0⦌) x
  have hv : (((underlyingSegalCounit 2).app (V ⋙ discrete)).app k).app (op ⦋0⦌) x =
      V.map (relabelFirst 1 k.unop).op e :=
    congrArg (fun φ => φ.app (op ⦋0⦌) x) (underlyingSegalCounit_two_discrete_app_app V k)
  have hc := congrArg (fun φ => φ.app (op ⦋0⦌) x)
    ((hasConstantPaths_cornerVertices V k).hoPullback_condition (cornerVertices V k)
      (cornerDegeneracies V k))
  let w : V.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) :=
    ((hoPullback.snd (cornerVertices V k) (cornerDegeneracies V k)).app (op ⦋0⦌) x) a
  refine ⟨V.map (fromZero _).op w, ?_⟩
  · rw [hv, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    refine Eq.trans ?_ ((congrFun hc a).symm.trans ?_)
    · refine congrArg (fun φ : cornerIndex k.unop ⟶ (consFunctor 1).obj (⦋0⦌, zeroIndex 1) =>
        V.map φ.op w) (funext fun i => ?_)
      induction i using Fin.cases with
      | zero =>
        exact (SimplexCategory.hom_zero_zero _).trans (SimplexCategory.hom_zero_zero _).symm
      | succ j => exact Subsingleton.elim (α := _ ⟶ (⦋0⦌ : SimplexCategory)) _ _
    · exact congrArg (fun φ : cornerIndex k.unop ⟶
        (consFunctor 1).obj (k.unop 0, fun j => k.unop j.succ) => V.map φ.op e)
        (cornerMap_relabelFirst k a).symm

end Level

/-- The natural map at a level, to the elements with degenerate corners. -/
noncomputable def toCornersApp (k : (Fin 2 → SimplexCategory)ᵒᵖ) :
    ((underlyingSegal 2).obj (V ⋙ discrete)).obj k ⟶ discrete.obj ((cornerSubfunctor V).obj k) :=
  discreteHomEquiv.symm (SSet.π₀.lift
    (fun x => (⟨_, hasDegenerateCorners_counit V k x⟩ : (cornerSubfunctor V).obj k))
    fun _ _ e => Subtype.ext
      (discrete_app_edge (((underlyingSegalCounit 2).app (V ⋙ discrete)).app k) e))

/-- The value of the map to the elements with degenerate corners is the value of the natural
map. -/
theorem toCornersApp_val (k : (Fin 2 → SimplexCategory)ᵒᵖ)
    (x : (((underlyingSegal 2).obj (V ⋙ discrete)).obj k) _⦋0⦌) :
    Subtype.val ((toCornersApp V k).app (op ⦋0⦌) x) =
      (((underlyingSegalCounit 2).app (V ⋙ discrete)).app k).app (op ⦋0⦌) x :=
  congrArg Subtype.val (discreteHomEquiv_symm_app _ x)

/-- The natural map from the underlying 2-fold Segal space, to the elements with degenerate
corners. -/
noncomputable def toCorners :
    (underlyingSegal 2).obj (V ⋙ discrete) ⟶ cornerSubfunctor V ⋙ discrete where
  app := toCornersApp V
  naturality k k' f := discrete_hom_ext fun x => Subtype.ext <|
    (toCornersApp_val V k' _).trans ((congrArg (fun φ => φ.app (op ⦋0⦌) x)
      (((underlyingSegalCounit 2).app (V ⋙ discrete)).naturality f)).trans
        (congrArg (V.map f) (toCornersApp_val V k x)).symm)

/-- The map to the elements with degenerate corners, followed by their inclusion, is the natural
map. -/
@[reassoc]
theorem toCorners_incl :
    toCorners V ≫ Functor.whiskerRight (cornerIncl V) discrete =
      (underlyingSegalCounit 2).app (V ⋙ discrete) := by
  refine NatTrans.ext (funext fun k => discrete_hom_ext fun x => ?_)
  exact toCornersApp_val V k x

/-- The underlying 2-fold Segal space of a bisimplicial set with discrete levels consists of the
elements with degenerate corners. -/
instance isIso_toCorners : IsIso (toCorners V) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  have h : (toCorners V).app k ≫ discrete.map ((cornerIncl V).app k) =
      ((underlyingSegalCounit 2).app (V ⋙ discrete)).app k :=
    congrArg (fun φ => φ.app k) (toCorners_incl V)
  have : Mono ((toCorners V).app k) := by
    have : Mono ((toCorners V).app k ≫ discrete.map ((cornerIncl V).app k)) := h ▸ inferInstance
    exact mono_of_mono _ (discrete.map ((cornerIncl V).app k))
  choose w hw using fun v : (cornerSubfunctor V).obj k => v.2
  let e : (cornerSubfunctor V).obj k → relabelled V k := fun v =>
    V.map (inv (relabelFirst 1 k.unop)).op v.1
  let b : (cornerSubfunctor V).obj k → Fin ((k.unop 0).len + 1) →
      V.obj (op ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))) := fun v a =>
    V.map (toZero ((consFunctor 1).obj (⦋0⦌, zeroIndex 1))).op (w v a)
  have comm : discrete.map (↾e) ≫ cornerVertices V k =
      vertexPower.lift (op (k.unop 0)) (fun a => discrete.map (↾fun v => b v a)) ≫
        cornerDegeneracies V k := by
    refine vertexPower.hom_ext fun a => discrete_source_hom_ext fun v => ?_
    show V.map ((consFunctor 1).map (Prod.mkHom (SimplexCategory.const ⦋0⦌ (k.unop 0) a)
        (𝟙 fun j : Fin 1 => k.unop j.succ))).op (e v) = V.map (toObjects k).op (b v a)
    simp only [e, b]
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
    refine Eq.trans ?_ ((hw v a).symm.trans ?_)
    · exact congrArg (fun φ : cornerIndex k.unop ⟶ k.unop => V.map φ.op v.1)
        (((IsIso.comp_inv_eq _).2 (cornerMap_relabelFirst k a).symm))
    · exact congrArg (fun φ : cornerIndex k.unop ⟶ zeroIndex 2 => V.map φ.op (w v a))
        (hom_zeroIndex_ext _ _)
  have hs : hoPullback.lift comm ≫ (toCorners V).app k = 𝟙 _ := by
    refine discrete_hom_ext fun v => Subtype.ext ?_
    refine (congrArg (fun φ => φ.app (op ⦋0⦌) ((hoPullback.lift comm).app (op ⦋0⦌) v))
      h).trans ?_
    rw [underlyingSegalCounit_two_discrete_app_app]
    refine (congrArg (V.map (relabelFirst 1 k.unop).op)
      (congrArg (fun φ => φ.app (op ⦋0⦌) v) (hoPullback.lift_fst comm))).trans ?_
    show V.map _ (V.map _ v.1) = v.1
    rw [← Functor.map_comp_apply, ← op_comp, IsIso.hom_inv_id]
    exact Functor.map_id_apply V _ v.1
  have : IsSplitEpi ((toCorners V).app k) := IsSplitEpi.mk' ⟨_, hs⟩
  exact isIso_of_mono_of_isSplitEpi _

end HigherCat
