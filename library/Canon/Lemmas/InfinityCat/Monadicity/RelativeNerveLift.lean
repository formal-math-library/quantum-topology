/-
Lifting in relative nerves against simplices that contain the last vertex.
-/
import Canon.Export.Higher.RelativeNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Maps into relative nerves and their lifting properties

A map into the nerve of `I` relative to a diagram `F` over a given map `b` to the nerve of `I`
is the same as a compatible family which sends each simplex to a simplex of the value of `F` at
its last object.  Hence a lifting problem against a simplicial subset of `Δ[n]` which misses only
simplices through the last vertex is a lifting problem in the value of `F` at the last object of
the chain (Lurie, *Higher topos theory*, §3.2.5).

## Main definitions and results

* `InfinityCat.Monadicity.Family`: compatible families over a map to the nerve.
* `InfinityCat.Monadicity.nerveMapNat`: the map of relative nerves of a natural transformation.
* `InfinityCat.Monadicity.exists_lift_of_last`: the reduction of lifting problems.
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}

theorem map_map_apply (F : I ⥤ SSet.{u}) {i j l : I} (f : i ⟶ j) (g : j ⟶ l)
    {k : SimplexCategoryᵒᵖ} (x : (F.obj i).obj k) :
    (F.map g).app k ((F.map f).app k x) = (F.map (f ≫ g)).app k x := by
  rw [F.map_comp]
  rfl

/-- Two successive transports along morphisms with equal composites agree. -/
theorem map_map_congr (F : I ⥤ SSet.{u}) {i j j' l : I} (f : i ⟶ j) (g : j ⟶ l) (f' : i ⟶ j')
    (g' : j' ⟶ l) (w : f ≫ g = f' ≫ g') {k : SimplexCategoryᵒᵖ} (x : (F.obj i).obj k) :
    (F.map g).app k ((F.map f).app k x) = (F.map g').app k ((F.map f').app k x) := by
  rw [map_map_apply, map_map_apply, w]

/-- Transport of a simplex of a value along an equality of objects is heterogeneously trivial. -/
theorem map_eqToHom_heq (F : I ⥤ SSet.{u}) {i j : I} (h : i = j) {k : SimplexCategoryᵒᵖ}
    (x : (F.obj i).obj k) : (F.map (eqToHom h)).app k x ≍ x := by
  subst h
  rw [eqToHom_refl, F.map_id]
  rfl

/-- Simplices of a relative nerve over the same chain are equal when their families are. -/
theorem simplex_ext {n : SimplexCategory} {s t : RelativeNerveSimplex F n}
    (h : s.chain = t.chain)
    (hf : ∀ (k : SimplexCategory) (θ : k ⟶ n),
      (F.map (eqToHom (Functor.congr_obj h (θ.toOrderHom (Fin.last k.len))))).app (op k)
          (s.family k θ) = t.family k θ) : s = t := by
  refine RelativeNerveSimplex.ext h (Function.hfunext rfl fun k k' hk => ?_)
  cases eq_of_heq hk
  refine Function.hfunext rfl fun θ θ' hθ => ?_
  cases eq_of_heq hθ
  exact (map_eqToHom_heq F _ _).symm.trans (heq_of_eq (hf k θ))

variable {K : SSet.{u}}

/-- The chain that a map to the nerve assigns to a simplex. -/
def chainAt (b : K ⟶ nerve I) {k : SimplexCategory} (a : K.obj (op k)) :
    ComposableArrows I k.len :=
  b.app (op k) a

/-- The last object of the chain that a map to the nerve assigns to a simplex. -/
abbrev lastObj (b : K ⟶ nerve I) {k : SimplexCategory} (a : K.obj (op k)) : I :=
  (chainAt b a).obj (Fin.last k.len)

/-- The chain of a simplex after an operator. -/
theorem chain_map (b : K ⟶ nerve I) {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)) :
    chainAt b (K.map ψ.op a) = (chainAt b a).whiskerLeft ψ.toOrderHom.monotone.functor :=
  NatTrans.naturality_apply b ψ.op a

/-- The last object after an operator is an object of the chain. -/
theorem lastObj_map (b : K ⟶ nerve I) {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)) :
    lastObj b (K.map ψ.op a) = (chainAt b a).obj (ψ.toOrderHom (Fin.last l.len)) :=
  Functor.congr_obj (chain_map b ψ a) _

/-- The morphism from the last object after an operator to the last object. -/
def lastTransition (b : K ⟶ nerve I) {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)) :
    lastObj b (K.map ψ.op a) ⟶ lastObj b a :=
  eqToHom (lastObj_map b ψ a) ≫ (chainAt b a).map (homOfLE (Fin.le_last _))

/-- A compatible family over a map `b : K ⟶ N(I)`: a simplex of the value of the diagram at the
last object of every simplex of `K`, compatibly with the operators. -/
@[ext]
structure Family (b : K ⟶ nerve I) (F : I ⥤ SSet.{u}) where
  /-- The simplex given to a simplex of `K`. -/
  val : ∀ (k : SimplexCategory) (a : K.obj (op k)), (F.obj (lastObj b a)).obj (op k)
  /-- The compatibility with operators. -/
  compat : ∀ {k l : SimplexCategory} (ψ : l ⟶ k) (a : K.obj (op k)),
    (F.map (lastTransition b ψ a)).app (op l) (val l (K.map ψ.op a)) =
      (F.obj (lastObj b a)).map ψ.op (val k a)

/-- Values of a family at equal simplices. -/
theorem Family.val_congr {b : K ⟶ nerve I} (φ : Family b F) {k : SimplexCategory}
    {a a' : K.obj (op k)} (h : a = a') :
    (F.map (eqToHom (congrArg (lastObj b) h))).app (op k) (φ.val k a) = φ.val k a' := by
  subst h
  rw [eqToHom_refl, F.map_id]
  rfl

/-- The component at an operator of the simplex that a family gives to a simplex. -/
def Family.component {b : K ⟶ nerve I} (φ : Family b F) {n k : SimplexCategory}
    (a : K.obj (op n)) (θ : k ⟶ n) :
    (F.obj ((chainAt b a).obj (θ.toOrderHom (Fin.last k.len)))).obj (op k) :=
  (F.map (eqToHom (lastObj_map b θ a))).app (op k) (φ.val k (K.map θ.op a))

/-- The components of a family may be computed at any equal simplex. -/
theorem Family.component_eq {b : K ⟶ nerve I} (φ : Family b F) {n k : SimplexCategory}
    (a : K.obj (op n)) (θ : k ⟶ n) {a' : K.obj (op k)} (h : a' = K.map θ.op a)
    (h' : lastObj b a' = (chainAt b a).obj (θ.toOrderHom (Fin.last k.len))) :
    (F.map (eqToHom h')).app (op k) (φ.val k a') = φ.component a θ := by
  subst h
  rfl

/-- The components of a family are compatible with operators. -/
theorem Family.component_compat {b : K ⟶ nerve I} (φ : Family b F) {n k l : SimplexCategory}
    (a : K.obj (op n)) (ψ : l ⟶ k) (θ : k ⟶ n) :
    (F.map ((chainAt b a).map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))).app (op l)
        (φ.component a (ψ ≫ θ)) =
      (F.obj ((chainAt b a).obj (θ.toOrderHom (Fin.last k.len)))).map ψ.op
        (φ.component a θ) := by
  have hψ : K.map ψ.op (K.map θ.op a) = K.map (ψ ≫ θ).op a := by
    rw [op_comp, Functor.map_comp_apply]
  rw [← φ.component_eq a (ψ ≫ θ) hψ
    ((congrArg (lastObj b) hψ).trans (lastObj_map b (ψ ≫ θ) a))]
  refine ((map_map_congr F _ _ (lastTransition b ψ (K.map θ.op a))
    (eqToHom (lastObj_map b θ a)) ?_ _).trans ?_).trans
    (NatTrans.naturality_apply (F.map (eqToHom (lastObj_map b θ a))) ψ.op
      (φ.val k (K.map θ.op a)))
  · have h1 := Functor.congr_hom (chain_map b θ a)
      (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l.len))))
    rw [lastTransition, h1]
    simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
    exact congrArg (eqToHom _ ≫ ·) (Category.comp_id _).symm
  · exact congrArg (fun z => (F.map (eqToHom (lastObj_map b θ a))).app (op l) z)
      (φ.compat ψ (K.map θ.op a))

/-- The simplex of the relative nerve that a family gives to a simplex. -/
def Family.simplex {b : K ⟶ nerve I} (φ : Family b F) {n : SimplexCategory} (a : K.obj (op n)) :
    RelativeNerveSimplex F n where
  chain := chainAt b a
  family _ θ := φ.component a θ
  compat _ _ ψ θ := φ.component_compat a ψ θ

/-- The map into the relative nerve that a family gives. -/
def Family.toHom {b : K ⟶ nerve I} (φ : Family b F) : K ⟶ relativeNerve F where
  app n := ↾fun a => φ.simplex (n := n.unop) a
  naturality n m f := ConcreteCategory.hom_ext _ _ fun a => by
    refine simplex_ext (chain_map b f.unop a) fun k θ => ?_
    have h : K.map θ.op (K.map f a) = K.map (θ ≫ f.unop).op a := by
      rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]
    refine ((map_map_apply F _ _ _).trans ?_).trans
      (φ.component_eq a (θ ≫ f.unop) h
        ((congrArg (lastObj b) h).trans (lastObj_map b (θ ≫ f.unop) a)))
    exact congrArg (fun g => (F.map g).app (op k) _) (eqToHom_trans _ _)

/-- The map that a family gives lies over `b`. -/
@[reassoc (attr := simp)]
theorem Family.toHom_proj {b : K ⟶ nerve I} (φ : Family b F) :
    φ.toHom ≫ Export.relativeNerve.proj F = b :=
  rfl

/-- The last component of a simplex of the relative nerve, moved along an equality of chains. -/
def lastValue {k : SimplexCategory} (s : RelativeNerveSimplex F k) {i : I}
    (h : s.chain.obj (Fin.last k.len) = i) : (F.obj i).obj (op k) :=
  (F.map (eqToHom h)).app (op k) (s.family k (𝟙 k))

/-- Last values moved along two equalities. -/
theorem map_eqToHom_lastValue {k : SimplexCategory} (s : RelativeNerveSimplex F k) {i j : I}
    (h : s.chain.obj (Fin.last k.len) = i) (e : i = j) :
    (F.map (eqToHom e)).app (op k) (lastValue s h) = lastValue s (h.trans e) := by
  subst e
  rw [eqToHom_refl, F.map_id]
  rfl

/-- The simplex that a map into the relative nerve assigns to a simplex. -/
def simplexAt (σ : K ⟶ relativeNerve F) {k : SimplexCategory} (a : K.obj (op k)) :
    RelativeNerveSimplex F k :=
  σ.app (op k) a

/-- A component of a simplex of the relative nerve is the last component of a face. -/
theorem family_eq_lastValue {n k : SimplexCategory} (s : RelativeNerveSimplex F n) (θ : k ⟶ n)
    (t : RelativeNerveSimplex F k) (ht : t = (relativeNerve F).map θ.op s)
    (h : t.chain.obj (Fin.last k.len) = s.chain.obj (θ.toOrderHom (Fin.last k.len))) :
    s.family k θ = lastValue t h := by
  subst ht
  refine eq_of_heq (HEq.trans ?_ (map_eqToHom_heq F h _).symm)
  exact congr_arg_heq (s.family k) (Category.id_comp θ).symm

/-- The chain of the simplex that a map over `b` assigns to a simplex. -/
theorem simplexAt_chain {b : K ⟶ nerve I} (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) {k : SimplexCategory} (a : K.obj (op k)) :
    (simplexAt σ a).chain = chainAt b a :=
  show (σ ≫ Export.relativeNerve.proj F).app (op k) a = b.app (op k) a from
    ConcreteCategory.congr_hom (NatTrans.congr_app h (op k)) a

/-- The family of a map into the relative nerve over `b`. -/
def Family.ofHom {b : K ⟶ nerve I} (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) : Family b F where
  val k a := lastValue (simplexAt σ a)
    (congrArg (fun c : ComposableArrows I k.len => c.obj (Fin.last _)) (simplexAt_chain σ h a))
  compat {k l} ψ a := by
    subst h
    have hσ : simplexAt σ (K.map ψ.op a) = (relativeNerve F).map ψ.op (simplexAt σ a) :=
      NatTrans.naturality_apply σ ψ.op a
    have hc := (simplexAt σ a).compat k l ψ (𝟙 k)
    rw [family_eq_lastValue (simplexAt σ a) (ψ ≫ 𝟙 k) (simplexAt σ (K.map ψ.op a))
      (hσ.trans (by rw [Category.comp_id]))
      (lastObj_map (σ ≫ Export.relativeNerve.proj F) ψ a)] at hc
    refine ((map_map_congr F _ _ _ _ ?_ _).trans hc).trans ?_
    · exact eqToHom_trans_assoc _ _ _
    · refine congrArg (fun z => (F.obj _).map ψ.op z) ?_
      change (simplexAt σ a).family k (𝟙 k) =
        (F.map (eqToHom rfl)).app (op k) ((simplexAt σ a).family k (𝟙 k))
      rw [eqToHom_refl, F.map_id]
      rfl

/-- A map into the relative nerve is given by its family. -/
theorem Family.toHom_ofHom {b : K ⟶ nerve I} (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) : (Family.ofHom σ h).toHom = σ := by
  ext n a
  refine simplex_ext (simplexAt_chain σ h a).symm fun k θ => ?_
  refine (congrArg (fun z => (F.map _).app (op k) z) (map_eqToHom_lastValue _ _ _)).trans ?_
  refine (map_eqToHom_lastValue _ _ _).trans ?_
  exact (family_eq_lastValue _ θ _ (NatTrans.naturality_apply σ θ.op a) _).symm

/-- Maps into the relative nerve over the same map to the nerve with equal families are equal. -/
theorem hom_ext {b : K ⟶ nerve I} {σ τ : K ⟶ relativeNerve F}
    (hσ : σ ≫ Export.relativeNerve.proj F = b) (hτ : τ ≫ Export.relativeNerve.proj F = b)
    (h : ∀ k a, (Family.ofHom σ hσ).val k a = (Family.ofHom τ hτ).val k a) : σ = τ := by
  rw [← Family.toHom_ofHom σ hσ, ← Family.toHom_ofHom τ hτ]
  exact congrArg Family.toHom (Family.ext (funext fun k => funext fun a => h k a))

end

end InfinityCat.Monadicity

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {K L : SSet.{u}}

/-- A transition moved along the equality of last objects is a morphism of the chain. -/
theorem lastTransition_eqToHom (b : K ⟶ nerve I) {n k l : SimplexCategory} (a : K.obj (op n))
    (ψ : l ⟶ k) (θ : k ⟶ n)
    (e : lastObj b (K.map ψ.op (K.map θ.op a)) =
      (chainAt b a).obj (θ.toOrderHom (ψ.toOrderHom (Fin.last l.len)))) :
    lastTransition b ψ (K.map θ.op a) ≫ eqToHom (lastObj_map b θ a) =
      eqToHom e ≫ (chainAt b a).map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))) := by
  have h1 := Functor.congr_hom (chain_map b θ a)
    (homOfLE (Fin.le_last (ψ.toOrderHom (Fin.last l.len))))
  rw [lastTransition, h1]
  simp only [eqToHom_trans_assoc, Category.assoc, eqToHom_trans]
  exact congrArg (eqToHom _ ≫ ·) (Category.comp_id _)

/-- Transitions compose to the transition of the composite operator. -/
theorem lastTransition_lastTransition (b : K ⟶ nerve I) {n k l : SimplexCategory}
    (a : K.obj (op n)) (ψ : l ⟶ k) (θ : k ⟶ n) :
    lastTransition b ψ (K.map θ.op a) ≫ lastTransition b θ a =
      eqToHom (congrArg (lastObj b)
        (show K.map ψ.op (K.map θ.op a) = K.map (ψ ≫ θ).op a by
          rw [op_comp, Functor.map_comp_apply])) ≫ lastTransition b (ψ ≫ θ) a := by
  have e : lastObj b (K.map ψ.op (K.map θ.op a)) =
      (chainAt b a).obj (θ.toOrderHom (ψ.toOrderHom (Fin.last l.len))) :=
    (lastObj_map b ψ _).trans (Functor.congr_obj (chain_map b θ a) _)
  have h3 := lastTransition_eqToHom b a ψ θ e
  conv_lhs => arg 2; unfold lastTransition
  rw [← Category.assoc, h3, Category.assoc, ← Functor.map_comp]
  unfold lastTransition
  rw [eqToHom_trans_assoc]
  rfl

/-- The simplex of a relative nerve moved by a natural transformation. -/
def mapSimplex (α : F ⟶ G) {n : SimplexCategory} (s : RelativeNerveSimplex F n) :
    RelativeNerveSimplex G n where
  chain := s.chain
  family k θ := (α.app _).app (op k) (s.family k θ)
  compat k l ψ θ := by
    refine Eq.trans ?_ (NatTrans.naturality_apply (α.app _) ψ.op (s.family k θ))
    rw [← s.compat k l ψ θ]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (α.naturality (s.chain.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last _))))) (op l))
      (s.family l (ψ ≫ θ))).symm

/-- The map of relative nerves given by a natural transformation. -/
def nerveMapNat (α : F ⟶ G) : relativeNerve F ⟶ relativeNerve G where
  app n := ↾fun s => mapSimplex α (n := n.unop) s
  naturality _ _ _ := rfl

@[reassoc (attr := simp)]
theorem nerveMapNat_proj (α : F ⟶ G) :
    nerveMapNat α ≫ Export.relativeNerve.proj G = Export.relativeNerve.proj F :=
  rfl

/-- The family of a composite with the map of a natural transformation. -/
theorem Family.ofHom_nerveMapNat {b : K ⟶ nerve I} (α : F ⟶ G) (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) (k : SimplexCategory) (a : K.obj (op k)) :
    (Family.ofHom (σ ≫ nerveMapNat α)
        ((Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (nerveMapNat_proj α)).trans h))).val k a =
      (α.app _).app (op k) ((Family.ofHom σ h).val k a) :=
  (congrArg (fun f => f.app (op k) ((simplexAt σ a).family k (𝟙 k)))
    (α.naturality (eqToHom (congrArg (fun c : ComposableArrows I k.len => c.obj (Fin.last _))
      (simplexAt_chain σ h a))))).symm

/-- The family of the map that a family gives is that family. -/
theorem Family.ofHom_toHom {b : K ⟶ nerve I} (φ : Family b F) :
    Family.ofHom φ.toHom φ.toHom_proj = φ := by
  refine Family.ext (funext fun k => funext fun a => ?_)
  refine (congrArg (fun z => (F.map _).app (op k) z)
    (φ.component_eq a (𝟙 k) (a' := a) ?_ rfl).symm).trans ?_
  · rw [op_id, K.map_id]
    rfl
  · exact (map_map_apply F _ _ _).trans ((congrArg (fun g => (F.map g).app (op k) _)
      (eqToHom_trans _ _)).trans (φ.val_congr rfl))

/-- The family of the restriction of a map. -/
theorem Family.ofHom_comp {b : K ⟶ nerve I} (σ : K ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) (g : L ⟶ K) (k : SimplexCategory)
    (a : L.obj (op k)) :
    (Family.ofHom (g ≫ σ) ((Category.assoc _ _ _).trans (congrArg (g ≫ ·) h))).val k a =
      (Family.ofHom σ h).val k (g.app (op k) a) :=
  rfl

section Last

variable {n : SimplexCategory} (b : stdSimplex.obj n ⟶ nerve I)

/-- The nondegenerate simplex of top dimension of a standard simplex. -/
abbrev topSimplex (n : SimplexCategory) : (stdSimplex.{u}.obj n).obj (op n) :=
  stdSimplex.objEquiv.symm (𝟙 n)

/-- A simplex of a standard simplex is the image of the top one. -/
theorem eq_map_topSimplex {k : SimplexCategory} (a : (stdSimplex.{u}.obj n).obj (op k)) :
    (stdSimplex.{u}.obj n).map (stdSimplex.objEquiv a).op (topSimplex n) = a := by
  apply stdSimplex.objEquiv.injective
  exact Category.comp_id (stdSimplex.objEquiv a)

/-- The morphism to the last object of the chain of the standard simplex. -/
def toLast {k : SimplexCategory} (a : (stdSimplex.{u}.obj n).obj (op k)) :
    lastObj b a ⟶ lastObj b (topSimplex n) :=
  eqToHom (congrArg (lastObj b) (eq_map_topSimplex a).symm) ≫
    lastTransition b (stdSimplex.objEquiv a) (topSimplex n)

/-- The morphism to the last object is the transition of any operator giving the simplex. -/
theorem toLast_eq {k : SimplexCategory} (a : (stdSimplex.{u}.obj n).obj (op k)) (f : k ⟶ n)
    (h : a = (stdSimplex.{u}.obj n).map f.op (topSimplex n)) :
    toLast b a = eqToHom (congrArg (lastObj b) h) ≫ lastTransition b f (topSimplex n) := by
  subst h
  have hf : stdSimplex.objEquiv ((stdSimplex.{u}.obj n).map f.op (topSimplex n)) = f :=
    Category.comp_id f
  have key : ∀ (g : k ⟶ n) (_ : g = f)
      (e : (stdSimplex.{u}.obj n).map f.op (topSimplex n) =
        (stdSimplex.{u}.obj n).map g.op (topSimplex n)),
      eqToHom (congrArg (lastObj b) e) ≫ lastTransition b g (topSimplex n) =
        eqToHom rfl ≫ lastTransition b f (topSimplex n) := by
    rintro g rfl e
    rfl
  exact key _ hf (eq_map_topSimplex _).symm

/-- The morphisms to the last object commute with the transitions. -/
theorem lastTransition_toLast {k l : SimplexCategory} (ψ : l ⟶ k)
    (a : (stdSimplex.{u}.obj n).obj (op k)) :
    lastTransition b ψ a ≫ toLast b a = toLast b ((stdSimplex.{u}.obj n).map ψ.op a) := by
  obtain ⟨f, rfl⟩ : ∃ f : k ⟶ n, (stdSimplex.{u}.obj n).map f.op (topSimplex n) = a :=
    ⟨_, eq_map_topSimplex a⟩
  rw [toLast_eq b _ f rfl, toLast_eq b _ (ψ ≫ f) (by rw [op_comp, Functor.map_comp_apply]),
    eqToHom_refl, Category.id_comp, lastTransition_lastTransition]

/-- The morphism to the last object is invertible at simplices through the last vertex. -/
theorem isIso_toLast {k : SimplexCategory} (a : (stdSimplex.{u}.obj n).obj (op k))
    (ha : (stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last n.len) :
    IsIso (toLast b a) := by
  have : ∀ (i : Fin (n.len + 1)) (h : i ≤ Fin.last n.len), i = Fin.last n.len →
      IsIso ((chainAt b (topSimplex n)).map (homOfLE h)) := by
    rintro i h rfl
    rw [show homOfLE h = 𝟙 _ from Subsingleton.elim _ _]
    exact (chainAt b (topSimplex n)).map_id _ ▸ inferInstance
  have := this _ (Fin.le_last _) ha
  unfold toLast lastTransition
  infer_instance

end Last

variable {n : SimplexCategory}

/-- The values of a family, moved by morphisms out of the last objects that commute with the
transitions, commute with operators. -/
theorem Family.map_val_natural {c : K ⟶ nerve I} (φ : Family c F) {k l : SimplexCategory}
    (f : l ⟶ k) (a : K.obj (op k)) {j : I} (t : lastObj c a ⟶ j)
    (t' : lastObj c (K.map f.op a) ⟶ j) (w : lastTransition c f a ≫ t = t') :
    (F.map t').app (op l) (φ.val l (K.map f.op a)) =
      (F.obj j).map f.op ((F.map t).app (op k) (φ.val k a)) := by
  subst w
  rw [← map_map_apply, φ.compat f a]
  exact NatTrans.naturality_apply (F.map t) f.op (φ.val k a)

/-- The morphisms to the last object along a map to a standard simplex commute with the
transitions. -/
theorem lastTransition_toLast_app (b : stdSimplex.obj n ⟶ nerve I) {A : SSet.{u}}
    (g : A ⟶ stdSimplex.obj n) {k l : SimplexCategory} (f : l ⟶ k) (a : A.obj (op k)) :
    (lastTransition (g ≫ b) f a ≫ toLast b (g.app (op k) a) :
        lastObj (g ≫ b) (A.map f.op a) ⟶ lastObj b (topSimplex n)) =
      toLast b (g.app (op l) (A.map f.op a)) := by
  have key : ∀ (x y : (stdSimplex.{u}.obj n).obj (op l)) (e : x = y),
      toLast b x = eqToHom (congrArg (lastObj b) e) ≫ toLast b y := by
    rintro x y rfl
    rw [eqToHom_refl, Category.id_comp]
  refine Eq.trans ?_ (key _ _ (NatTrans.naturality_apply g f.op a)).symm
  rw [← lastTransition_toLast b f (g.app (op k) a), ← Category.assoc]
  refine congrArg (· ≫ toLast b (g.app (op k) a)) ?_
  exact (eqToHom_trans_assoc _ _ _).symm

/-- A map into a relative nerve over a standard simplex, pushed to the value at the last object
of the chain. -/
def pushLast (b : stdSimplex.obj n ⟶ nerve I) {A : SSet.{u}} (g : A ⟶ stdSimplex.obj n)
    (σ : A ⟶ relativeNerve F) (h : σ ≫ Export.relativeNerve.proj F = g ≫ b) :
    A ⟶ F.obj (lastObj b (topSimplex n)) where
  app k := ↾fun a => (F.map (toLast b (g.app (op k.unop) a))).app (op k.unop)
    ((Family.ofHom σ h).val k.unop a)
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun a =>
    (Family.ofHom σ h).map_val_natural f.unop a _ _ (lastTransition_toLast_app b g f.unop a)

/-- The values of a map pushed to the last value. -/
theorem pushLast_app (b : stdSimplex.obj n ⟶ nerve I) {A : SSet.{u}} (g : A ⟶ stdSimplex.obj n)
    (σ : A ⟶ relativeNerve F) (h : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    (k : SimplexCategory) (a : A.obj (op k)) :
    (pushLast b g σ h).app (op k) a =
      (F.map (toLast b (g.app (op k) a))).app (op k) ((Family.ofHom σ h).val k a) :=
  rfl

/-- Pushing to the last value commutes with the map of a natural transformation. -/
theorem pushLast_nerveMapNat (α : F ⟶ G) (b : stdSimplex.obj n ⟶ nerve I) {A : SSet.{u}}
    (g : A ⟶ stdSimplex.obj n) (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    (h' : (σ ≫ nerveMapNat α) ≫ Export.relativeNerve.proj G = g ≫ b) :
    pushLast b g (σ ≫ nerveMapNat α) h' = pushLast b g σ h ≫ α.app _ := by
  ext k a
  exact (congrArg ((G.map (toLast b (g.app k a))).app k)
    (Family.ofHom_nerveMapNat α σ h k.unop a)).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app (α.naturality (toLast b (g.app k a))) k)
      ((Family.ofHom σ h).val k.unop a)).symm

/-- Pushing to the last value commutes with restriction. -/
theorem comp_pushLast (b : stdSimplex.obj n ⟶ nerve I) {A B : SSet.{u}} (i : B ⟶ A)
    (g : A ⟶ stdSimplex.obj n) (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    (h' : (i ≫ σ) ≫ Export.relativeNerve.proj F = (i ≫ g) ≫ b) :
    pushLast b (i ≫ g) (i ≫ σ) h' = i ≫ pushLast b g σ h :=
  rfl

variable (b : stdSimplex.obj n ⟶ nerve I) {A : (stdSimplex.obj n).Subcomplex}

/-- **Extension through simplices over the last vertex.** Let `g : K ⟶ Δ[n]` send the last vertex
of every simplex outside the subcomplex `B` to the last vertex.  A map from `B` to a relative
nerve over a chain extends to `K` over the chain, with any extension of its image in the value at
the last object as image there. -/
theorem exists_extension_over_last {K : SSet.{u}} (g : K ⟶ stdSimplex.obj n) {B : K.Subcomplex}
    (hB : ∀ (k : SimplexCategory) (a : K.obj (op k)), a ∉ B.obj (op k) →
      (stdSimplex.objEquiv (g.app (op k) a)).toOrderHom (Fin.last k.len) = Fin.last n.len)
    (σ : (B : SSet.{u}) ⟶ relativeNerve F)
    (hσ : σ ≫ Export.relativeNerve.proj F = (B.ι ≫ g) ≫ b)
    (l : K ⟶ F.obj (lastObj b (topSimplex n))) (hl : B.ι ≫ l = pushLast b (B.ι ≫ g) σ hσ) :
    ∃ (L : K ⟶ relativeNerve F) (hL : L ≫ Export.relativeNerve.proj F = g ≫ b),
      B.ι ≫ L = σ ∧ pushLast b g L hL = l := by
  classical
  let t : ∀ (k : SimplexCategory) (a : K.obj (op k)),
      lastObj (g ≫ b) a ⟶ lastObj b (topSimplex n) :=
    fun k a => toLast b (g.app (op k) a)
  let v : ∀ (k : SimplexCategory) (a : K.obj (op k)),
      (F.obj (lastObj (g ≫ b) a)).obj (op k) := fun k a =>
    if h : a ∈ B.obj (op k) then (Family.ofHom σ hσ).val k ⟨a, h⟩
    else
      have : IsIso (t k a) := isIso_toLast b (g.app (op k) a) (hB k a h)
      (F.map (inv (t k a))).app (op k) (l.app (op k) a)
  have hv₁ : ∀ (k : SimplexCategory) (a : B.obj (op k)),
      v k a.1 = (Family.ofHom σ hσ).val k a := fun k a => dif_pos a.2
  have hv : ∀ (k : SimplexCategory) (a : K.obj (op k)),
      (F.map (t k a)).app (op k) (v k a) = l.app (op k) a := by
    intro k a
    by_cases h : a ∈ B.obj (op k)
    · have e₁ : l.app (op k) a = (pushLast b (B.ι ≫ g) σ hσ).app (op k) ⟨a, h⟩ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hl (op k)) ⟨a, h⟩
      exact ((congrArg ((F.map (t k a)).app (op k)) (hv₁ k ⟨a, h⟩)).trans
        (pushLast_app b (B.ι ≫ g) σ hσ k ⟨a, h⟩).symm).trans e₁.symm
    · have : IsIso (t k a) := isIso_toLast b (g.app (op k) a) (hB k a h)
      rw [show v k a = _ from dif_neg h]
      refine (map_map_apply F _ _ _).trans ?_
      exact (congrArg (fun f => (F.map f).app (op k) (l.app (op k) a))
        (IsIso.inv_hom_id (t k a))).trans (by rw [F.map_id]; rfl)
  let φ : Family (g ≫ b) F :=
    { val := v
      compat := fun {k l'} ψ a => by
        by_cases h : a ∈ B.obj (op k)
        · refine (congrArg _ (hv₁ l' ⟨_, B.map ψ.op h⟩)).trans ?_
          exact ((Family.ofHom σ hσ).compat ψ ⟨a, h⟩).trans (congrArg _ (hv₁ k ⟨a, h⟩).symm)
        · have : IsIso (t k a) := isIso_toLast b (g.app (op k) a) (hB k a h)
          have hi : Function.Injective ((F.map (t k a)).app (op l')) := by
            intro x y hxy
            have e := congrArg (fun z => (F.map (inv (t k a))).app (op l') z) hxy
            simp only [map_map_apply, IsIso.hom_inv_id, F.map_id] at e
            exact e
          apply hi
          rw [map_map_apply, lastTransition_toLast_app b g ψ a,
            NatTrans.naturality_apply (F.map (t k a)) ψ.op, hv]
          exact (NatTrans.naturality_apply l ψ.op a).trans (congrArg _ (hv k a).symm) }
  refine ⟨φ.toHom, φ.toHom_proj, ?_, ?_⟩
  · refine hom_ext (b := (B.ι ≫ g) ≫ b) ((Category.assoc _ _ _).trans
      ((congrArg (B.ι ≫ ·) φ.toHom_proj).trans (Category.assoc _ _ _).symm)) hσ fun k a => ?_
    refine (Family.ofHom_comp φ.toHom φ.toHom_proj B.ι k a).trans ?_
    rw [φ.ofHom_toHom]
    exact hv₁ k a
  · ext k a
    refine (congrArg ((F.map _).app k) ?_).trans (hv k.unop a)
    exact congrArg (fun ψ : Family (g ≫ b) F => ψ.val k.unop a) φ.ofHom_toHom

/-- **Extension through simplices that contain the last vertex.** Let every simplex of `Δ[n]`
outside `A` contain the last vertex.  A map from `A` to a relative nerve over a chain extends to
`Δ[n]` over the chain, with any extension of its image in the value at the last object as image
there. -/
theorem exists_extension_of_last
    (hA : ∀ (k : SimplexCategory) (a : (stdSimplex.{u}.obj n).obj (op k)), a ∉ A.obj (op k) →
      (stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last n.len)
    (σ : (A : SSet.{u}) ⟶ relativeNerve F) (hσ : σ ≫ Export.relativeNerve.proj F = A.ι ≫ b)
    (l : stdSimplex.obj n ⟶ F.obj (lastObj b (topSimplex n)))
    (hl : A.ι ≫ l = pushLast b A.ι σ hσ) :
    ∃ (L : stdSimplex.obj n ⟶ relativeNerve F)
      (hL : L ≫ Export.relativeNerve.proj F = 𝟙 _ ≫ b),
      A.ι ≫ L = σ ∧ pushLast b (𝟙 _) L hL = l :=
  exists_extension_over_last b (𝟙 _) hA σ
    (hσ.trans (congrArg (· ≫ b) (Category.comp_id A.ι).symm)) l hl

/-- **Lifting through simplices over the last vertex.** A lifting problem for the map of relative
nerves of `α` over `g : K ⟶ Δ[n]`, whose simplices outside `B` end over the last vertex, has a
solution with any solution of the problem at the last object of the chain as image there. -/
theorem exists_lift_over_last (α : F ⟶ G) {K : SSet.{u}} (g : K ⟶ stdSimplex.obj n)
    {B : K.Subcomplex}
    (hB : ∀ (k : SimplexCategory) (a : K.obj (op k)), a ∉ B.obj (op k) →
      (stdSimplex.objEquiv (g.app (op k) a)).toOrderHom (Fin.last k.len) = Fin.last n.len)
    (σ : (B : SSet.{u}) ⟶ relativeNerve F) (τ : K ⟶ relativeNerve G)
    (hτ : τ ≫ Export.relativeNerve.proj G = g ≫ b)
    (hσ : σ ≫ Export.relativeNerve.proj F = (B.ι ≫ g) ≫ b)
    (w : σ ≫ nerveMapNat α = B.ι ≫ τ)
    (l : K ⟶ F.obj (lastObj b (topSimplex n)))
    (hl : B.ι ≫ l = pushLast b (B.ι ≫ g) σ hσ) (hlα : l ≫ α.app _ = pushLast b g τ hτ) :
    ∃ (L : K ⟶ relativeNerve F) (hL : L ≫ Export.relativeNerve.proj F = g ≫ b),
      B.ι ≫ L = σ ∧ L ≫ nerveMapNat α = τ ∧ pushLast b g L hL = l := by
  obtain ⟨L, hL, hLA, hLl⟩ := exists_extension_over_last b g hB σ hσ l hl
  have hLα : (L ≫ nerveMapNat α) ≫ Export.relativeNerve.proj G = g ≫ b := by
    rw [Category.assoc, nerveMapNat_proj, hL]
  refine ⟨L, hL, hLA, hom_ext hLα hτ fun k a => ?_, hLl⟩
  by_cases h : a ∈ B.obj (op k)
  · have e : (B.ι ≫ L) ≫ nerveMapNat α = B.ι ≫ τ := by rw [hLA, w]
    have e' : B.ι ≫ L ≫ nerveMapNat α = B.ι ≫ τ := (Category.assoc _ _ _).symm.trans e
    refine (Family.ofHom_comp (L ≫ nerveMapNat α) hLα B.ι k ⟨a, h⟩).symm.trans ?_
    refine Eq.trans ?_ (Family.ofHom_comp τ hτ B.ι k ⟨a, h⟩)
    simp only [e']
  · let t : lastObj (g ≫ b) a ⟶ lastObj b (topSimplex n) := toLast b (g.app (op k) a)
    have : IsIso t := isIso_toLast b (g.app (op k) a) (hB k a h)
    have hinj : Function.Injective ((G.map t).app (op k)) := by
      intro x y hxy
      have e := congrArg (fun z => (G.map (inv t)).app (op k) z) hxy
      simp only [map_map_apply, IsIso.hom_inv_id, G.map_id] at e
      exact e
    apply hinj
    have e := (pushLast_nerveMapNat α b g L hL hLα).trans
      ((congrArg (fun φ => φ ≫ α.app (lastObj b (topSimplex n))) hLl).trans hlα)
    have e' := ConcreteCategory.congr_hom (NatTrans.congr_app e (op k)) a
    rw [pushLast_app, pushLast_app] at e'
    exact e' 

/-- **Lifting through simplices that contain the last vertex.** A lifting problem for the map of
relative nerves of `α` against `A` has a solution when the problem it gives for the component of
`α` at the last object of the chain has one. -/
theorem exists_lift_of_last (α : F ⟶ G)
    (hA : ∀ (k : SimplexCategory) (a : (stdSimplex.{u}.obj n).obj (op k)), a ∉ A.obj (op k) →
      (stdSimplex.objEquiv a).toOrderHom (Fin.last k.len) = Fin.last n.len)
    (σ : (A : SSet.{u}) ⟶ relativeNerve F) (τ : stdSimplex.obj n ⟶ relativeNerve G)
    (hτ : τ ≫ Export.relativeNerve.proj G = 𝟙 _ ≫ b)
    (hσ : σ ≫ Export.relativeNerve.proj F = A.ι ≫ b)
    (w : σ ≫ nerveMapNat α = A.ι ≫ τ)
    (l : stdSimplex.obj n ⟶ F.obj (lastObj b (topSimplex n)))
    (hl : A.ι ≫ l = pushLast b A.ι σ hσ) (hlα : l ≫ α.app _ = pushLast b (𝟙 _) τ hτ) :
    ∃ L : stdSimplex.obj n ⟶ relativeNerve F, A.ι ≫ L = σ ∧ L ≫ nerveMapNat α = τ := by
  obtain ⟨L, -, hLA, hLα, -⟩ := exists_lift_over_last b α (𝟙 _) hA σ τ hτ
    (hσ.trans (congrArg (· ≫ b) (Category.comp_id A.ι).symm)) w l hl hlα
  exact ⟨L, hLA, hLα⟩

end

end InfinityCat.Monadicity
