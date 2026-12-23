import Canon.Lemmas.HigherCat.LocallyTrivial
import Canon.Lemmas.HigherFusion.Ribbon.Strata.RigidSquare
import Canon.Lemmas.HigherFusion.Ribbon.Strata.VertexIso

/-!
# Bundles over the simplex and their fibres over the vertices

Restriction to the vertices takes bundles over the simplex, with all their isomorphisms, to families
of regions. If these families are locally trivial, then the bundles with fibres in a family over a
simplex are a product: they are carried along isomorphisms of the family with a constant one. So the
restriction is sharp, and the bundles whose isomorphisms are the identity over the vertices, which
are its strict fibres, are its homotopy fibres too.

## Main definitions

* `HigherFusion.Region.modelMap`: the bundles with fibres in a family over a simplex as a product.

## Main results

* `HigherFusion.Region.isSharp_toVertexObjects`
* `HigherFusion.Region.isFullyFaithfulAt_rigidBundlesι`
-/

open CategoryTheory Simplicial Opposite HigherBord MonoidalCategory CartesianMonoidalCategory
open CobordismProgram.Bisimplicial HigherCat
open CobordismSingularities.Pullback (isHomotopyPullback_flip_iff)

noncomputable section

namespace HigherFusion.Region

open ParameterSpace (cube simplex IsSmooth)

variable {O : SSet.{0}} {V : O ⟶ regions} {m n : ℕ}

/-- The constant family of regions over a simplex. -/
abbrev constant (C : Region (simplex 0)) (p : ℕ) : Region (simplex p) :=
  C.pull (simplexMap (OrderHom.const _ 0))

/-- Constant families pull back to constant families. -/
theorem constant_pull (C : Region (simplex 0)) {p q : ℕ} (α : Fin (q + 1) →o Fin (p + 1)) :
    (constant C p).pull (simplexMap α) = constant C q :=
  congrArg C.pull (simplexMap_comp (OrderHom.const _ 0) α).symm

/-- The rigid isomorphisms of bundles with constant fibres. -/
def constantBundles (C : Fin (n + 1) → Region (simplex 0)) :
    (diag.obj ((rigidBundles (𝟙 regions)).obj (op ⦋n⦌))).Subcomplex where
  obj L := {c | ∀ a j, c.1.label a j = constant (C j) L.unop.len}
  map f _ hc a j := (congrArg (fun R => Region.pull R (simplexMap f.unop.toOrderHom))
    (hc (f.unop.toOrderHom a) j)).trans (constant_pull (C j) f.unop.toOrderHom)

/-- Chains carried along isomorphisms pulled back along equal maps. -/
theorem BundleChain.fibreConj_pullIso_congr {P Q : ParameterSpace} {q : ℕ} (c : BundleChain P q n)
    {D D' : Fin (q + 1) → Fin (n + 1) → Region Q} (e : ∀ a j, D a j ≅ D' a j)
    {g g' : P.Point → Q.Point} (h : g = g') (hg : IsSmooth g)
    (hc : ∀ a, (c.bundle a).fibre = fun j => (D a j).pull g) :
    c.fibreConj (fun a j => pullIso (e a j) g hg) hc =
      c.fibreConj (fun a j => pullIso (e a j) g' (h ▸ hg)) (h ▸ hc) := by
  subst h
  rfl

namespace BundleChain

variable {P : ParameterSpace} {q : ℕ} (c : BundleChain P q n) {D : Fin (n + 1) → Region P}
  {D' : Fin (q + 1) → Fin (n + 1) → Region P} (e : ∀ a j, D j ≅ D' a j)

/-- The isomorphisms over the vertices of a rigid chain carried along isomorphisms of the fibres. -/
theorem fibreConj_iso_vertex (h : ∀ a, (c.bundle a).fibre = D) (hc : c.IsRigid) (a b : Fin (q + 1))
    (j : Fin (n + 1)) {x : P.Space} (hx : x ∈ (D' a j).space) :
    (c.fibreConj e h).iso a b j (x.1, x.2, 1) = Map.ψ ((e a j).inv ≫ (e b j).hom) x ∧
      ∀ t, (c.fibreConj e h).isoFrame a b j (x.1, x.2, 1) t =
        Map.frame ((e a j).inv ≫ (e b j).hom) x t := by
  have hx' : (x.1, x.2, (1 : Fin j → ℝ)) ∈ (c.bundle a).fibreSet (e a) j :=
    (c.fibreConj e h).vertex_mem a j hx
  have h₁ := c.fibreConj_iso e h b hx'
  have hy := mem_iso (e a j).symm hx
  have h₂ := hc.iso a b j (Map.ψ (e a j).inv x, x.2) (h a ▸ hy)
  have hxU : x ∈ Map.compSet (e a j).inv (e b j).hom :=
    ⟨(U_iso (e a j).symm).ge hx, (U_iso (e b j)).ge hy⟩
  dsimp only at h₁ h₂
  rw [h₂.1] at h₁
  refine ⟨h₁.1.trans (Map.comp_ψ _ _ hxU).symm, fun t => (h₁.2 t).trans ?_⟩
  rw [h₂.2, one_mul]
  exact (Map.comp_frame _ _ hxU t).symm

/-- A chain that is the composite of isomorphisms of the fibres over the vertices becomes rigid when
it is carried back along them. -/
theorem isRigid_fibreConj_symm (h : ∀ a, (c.bundle a).fibre = D' a)
    (hv : ∀ a b j, ∀ x ∈ (D' a j).space, c.iso a b j (x.1, x.2, 1) =
      Map.ψ ((e a j).inv ≫ (e b j).hom) x ∧ ∀ t, c.isoFrame a b j (x.1, x.2, 1) t =
        Map.frame ((e a j).inv ≫ (e b j).hom) x t) :
    (c.fibreConj (fun a j => (e a j).symm) h).IsRigid where
  fibre _ _ := rfl
  iso a b j x hx := by
    have hx' : (x.1, x.2, (1 : Fin j → ℝ)) ∈ (c.bundle a).fibreSet (fun j => (e a j).symm) j :=
      (c.fibreConj (fun a j => (e a j).symm) h).vertex_mem a j hx
    have h₁ := c.fibreConj_iso (fun a j => (e a j).symm) h b hx'
    have hy := mem_iso (e a j) hx
    have h₂ := hv a b j _ hy
    have h₃ := inv_hom_iso (e a j) hx
    have h₄ := inv_hom_iso (e b j) hx
    have hyU : (Map.ψ (e a j).hom x, x.2) ∈ Map.compSet (e a j).inv (e b j).hom :=
      ⟨(U_iso (e a j).symm).ge hy, (U_iso (e b j)).ge (mem_iso (e a j).symm hy)⟩
    have h₅ := (Map.comp_ψ _ _ hyU).trans (congrArg (fun y => Map.ψ (e b j).hom (y, x.2)) h₃.1)
    have h₆ := fun t => (Map.comp_frame _ _ hyU t).trans (congrArg (fun y =>
      Map.frame (e b j).hom (y, x.2) t * Map.frame (e a j).inv (Map.ψ (e a j).hom x, x.2) t) h₃.1)
    dsimp only [Iso.symm_inv, Iso.symm_hom] at h₁ h₂
    rw [h₂.1] at h₁
    refine ⟨h₁.1.trans ((congrArg (fun y => Map.ψ (e b j).inv (y, x.2)) h₅).trans h₄.1),
      fun t => (h₁.2 t).trans ?_⟩
    have key (A B E F : Matrix (Fin 3) (Fin 3) ℝ) (h : A * B = 1) (h' : E * F = 1) :
        A * (B * E * F) = 1 := by
      rw [mul_assoc, h', mul_one, h]
    refine Eq.trans ?_ (key _ _ _ _ (h₄.2 t) (h₃.2 t))
    exact congrArg₂ (· * ·) (congrArg (fun y => Map.frame (e b j).inv (y, x.2) t) h₅)
      (congrArg (· * _) ((h₂.2 t).trans (h₆ t)))

/-- The isomorphisms of the restriction to a vertex. -/
theorem reindex_vertex (v : Fin (n + 1)) (a b : Fin (q + 1)) {x : P.Space}
    (hx : x ∈ ((c.bundle a).fibre v).space) :
    (c.reindex (toVertexHom v)).iso a b 0 (x.1, x.2, 1) = c.iso a b v (x.1, x.2, 1) ∧
      (c.reindex (toVertexHom v)).isoFrame a b 0 (x.1, x.2, 1) =
        c.isoFrame a b v (x.1, x.2, 1) := by
  have h := c.reindexIso_of_mem (toVertexHom v) a b (j := 0) (x := (x.1, x.2, 1))
    ((c.reindex (toVertexHom v)).vertex_mem a 0 hx)
  have e : SimplexBundle.unzipPoint (toVertexHom v) 0 (x.1, x.2, 1) = (x.1, x.2, 1) :=
    Prod.ext rfl (Prod.ext rfl (unzipMap_one _ 0))
  rwa [e] at h

/-- Chains that become equal when they are carried along isomorphisms of the fibres are equal. -/
theorem fibreConj_injective {D : Fin (q + 1) → Fin (n + 1) → Region P} (e : ∀ a j, D a j ≅ D' a j)
    {c d : BundleChain P q n} {h : ∀ a, (c.bundle a).fibre = D a}
    {h' : ∀ a, (d.bundle a).fibre = D a} (H : c.fibreConj e h = d.fibreConj e h') : c = d := by
  have key {u u' : BundleChain P q n} (hu : ∀ a, (u.bundle a).fibre = D' a)
      (hu' : ∀ a, (u'.bundle a).fibre = D' a) (H : u = u') :
      u.fibreConj (fun a j => (e a j).symm) hu = u'.fibreConj (fun a j => (e a j).symm) hu' := by
    subst H
    rfl
  exact (c.fibreConj_symm e h).symm.trans
    ((key (fun _ => rfl) (fun _ => rfl) H).trans (d.fibreConj_symm e h'))

end BundleChain

section Model

variable (β : Fin (n + 1) → LabelledChain V m 0 (op ⦋m⦌)) {C : Fin (n + 1) → Region (simplex 0)}
  (K : ∀ a j, constant (C j) m ≅ ((β j).chain.bundle a).fibre 0) {L L' : SimplexCategoryᵒᵖ}

/-- The isomorphisms of the fibres pulled back along an operator. -/
def fibreIso (α : L.unop ⟶ ⦋m⦌) (a : Fin (L.unop.len + 1)) (j : Fin (n + 1)) :
    (constant (C j) m).pull (simplexMap α.toOrderHom) ≅
      (((β j).chain.bundle (α.toOrderHom a)).fibre 0).pull (simplexMap α.toOrderHom) :=
  pullIso (K (α.toOrderHom a) j) (simplexMap α.toOrderHom) (isSmooth_simplexMap _)

/-- The chain with given isomorphisms of the fibres over the vertices that a rigid chain of bundles
with constant fibres gives. -/
def model (α : L.unop ⟶ ⦋m⦌) (c : LabelledChain (𝟙 regions) L.unop.len n L)
    (hc : ∀ a j, c.label a j = constant (C j) L.unop.len) : LabelledChain V L.unop.len n L where
  label a j := O.map α.op ((β j).label (α.toOrderHom a) 0)
  chain := c.chain.fibreConj (fibreIso β K α) fun a => funext fun j =>
    (c.fibre a j).trans ((hc a j).trans (constant_pull (C j) α.toOrderHom).symm)
  fibre a j := (congrArg (fun R => R.pull (simplexMap α.toOrderHom))
    ((β j).fibre (α.toOrderHom a) 0)).trans
      (ConcreteCategory.congr_hom (V.naturality α.op) ((β j).label (α.toOrderHom a) 0)).symm

/-- The chains are natural in the parameters. -/
theorem model_restrict (f : L ⟶ L') (α : L.unop ⟶ ⦋m⦌)
    (c : LabelledChain (𝟙 regions) L.unop.len n L)
    (hc : ∀ a j, c.label a j = constant (C j) L.unop.len)
    (hc' : ∀ a j, ((c.select f.unop.toOrderHom).restrict f).label a j =
      constant (C j) L'.unop.len) :
    model β K (f.unop ≫ α) ((c.select f.unop.toOrderHom).restrict f) hc' =
      ((model β K α c hc).select f.unop.toOrderHom).restrict f := by
  refine LabelledChain.ext (funext fun a => funext fun j =>
    ConcreteCategory.congr_hom (O.map_comp α.op f)
      ((β j).label (α.toOrderHom (f.unop.toOrderHom a)) 0)) ?_
  exact BundleChain.fibreConj_pullIso_congr _
    (fun a j => K (α.toOrderHom (f.unop.toOrderHom a)) j)
    (simplexMap_comp α.toOrderHom f.unop.toOrderHom) (isSmooth_simplexMap _) _

/-- The chains that rigid chains with constant fibres give, in families. -/
def modelMap : (constantBundles C : SSet.{0}) ⊗ Δ[m] ⟶ (bundles V ⋙ diag).obj (op ⦋n⦌) where
  app _ := TypeCat.ofHom fun z => model β K (SSet.stdSimplex.objEquiv z.2) z.1.1.1 z.1.2
  naturality L L' f := by
    ext z : 3
    exact model_restrict β K f (SSet.stdSimplex.objEquiv z.2) z.1.1.1 z.1.2
      ((constantBundles C).map f z.1.2)

variable (hK : ∀ a b j, (K a j).inv ≫ (K b j).hom = (β j).chain.vertexMap a b 0)

include hK in
/-- The isomorphisms of the fibres of a model. -/
theorem fibreIso_comp (α : L.unop ⟶ ⦋m⦌) (a b : Fin (L.unop.len + 1)) (v : Fin (n + 1))
    (x : (simplex L.unop.len).Space) :
    Map.ψ ((fibreIso β K α a v).inv ≫ (fibreIso β K α b v).hom) x =
        (β v).chain.iso (α.toOrderHom a) (α.toOrderHom b) 0
          (x.1, simplexMap α.toOrderHom x.2, 1) ∧
      Map.frame ((fibreIso β K α a v).inv ≫ (fibreIso β K α b v).hom) x =
        (β v).chain.isoFrame (α.toOrderHom a) (α.toOrderHom b) 0
          (x.1, simplexMap α.toOrderHom x.2, 1) := by
  have h := hK (α.toOrderHom a) (α.toOrderHom b) v
  exact ⟨congrArg (fun f => Map.ψ f (x.1, simplexMap α.toOrderHom x.2)) h,
    congrArg (fun f => Map.frame f (x.1, simplexMap α.toOrderHom x.2)) h⟩

include hK in
/-- The restrictions of a model to the vertices. -/
theorem model_reindex (α : L.unop ⟶ ⦋m⦌) (c : LabelledChain (𝟙 regions) L.unop.len n L)
    (hr : c.IsRigid) (hc : ∀ a j, c.label a j = constant (C j) L.unop.len) (v : Fin (n + 1)) :
    (model β K α c hc).reindex (toVertexHom v) =
      ((β v).select α.toOrderHom).restrict α.op := by
  have h0 : ∀ j : Fin (0 + 1), 0 = j := fun j => Subsingleton.elim (α := Fin 1) 0 j
  refine LabelledChain.ext (funext fun a => funext fun j => ?_) (BundleChain.ext_vertex
    (fun a => funext fun j => ?_) fun a b j x hx => ?_)
  · obtain rfl := h0 j
    rfl
  · obtain rfl := h0 j
    rfl
  · obtain rfl := h0 j
    have h₁ := (model β K α c hc).chain.reindex_vertex v a b hx
    have h₂ := c.chain.fibreConj_iso_vertex (fibreIso β K α) (fun a => funext fun j =>
      (c.fibre a j).trans ((hc a j).trans (constant_pull (C j) α.toOrderHom).symm)) hr.2 a b v hx
    have h₃ := fibreIso_comp β K hK α a b v x
    exact ⟨h₁.1.trans (h₂.1.trans h₃.1), funext fun t =>
      (congrFun h₁.2 t).trans ((h₂.2 t).trans (congrFun h₃.2 t))⟩

include hK in
/-- The chains with given isomorphisms of the fibres over the vertices are those that rigid chains
of bundles with constant fibres give. -/
theorem isPullback_modelMap : IsPullback (modelMap β K) (snd _ Δ[m])
    ((toVertexObjects (bundles V ⋙ diag)).app (op ⦋n⦌)) (SSet.yonedaEquiv.symm β) := by
  refine .of_forall_isPullback_app fun L => (Limits.Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · exact ConcreteCategory.hom_ext _ _ fun z => funext fun v =>
      model_reindex β K hK (SSet.stdSimplex.objEquiv z.2) z.1.1.1 z.1.1.2 z.1.2 v
  · rintro ⟨c, x⟩ ⟨c', x'⟩ ⟨h, h'⟩
    obtain rfl : x = x' := h'
    refine Prod.ext (Subtype.ext (Subtype.ext (LabelledChain.ext ?_ ?_))) rfl
    · exact funext fun a => funext fun j => (c.2 a j).trans (c'.2 a j).symm
    · exact BundleChain.fibreConj_injective _ (congrArg LabelledChain.chain h)
  · intro y x h
    let α : L.unop ⟶ ⦋m⦌ := SSet.stdSimplex.objEquiv x
    let y' : LabelledChain V L.unop.len n L := y
    have hv : ∀ v, y'.reindex (toVertexHom v) = ((β v).select α.toOrderHom).restrict α.op :=
      congrFun h
    have hf : ∀ a, (y'.chain.bundle a).fibre = fun v =>
        (((β v).chain.bundle (α.toOrderHom a)).fibre 0).pull (simplexMap α.toOrderHom) := fun a =>
      funext fun v => congrArg (fun c => (c.chain.bundle a).fibre 0) (hv v)
    have hr : (y'.chain.fibreConj (fun a j => (fibreIso β K α a j).symm) hf).IsRigid := by
      refine y'.chain.isRigid_fibreConj_symm (fibreIso β K α) hf fun a b v x hx => ?_
      have h₁ := y'.chain.reindex_vertex v a b (x := x) (hf a ▸ hx)
      have h₂ := fibreIso_comp β K hK α a b v x
      have h₃ := congrArg (fun c => c.chain.iso a b 0 (x.1, x.2, 1)) (hv v)
      have h₄ := congrArg (fun c => c.chain.isoFrame a b 0 (x.1, x.2, 1)) (hv v)
      exact ⟨h₁.1.symm.trans (h₃.trans h₂.1.symm),
        congrFun (h₁.2.symm.trans (h₄.trans h₂.2.symm))⟩
    let c : LabelledChain (𝟙 regions) L.unop.len n L :=
      { label := fun _ j => constant (C j) L.unop.len
        chain := y'.chain.fibreConj (fun a j => (fibreIso β K α a j).symm) hf
        fibre := fun _ j => constant_pull (C j) α.toOrderHom }
    refine ⟨⟨⟨⟨c, fun _ _ => rfl, hr⟩, fun _ _ => rfl⟩, x⟩, ?_, rfl⟩
    exact LabelledChain.ext (funext fun a => funext fun v =>
      congrArg (fun c => c.label a 0) (hv v).symm)
        (y'.chain.fibreConj_symm (fun a j => (fibreIso β K α a j).symm) hf)

end Model

/-- **The map from bundles over the simplex to their fibres over the vertices is sharp**, if the
fibres come in locally trivial families. -/
theorem isSharp_toVertexObjects (hV : ∀ (p : ℕ) (l : O _⦋p⦌), ∃ C : Region (simplex 0),
      Nonempty (constant C p ≅ (V.app (op ⦋p⦌) l : Region (simplex p)))) (N : SimplexCategoryᵒᵖ) :
    Published2.SharpMap.IsSharp ((toVertexObjects (bundles V ⋙ diag)).app N) := by
  refine isSharp_of_isPullback_tensor fun m b => ?_
  obtain ⟨β, rfl⟩ := SSet.yonedaEquiv.symm.surjective b
  let β' : Fin (N.unop.len + 1) → LabelledChain V m 0 (op ⦋m⦌) := β
  have hβ : ∀ j, ∃ C : Region (simplex 0),
      Nonempty (constant C m ≅ ((β' j).chain.bundle 0).fibre 0) := fun j =>
    (β' j).fibre 0 0 ▸ hV m ((β' j).label 0 0)
  choose C k using hβ
  refine ⟨_, modelMap β' fun a j => (k j).some ≪≫ (β' j).chain.vertexIso 0 a 0,
    isPullback_modelMap β' _ fun a b j => ?_⟩
  rw [Iso.trans_inv, Iso.trans_hom, Category.assoc, Iso.inv_hom_id_assoc]
  exact (β' j).chain.vertexMap_comp a 0 b 0

/-- **Bundles with fibres over the vertices in given families are, up to homotopy, the rigid
ones.** -/
theorem isFullyFaithfulAt_rigidBundlesι (hV : ∀ (p : ℕ) (l : O _⦋p⦌), ∃ C : Region (simplex 0),
      Nonempty (constant C p ≅ (V.app (op ⦋p⦌) l : Region (simplex p)))) (N : SimplexCategoryᵒᵖ) :
    IsFullyFaithfulAt (Functor.whiskerRight (rigidBundlesι V) diag) N :=
  (isHomotopyPullback_flip_iff _ _ _ _).1 (AdditionalLemmas.PBordSegal.isHomotopyPullback_of_isSharp
    (isSharp_toVertexObjects hV N) (isPullback_rigidBundlesι V N).flip)

end HigherFusion.Region

end
