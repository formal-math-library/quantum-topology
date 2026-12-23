import Canon.Bridge.Proofs.InfinityCat.Rectification.SegalReindex
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.Links3.Proofs.FactorizationHomology.LabelledFamily
import Canon.Other.Proofs.HigherCategory.Manifold.EmbeddingDiagram

/-!
# From families of manifolds to the relative nerve of labelled manifolds

A simplex of the official category of manifolds has a finite family of manifolds at each vertex. For
a vertex `j`, pushing the families at the vertices up to `j` forward to the pointed set of `j` gives
a simplex of labelled manifolds, and these together are a simplex of the relative nerve of the
diagram of labelled manifolds.

## Main definitions

* `Published3.Links.ManifoldDiagram.chain`: the chain of finite pointed sets under a simplex.
* `Published3.Links.ManifoldDiagram.toRelative`: the map to the relative nerve.

## Main results

* `Published3.Links.ManifoldDiagram.eq_of_relativeSimplex_eq`: a simplex is determined by its
  families of manifolds and by its image in the relative nerve.
-/

open CategoryTheory TopologicalSpace Topology Simplicial SimplicialCategory
open Canon (SegalGamma LabelledManifold EmbeddingFamily TopologicalSimplex)
open Canon.RelativeNerve (initialSegment initialIncl initialRestrict)
open CoherentNerve (Chains Diagram)
open FactorizationHomology (MfldOp)
open FactorizationHomology.MfldOp.Fam (simplexMap)

noncomputable section

namespace Published3.Links.ManifoldDiagram

variable {n : ℕ} {X : SegalGamma}

/-- The coherent diagram of labelled manifolds given by a coherent diagram of families of manifolds
and by labels that its index maps keep. -/
def labelDiagram {J : Type} [LinearOrder J]
    (σ : EnrichedFunctor SSet.{0} (SimplicialThickening J) (MfldOp.Fam.{0} n))
    (φ : ∀ a : J, SegalGamma.mk (σ.obj ⟨a⟩).1 ⟶ X)
    (hφ : ∀ a b d (p : (Chains a b).obj d) t i,
      ((simplexMap ((σ.map ⟨a⟩ ⟨b⟩).app d p) t).1.1 i).bind (φ b).toFun = (φ a).toFun i) :
    Diagram (C := ForgetEnrichment SSet.{0} (LabelledManifold n X)) fun a =>
      ForgetEnrichment.of SSet.{0} (ofFamily (σ.obj ⟨a⟩) (φ a)) where
  app a b d p := toFamily ((σ.map ⟨a⟩ ⟨b⟩).app d p) (hφ a b d p)
  app_map a b d d' θ s := by
    refine embeddingFamily_ext fun t p => (inl_toFamily _ (hφ a b d' _) t p).trans ?_
    refine Eq.trans ?_ (inl_toFamily _ (hφ a b d s) (TopologicalSimplex.map θ.unop t) p).symm
    rw [NatTrans.naturality_apply (σ.map ⟨a⟩ ⟨b⟩) θ s]
    rfl
  app_id a d := by
    refine embeddingFamily_ext fun t p => (inl_toFamily _ (hφ a a d _) t p).trans ?_
    rw [CoherentNerve.map_app_chainsId]
    rfl
  app_comp a c b d s t := by
    refine embeddingFamily_ext fun u p => (inl_toFamily _ (hφ a b d _) u p).trans ?_
    rw [CoherentNerve.map_app_chainsComp, MfldOp.Fam.simplexMap_sComp]
    refine Eq.trans ?_ (inl_toFamily _ (hφ c b d t) u
      ((toFamily _ (hφ a c d s)).toFun (u, p))).symm
    exact congrArg (simplexMap ((σ.map ⟨c⟩ ⟨b⟩).app d t) u).1.2
      (inl_toFamily _ (hφ a c d s) u p).symm

/-- The images of a chain of paths under two monotone maps are the image under the composite. -/
theorem push_push {J K L : Type} [LinearOrder J] [LinearOrder K] [LinearOrder L] (f : J →o K)
    (g : K →o L) {a b : J} {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d) :
    Chains.push g (Chains.push f p) = Chains.push (g.comp f) p :=
  Chains.ext fun i => by
    rw [Chains.push_obj, Chains.push_obj, Chains.push_obj, ← Set.image_comp]
    rfl

section Segments

variable {m : ℕ}

/-- The inclusion of the vertices up to `j`. -/
abbrev segment (j : Fin (m + 1)) : ULift.{0} (Fin (j + 1)) →o ULift.{0} (Fin (m + 1)) :=
  (initialSegment j).toOrderHom.uliftMap

/-- The vertices of an initial segment are at most its last vertex. -/
theorem segment_le (j : Fin (m + 1)) (a : ULift.{0} (Fin (j + 1))) : (segment j a).down ≤ j :=
  Nat.le_of_lt_succ a.down.2

/-- A path between vertices up to `b` as a path of the initial segment. -/
def pullFunctor (b : Fin (m + 1)) (a c : ULift.{0} (Fin (b + 1))) :
    (SimplicialThickening.mk (segment b a) ⟶ SimplicialThickening.mk (segment b c)) ⥤
      (SimplicialThickening.mk a ⟶ SimplicialThickening.mk c) where
  obj I :=
    { I := segment b ⁻¹' I.I
      left := I.left
      right := I.right
      left_le := fun _ hk => I.left_le _ hk
      le_right := fun _ hk => I.le_right _ hk }
  map f := ⟨⟨⟨Set.preimage_mono f.1.1.1⟩⟩⟩

/-- A chain of paths between vertices up to `b` as a chain of paths of the initial segment. -/
def pull (b : Fin (m + 1)) {a c : ULift.{0} (Fin (b + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains (segment b a) (segment b c)).obj d) : (Chains a c).obj d :=
  p ⋙ pullFunctor b a c

/-- A chain of paths is the image of the chain of paths of the initial segment. -/
theorem push_pull (b : Fin (m + 1)) {a c : ULift.{0} (Fin (b + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains (segment b a) (segment b c)).obj d) :
    Chains.push (segment b) (pull b p) = p :=
  Chains.ext fun i => (Chains.push_obj _ _ i).trans (Set.image_preimage_eq_of_subset fun x hx =>
    ⟨⟨⟨x.down.1, lt_of_le_of_lt ((p.obj i).le_right x hx) c.down.2⟩⟩, rfl⟩)

/-- The start of a chain of paths is below its end. -/
theorem le_of_chain {a b : ULift.{0} (Fin (m + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) : a.down ≤ b.down :=
  have h : a ≤ b := SimplicialThickening.Path.le (p.obj 0)
  h

/-- A vertex below `b` as a vertex of the initial segment up to `b`. -/
abbrev below {a b : ULift.{0} (Fin (m + 1))} (h : a.down ≤ b.down) :
    ULift.{0} (Fin (b.down + 1)) :=
  ⟨⟨a.down.1, Nat.lt_succ_of_le h⟩⟩

/-- A chain of paths as a chain of paths of the initial segment up to its end. -/
abbrev pullLast {a b : ULift.{0} (Fin (m + 1))} {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d) :
    (Chains (below (le_of_chain p)) ⟨Fin.last b.down⟩).obj d :=
  pull b.down p

/-- A chain of paths is the image of its chain of paths of the initial segment up to its end. -/
theorem push_pullLast {a b : ULift.{0} (Fin (m + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) : Chains.push (segment b.down) (pullLast p) = p :=
  push_pull b.down (a := below (le_of_chain p)) (c := ⟨Fin.last _⟩) p

end Segments

section Values

variable {m m' : SimplexCategoryᵒᵖ} (σ : (MfldOp.{0} n).obj m)

/-- The chain of finite pointed sets under a simplex of families of manifolds. -/
abbrev chain : ComposableArrows SegalGamma m.unop.len :=
  ((MfldOp.proj n).app m σ : ComposableArrows InfinityCat.FinPtd.{1} m.unop.len) ⋙
    InfinityCat.FinPtd.toSegal

/-- The family of manifolds at a vertex of a simplex. -/
abbrev vertexFamily (a : ULift.{0} (Fin (m.unop.len + 1))) : MfldOp.Fam.{0} n :=
  EnrichedFunctor.obj σ ⟨a⟩

/-- The value of a simplex on a chain of paths. -/
abbrev value {a b : ULift.{0} (Fin (m.unop.len + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) : (sHom (vertexFamily σ a) (vertexFamily σ b)).obj d :=
  (EnrichedFunctor.map σ ⟨a⟩ ⟨b⟩).app d p

/-- The index maps of the values of a simplex are the maps of its chain of finite pointed sets. -/
theorem index_value {a b : ULift.{0} (Fin (m.unop.len + 1))} (h : a.down ≤ b.down)
    {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d) (t : TopologicalSimplex d.unop.len) :
    (simplexMap (value σ p) t).1.1 = ((chain σ).map (homOfLE h)).toFun := by
  have hab : a ≤ b := h
  let γ : (MfldOp.Fam.indexFunctor n).obj (vertexFamily σ a) ⟶
      (MfldOp.Fam.indexFunctor n).obj (vertexFamily σ b) := ((chain σ).map (homOfLE h)).toFun
  have h₀ : CoherentNerve.Over (MfldOp.Fam.indexFunctor n) γ
      (value σ (Chains.edge a b hab (Opposite.op ⦋0⦌))) := by
    refine (CoherentNerve.over_zero_iff _ _ _).2 (congrArg (MfldOp.Fam.indexFunctor n).map ?_)
    refine Eq.trans ?_ (CoherentNerve.underlying_map σ _).symm
    exact congrArg (fun p => (homEquiv' _ _).symm ((EnrichedFunctor.map σ ⟨a⟩ ⟨b⟩).app _ p))
      (ComposableArrows.ext₀ rfl)
  have h₁ := CoherentNerve.over_of_over_edge hab (obj := vertexFamily σ)
    (MfldOp.Fam.indexFunctor n) (MfldOp.Fam.isConstantOnEdges_indexFunctor n) γ
    (EnrichedFunctor.map σ ⟨a⟩ ⟨b⟩) h₀ d p
  exact (MfldOp.Fam.over_indexFunctor_iff γ (value σ p)).1 h₁ t

/-- The index maps of the values up to a vertex keep the labels in the pointed set of the vertex. -/
theorem index_segment (j : Fin (m.unop.len + 1)) {a b : ULift.{0} (Fin (j + 1))}
    {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d) (t : TopologicalSimplex d.unop.len)
    (i : Fin (vertexFamily σ (segment j a)).1) :
    ((simplexMap (value σ (Chains.push (segment j) p)) t).1.1 i).bind
        ((chain σ).map (homOfLE (segment_le j b))).toFun =
      ((chain σ).map (homOfLE (segment_le j a))).toFun i := by
  have hab : (segment j a).down ≤ (segment j b).down :=
    (segment j).monotone (SimplicialThickening.Path.le (p.obj 0))
  exact (congrArg (fun g => Option.bind (g i) _)
    (index_value σ hab (Chains.push (segment j) p) t)).trans (congrArg (fun f =>
      SegalGamma.Hom.toFun f i) ((chain σ).map_comp (homOfLE hab) (homOfLE (segment_le j b)))).symm

/-- The diagram of labelled manifolds of a simplex at a vertex: the families at the vertices up to
it, labelled in its pointed set. -/
def fibreDiagram (j : Fin (m.unop.len + 1)) :
    Diagram (C := ForgetEnrichment SSet.{0} (LabelledManifold n ((chain σ).obj j))) fun a =>
      ForgetEnrichment.of SSet.{0} (ofFamily (vertexFamily σ (segment j a))
        ((chain σ).map (homOfLE (segment_le j a)))) :=
  labelDiagram ((MfldOp.{0} n).map (initialSegment j).op σ)
    (fun a => (chain σ).map (homOfLE (segment_le j a))) fun _ _ _ p t i => index_segment σ j p t i

/-- The embeddings of the diagram at a vertex are the maps of the simplex. -/
theorem inl_fibreDiagram (j : Fin (m.unop.len + 1)) {a b : ULift.{0} (Fin (j + 1))}
    {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d) (t : TopologicalSimplex d.unop.len)
    (x : (ofFamily (vertexFamily σ (segment j a))
      ((chain σ).map (homOfLE (segment_le j a)))).support) :
    (Sum.inl (EmbeddingFamily.toFun ((fibreDiagram σ j).app a b d p) (t, x)).1 :
        (vertexFamily σ (segment j b)).pointed) =
      (simplexMap (value σ (Chains.push (segment j) p)) t).1.2 (Sum.inl x.1) :=
  inl_toFamily _ (index_segment σ j p) t x

/-- Pushing the diagram at a vertex forward to a later vertex gives the part of the diagram there
up to the first vertex. -/
theorem fibre_compat (i j : Fin (m.unop.len + 1)) (h : i ≤ j) :
    ((Canon.manifoldDiagram n).map ((chain σ).map (homOfLE h))).app (Opposite.op ⦋(i : ℕ)⦌)
        (fibreDiagram σ i).toFunctor =
      ((Canon.manifoldDiagram n).obj ((chain σ).obj j)).map (initialIncl h).op
        (fibreDiagram σ j).toFunctor := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun a b d p => ?_
  let u : ULift.{0} (Fin (i + 1)) →o ULift.{0} (Fin (j + 1)) := (initialIncl h).toOrderHom.uliftMap
  refine sigma_ext (S := vertexFamily σ (segment i a.as)) (T := vertexFamily σ (segment i b.as))
    (φ := (chain σ).map (homOfLE (segment_le i a.as)) ≫ (chain σ).map (homOfLE h))
    (ψ := (chain σ).map (homOfLE (segment_le i b.as)) ≫ (chain σ).map (homOfLE h))
    (φ' := (chain σ).map (homOfLE (segment_le j (u a.as))))
    (ψ' := (chain σ).map (homOfLE (segment_le j (u b.as))))
    ((chain σ).map_comp _ _).symm ((chain σ).map_comp _ _).symm
    (EmbeddingFamily.push ((chain σ).map (homOfLE h)) ((fibreDiagram σ i).app a.as b.as d p))
    ((fibreDiagram σ j).app (u a.as) (u b.as) d (Chains.push u p)) fun t q hq hq' => ?_
  have hq₀ : ((chain σ).map (homOfLE (segment_le i a.as))).toFun q.1 ≠ none := fun h₀ =>
    hq ((congrArg (Option.bind · _) h₀).trans rfl)
  refine (inl_fibreDiagram σ i p t ⟨q, hq₀⟩).trans (Eq.trans ?_
    (inl_fibreDiagram σ j (Chains.push u p) t ⟨q, hq'⟩).symm)
  rw [push_push]
  rfl

/-- The simplex of the relative nerve of the diagram of labelled manifolds given by a simplex of
families of manifolds. -/
def relativeSimplex : Canon.RelativeNerve.Simplex (Canon.manifoldDiagram n) m.unop.len where
  base := chain σ
  fibre j := (fibreDiagram σ j).toFunctor
  compat := fibre_compat σ

/-- The chain under the image of a simplex under a simplicial operator. -/
theorem chain_map (g : m ⟶ m') : chain ((MfldOp.{0} n).map g σ) =
    (chain σ).whiskerLeft g.unop.toOrderHom.monotone.functor :=
  congrArg (fun c : ComposableArrows InfinityCat.FinPtd.{1} m'.unop.len =>
    c ⋙ InfinityCat.FinPtd.toSegal) (NatTrans.naturality_apply (MfldOp.proj n) g σ)

/-- The maps of the chain under the image of a simplex under a simplicial operator. -/
theorem chain_map_map (g : m ⟶ m') {i j : Fin (m'.unop.len + 1)} (h : i ≤ j) :
    (chain ((MfldOp.{0} n).map g σ)).map (homOfLE h) =
      (chain σ).map (homOfLE (g.unop.toOrderHom.monotone h)) :=
  (Functor.congr_hom (chain_map σ g) (homOfLE h)).trans
    ((Category.id_comp _).trans (Category.comp_id _))

/-- The diagram at a vertex of the image of a simplex under a simplicial operator. -/
theorem fibre_map (g : m ⟶ m') (j : Fin (m'.unop.len + 1)) :
    (fibreDiagram ((MfldOp.{0} n).map g σ) j).toFunctor =
      ((Canon.manifoldDiagram n).obj ((chain σ).obj (g.unop.toOrderHom j))).map
        (initialRestrict g.unop j).op (fibreDiagram σ (g.unop.toOrderHom j)).toFunctor := by
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun a b d p => ?_
  let u : ULift.{0} (Fin (j + 1)) →o ULift.{0} (Fin (g.unop.toOrderHom j + 1)) :=
    (initialRestrict g.unop j).toOrderHom.uliftMap
  refine sigma_ext (S := vertexFamily σ (segment (g.unop.toOrderHom j) (u a.as)))
    (T := vertexFamily σ (segment (g.unop.toOrderHom j) (u b.as)))
    (φ := (chain ((MfldOp.{0} n).map g σ)).map (homOfLE (segment_le j a.as)))
    (ψ := (chain ((MfldOp.{0} n).map g σ)).map (homOfLE (segment_le j b.as)))
    (φ' := (chain σ).map (homOfLE (segment_le (g.unop.toOrderHom j) (u a.as))))
    (ψ' := (chain σ).map (homOfLE (segment_le (g.unop.toOrderHom j) (u b.as))))
    (chain_map_map σ g _) (chain_map_map σ g _)
    ((fibreDiagram ((MfldOp.{0} n).map g σ) j).app a.as b.as d p)
    ((fibreDiagram σ (g.unop.toOrderHom j)).app (u a.as) (u b.as) d (Chains.push u p))
    fun t q hq hq' => ?_
  refine (inl_fibreDiagram ((MfldOp.{0} n).map g σ) j p t ⟨q, hq⟩).trans (Eq.trans ?_
    (inl_fibreDiagram σ (g.unop.toOrderHom j) (Chains.push u p) t ⟨q, hq'⟩).symm)
  have h : value ((MfldOp.{0} n).map g σ) (Chains.push (segment j) p) =
      value σ (Chains.push g.unop.toOrderHom.uliftMap (Chains.push (segment j) p)) := rfl
  rw [push_push, h, push_push]
  rfl

/-- The simplices of the relative nerve are compatible with the simplicial operators. -/
theorem relativeSimplex_map (g : m ⟶ m') :
    relativeSimplex ((MfldOp.{0} n).map g σ) = (relativeSimplex σ).pull g.unop :=
  Canon.RelativeNerve.Simplex.ext (chain_map σ g) (heq_of_eq (funext fun j => fibre_map σ g j))

end Values

/-- The map from the official category of manifolds to the relative nerve of the diagram of labelled
manifolds. -/
def toRelative (n : ℕ) : MfldOp.{0} n ⟶ Canon.relativeNerve (Canon.manifoldDiagram n) where
  app _ := ↾relativeSimplex
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun σ => relativeSimplex_map σ g

/-- Equal simplices of a relative nerve have equal components. -/
theorem fibre_heq {m : ℕ} {s t : Canon.RelativeNerve.Simplex (Canon.manifoldDiagram n) m}
    (h : s = t) (j : Fin (m + 1)) : s.fibre j ≍ t.fibre j := by
  subst h
  rfl

/-- A simplex of the category of manifolds is determined by its families of manifolds and by its
image in the relative nerve. -/
theorem eq_of_relativeSimplex_eq {m : SimplexCategoryᵒᵖ} {σ σ' : (MfldOp.{0} n).obj m}
    (h : relativeSimplex σ = relativeSimplex σ') (hv : ∀ a, vertexFamily σ a = vertexFamily σ' a) :
    σ = σ' := by
  obtain ⟨obj, map, hid, hcomp⟩ := σ
  obtain ⟨obj', map', hid', hcomp'⟩ := σ'
  obtain rfl : obj = obj' := funext fun a => hv a.as
  let σ : (MfldOp.{0} n).obj m := ⟨obj, map, hid, hcomp⟩
  let σ' : (MfldOp.{0} n).obj m := ⟨obj, map', hid', hcomp'⟩
  have hbase : ∀ {i j : Fin (m.unop.len + 1)} (hij : i ≤ j),
      (chain σ).map (homOfLE hij) = (chain σ').map (homOfLE hij) := fun hij =>
    (Functor.congr_hom (congrArg Canon.RelativeNerve.Simplex.base h) (homOfLE hij)).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hmap : ∀ (a b : ULift.{0} (Fin (m.unop.len + 1))) (d : SimplexCategoryᵒᵖ)
      (p : (Chains a b).obj d), value σ p = value σ' p := by
    intro a b d p
    have hab := le_of_chain p
    have hp := push_pullLast p
    have hfib : (fibreDiagram σ b.down).toFunctor = (fibreDiagram σ' b.down).toFunctor :=
      eq_of_heq (fibre_heq h b.down)
    have hval := congrArg (fun G : EnrichedFunctor SSet.{0}
        (SimplicialThickening (ULift.{0} (Fin (b.down + 1))))
        (ForgetEnrichment SSet.{0} (LabelledManifold n (SegalGamma.mk (obj ⟨b⟩).1))) =>
      (⟨G.obj ⟨below hab⟩, G.obj ⟨⟨Fin.last _⟩⟩,
          (G.map ⟨below hab⟩ ⟨⟨Fin.last _⟩⟩).app d (pullLast p)⟩ :
        Σ A B : LabelledManifold n (SegalGamma.mk (obj ⟨b⟩).1),
          EmbeddingFamily A B d.unop.len)) hfib
    refine MfldOp.Fam.simplexMap_injective (ContinuousMap.ext fun t => ?_)
    have h₁ := index_value σ hab p t
    have h₂ := index_value σ' hab p t
    refine Subtype.ext (Prod.ext (h₁.trans ((congrArg SegalGamma.Hom.toFun (hbase hab)).trans
      h₂.symm)) (ContinuousMap.ext fun q => ?_))
    rcases q with q | q
    · have hlab := congrArg (fun f => SegalGamma.Hom.toFun f q.1) (hbase hab)
      by_cases hq : ((chain σ).map (homOfLE hab)).toFun q.1 = none
      · exact (map_inl_eq_inr _ ((congrFun h₁ q.1).trans hq)).trans
          (map_inl_eq_inr _ ((congrFun h₂ q.1).trans (hlab.symm.trans hq))).symm
      · have hq' : ((chain σ').map (homOfLE hab)).toFun q.1 ≠ none := fun h₀ => hq (hlab.trans h₀)
        have e₁ := inl_fibreDiagram σ b.down (pullLast p) t ⟨q, hq⟩
        have e₂ := inl_fibreDiagram σ' b.down (pullLast p) t ⟨q, hq'⟩
        rw [hp] at e₁ e₂
        exact e₁.symm.trans ((congrArg Sum.inl (eval_eq_of_sigma_eq (hbase hab)
          (hbase (le_refl b.down)) hval t hq hq')).trans e₂)
    · exact (map_inr _ q).trans (map_inr _ q).symm
  obtain rfl : map = map' := by
    funext a b
    ext d p
    exact hmap a.as b.as d p
  rfl

end Published3.Links.ManifoldDiagram
