import Canon.Lemmas.Links3.Proofs.FactorizationHomology.RelativeSimplex

/-!
# Lifting simplices of the relative nerve of labelled manifolds

Let a simplex of the relative nerve of labelled manifolds have, at each vertex, the labelled
manifold of a family of manifolds indexed by the pointed set there. Its families of embeddings then
come from a simplex of the official category of manifolds with these families at the vertices.

## Main definitions

* `Published3.Links.ManifoldDiagram.liftSimplex`: the simplex of families of manifolds.

## Main results

* `Published3.Links.ManifoldDiagram.relativeSimplex_liftSimplex`: it lies over the given simplex.
-/

open CategoryTheory TopologicalSpace Topology Simplicial SimplicialCategory
open Canon (SegalGamma LabelledManifold EmbeddingFamily TopologicalSimplex)
open Canon.RelativeNerve (initialIncl)
open CoherentNerve (Chains Diagram)
open FactorizationHomology (MfldOp)
open FactorizationHomology.MfldOp.Fam (simplexMap)

noncomputable section

namespace Published3.Links.ManifoldDiagram

variable {n m : ℕ}

/-- The images of chains of paths under an injective monotone map determine the chains. -/
theorem push_injective {J K : Type} [LinearOrder J] [LinearOrder K] {f : J →o K}
    (hf : Function.Injective f) {a b : J} {d : SimplexCategoryᵒᵖ} :
    Function.Injective (Chains.push f : (Chains a b).obj d → _) := fun _ _ h =>
  Chains.ext fun i => hf.image_injective (congrArg (fun q => (q.obj i).I) h)

/-- The inclusion of an initial segment is injective. -/
theorem segment_injective (j : Fin (m + 1)) : Function.Injective (segment j) := fun _ _ h =>
  ULift.ext _ _ (Fin.ext (congrArg (fun x => (x.down : ℕ)) h))

/-- The inclusion of an initial segment into a longer one. -/
abbrev segmentIncl {i j : Fin (m + 1)} (h : i ≤ j) :
    ULift.{0} (Fin (i + 1)) →o ULift.{0} (Fin (j + 1)) :=
  (initialIncl h).toOrderHom.uliftMap

variable (τ : Canon.RelativeNerve.Simplex (Canon.manifoldDiagram n) m)
  (M : ∀ i, Fin (τ.base.obj i).card → FactorizationHomology.Mfld.{0} n)

/-- The component of a relative simplex at a vertex, as a functor to labelled manifolds. -/
abbrev fibreFunctor (j : Fin (m + 1)) :
    EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin (j + 1))))
      (ForgetEnrichment SSet.{0} (LabelledManifold n (τ.base.obj j))) :=
  τ.fibre j

/-- The family of manifolds at a vertex. -/
abbrev family (i : Fin (m + 1)) : MfldOp.Fam.{0} n := ⟨(τ.base.obj i).card, M i⟩

variable (hM : ∀ i, (fibreFunctor τ i).obj ⟨⟨Fin.last _⟩⟩ =
  ForgetEnrichment.of SSet.{0} (ofFamily (family τ M i) (𝟙 (τ.base.obj i))))

include hM in
/-- The labelled manifolds of the component at `j` are those of the families at the vertices up to
`j`, labelled in the pointed set of `j`. -/
theorem fibre_obj (j : Fin (m + 1)) (a : ULift.{0} (Fin (j + 1))) :
    (fibreFunctor τ j).obj ⟨a⟩ = ForgetEnrichment.of SSet.{0}
      (ofFamily (family τ M (segment j a).down) (τ.base.map (homOfLE (segment_le j a)))) := by
  have h := congrArg (fun G : EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin ((segment j a).down + 1))))
      (ForgetEnrichment SSet.{0} (LabelledManifold n (τ.base.obj j))) => G.obj ⟨⟨Fin.last _⟩⟩)
    (τ.compat _ _ (segment_le j a))
  exact h.symm.trans (congrArg (fun A => ForgetEnrichment.of SSet.{0} (LabelledManifold.push
    (τ.base.map (homOfLE (segment_le j a))) (ForgetEnrichment.to SSet.{0} A)))
      (hM (segment j a).down))

/-- The component at a vertex as a diagram on the labelled manifolds of the families. -/
def fibreValues (j : Fin (m + 1)) :
    Diagram (C := ForgetEnrichment SSet.{0} (LabelledManifold n (τ.base.obj j))) fun a =>
      ForgetEnrichment.of SSet.{0} (ofFamily (family τ M (segment j a).down)
        (τ.base.map (homOfLE (segment_le j a)))) :=
  Diagram.ofFunctor (fibreFunctor τ j) (fibre_obj τ M hM j)

/-- The family of embeddings of the component at a vertex for a chain of paths. -/
abbrev fibreFamily (j : Fin (m + 1)) {a b : ULift.{0} (Fin (j + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) :
    EmbeddingFamily
      (ofFamily (family τ M (segment j a).down) (τ.base.map (homOfLE (segment_le j a))))
      (ofFamily (family τ M (segment j b).down) (τ.base.map (homOfLE (segment_le j b))))
      d.unop.len :=
  (fibreValues τ M hM j).app a b d p

/-- The families of embeddings are the values of the component. -/
theorem mk_fibreFamily (j : Fin (m + 1)) {a b : ULift.{0} (Fin (j + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) :
    (⟨_, _, fibreFamily τ M hM j p⟩ :
        Σ A B : LabelledManifold n (τ.base.obj j), EmbeddingFamily A B d.unop.len) =
      ⟨(fibreFunctor τ j).obj ⟨a⟩, (fibreFunctor τ j).obj ⟨b⟩,
        ((fibreFunctor τ j).map ⟨a⟩ ⟨b⟩).app d p⟩ :=
  CoherentNerve.mk_sCast (C := ForgetEnrichment SSet.{0} (LabelledManifold n (τ.base.obj j)))
    (fibre_obj τ M hM j a) (fibre_obj τ M hM j b) (((fibreFunctor τ j).map ⟨a⟩ ⟨b⟩).app d p)

/-- The components at two vertices have the same embeddings where both are defined. -/
theorem fibreFamily_eval {i j : Fin (m + 1)} (h : i ≤ j) {a b : ULift.{0} (Fin (i + 1))}
    {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d) (t : TopologicalSimplex d.unop.len)
    {q : (family τ M (segment i a).down).total}
    (hq : (τ.base.map (homOfLE (segment_le i a))).toFun q.1 ≠ none)
    (hq' : (τ.base.map (homOfLE (segment_le j (segmentIncl h a)))).toFun q.1 ≠ none) :
    ((fibreFamily τ M hM i p).toFun (t, ⟨q, hq⟩)).1 =
      ((fibreFamily τ M hM j (Chains.push (segmentIncl h) p)).toFun (t, ⟨q, hq'⟩)).1 := by
  have h₁ := congrArg (fun V : Σ A B : LabelledManifold n (τ.base.obj i),
      EmbeddingFamily A B d.unop.len => (⟨V.1.push (τ.base.map (homOfLE h)),
        V.2.1.push (τ.base.map (homOfLE h)), V.2.2.push (τ.base.map (homOfLE h))⟩ :
          Σ A B : LabelledManifold n (τ.base.obj j), EmbeddingFamily A B d.unop.len))
    (mk_fibreFamily τ M hM i p)
  have h₂ := congrArg (fun G : EnrichedFunctor SSet.{0}
      (SimplicialThickening (ULift.{0} (Fin (i + 1))))
      (ForgetEnrichment SSet.{0} (LabelledManifold n (τ.base.obj j))) =>
      (⟨G.obj ⟨a⟩, G.obj ⟨b⟩, (G.map ⟨a⟩ ⟨b⟩).app d p⟩ :
        Σ A B : LabelledManifold n (τ.base.obj j), EmbeddingFamily A B d.unop.len))
    (τ.compat i j h)
  have h₃ := mk_fibreFamily τ M hM j (Chains.push (segmentIncl h) p)
  have hc : ∀ c : ULift.{0} (Fin (i + 1)), τ.base.map (homOfLE (segment_le i c)) ≫
      τ.base.map (homOfLE h) = τ.base.map (homOfLE (segment_le j (segmentIncl h c))) := fun c =>
    (τ.base.map_comp _ _).symm
  have hq₀ : (τ.base.map (homOfLE (segment_le i a)) ≫ τ.base.map (homOfLE h)).toFun q.1 ≠ none :=
    fun h₀ => hq' ((congrArg (fun f => SegalGamma.Hom.toFun f q.1) (hc a)).symm.trans h₀)
  exact eval_eq_of_sigma_eq (S := family τ M (segment i a).down)
    (T := family τ M (segment i b).down) (hc a) (hc b)
    (F := (fibreFamily τ M hM i p).push (τ.base.map (homOfLE h)))
    (F' := fibreFamily τ M hM j (Chains.push (segmentIncl h) p))
    (h₁.trans (h₂.trans h₃.symm)) t hq₀ hq'

/-- The morphisms of families of manifolds that a relative simplex gives for a chain of paths. -/
def liftValue {a b : ULift.{0} (Fin (m + 1))} {d : SimplexCategoryᵒᵖ} (p : (Chains a b).obj d) :
    (sHom (family τ M a.down) (family τ M b.down)).obj d :=
  ofEmbeddings (S := family τ M a.down) (T := family τ M b.down)
    (β := τ.base.map (homOfLE (le_of_chain p)))
    (ι := τ.base.map (homOfLE (le_refl b.down))) (τ.base.map_id b.down)
    (fibreFamily τ M hM b.down (pullLast p))

/-- The index maps of the morphisms are the maps of the chain of finite pointed sets. -/
theorem liftValue_index {a b : ULift.{0} (Fin (m + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) (t : TopologicalSimplex d.unop.len) :
    (simplexMap (liftValue τ M hM p) t).1.1 = (τ.base.map (homOfLE (le_of_chain p))).toFun :=
  index_ofEmbeddings _ _ t

/-- The morphisms are the embeddings of the component at the last vertex. -/
theorem liftValue_inl_last {a b : ULift.{0} (Fin (m + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) (t : TopologicalSimplex d.unop.len)
    (q : (ofFamily (family τ M a.down) (τ.base.map (homOfLE (le_of_chain p)))).support) :
    (simplexMap (liftValue τ M hM p) t).1.2 (Sum.inl q.1) =
      Sum.inl ((fibreFamily τ M hM b.down (pullLast p)).toFun (t, q)).1 :=
  ofEmbeddings_inl (S := family τ M a.down) (T := family τ M b.down)
    (β := τ.base.map (homOfLE (le_of_chain p))) (τ.base.map_id b.down)
    (fibreFamily τ M hM b.down (pullLast p)) t q

/-- The morphisms are the embeddings of the component at every later vertex. -/
theorem liftValue_inl (j : Fin (m + 1)) {a b : ULift.{0} (Fin (j + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) (t : TopologicalSimplex d.unop.len)
    (q : (ofFamily (family τ M (segment j a).down)
      (τ.base.map (homOfLE (segment_le j a)))).support) :
    (simplexMap (liftValue τ M hM (Chains.push (segment j) p)) t).1.2 (Sum.inl q.1) =
      Sum.inl ((fibreFamily τ M hM j p).toFun (t, q)).1 := by
  let s : (Chains (segment j a) (segment j b)).obj d := Chains.push (segment j) p
  have hp : Chains.push (segmentIncl (segment_le j b)) (pullLast s) = p :=
    push_injective (segment_injective j) ((push_push _ _ _).trans (push_pullLast s))
  have hq₀ : (τ.base.map (homOfLE (le_of_chain s))).toFun q.1.1 ≠ none := fun h₀ => q.2 (by
    have h := congrArg (fun f => SegalGamma.Hom.toFun f q.1.1)
      (τ.base.map_comp (homOfLE (le_of_chain s)) (homOfLE (segment_le j b)))
    exact h.trans ((congrArg (Option.bind · _) h₀).trans rfl))
  refine (liftValue_inl_last τ M hM s t ⟨q.1, hq₀⟩).trans (congrArg Sum.inl ?_)
  refine (fibreFamily_eval τ M hM (segment_le j b) (pullLast s) t hq₀ q.2).trans ?_
  exact congrArg (fun p => ((fibreFamily τ M hM j p).toFun (t, q)).1) hp

/-- The morphisms are determined by their index maps and their embeddings. -/
theorem eq_liftValue {a b : ULift.{0} (Fin (m + 1))} {d : SimplexCategoryᵒᵖ}
    (p : (Chains a b).obj d) (x : (sHom (family τ M a.down) (family τ M b.down)).obj d)
    (h₁ : ∀ t, (simplexMap x t).1.1 = (τ.base.map (homOfLE (le_of_chain p))).toFun)
    (h₂ : ∀ t (q : (ofFamily (family τ M a.down)
      (τ.base.map (homOfLE (le_of_chain p)))).support), (simplexMap x t).1.2 (Sum.inl q.1) =
        Sum.inl ((fibreFamily τ M hM b.down (pullLast p)).toFun (t, q)).1) :
    liftValue τ M hM p = x :=
  (eq_ofEmbeddings (S := family τ M a.down) (T := family τ M b.down)
    (β := τ.base.map (homOfLE (le_of_chain p))) (τ.base.map_id b.down)
    (fibreFamily τ M hM b.down (pullLast p)) x h₁ h₂).symm

/-- The coherent diagram of families of manifolds given by a relative simplex. -/
def liftDiagram : Diagram (C := MfldOp.Fam.{0} n)
    fun a : ULift.{0} (Fin (m + 1)) => family τ M a.down where
  app _ _ _ p := liftValue τ M hM p
  app_map a b d d' θ s := by
    refine eq_liftValue τ M hM _ _ (fun t => liftValue_index τ M hM s _) fun t q => ?_
    refine (liftValue_inl_last τ M hM s (TopologicalSimplex.map θ.unop t) q).trans ?_
    exact congrArg (fun F : EmbeddingFamily (ofFamily (family τ M a.down)
        (τ.base.map (homOfLE (le_of_chain s)))) (ofFamily (family τ M b.down)
          (τ.base.map (homOfLE (le_refl b.down)))) d'.unop.len =>
        (Sum.inl (F.toFun (t, q)).1 : (family τ M b.down).pointed))
      ((fibreValues τ M hM b.down).app_map _ _ θ (pullLast s)).symm
  app_id a d := by
    refine eq_liftValue τ M hM _ _ (fun t =>
      (congrArg SegalGamma.Hom.toFun (τ.base.map_id a.down)).symm) fun t q => ?_
    have h : pullLast (Chains.id a d) =
        Chains.id (⟨Fin.last a.down⟩ : ULift.{0} (Fin (a.down + 1))) d :=
      push_injective (segment_injective a.down) ((push_pull a.down _).trans
        (Chains.ext fun i => (Set.image_singleton (f := segment a.down)
          (a := ⟨Fin.last a.down⟩)).symm))
    exact congrArg (fun F : EmbeddingFamily (ofFamily (family τ M a.down)
        (τ.base.map (homOfLE (le_refl a.down)))) (ofFamily (family τ M a.down)
          (τ.base.map (homOfLE (le_refl a.down)))) d.unop.len =>
        (Sum.inl (F.toFun (t, q)).1 : (family τ M a.down).pointed))
      (((congrArg ((fibreValues τ M hM a.down).app _ _ d) h).trans
        ((fibreValues τ M hM a.down).app_id ⟨Fin.last a.down⟩ d)).symm)
  app_comp a c b d s u := by
    have hac := le_of_chain s
    have hcb := le_of_chain u
    refine eq_liftValue τ M hM _ _ (fun t => ?_) fun t q => ?_
    · refine (congrArg (fun f : family τ M a.down ⟶ family τ M b.down => f.1.1)
        (MfldOp.Fam.simplexMap_sComp (liftValue τ M hM s) (liftValue τ M hM u) t)).trans ?_
      refine Eq.trans (funext fun i => ?_) (congrArg SegalGamma.Hom.toFun
        (τ.base.map_comp (homOfLE hac) (homOfLE hcb))).symm
      exact congrArg₂ (fun f g => Option.bind (f i) g) (liftValue_index τ M hM s t)
        (liftValue_index τ M hM u t)
    · let s' : (Chains (below (hac.trans hcb)) (below hcb)).obj d := pull b.down s
      have hs : Chains.push (segment b.down) s' = s := push_pull b.down _
      have h : pullLast (Chains.comp s u) = Chains.comp s' (pullLast u) :=
        Chains.ext fun i => rfl
      have e₁ := liftValue_inl τ M hM b.down s' t q
      rw [hs] at e₁
      refine (congrArg (fun f : family τ M a.down ⟶ family τ M b.down => f.1.2 (Sum.inl q.1))
        (MfldOp.Fam.simplexMap_sComp (liftValue τ M hM s) (liftValue τ M hM u) t)).trans ?_
      refine (congrArg (simplexMap (liftValue τ M hM u) t).1.2 e₁).trans ?_
      refine (liftValue_inl_last τ M hM u t ((fibreFamily τ M hM b.down s').toFun (t, q))).trans ?_
      exact congrArg (fun F : EmbeddingFamily (ofFamily (family τ M a.down)
          (τ.base.map (homOfLE (hac.trans hcb)))) (ofFamily (family τ M b.down)
            (τ.base.map (homOfLE (le_refl b.down)))) d.unop.len =>
          (Sum.inl (F.toFun (t, q)).1 : (family τ M b.down).pointed))
        ((congrArg ((fibreValues τ M hM b.down).app _ _ d) h).trans
          ((fibreValues τ M hM b.down).app_comp _ _ _ d s' (pullLast u))).symm

/-- The simplex of families of manifolds given by a relative simplex. -/
def liftSimplex : (MfldOp.{0} n) _⦋m⦌ := (liftDiagram τ M hM).toFunctor

/-- The maps of finite pointed sets under the lifted simplex are those of the relative simplex. -/
theorem chain_liftSimplex {i j : Fin (m + 1)} (h : i ≤ j) :
    (chain (liftSimplex τ M hM)).map (homOfLE h) = τ.base.map (homOfLE h) := by
  let p : (Chains (⟨i⟩ : ULift.{0} (Fin (m + 1))) ⟨j⟩).obj (Opposite.op ⦋0⦌) :=
    Chains.edge (⟨i⟩ : ULift.{0} (Fin (m + 1))) ⟨j⟩ h _
  exact SegalGamma.Hom.ext ((index_value (liftSimplex τ M hM) h p default).symm.trans
    (liftValue_index τ M hM p default))

/-- **Lifts.** The image of the lifted simplex in the relative nerve is the given simplex. -/
theorem relativeSimplex_liftSimplex : relativeSimplex (liftSimplex τ M hM) = τ := by
  refine Canon.RelativeNerve.Simplex.ext (CategoryTheory.Functor.hext (fun _ => rfl)
    fun i j f => heq_of_eq (chain_liftSimplex τ M hM (leOfHom f)))
    (heq_of_eq (funext fun j => ?_))
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun a b d p => ?_
  refine Eq.trans ?_ (mk_fibreFamily τ M hM j p)
  refine sigma_ext (S := family τ M (segment j a.as).down) (T := family τ M (segment j b.as).down)
    (φ := (chain (liftSimplex τ M hM)).map (homOfLE (segment_le j a.as)))
    (ψ := (chain (liftSimplex τ M hM)).map (homOfLE (segment_le j b.as)))
    (chain_liftSimplex τ M hM _) (chain_liftSimplex τ M hM _)
    ((fibreDiagram (liftSimplex τ M hM) j).app a.as b.as d p) (fibreFamily τ M hM j p)
    fun t q hq hq' => ?_
  exact (inl_fibreDiagram (liftSimplex τ M hM) j p t ⟨q, hq⟩).trans
    (liftValue_inl τ M hM j p t ⟨q, hq'⟩)

end Published3.Links.ManifoldDiagram
