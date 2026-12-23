import Canon.Lemmas.InfinityCat.CatObjFullPart
import Canon.Lemmas.InfinityCat.CoherentDiscrete
import Canon.Lemmas.InfinityCat.IsomorphicObjects
import Canon.Lemmas.InfinityCat.Straightening.ConsequenceFibres

/-!
# Objects reached by diagrams of infinity-categories

A diagram of infinity-categories with an upper part that is constant at `m` can be restricted to the
full part of `m` on the objects that come, up to isomorphism, from the values at the lower part.

## Main definitions and results

* `InfinityCat.CatObj.Reaches`: an object comes from the source of an edge.
* `InfinityCat.CatObj.isApexedMap_reached`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet CoherentNerve
open InfinityCat.Straightening (arrowOfEdge)

noncomputable section

namespace InfinityCat.CatObj

variable {A B : CatObj.{u}}

/-- The value of a functor at an object. -/
abbrev value (f : A ⟶ B) (a : A.carrier _⦋0⦌) : B.carrier _⦋0⦌ :=
  (show A.carrier ⟶ B.carrier from f).app _ a

/-- The evaluation of functors at an object. -/
def evaluate (X Y : SSet.{u}) (x : X _⦋0⦌) : sHom X Y ⟶ Y where
  app d := ↾fun s => s.app d (𝟙 d) (X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x)
  naturality d d' g := by
    refine ConcreteCategory.hom_ext _ _ fun s => ?_
    have h := ConcreteCategory.congr_hom (s.naturality g (𝟙 d))
      (X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x)
    have e : X.map g (X.map (SimplexCategory.const d.unop ⦋0⦌ 0).op x) =
        X.map (SimplexCategory.const d'.unop ⦋0⦌ 0).op x :=
      (Functor.map_comp_apply X _ _ x).symm
    exact (congrArg₂ (fun a b => s.app d' a b)
      ((Category.comp_id g).trans (Category.id_comp g).symm) e.symm).trans h

/-- The value of a functor is its evaluation. -/
theorem evaluate_homEquiv' {X Y : SSet.{u}} (k : X ⟶ Y) (x : X _⦋0⦌) :
    (evaluate X Y x).app _ (homEquiv' X Y k) = k.app _ x :=
  congrArg (k.app (op ⦋0⦌)) ((congrArg (fun r : ⦋0⦌ ⟶ ⦋0⦌ => X.map r.op x)
    (Subsingleton.elim _ (𝟙 _))).trans (Functor.map_id_apply X (op ⦋0⦌) x))

/-- The values of a vertex of a simplex of functors. -/
theorem value_map_symm {d : SimplexCategoryᵒᵖ} (w : (sHom A B).obj d) (i : d ⟶ op ⦋0⦌)
    (a : A.carrier _⦋0⦌) : value ((homEquiv' A B).symm ((sHom A B).map i w)) a =
      (show (mappingSpace A B : SSet.{u}).obj d from w).1.app (op ⦋0⦌) i a :=
  congrArg (fun j => (show (mappingSpace A B : SSet.{u}).obj d from w).1.app (op ⦋0⦌) j a)
    ((congrArg (i ≫ ·) (Quiver.Hom.unop_inj (Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _))).trans
      (Category.comp_id i))

/-- The values of the ends of an edge of functors are isomorphic. -/
theorem areIsoObjects_of_edge {f g : A ⟶ B} {e : (sHom A B) _⦋1⦌}
    (h₁ : (sHom A B).δ 1 e = homEquiv' A B f) (h₀ : (sHom A B).δ 0 e = homEquiv' A B g)
    (a : A.carrier _⦋0⦌) : AreIsoObjects B.carrier (value f a) (value g a) := by
  let e' : (mappingSpace A B : SSet.{u}) _⦋1⦌ := e
  have hv (k : A ⟶ B) : (evaluate A.carrier B.carrier a).app _
      (show (mappingSpace A B : SSet.{u}) _⦋0⦌ from homEquiv' A B k).1 = value k a :=
    evaluate_homEquiv' (show A.carrier ⟶ B.carrier from k) a
  let E : Edge (value f a) (value g a) := Edge.mk ((evaluate A.carrier B.carrier a).app _ e'.1)
    ((δ_naturality_apply _ 1 _).symm.trans ((congrArg (fun s : (mappingSpace A B : SSet.{u}) _⦋0⦌ =>
      (evaluate A.carrier B.carrier a).app _ s.1) h₁).trans (hv f)))
    ((δ_naturality_apply _ 0 _).symm.trans ((congrArg (fun s : (mappingSpace A B : SSet.{u}) _⦋0⦌ =>
      (evaluate A.carrier B.carrier a).app _ s.1) h₀).trans (hv g)))
  have hE : B.carrier.IsInvertibleEdge E.edge := by
    have h := (e'.2 (𝟙 _)).map (evaluate A.carrier B.carrier a)
    refine (isInvertibleEdge_iff_edge E).1 (isInvertibleEdge_of_edge_eq ?_ h)
    have h' : (sHom A.carrier B.carrier).map (𝟙 ⦋1⦌).op e'.1 = e'.1 :=
      Functor.map_id_apply (sHom A.carrier B.carrier) (op ⦋1⦌) e'.1
    exact congrArg ((evaluate A.carrier B.carrier a).app (op ⦋1⦌)) h'
  exact areIsoObjects_of_isInvertibleEdge hE

/-- An edge of the infinity-category of infinity-categories reaches an object of its target if the
object is isomorphic to a value of the functor that it is. -/
def Reaches (ε : (SimplicialNerve CatObj.{u}) _⦋1⦌) (c : B.carrier _⦋0⦌) : Prop :=
  ∃ (A : CatObj.{u}) (f : A ⟶ B) (a : A.carrier _⦋0⦌), arrowOfEdge ε = Arrow.mk f ∧
    AreIsoObjects B.carrier (value f a) c

/-- What the long side of a triangle reaches is reached by the last side. -/
theorem Reaches.last (T : (SimplicialNerve CatObj.{u}) _⦋2⦌) {c : B.carrier _⦋0⦌}
    (h : Reaches ((SimplicialNerve CatObj.{u}).δ 1 T) c) :
    Reaches ((SimplicialNerve CatObj.{u}).δ 0 T) c := by
  obtain ⟨A, f, a, hf, hc⟩ := h
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_two_simplex T
  have h₀ := congrArg Arrow.mk (underlying_face_map T 0)
  have h₁ := (congrArg Arrow.mk (underlying_face_map T 1)).symm.trans hf
  have key : ∀ {A' D B' : CatObj.{u}} (p : A' ⟶ D) (q : D ⟶ B') (r : A' ⟶ B')
      (e : (sHom A' B') _⦋1⦌), (homEquiv' A' B').symm ((sHom A' B').δ 1 e) = r →
      (homEquiv' A' B').symm ((sHom A' B').δ 0 e) = p ≫ q → Arrow.mk r = Arrow.mk f →
      ∃ (q' : D ⟶ B) (d : D.carrier _⦋0⦌), Arrow.mk q = Arrow.mk q' ∧
        AreIsoObjects B.carrier (value q' d) c := by
    intro A' D B' p q r e h h' hr
    obtain rfl : A' = A := congrArg Comma.left hr
    obtain rfl : B' = B := congrArg Comma.right hr
    obtain rfl := Arrow.mk_injective _ _ hr
    exact ⟨q, value p a, rfl, (areIsoObjects_of_edge ((Equiv.symm_apply_eq _).1 h)
      ((Equiv.symm_apply_eq _).1 h') a).symm.trans hc⟩
  obtain ⟨q, d, hq, hd⟩ := key _ _ _ e he₁ he₀ h₁
  exact ⟨_, q, d, h₀.trans hq, hd⟩

/-- What the last side of a triangle reaches is reached by the long side if the first side is an
identity. -/
theorem Reaches.long (T : (SimplicialNerve CatObj.{u}) _⦋2⦌) {P : CatObj.{u}}
    (hP : arrowOfEdge ((SimplicialNerve CatObj.{u}).δ 2 T) = Arrow.mk (𝟙 P)) {c : B.carrier _⦋0⦌}
    (h : Reaches ((SimplicialNerve CatObj.{u}).δ 0 T) c) :
    Reaches ((SimplicialNerve CatObj.{u}).δ 1 T) c := by
  obtain ⟨A, f, a, hf, hc⟩ := h
  obtain ⟨e, he₁, he₀⟩ := exists_edge_of_two_simplex T
  have h₀ := (congrArg Arrow.mk (underlying_face_map T 0)).symm.trans hf
  have h₁ := congrArg Arrow.mk (underlying_face_map T 1)
  have h₂ := (congrArg Arrow.mk (underlying_face_map T 2)).symm.trans hP
  have key : ∀ {A' D B' : CatObj.{u}} (p : A' ⟶ D) (q : D ⟶ B') (r : A' ⟶ B')
      (e : (sHom A' B') _⦋1⦌), (homEquiv' A' B').symm ((sHom A' B').δ 1 e) = r →
      (homEquiv' A' B').symm ((sHom A' B').δ 0 e) = p ≫ q → Arrow.mk q = Arrow.mk f →
      Arrow.mk p = Arrow.mk (𝟙 P) → ∃ (r' : A' ⟶ B) (d : A'.carrier _⦋0⦌),
        Arrow.mk r = Arrow.mk r' ∧ AreIsoObjects B.carrier (value r' d) c := by
    intro A' D B' p q r e h h' hq hp
    obtain rfl : D = A := congrArg Comma.left hq
    obtain rfl : B' = B := congrArg Comma.right hq
    obtain rfl := Arrow.mk_injective _ _ hq
    obtain rfl : A' = P := congrArg Comma.left hp
    obtain rfl : D = A' := congrArg Comma.right hp
    obtain rfl := Arrow.mk_injective _ _ hp
    exact ⟨r, a, rfl, (areIsoObjects_of_edge ((Equiv.symm_apply_eq _).1 h)
      ((Equiv.symm_apply_eq _).1 (h'.trans (Category.id_comp q))) a).trans hc⟩
  obtain ⟨r, d, hr, hd⟩ := key _ _ _ e he₁ he₀ h₀ h₂
  exact ⟨_, r, d, h₁.trans hr, hd⟩

section Diagrams

variable {L : SSet.{u + 1}} (H : L ⟶ SimplicialNerve CatObj.{u}) (τ : L ⟶ Δ[1])

/-- The objects reached by the edges from the lower to the upper part of a diagram. -/
def reached (B : CatObj.{u}) : Set (B.carrier _⦋0⦌) :=
  {c | ∃ ε : L _⦋1⦌, thr.{u} τ ε ⟨0⟩ = 0 ∧ thr.{u} τ ε ⟨1⟩ = 1 ∧ Reaches (H.app _ ε) c}

variable {H τ}

/-- The edge of a simplex of a coherent nerve between two vertices. -/
theorem arrowOfEdge_map {d : SimplexCategoryᵒᵖ} (S : (SimplicialNerve CatObj.{u}).obj d)
    (θ : ⦋1⦌ ⟶ d.unop) :
    arrowOfEdge ((SimplicialNerve CatObj.{u}).map θ.op S) =
      Arrow.mk ((CoherentNerve.underlying (C := CatObj.{u}) S).map (edgePath
        (θ.toOrderHom.uliftMap (⟨0⟩ : ULift.{u} (Fin 2))) (θ.toOrderHom.uliftMap ⟨1⟩)
          (θ.toOrderHom.uliftMap.monotone (Fin.zero_le (1 : Fin 2))))) :=
  congrArg Arrow.mk ((underlying_comp_map (SimplicialThickening.functor θ.toOrderHom.uliftMap)
    S _).trans (congrArg (CoherentNerve.underlying (C := CatObj.{u}) S).map
      (underlying_functor_map_edgePath θ.toOrderHom.uliftMap ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))))

/-- The value of a path is joined by an edge to that of the path without intermediate vertex. -/
theorem exists_edge_of_path {J : Type u} [LinearOrder J]
    (S : EnrichedFunctor SSet.{u} (SimplicialThickening J) CatObj.{u}) {a b : J} (h : a ≤ b)
    (v : (Chains a b).obj (op ⦋0⦌)) : ∃ e : (sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)) _⦋1⦌,
      (sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)).δ 1 e =
        homEquiv' _ _ ((CoherentNerve.underlying S).map (edgePath a b h)) ∧
      (sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)).δ 0 e = (S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) v := by
  let ε : (Chains a b).obj (op ⦋1⦌) := ComposableArrows.mk₁ (edgePathHom (v.obj 0))
  have k₁ : (Chains a b).δ 1 ε = homEquiv' _ _ (edgePath a b h) := ComposableArrows.ext₀ rfl
  have k₀ : (Chains a b).δ 0 ε = v := ComposableArrows.ext₀ rfl
  refine ⟨(S.map ⟨a⟩ ⟨b⟩).app (op ⦋1⦌) ε, ?_, ?_⟩
  · exact ((δ_naturality_apply (S.map ⟨a⟩ ⟨b⟩) 1 ε).symm.trans
      (congrArg ((S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌)) k₁)).trans
        ((Equiv.symm_apply_eq _).1 (underlying_map S (edgePath a b h)).symm)
  · exact (δ_naturality_apply (S.map ⟨a⟩ ⟨b⟩) 0 ε).symm.trans
      (congrArg ((S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌)) k₀)

/-- The values of a simplex of a diagram from the lower to the upper part are reached. -/
theorem value_mem_reached {d d' : SimplexCategoryᵒᵖ} (x : L.obj d)
    {a b : ULift.{u} (Fin (d.unop.len + 1))} (v : (Chains a b).obj d') (ha : thr.{u} τ x a = 0)
    (hb : thr.{u} τ x b = 1) (i : d' ⟶ op ⦋0⦌)
    (y : ((H.app d x).obj ⟨a⟩ : CatObj.{u}).carrier _⦋0⦌) :
    (show (mappingSpace ((H.app d x).obj ⟨a⟩) ((H.app d x).obj ⟨b⟩) : SSet.{u}).obj d' from
      ((H.app d x).map ⟨a⟩ ⟨b⟩).app d' v).1.app (op ⦋0⦌) i y ∈ reached H τ _ := by
  have hab : a ≤ b := SimplicialThickening.Path.le (v.obj 0)
  let θ : ⦋1⦌ ⟶ d.unop := SimplexCategory.mkOfLe a.down b.down hab
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (d.unop.len + 1))))
    CatObj.{u} := H.app d x
  obtain ⟨e, h₁, h₀⟩ := exists_edge_of_path S hab ((Chains a b).map i v)
  refine ⟨L.map θ.op x, ?_, ?_, _, (CoherentNerve.underlying S).map (edgePath a b hab), y, ?_, ?_⟩
  · rw [thr_map]
    exact ha
  · rw [thr_map]
    exact hb
  · rw [NatTrans.naturality_apply]
    exact arrowOfEdge_map S θ
  · have h := areIsoObjects_of_edge h₁ (h₀.trans (Equiv.apply_symm_apply (homEquiv' _ _) _).symm) y
    rw [NatTrans.naturality_apply, value_map_symm] at h
    exact h

/-- A diagram that is constant at `m` over `1` can be restricted to the objects that it reaches. -/
theorem isApexedMap_reached {m : CatObj.{u}}
    (h : (ApexTransfer.postcomp (𝟙 m)).IsConstantAtOne H τ) :
    IsApexedMap (fullPartι m (reached H τ m)) H τ := fun d x =>
  { top := (h.isApexed x).top
    cross := fun a b d' v ha hb => by
      have hm : (H.app d x).obj ⟨b⟩ = m := congrArg Sigma.fst
        ((h.isApexed x).top b b (op ⦋0⦌) (Chains.id b _) hb hb)
      have key : ∀ {A B : CatObj.{u}} (hB : B = m) (w : (sHom A B).obj d'),
          (∀ (i : d' ⟶ op ⦋0⦌) (y : A.carrier _⦋0⦌),
            (show (mappingSpace A B : SSet.{u}).obj d' from w).1.app (op ⦋0⦌) i y ∈
              reached H τ B) →
          ∃ y : (sHom A (fullPart m (reached H τ m))).obj d',
            (⟨A, m, sComp y (constSimplex (fullPartι m _) d')⟩ :
              Σ A B : CatObj.{u}, (sHom A B).obj d') = ⟨A, B, w⟩ := by
        rintro A B rfl w hw
        obtain ⟨y, hy⟩ := exists_sComp_fullPartι w hw
        exact ⟨y, congrArg (fun s => (⟨A, B, s⟩ : Σ A B : CatObj.{u}, (sHom A B).obj d')) hy⟩
      exact key hm _ fun i y => value_mem_reached x v ha hb i y }

end Diagrams

end InfinityCat.CatObj

end
