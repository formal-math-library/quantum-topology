import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentExtension
import Canon.Lemmas.InfinityCat.CoherentHorn
import Canon.Lemmas.InfinityCat.CoherentInner
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Maps of coherent nerves given by simplicial functors

Let `G` be a simplicial functor whose maps on mapping objects are Kan fibrations.  The map of
coherent nerves that it induces is an inner fibration, and a morphism `e : X ⟶ Y` gives a
coCartesian edge as soon as, for every object `Z`, composition with `e` identifies the mapping
object out of `Y` with the fibre product of the mapping object out of `X` and the one out of
`G Y` over the one out of `G X`.  If every morphism out of the image of an object has such a
lift, the map of coherent nerves is a coCartesian fibration.

See more: Lurie, *Higher topos theory*, 2.4.1.10.

## Main results

* `CoherentNerve.innerFibration_mapOfEnriched`.
* `CoherentNerve.isCoCartesianEdge_mapOfEnriched`.
* `CoherentNerve.isCoCartesianFibration_mapOfEnriched`.
-/

universe w v u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Opposite SSet
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace CoherentNerve

section Values

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D)

/-- A simplicial functor commutes with the composition of simplices. -/
theorem map_app_sComp {X Y Z : C} {d : SimplexCategoryᵒᵖ} (x : (sHom X Y).obj d)
    (y : (sHom Y Z).obj d) :
    (G.map X Z).app d (sComp x y) = sComp ((G.map X Y).app d x) ((G.map Y Z).app d y) :=
  congrArg (fun φ : (sHom X Y ⊗ sHom Y Z : SSet.{v}) ⟶ sHom (G.obj X) (G.obj Z) =>
    φ.app d (show (sHom X Y ⊗ sHom Y Z : SSet.{v}).obj d from (x, y))) (G.map_comp X Y Z)

/-- A simplicial functor commutes with the transport of simplices along equalities of
objects. -/
theorem map_app_sCast {X Y X' Y' : C} (hX : X' = X) (hY : Y' = Y) {d : SimplexCategoryᵒᵖ}
    (p : (sHom X' Y').obj d) :
    (G.map X Y).app d (sCast hX hY p) =
      sCast (congrArg G.obj hX) (congrArg G.obj hY) ((G.map X' Y').app d p) := by
  subst hX hY
  rfl

/-- A simplicial functor sends the constant simplex at a morphism to the constant simplex at
its image. -/
theorem map_app_constSimplex {X Y : C} (f : X ⟶ Y) (d : SimplexCategoryᵒᵖ) :
    (G.map X Y).app d (constSimplex f d) = constSimplex ((underlying G).map f) d := by
  have h : homEquiv' (G.obj X) (G.obj Y) ((underlying G).map f) =
      (G.map X Y).app _ (homEquiv' X Y f) := by
    rw [underlying_map]
    exact Equiv.apply_symm_apply _ _
  refine Eq.trans ?_ (congrArg ((sHom (G.obj X) (G.obj Y)).map (d.unop.const ⦋0⦌ 0).op) h).symm
  exact NatTrans.naturality_apply (G.map X Y) (d.unop.const ⦋0⦌ 0).op (homEquiv' X Y f)

/-- The map of coherent nerves given by a simplicial functor extends the map of nerves given
by its underlying functor. -/
theorem ofNerve_comp_mapOfEnriched :
    ofNerve C ≫ mapOfEnriched G = nerveMap (underlying G) ≫ ofNerve D := by
  ext d x
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  exact congrArg (fun p => (⟨G.obj (x.obj i.as.down), G.obj (x.obj j.as.down), p⟩ :
      Σ X Y : D, (sHom X Y).obj e))
    (map_app_constSimplex G ((down.{v} d.unop.len ⋙ x).map
      (homOfLE (SimplicialThickening.Path.le (s.obj 0)))) e)

/-- The morphism `e : X ⟶ Y` is *strictly coCartesian relative to* the simplicial functor `G`:
for every object `Z`, a simplex of the mapping object from `Y` to `Z` is the same as a simplex
`x` of the mapping object from `X` to `Z` and a simplex `g` of the mapping object from `G Y` to
`G Z` such that the image of `x` is the composite of `G e` and `g`. -/
def IsStrictlyCoCartesianRel {X Y : C} (e : X ⟶ Y) : Prop :=
  ∀ (Z : C) (d : SimplexCategoryᵒᵖ) (x : (sHom X Z).obj d)
    (g : (sHom (G.obj Y) (G.obj Z)).obj d),
    (G.map X Z).app d x = sComp (constSimplex ((underlying G).map e) d) g →
    ∃! y : (sHom Y Z).obj d, (G.map Y Z).app d y = g ∧ sComp (constSimplex e d) y = x

end Values

/-- A morphism followed by the transport along an equality is the transported composite. -/
theorem eq_comp_eqToHom {E : Type*} [Category E] {A B B' A' : E} (hB : B = B') {hA : A = A'}
    (g : A ⟶ B) (φ : A' ⟶ B') (he : g ≫ eqToHom hB = eqToHom hA ≫ φ) :
    g = eqToHom hA ≫ φ ≫ eqToHom hB.symm := by
  subst hB hA
  simpa using he

section Diagrams

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {J : Type v} [LinearOrder J]

/-- A simplicial functor on a thickening commutes with the composition of chains. -/
theorem map_app_chainsComp (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) {a e b : J}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a e).obj d) (t : (Chains e b).obj d) :
    (S.map ⟨a⟩ ⟨b⟩).app d (Chains.comp s t) =
      sComp ((S.map ⟨a⟩ ⟨e⟩).app d s) ((S.map ⟨e⟩ ⟨b⟩).app d t) :=
  congrArg (fun φ : (Chains a e ⊗ Chains e b : SSet.{v}) ⟶ _ =>
    φ.app d (show (Chains a e ⊗ Chains e b : SSet.{v}).obj d from (s, t)))
    (S.map_comp ⟨a⟩ ⟨e⟩ ⟨b⟩)

/-- A simplicial functor on a thickening sends the identity chain to the identity simplex. -/
theorem map_app_chainsId (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C) (i : J)
    (d : SimplexCategoryᵒᵖ) :
    (S.map ⟨i⟩ ⟨i⟩).app d (Chains.id i d) = sId (S.obj ⟨i⟩) d :=
  congrArg (fun φ => φ.app d PUnit.unit) (S.map_id ⟨i⟩)

/-- The coherent diagram given by a simplicial functor on the thickening of `J`, with objects
equal to given ones. -/
noncomputable def Diagram.ofFunctor (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) C)
    {obj : J → C} (h : ∀ a, S.obj ⟨a⟩ = obj a) : Diagram obj where
  app a b d s := sCast (h a) (h b) ((S.map ⟨a⟩ ⟨b⟩).app d s)
  app_map a b _ _ θ s :=
    (congrArg (sCast _ _) (NatTrans.naturality_apply (S.map ⟨a⟩ ⟨b⟩) θ s)).trans
      (sCast_map _ _ θ _).symm
  app_id a d := (congrArg (sCast _ _) (map_app_chainsId S a d)).trans (sCast_sId _ d)
  app_comp _ _ _ _ s t :=
    (congrArg (sCast _ _) (map_app_chainsComp S s t)).trans (sComp_sCast _ _ _ _ _).symm

end Diagrams

section Lifting

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D) {J : Type v} [LinearOrder J]

/-- Let the partial diagram `P` lie over the coherent diagram `T`.  If the inclusion of `B`
lifts against the map of mapping objects from `obj z` to `obj t`, there is a map on all chains
from `z` to `t` over `T` with the values of the partial diagram on `B`. -/
theorem HornDiagram.exists_mapOver {w z o t : J} (how : o ≠ w) (htw : t ≠ w) (hzo : z ≤ o)
    {obj : J → C} (P : HornDiagram w obj) (T : Diagram fun a => G.obj (obj a))
    (hPT : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J) (hc : c ≠ w)
      (h : s ∈ (Chains.avoid c a b).obj d),
      (G.map (obj a) (obj b)).app d (P.app a b d s c hc h) = T.app a b d s)
    (B : (Chains z t).Subcomplex)
    (hB : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d), s ∈ B.obj d →
      (∃ c, c ≠ w ∧ s ∈ (Chains.avoid c z t).obj d) ∨
        ∃ e, o < e ∧ e < t ∧ s ∈ (Chains.through e z t).obj d)
    (hext : ∀ (g : (B : SSet.{v}) ⟶ sHom (obj z) (obj t))
      (τ : Chains z t ⟶ sHom (G.obj (obj z)) (G.obj (obj t))),
      g ≫ G.map (obj z) (obj t) = B.ι ≫ τ →
        ∃ φ : Chains z t ⟶ sHom (obj z) (obj t), B.ι ≫ φ = g ∧ φ ≫ G.map (obj z) (obj t) = τ) :
    ∃ φ : Chains z t ⟶ sHom (obj z) (obj t),
      (∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ w)
        (h : s ∈ (Chains.avoid c z t).obj d), s ∈ B.obj d →
        φ.app d s = P.app z t d s c hc h) ∧
      (∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t) (s : (Chains z e).obj d)
        (u : (Chains e t).obj d), Chains.comp s u ∈ B.obj d → φ.app d (Chains.comp s u) =
          sComp (P.app z e d s t htw (Chains.mem_avoid_of_lt het _))
            (P.app e t d u o how (Chains.mem_avoid_of_gt hoe _))) ∧
      ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d),
        (G.map (obj z) (obj t)).app d (φ.app d s) = T.app z t d s := by
  obtain ⟨g, hg₁, hg₂⟩ := P.exists_boxMap how htw hzo B hB
  let τ : Chains z t ⟶ sHom (G.obj (obj z)) (G.obj (obj t)) :=
    { app := fun d => ↾(T.app z t d)
      naturality := fun d d' θ => by
        ext s
        exact T.app_map z t θ s }
  have hgτ : g ≫ G.map (obj z) (obj t) = B.ι ≫ τ := by
    ext d ⟨s, hs⟩
    change (G.map _ _).app d (g.app d ⟨s, hs⟩) = T.app z t d s
    rcases hB d s hs with ⟨c, hc, h⟩ | ⟨e, he₁, he₂, he⟩
    · rw [hg₁ d s hs c hc h, hPT]
    · rw [hg₂ d s hs e he₁ he₂ he]
      unfold throughApp
      rw [map_app_sComp, hPT, hPT, ← T.app_comp, Chains.comp_cutLeft_cutRight _ _ s he]
  obtain ⟨φ, hφ, hφτ⟩ := hext g τ hgτ
  have hφ' : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ B.obj d),
      φ.app d s = g.app d ⟨s, hs⟩ := by
    intro d s hs
    rw [← hφ]
    rfl
  refine ⟨φ, fun d s c hc h hs => ?_, fun d e hoe het s u hs => ?_, fun d s => ?_⟩
  · rw [hφ' d s hs, hg₁ d s hs c hc h]
  · rw [hφ' d _ hs, hg₂ d _ hs e hoe het (Chains.comp_mem_through s u), throughApp_comp]
  · exact congrArg (fun ψ => ψ.app d s) hφτ

/-- Let `J` have least element `z`, covered by `o`, and greatest element `t > o`, and let a
partial diagram on the chains that avoid some element other than `z` lie over a coherent
diagram `T`.  If the maps of mapping objects are Kan fibrations and the morphism from `z` to
`o` is strictly coCartesian relative to `G`, the partial diagram extends over `T`. -/
theorem HornDiagram.exists_diagramOver {z o t : J} (hz : ∀ x, z ≤ x) (hzo : z < o)
    (hcov : ∀ x, z < x → o ≤ x) (hot : o < t) (ht : ∀ x, x ≤ t) {obj : J → C}
    (P : HornDiagram z obj) (T : Diagram fun a => G.obj (obj a))
    (hPT : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c a b).obj d),
      (G.map (obj a) (obj b)).app d (P.app a b d s c hc h) = T.app a b d s)
    [Fibration (G.map (obj z) (obj t))]
    (he : IsStrictlyCoCartesianRel G ((homEquiv' (obj z) (obj o)).symm
      (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t (hzo.trans hot).ne'
        (Chains.mem_avoid_of_lt hot _)))) :
    ∃ F : Diagram obj, F.Extends P ∧
      ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        (G.map (obj a) (obj b)).app d (F.app a b d s) = T.app a b d s := by
  have htz : t ≠ z := (hzo.trans hot).ne'
  have hoz : o ≠ z := hzo.ne'
  obtain ⟨φ₀, hφ₀a', hφ₀c', hφ₀T⟩ := P.exists_mapOver G hoz htz hzo.le T hPT (Chains.box z o t)
    (fun d s hs => hs.imp (fun ⟨c, hc, _, h⟩ => ⟨c, hc.ne', h⟩) id)
    (fun g τ => Chains.exists_lift_of_box hzo hot _ g τ)
  have hφ₀a : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c z t).obj d), φ₀.app d s = P.app z t d s c hc h := fun d s c hc h =>
    hφ₀a' d s c hc h (Or.inl ⟨c, lt_of_le_of_ne (hz c) hc.symm,
      lt_of_le_of_ne (ht c) (fun e => h 0 (e ▸ (s.obj 0).right)), h⟩)
  have hφ₀c : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
      (s : (Chains z e).obj d) (u : (Chains e t).obj d), φ₀.app d (Chains.comp s u) =
        sComp (P.app z e d s t htz (Chains.mem_avoid_of_lt het _))
          (P.app e t d u o hoz (Chains.mem_avoid_of_gt hoe _)) := fun d e hoe het s u =>
    hφ₀c' d e hoe het s u (Or.inr ⟨e, hoe, het, Chains.comp_mem_through s u⟩)
  set ε := (homEquiv' (obj z) (obj o)).symm (P.app z o (op ⦋0⦌) (Chains.edge z o hzo.le _) t htz
    (Chains.mem_avoid_of_lt hot _))
  have hE : ∀ d : SimplexCategoryᵒᵖ, constSimplex ε d =
      P.app z o d (Chains.edge z o hzo.le d) t htz (Chains.mem_avoid_of_lt hot _) := by
    intro d
    unfold constSimplex
    rw [Equiv.apply_symm_apply]
    exact (P.app_map z o _ _ t htz _).symm
  choose y hy huniq using fun (d : SimplexCategoryᵒᵖ) (u : (Chains o t).obj d) =>
    he (obj t) d (φ₀.app d (Chains.comp (Chains.edge z o hzo.le d) u)) (T.app o t d u) (by
      rw [hφ₀T, T.app_comp, ← map_app_constSimplex, hE, hPT]
      rfl)
  let φ₁ : Chains o t ⟶ sHom (obj o) (obj t) :=
    { app := fun d => ↾(y d)
      naturality := fun d d' θ => by
        ext u
        refine (huniq d' _ ((sHom (obj o) (obj t)).map θ (y d u)) ⟨?_, ?_⟩).symm
        · rw [NatTrans.naturality_apply, (hy d u).1]
          exact (T.app_map o t θ u).symm
        · rw [← map_constSimplex ε θ, ← sComp_map, (hy d u).2]
          exact (NatTrans.naturality_apply φ₀ θ _).symm }
  have hφ₁a : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains o t).obj d) (c : J) (hc : c ≠ z)
      (h : s ∈ (Chains.avoid c o t).obj d), φ₁.app d s = P.app o t d s c hc h := by
    intro d s c hc h
    refine (huniq d s _ ⟨hPT o t d s c hc h, ?_⟩).symm
    have hedge : Chains.edge z o hzo.le d ∈ (Chains.avoid c z o).obj d :=
      fun i hi => hi.elim hc (fun hco => h 0 (hco ▸ (s.obj 0).left))
    rw [hE, hφ₀a d _ c hc (Chains.comp_mem_avoid hedge h)]
    exact (P.app_comp' _ _ c t c hc htz hc _ _ _).symm
  have hφ₁c : ∀ (d : SimplexCategoryᵒᵖ) (e : J) (hoe : o < e) (het : e < t)
      (s : (Chains o e).obj d) (u : (Chains e t).obj d), φ₁.app d (Chains.comp s u) =
        sComp (P.app o e d s t htz (Chains.mem_avoid_of_lt het _))
          (P.app e t d u o hoz (Chains.mem_avoid_of_gt hoe _)) := by
    intro d e hoe het s u
    refine (huniq d _ _ ⟨?_, ?_⟩).symm
    · rw [map_app_sComp, hPT, hPT, T.app_comp]
    · rw [hE, ← sComp_assoc, ← Chains.comp_assoc, hφ₀c d e hoe het,
        ← P.app_comp' (Chains.edge z o hzo.le d) s t t t htz htz htz
          (Chains.mem_avoid_of_lt het _) _ _]
  obtain ⟨F, hF, hF₀, hF₁⟩ := P.exists_diagram_with_maps hz hzo hcov hot ht φ₀ φ₁ hφ₀a hφ₀c
    (fun d u => by rw [← hE]; exact (hy d u).2) hφ₁a hφ₁c
  refine ⟨F, hF, fun a b d s => ?_⟩
  rcases eq_or_ne b t with hb | hb
  swap
  · rw [hF a b d s t htz (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s), hPT]
  subst b
  rcases eq_or_lt_of_le (hz a) with rfl | ha
  · rw [hF₀, hφ₀T]
  rcases eq_or_lt_of_le (hcov a ha) with rfl | ha
  · rw [hF₁]
    exact (hy d s).1
  · rw [hF a t d s o hoz (Chains.mem_avoid_of_gt ha s), hPT]

/-- Let `J` have least element `z` and greatest element `t`, let `k` be strictly between them,
and let a partial diagram on the chains that avoid some element other than `k` lie over a
coherent diagram `T`.  If the map of mapping objects from `obj z` to `obj t` is a Kan fibration,
the partial diagram extends over `T`. -/
theorem HornDiagram.exists_diagramOver_of_inner {z k t : J} (hz : ∀ x, z ≤ x) (hzk : z < k)
    (hkt : k < t) (ht : ∀ x, x ≤ t) {obj : J → C} (P : HornDiagram k obj)
    (T : Diagram fun a => G.obj (obj a))
    (hPT : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) (c : J) (hc : c ≠ k)
      (h : s ∈ (Chains.avoid c a b).obj d),
      (G.map (obj a) (obj b)).app d (P.app a b d s c hc h) = T.app a b d s)
    [Fibration (G.map (obj z) (obj t))] :
    ∃ F : Diagram obj, F.Extends P ∧
      ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
        (G.map (obj a) (obj b)).app d (F.app a b d s) = T.app a b d s := by
  obtain ⟨φ, hφa, hφc, hφT⟩ := P.exists_mapOver G hzk.ne hkt.ne' le_rfl T hPT
    (Chains.innerBox z k t) (fun d s hs => hs.imp (fun ⟨c, _, _, hc, h⟩ => ⟨c, hc, h⟩) id)
    (fun g τ => Chains.exists_lift_of_innerBox hzk hkt _ g τ)
  obtain ⟨F, hF, hFφ⟩ := P.exists_diagram_of_innerMap hz hzk hkt ht φ
    (fun d s c hc h => hφa d s c hc h (Or.inl ⟨c,
      lt_of_le_of_ne (hz c) (fun e => h 0 (e ▸ (s.obj 0).left)),
      lt_of_le_of_ne (ht c) (fun e => h 0 (e ▸ (s.obj 0).right)), hc, h⟩))
    (fun d e hze het s u => hφc d e hze het s u
      (Or.inr ⟨e, hze, het, Chains.comp_mem_through s u⟩))
  refine ⟨F, hF, fun a b d s => ?_⟩
  rcases eq_or_ne b t with hb | hb
  swap
  · rw [hF a b d s t hkt.ne' (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s), hPT]
  subst b
  rcases eq_or_lt_of_le (hz a) with rfl | ha
  · rw [hFφ, hφT]
  · rw [hF a t d s z hzk.ne (Chains.mem_avoid_of_gt ha s), hPT]

end Lifting

section Horns

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- The value of a map out of a standard simplex at a simplex is the image of its value at the
top simplex under the corresponding operator. -/
theorem app_objEquiv_symm {X : SSet.{w}} {m r : ℕ} (τ : Δ[m] ⟶ X) (f : ⦋r⦌ ⟶ ⦋m⦌) :
    τ.app (op ⦋r⦌) (stdSimplex.objEquiv.symm f) = X.map f.op (yonedaEquiv τ) :=
  (congrArg (τ.app _) (by rw [← Category.comp_id f]; rfl :
    stdSimplex.objEquiv.symm f =
      (Δ[m] : SSet.{w}).map f.op (stdSimplex.objEquiv.symm (𝟙 _)))).trans
    (NatTrans.naturality_apply τ f.op _)

/-- The restriction of the partial diagram of a horn of the coherent nerve along the map that
omits `c` is the face of the horn opposite to `c`. -/
theorem HornDiagram.isFace_ofHorn {n : ℕ} {k : Fin (n + 3)}
    (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C) (c : Fin (n + 3)) (hc : c ≠ k) :
    (HornDiagram.ofHorn σ₀).IsFace (faceMap n c) (ULift.up c)
      (fun h => hc (congrArg ULift.down h)) (faceMap_ne n c) (σ₀.app _ (horn.face k c hc)) :=
  fun i j d s => (mk_sCast _ _ _).trans
    ((chainValue_map (hornCollapse σ₀ c hc) (SimplexCategory.δ c) d s).symm.trans
      (congrArg (fun x => chainValue x d ⟨i, j, s⟩)
        (map_hornCollapse σ₀ c hc (SimplexCategory.δ c) fun l => Fin.succAbove_ne c l)))

variable (G : EnrichedFunctor SSet.{v} C D) {n : ℕ} {k : Fin (n + 3)}
  (σ₀ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve C)
  (τ : (Δ[n + 2] : SSet.{max u v}) ⟶ SimplicialNerve D)

/-- If a horn of the coherent nerve of `C` lies over a simplex of the coherent nerve of `D`,
the objects of the simplex are the images of those of the horn. -/
theorem obj_eq_of_comp_eq (hτ : σ₀ ≫ mapOfEnriched G = Λ[n + 2, k].ι ≫ τ)
    (a : ULift.{v} (Fin (n + 3))) :
    EnrichedFunctor.obj (yonedaEquiv τ) ⟨a⟩ = G.obj (hornObj σ₀ a) := by
  have h1 := congrArg (fun φ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve D =>
    φ.app (op ⦋0⦌) (horn.const n k a.down (op ⦋0⦌))) hτ
  have h2 : τ.app (op ⦋0⦌) (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋n + 2⦌ a.down)) =
      _ := app_objEquiv_symm τ _
  exact congrArg (fun x : EnrichedFunctor SSet.{v}
    (SimplicialThickening (ULift.{v} (Fin 1))) D => x.obj ⟨ULift.up 0⟩) (h2.symm.trans h1.symm)

/-- The coherent diagram of a simplex of the coherent nerve of `D` over which a horn of the
coherent nerve of `C` lies. -/
noncomputable def Diagram.ofBase (hτ : σ₀ ≫ mapOfEnriched G = Λ[n + 2, k].ι ≫ τ) :
    Diagram fun a => G.obj (hornObj σ₀ a) :=
  Diagram.ofFunctor (yonedaEquiv τ) (obj_eq_of_comp_eq G σ₀ τ hτ)

/-- The partial diagram of a horn over a simplex lies over the diagram of the simplex. -/
theorem map_app_ofHorn (hτ : σ₀ ≫ mapOfEnriched G = Λ[n + 2, k].ι ≫ τ)
    (a b : ULift.{v} (Fin (n + 3))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
    (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up k)
    (h : s ∈ (Chains.avoid c a b).obj d) :
    (G.map (hornObj σ₀ a) (hornObj σ₀ b)).app d ((HornDiagram.ofHorn σ₀).app a b d s c hc h) =
      (Diagram.ofBase G σ₀ τ hτ).app a b d s := by
  have hc' : c.down ≠ k := fun h0 => hc (ULift.ext _ _ h0)
  have hk : k ∉ ({c.down} : Finset (Fin (n + 3))) := by simpa using hc'.symm
  let e : ⦋n + 2⦌ ⟶ ⦋n + 2⦌ := SimplexCategory.Hom.mk (skipTo k {c.down} hk)
  have h1 : (mapOfEnriched G).app (op ⦋n + 2⦌) (hornCollapse σ₀ c.down hc') =
      (SimplicialNerve D).map e.op (yonedaEquiv τ) :=
    (congrArg (fun φ : (Λ[n + 2, k] : SSet.{max u v}) ⟶ SimplicialNerve D =>
      φ.app (op ⦋n + 2⦌) (hornSimplex k e c.down hc'
        (skipTo_ne k {c.down} hk (Finset.mem_singleton_self _)))) hτ).trans
      (app_objEquiv_symm τ e)
  refine (map_app_sCast G _ _ _).trans (sCast_eq_of_sigma_eq _ _ _ _ _ _ ?_)
  refine Eq.trans (congrArg (fun x => chainValue x d ⟨a, b, s⟩) h1) ?_
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 3)))) D :=
    yonedaEquiv τ
  refine (chainValue_map S e d s).trans ?_
  refine Eq.trans (congrArg (chainValue S d) ?_) (rfl : chainValue S d ⟨a, b, s⟩ = _)
  exact Chains.sigma_push_eq _ s fun i x hx => by
    apply ULift.ext
    refine skipTo_of_notMem k {c.down} hk ?_
    rw [Finset.mem_singleton]
    exact fun hxc => h i ((ULift.ext _ _ hxc : x = c) ▸ hx)

/-- A coherent diagram that extends the partial diagram of a horn over the diagram of a simplex
is a filler of the horn over the simplex. -/
theorem exists_fill_of_diagramOver (hτ : σ₀ ≫ mapOfEnriched G = Λ[n + 2, k].ι ≫ τ)
    (F : Diagram (hornObj σ₀)) (hF : F.Extends (HornDiagram.ofHorn σ₀))
    (hFT : ∀ (a b : ULift.{v} (Fin (n + 3))) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      (G.map (hornObj σ₀ a) (hornObj σ₀ b)).app d (F.app a b d s) =
        (Diagram.ofBase G σ₀ τ hτ).app a b d s) :
    ∃ σ : Δ[n + 2] ⟶ SimplicialNerve C,
      Λ[n + 2, k].ι ≫ σ = σ₀ ∧ σ ≫ mapOfEnriched G = τ := by
  refine ⟨yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌),
    ι_comp_yonedaEquiv_symm_toFunctor k σ₀ _ (HornDiagram.isFace_ofHorn σ₀) F hF, ?_⟩
  refine (yonedaEquiv_symm_comp _ _).trans (yonedaEquiv.symm_apply_eq.2 ?_)
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  exact (congrArg (fun p => (⟨G.obj (hornObj σ₀ i.as), G.obj (hornObj σ₀ j.as), p⟩ :
    Σ X Y : D, (sHom X Y).obj d)) (hFT i.as j.as d s)).trans (mk_sCast _ _ _)

/-- The map of coherent nerves of a simplicial functor whose maps on mapping objects are Kan
fibrations is an inner fibration. -/
theorem innerFibration_mapOfEnriched (hG : ∀ X Y : C, Fibration (G.map X Y)) :
    InnerFibration (mapOfEnriched G) := by
  refine ⟨fun _ _ _ hi => ?_⟩
  obtain @⟨m, i, h0, hm⟩ := hi
  refine ⟨fun {σ₁ τ₁} sq => ?_⟩
  obtain ⟨F, hF, hFT⟩ := (HornDiagram.ofHorn σ₁).exists_diagramOver_of_inner G
    (z := ULift.up 0) (t := ULift.up (Fin.last _)) (fun x => Fin.zero_le x.down) h0 hm
    (fun x => Fin.le_last x.down) (Diagram.ofBase G σ₁ τ₁ sq.w) (map_app_ofHorn G σ₁ τ₁ sq.w)
  obtain ⟨σ, h₁, h₂⟩ := exists_fill_of_diagramOver G σ₁ τ₁ sq.w F hF hFT
  exact ⟨⟨{ l := σ, fac_left := h₁, fac_right := h₂ }⟩⟩

/-- The edge of a morphism that is strictly coCartesian relative to a simplicial functor with
Kan fibrations on mapping objects is coCartesian for the map of coherent nerves. -/
theorem isCoCartesianEdge_mapOfEnriched (hG : ∀ X Y : C, Fibration (G.map X Y)) {X Y : C}
    (e : X ⟶ Y) (he : IsStrictlyCoCartesianRel G e) :
    InfinityCat.IsCoCartesianEdge (mapOfEnriched G)
      ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e)) := by
  intro n σ₀ τ hτ hedge
  let P := HornDiagram.ofHorn σ₀
  have hzo : (ULift.up (0 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up 1 :=
    (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1)
  have hot : (ULift.up (1 : Fin (n + 3)) : ULift.{v} (Fin (n + 3))) < ULift.up (Fin.last _) := by
    change (1 : Fin (n + 3)) < Fin.last _
    rw [Fin.lt_def]
    simp
  have key := hornDiagram_app_edge σ₀ P (HornDiagram.isFace_ofHorn σ₀) hzo.le
    (ULift.up (Fin.last _)) (hzo.trans hot).ne' (Chains.mem_avoid_of_lt hot _)
  rw [hedge] at key
  have key' := key.trans (congrArg (fun f : X ⟶ Y => (⟨X, Y, f⟩ : Σ X Y : C, X ⟶ Y))
    (underlying_ofOrderFunctor_map_edgePath _ _ _ _))
  have hrel : ∀ t : Σ X Y : C, X ⟶ Y, t = ⟨X, Y, e⟩ → IsStrictlyCoCartesianRel G t.2.2 := by
    rintro t rfl
    exact he
  obtain ⟨F, hF, hFT⟩ := P.exists_diagramOver G (z := ULift.up 0) (o := ULift.up 1)
    (t := ULift.up (Fin.last _)) (fun x => Fin.zero_le x.down) hzo
    (fun x hx => Fin.one_le_of_ne_zero (Fin.pos_iff_ne_zero.1 hx)) hot
    (fun x => Fin.le_last x.down) (Diagram.ofBase G σ₀ τ hτ) (map_app_ofHorn G σ₀ τ hτ)
    (hrel _ key')
  exact exists_fill_of_diagramOver G σ₀ τ hτ F hF hFT

/-- A simplicial functor with Kan fibrations on mapping objects, such that every morphism out
of the image of an object lifts to a strictly coCartesian one, gives a coCartesian fibration of
coherent nerves. -/
theorem isCoCartesianFibration_mapOfEnriched (hG : ∀ X Y : C, Fibration (G.map X Y))
    (hlift : ∀ (X : C) (Z : D) (φ : G.obj X ⟶ Z), ∃ (Y : C) (e : X ⟶ Y) (h : G.obj Y = Z),
      (underlying G).map e ≫ eqToHom h = φ ∧ IsStrictlyCoCartesianRel G e) :
    InfinityCat.IsCoCartesianFibration (mapOfEnriched G) := by
  refine ⟨innerFibration_mapOfEnriched G hG, fun x f hf => ?_⟩
  let a : C := EnrichedFunctor.obj x ⟨ULift.up 0⟩
  have h0 : EnrichedFunctor.obj f ⟨ULift.up 0⟩ = G.obj a :=
    congrArg (fun y : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) D =>
      y.obj ⟨ULift.up 0⟩) hf
  let φ := (underlying f).map (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  obtain ⟨Y, e, hY, he, hec⟩ := hlift a _ (eqToHom h0.symm ≫ φ)
  refine ⟨(ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ e), ?_, ?_,
    isCoCartesianEdge_mapOfEnriched G hG e hec⟩
  · refine enrichedFunctor_ext_of_sigma fun ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ d s => ?_
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rw [Chains.eq_id s]
    exact congrArg (fun p => (⟨a, a, p⟩ : Σ X Y : C, (sHom X Y).obj d))
      ((map_app_chainsId (J := ULift.{v} (Fin 1)) _ ⟨0⟩ d).trans
        (map_app_chainsId (J := ULift.{v} (Fin 1)) x ⟨0⟩ d).symm)
  · refine (congrArg (fun ψ : nerve C ⟶ SimplicialNerve D =>
      ψ.app (op ⦋1⦌) (ComposableArrows.mk₁ e)) (ofNerve_comp_mapOfEnriched G)).trans ?_
    refine Eq.trans (congrArg ((ofNerve D).app (op ⦋1⦌)) ?_) (eq_ofOrderFunctor_mk₁ f).symm
    refine ComposableArrows.ext₁ h0.symm hY ?_
    change (underlying G).map e = eqToHom h0.symm ≫ φ ≫ eqToHom hY.symm
    exact eq_comp_eqToHom hY _ _ he

end Horns

end CoherentNerve
