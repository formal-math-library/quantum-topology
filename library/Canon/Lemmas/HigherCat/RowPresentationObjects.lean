import Canon.Lemmas.HigherCat.AlgGammaNerve
import Canon.Lemmas.HigherCat.AlgRowsObjects
import Canon.Lemmas.HigherCat.DeltaPowerTruthValues
import Canon.Lemmas.HigherCat.Discrete
import Canon.Lemmas.InfinityCat.CompositeZero

/-!
# The objects of a presented `Γ`-object with discrete levels

Let the row `q` present a `Γ`-object `N` with discrete levels.  An object `P` of the `k`-th
power of `q` at which the degenerate edge is coCartesian is a composite algebra with no
multiplication, and so gives a point of the level `0` of the composite algebras, whose component
corresponds to a vertex of `N⟨k⟩`, its class.  Every vertex is the class of such an object, the
classes are natural in `⟨k⟩`, and an edge between two objects gives an edge between their
classes.

## Main results

* `HigherCat.IsClassOf`: the relation between objects and their classes.
* `HigherCat.exists_isClassOf_left`, `HigherCat.exists_isClassOf_right`,
  `HigherCat.IsClassOf.map`, `HigherCat.IsClassOf.exists_edge`: its properties.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace InfinityCat

variable {C : SSet.{u}}

/-- The image of a vertex under the map to the maps from `O` is the constant map at it. -/
theorem curry_snd_app_vertex (O : SSet.{u}) (v : C _⦋0⦌) :
    (MonoidalClosed.curry (snd O C)).app _ v = homVertexEquiv O C (SSet.const v) := by
  rw [← Equiv.symm_apply_eq, homVertexEquiv_symm_app_eq_lift_comp_uncurry,
    MonoidalClosed.uncurry_curry, lift_snd]

/-- The simplices all of whose vertices have coCartesian degenerate edges are, with no tensor
products, simplices of composite algebras. -/
theorem curry_snd_app_mem_compositeAlg_zero {p : C ⟶ NDelta.{u} 0} [IsDeltaMonoidal 0 p]
    (I : Fin 0 → SimplexCategory) {Δ : SimplexCategoryᵒᵖ} (z : C.obj Δ)
    (hz : ∀ v : ⦋0⦌ ⟶ Δ.unop, IsCoCartesianEdge p (C.σ 0 (C.map v.op z))) :
    (MonoidalClosed.curry (snd (NDelta.over.{u} I) C)).app _ z ∈ (compositeAlg p I).obj Δ := by
  have key : ∀ v : ⦋0⦌ ⟶ Δ.unop,
      DeltaAlg.IsComposite p I ((homVertexEquiv (NDelta.over.{u} I) C).symm
        (((ihom (NDelta.over.{u} I)).obj C).map v.op
          ((MonoidalClosed.curry (snd (NDelta.over.{u} I) C)).app _ z))) := fun v => by
    rw [← NatTrans.naturality_apply, curry_snd_app_vertex, Equiv.symm_apply_apply]
    exact isComposite_zero_const I _ (hz v)
  refine ⟨⟨?_, (mem_fullSubcomplex_iff _).2 fun v => (key v).2.2.1⟩,
    (mem_fullSubcomplex_iff _).2 key⟩
  exact (Subcomplex.mem_ofSimplex_obj_iff _ _).2
    ⟨SimplexCategory.const _ _ 0, Subsingleton.elim _ _⟩

/-- With no tensor products a composite algebra is the constant map at an object with
coCartesian degenerate edge. -/
theorem exists_eq_curry_snd_of_mem_compositeAlg_zero {p : C ⟶ NDelta.{u} 0}
    (I : Fin 0 → SimplexCategory) (x : ((ihom (NDelta.over.{u} I)).obj C) _⦋0⦌)
    (hx : x ∈ (compositeAlg p I).obj _) :
    IsDeltaMonoidal 0 p ∧ ∃ c : C _⦋0⦌, IsCoCartesianEdge p (C.σ 0 c) ∧
      (MonoidalClosed.curry (snd (NDelta.over.{u} I) C)).app _ c = x := by
  obtain ⟨c, hc⟩ := NDelta.exists_eq_const_of_over_zero I
    ((homVertexEquiv (NDelta.over.{u} I) C).symm x)
  have h := (vertex_mem_fullSubcomplex_iff _).1 hx.2
  obtain ⟨hp, -, ⟨-, halg⟩, -⟩ := h
  refine ⟨hp, c, ?_, ?_⟩
  · let v₀ : (NDelta.over.{u} I) _⦋0⦌ := nerveEquiv.symm (op (Over.mk (𝟙 (DeltaN.of.{u} I))))
    have he := halg ((NDelta.over.{u} I).σ 0 v₀) (fun n σ₀ τ _ _ =>
      ⟨SSet.const v₀, NDelta.hom_over_zero_ext I _ _ _, NDelta.hom_zero_ext _ _ _⟩)
      (fun i => i.elim0)
    rwa [hc, const_app_edge] at he
  · rw [curry_snd_app_vertex, ← hc, Equiv.apply_symm_apply]

end InfinityCat

namespace HigherCat

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- A simplex of the power all of whose vertices have coCartesian degenerate edges gives a
chain of composite algebras. -/
theorem algChainVertex_mem_algLevel_zero {C : SSet.{u}} {p : C ⟶ NDelta.{u} 0}
    [IsDeltaMonoidal 0 p] (K : Fin (0 + 1) → SimplexCategory) (x : C.obj (op (K (Fin.last 0))))
    (hx : ∀ v : ⦋0⦌ ⟶ K (Fin.last 0), IsCoCartesianEdge p (C.σ 0 (C.map v.op x))) :
    algChainVertex C K x ∈
      (algLevel p ((initFunctor 0).obj K) (K (Fin.last 0))).obj (op ⦋0⦌) := by
  have hM : Subcomplex.range (yonedaEquiv.symm x ≫
      MonoidalClosed.curry (snd (NDelta.over.{u} ((initFunctor 0).obj K)) C)) ≤
      compositeAlg p ((initFunctor 0).obj K) := by
    rintro Δ _ ⟨y, rfl⟩
    exact curry_snd_app_mem_compositeAlg_zero _ _ fun v => by
      have h : C.map v.op ((yonedaEquiv.symm x).app Δ y) =
          C.map (v ≫ stdSimplex.objEquiv y).op x :=
        (Functor.map_comp_apply C _ _ x).symm
      exact h.symm ▸ hx _
  refine ⟨⟨homVertexEquiv _ _ (Subcomplex.lift _ hM), vertex_mem_core _ _⟩, ?_⟩
  exact (homVertexEquiv_comp _ _).symm.trans (congrArg (homVertexEquiv _ _)
    (Subcomplex.lift_ι _ hM))

variable {N : SegalGamma ⥤ SSet.{u}} {Y B : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1}

/-- Given natural maps `i : N ⟶ B` and `j : Y ⟶ B`, with the discrete levels of `N`, and a map
`ι` from `Y` to all maps into the powers of `q`, a vertex `c` of `N⟨k⟩` *is the class of* the
object `P` of the `k`-th power if a point of `Y` over the constant algebra at `P` has, in `B`,
the component of `c`. -/
def IsClassOf (ι : Y ⟶ gammaAmbient V 0) (i : N ⋙ discreteSpace ⟶ B) (j : Y ⟶ B)
    (k : SegalGamma) (P : (deltaPower q 0 k : SSet.{u}) _⦋0⦌) (c : (N.obj k) _⦋0⦌) : Prop :=
  ∃ y : ((Y.obj k).obj (op (zeroIndex (0 + 1)))) _⦋0⦌,
    ((ι.app k).app (op (zeroIndex (0 + 1)))).app _ y =
        (((gammaChainMap q).app k).app (op (zeroIndex (0 + 1)))).app (op ⦋0⦌) P ∧
      SSet.mapπ₀ ((j.app k).app (op (zeroIndex (0 + 1)))) (SSet.π₀.mk y) =
        SSet.mapπ₀ ((i.app k).app (op (zeroIndex (0 + 1))))
          (SSet.π₀.mk (X := discrete.obj ((N.obj k) _⦋0⦌)) c)

/-- The chain of a simplex, in the ambient space of the powers. -/
theorem gammaChainMap_app_app (k : SegalGamma) (K : Fin (0 + 1) → SimplexCategory)
    (x : (deltaPower q 0 k : SSet.{u}).obj (op (K (Fin.last 0)))) :
    (((gammaChainMap q).app k).app (op K)).app (op ⦋0⦌) x =
      (((algAmbient 0).map (deltaPower q 0 k).ι).app (op K)).app _
        (algChainVertex (deltaPower q 0 k : SSet.{u}) K x) := by
  refine Eq.trans ?_ (algAmbient_map_algChainVertex (deltaPower q 0 k).ι K x).symm
  exact discreteVertexMap_app_zero
    (algChainVertex ((ihom (gammaUnder.{u}.obj (op k))).obj V ⊗ NDelta.{u} 0) K)
    ((deltaPower q 0 k).ι.app _ x)

variable {ι : Y ⟶ gammaAmbient V 0}
  (hι : ∀ (k : SegalGamma) (K : Fin (0 + 1) → SimplexCategory), Mono ((ι.app k).app (op K)) ∧
    Subcomplex.range ((ι.app k).app (op K)) =
      (algLevel (deltaPower.proj q 0 k) ((initFunctor 0).obj K) (K (Fin.last 0))).image
        (((algAmbient 0).map (deltaPower q 0 k).ι).app (op K)))

include hι in
/-- The points of the level `0` are objects with coCartesian degenerate edge. -/
theorem exists_eq_gammaChainMap (k : SegalGamma)
    (y : ((Y.obj k).obj (op (zeroIndex (0 + 1)))) _⦋0⦌) :
    IsDeltaMonoidal 0 (deltaPower.proj q 0 k) ∧ ∃ P : (deltaPower q 0 k : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge (deltaPower.proj q 0 k) ((deltaPower q 0 k : SSet.{u}).σ 0 P) ∧
        ((ι.app k).app (op (zeroIndex (0 + 1)))).app _ y =
          (((gammaChainMap q).app k).app (op (zeroIndex (0 + 1)))).app (op ⦋0⦌) P := by
  have hy : ((ι.app k).app (op (zeroIndex (0 + 1)))).app _ y ∈
      (Subcomplex.range ((ι.app k).app (op (zeroIndex (0 + 1))))).obj _ := ⟨y, rfl⟩
  rw [(hι k _).2] at hy
  obtain ⟨w, hw, hwy⟩ := hy
  obtain ⟨x, hx, rfl⟩ := (mem_range_core_ihom_point_iff _ w).1 hw
  obtain ⟨hp, P, hP, rfl⟩ := exists_eq_curry_snd_of_mem_compositeAlg_zero _ x hx
  refine ⟨hp, P, hP, hwy.symm.trans ?_⟩
  rw [gammaChainMap_app_app]
  refine congrArg _ ?_
  rw [curry_snd_app_vertex]
  refine congrArg (homVertexEquiv _ _) ?_
  refine (const_comp P (MonoidalClosed.curry (snd _ _))).symm.trans ?_
  exact congrArg (· ≫ _) ((Equiv.eq_symm_apply _).2 (yonedaEquiv_const P))

include hι in
/-- The points of a level come from chains of objects with coCartesian degenerate edges. -/
theorem exists_app_eq_gammaChainMap (k : SegalGamma) [IsDeltaMonoidal 0 (deltaPower.proj q 0 k)]
    (K : Fin (0 + 1) → SimplexCategory)
    (x : (deltaPower q 0 k : SSet.{u}).obj (op (K (Fin.last 0))))
    (hx : ∀ v : ⦋0⦌ ⟶ K (Fin.last 0), IsCoCartesianEdge (deltaPower.proj q 0 k)
      ((deltaPower q 0 k : SSet.{u}).σ 0 ((deltaPower q 0 k : SSet.{u}).map v.op x))) :
    ∃ y : ((Y.obj k).obj (op K)) _⦋0⦌, ((ι.app k).app (op K)).app _ y =
      (((gammaChainMap q).app k).app (op K)).app (op ⦋0⦌) x := by
  have hy : (((gammaChainMap q).app k).app (op K)).app (op ⦋0⦌) x ∈
      (Subcomplex.range ((ι.app k).app (op K))).obj (op ⦋0⦌) := by
    rw [(hι k K).2, gammaChainMap_app_app]
    exact ⟨_, algChainVertex_mem_algLevel_zero K x hx, rfl⟩
  exact hy

include hι in
theorem injective_app_app (k : SegalGamma) (K : Fin (0 + 1) → SimplexCategory) :
    Function.Injective (((ι.app k).app (op K)).app (op ⦋0⦌)) :=
  have := (hι k K).1
  (mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 this) (op ⦋0⦌))

variable {i : N ⋙ discreteSpace ⟶ B} {j : Y ⟶ B}
  (hw : ∀ (k : SegalGamma) (K : (Fin (0 + 1) → SimplexCategory)ᵒᵖ),
    IsWeakEquivalence ((i.app k).app K) ∧ IsWeakEquivalence ((j.app k).app K))

include hι hw in
/-- Every vertex is a class, of an object with coCartesian degenerate edge. -/
theorem exists_isClassOf_right (k : SegalGamma) (c : (N.obj k) _⦋0⦌) :
    IsDeltaMonoidal 0 (deltaPower.proj q 0 k) ∧
      ∃ P, IsCoCartesianEdge (deltaPower.proj q 0 k) ((deltaPower q 0 k : SSet.{u}).σ 0 P) ∧
        IsClassOf ι i j k P c := by
  obtain ⟨d, hd⟩ := (hw k (op (zeroIndex (0 + 1)))).2.bijective_mapπ₀.2
    (SSet.mapπ₀ ((i.app k).app (op (zeroIndex (0 + 1))))
      (SSet.π₀.mk (X := discrete.obj ((N.obj k) _⦋0⦌)) c))
  induction d using SSet.π₀.rec with | _ y =>
  obtain ⟨hp, P, hP, hy⟩ := exists_eq_gammaChainMap hι k y
  exact ⟨hp, P, hP, y, hy, hd⟩

include hι hw in
/-- Every object with coCartesian degenerate edge has a class. -/
theorem exists_isClassOf_left (k : SegalGamma) [IsDeltaMonoidal 0 (deltaPower.proj q 0 k)]
    (P : (deltaPower q 0 k : SSet.{u}) _⦋0⦌)
    (hP : IsCoCartesianEdge (deltaPower.proj q 0 k) ((deltaPower q 0 k : SSet.{u}).σ 0 P)) :
    ∃ c, IsClassOf ι i j k P c := by
  obtain ⟨y, hy⟩ := exists_app_eq_gammaChainMap hι k (zeroIndex (0 + 1)) P fun v => by
    obtain rfl : v = 𝟙 _ := SimplexCategory.isTerminalZero.hom_ext _ _
    rwa [op_id, CategoryTheory.Functor.map_id_apply]
  obtain ⟨d, hd⟩ := (hw k (op (zeroIndex (0 + 1)))).1.bijective_mapπ₀.2
    (SSet.mapπ₀ ((j.app k).app (op (zeroIndex (0 + 1)))) (SSet.π₀.mk y))
  induction d using SSet.π₀.rec with | _ c =>
  exact ⟨c, y, hy, hd.symm⟩

/-- Classes are natural in `⟨k⟩`. -/
theorem IsClassOf.map {k k' : SegalGamma} (f : k ⟶ k')
    {P : (deltaPower q 0 k : SSet.{u}) _⦋0⦌} {c : (N.obj k) _⦋0⦌} (h : IsClassOf ι i j k P c) :
    IsClassOf ι i j k' ((deltaPowerMap q 0 f).app _ P) ((N.map f).app _ c) := by
  obtain ⟨y, hy, hd⟩ := h
  refine ⟨((Y.map f).app _).app _ y, ?_, ?_⟩
  · refine (congrArg (fun φ => φ.app (op ⦋0⦌) y)
      (congrArg (fun φ => φ.app (op (zeroIndex (0 + 1)))) (ι.naturality f))).trans ?_
    refine (congrArg ((((gammaAmbient V 0).map f).app (op (zeroIndex (0 + 1)))).app _) hy).trans ?_
    exact congrArg (fun φ => φ.app (op ⦋0⦌) P)
      (congrArg (fun φ => φ.app (op (zeroIndex (0 + 1)))) ((gammaChainMap q).naturality f).symm)
  · rw [← SSet.mapπ₀_mk, ← SSet.mapπ₀_comp_apply, ← NatTrans.comp_app, j.naturality,
      NatTrans.comp_app, SSet.mapπ₀_comp_apply, hd]
    let x₀ : SSet.π₀ (((N ⋙ discreteSpace).obj k).obj (op (zeroIndex (0 + 1)))) :=
      SSet.π₀.mk (X := discrete.obj ((N.obj k) _⦋0⦌)) c
    exact (SSet.mapπ₀_comp_apply _ _ x₀).symm.trans
      ((congrArg (fun φ => SSet.mapπ₀ φ x₀) (congrArg (fun φ => φ.app (op (zeroIndex (0 + 1))))
        (i.naturality f)).symm).trans (SSet.mapπ₀_comp_apply _ _ x₀))

include hι hw in
/-- An edge between objects gives an edge between their classes. -/
theorem IsClassOf.exists_edge {k : SegalGamma} {P P' : (deltaPower q 0 k : SSet.{u}) _⦋0⦌}
    {c c' : (N.obj k) _⦋0⦌} (h : IsClassOf ι i j k P c) (h' : IsClassOf ι i j k P' c')
    (hP : IsCoCartesianEdge (deltaPower.proj q 0 k) ((deltaPower q 0 k : SSet.{u}).σ 0 P))
    (hP' : IsCoCartesianEdge (deltaPower.proj q 0 k) ((deltaPower q 0 k : SSet.{u}).σ 0 P'))
    [IsDeltaMonoidal 0 (deltaPower.proj q 0 k)]
    (e : (deltaPower q 0 k : SSet.{u}) _⦋1⦌) (he₁ : (deltaPower q 0 k : SSet.{u}).δ 1 e = P)
    (he₀ : (deltaPower q 0 k : SSet.{u}).δ 0 e = P') :
    ∃ a : (N.obj k) _⦋1⦌, (N.obj k).δ 1 a = c ∧ (N.obj k).δ 0 a = c' := by
  let K : Fin (0 + 1) → SimplexCategory := fun _ => ⦋1⦌
  obtain ⟨y, hy⟩ := exists_app_eq_gammaChainMap hι k K e fun v => by
    obtain ⟨a, rfl⟩ : ∃ a : Fin 2, v = SimplexCategory.const ⦋0⦌ ⦋1⦌ a :=
      ⟨v.toOrderHom 0, SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x => by
        rw [Fin.eq_zero x]; rfl))⟩
    fin_cases a
    · have : (deltaPower q 0 k : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op e = P :=
        (congrArg (fun g => (deltaPower q 0 k : SSet.{u}).map (Quiver.Hom.op g) e)
          SimplexCategory.δ_one_eq_const.symm).trans he₁
      exact this.symm ▸ hP
    · have : (deltaPower q 0 k : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op e = P' :=
        (congrArg (fun g => (deltaPower q 0 k : SSet.{u}).map (Quiver.Hom.op g) e)
          SimplexCategory.δ_zero_eq_const.symm).trans he₀
      exact this.symm ▸ hP'
  obtain ⟨d, hd⟩ := (hw k (op K)).1.bijective_mapπ₀.2
    (SSet.mapπ₀ ((j.app k).app (op K)) (SSet.π₀.mk y))
  induction d using SSet.π₀.rec with | _ a =>
  have key : ∀ (φ : zeroIndex (0 + 1) ⟶ K) {P₀ : (deltaPower q 0 k : SSet.{u}) _⦋0⦌}
      {c₀ : (N.obj k) _⦋0⦌}, IsClassOf ι i j k P₀ c₀ →
      (deltaPower q 0 k : SSet.{u}).map (φ (Fin.last 0)).op e = P₀ →
      (N.obj k).map (φ (Fin.last 0)).op a = c₀ := by
    intro φ P₀ c₀ h₀ he
    obtain ⟨y₀, hy₀, hd₀⟩ := h₀
    have hyy : ((Y.obj k).map φ.op).app _ y = y₀ := by
      apply injective_app_app hι k _
      rw [hy₀, ← he]
      refine (congrArg (fun ψ => ψ.app (op ⦋0⦌) y) ((ι.app k).naturality φ.op)).trans ?_
      refine (congrArg ((((gammaAmbient V 0).obj k).map φ.op).app _) hy).trans ?_
      exact congrArg (fun ψ => ψ.app (op ⦋0⦌) e) (((gammaChainMap q).app k).naturality φ.op).symm
    have hi₀ := (hw k (op (zeroIndex (0 + 1)))).1.bijective_mapπ₀
    have := hi₀.1 (a₁ := SSet.mapπ₀ (((N ⋙ discreteSpace).obj k).map φ.op) (SSet.π₀.mk a))
      (a₂ := SSet.π₀.mk (X := discrete.obj ((N.obj k) _⦋0⦌)) c₀) (by
        rw [← SSet.mapπ₀_comp_apply, (i.app k).naturality, SSet.mapπ₀_comp_apply, hd,
          ← SSet.mapπ₀_comp_apply, ← (j.app k).naturality, SSet.mapπ₀_comp_apply, SSet.mapπ₀_mk,
          hyy, hd₀])
    exact congrArg (π₀DiscreteEquiv _) this
  exact ⟨a, key (fun _ => SimplexCategory.δ 1) h he₁, key (fun _ => SimplexCategory.δ 0) h' he₀⟩

end HigherCat
