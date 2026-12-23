import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.MeetAlgebra
import Canon.Lemmas.InfinityCat.SectionConservative
import Canon.Lemmas.InfinityCat.SegalConservative
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# The values of an algebra in presentable infinity-categories are powers

In the operad of presentable infinity-categories the morphism from a family to one of its members
over a projection of pointed sets is coCartesian.  An algebra takes that projection to a
coCartesian edge too, and the two differ by an invertible edge.  Hence the functor that the
diagram of the algebra gives there is a projection followed by an equivalence, and every member
at `{*, 1, …, n}` is equivalent to the underlying infinity-category.

## Main results

* `FurtherTheory.PrLAlgebra.exists_isEquivalence_rho`.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

open InfinityCat InfinityCat.MeetAlgebra
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace FurtherTheory.PrLAlgebra

/-- A family of presentable infinity-categories as an object of the simplicial subcategory. -/
abbrev family {n : ℕ} (C : Fin n → PresentableObj.{w, u}) :
    PresentableFamily.subcategory.{w, u}.Obj :=
  (⟨n, C⟩ : PresentableFamily.{w, u})

/-- The map of pointed finite sets that keeps one index. -/
abbrev keep {n : ℕ} (i : Fin n) : Fin n → Option (Fin 1) := FinPtd.rho.{0} n i

/-- The only index over the point is the one that is kept. -/
theorem keep_eq_some_iff {n : ℕ} (i l : Fin n) (k : Fin 1) : keep i l = some k ↔ l = i := by
  obtain rfl : k = 0 := Subsingleton.elim _ _
  by_cases h : l = i <;> simp [keep, FinPtd.rho, h]

variable {n : ℕ} (C : Fin n → PresentableObj.{w, u}) (i : Fin n)

/-- The morphism from a family to one of its members, given by the projection. -/
def memberHom : family C ⟶ family fun _ : Fin 1 => C i :=
  PrLTensor.familyHom C (fun _ : Fin 1 => C i) (keep i)
    (fun k => piSSetProj (X := fun l : {l // keep i l = some k} => (C l.1).carrier)
      ⟨i, (keep_eq_some_iff i i k).2 rfl⟩)
    fun k l x => by
      obtain rfl : l = ⟨i, (keep_eq_some_iff i i k).2 rfl⟩ :=
        Subtype.ext ((keep_eq_some_iff i l.1 k).1 l.2)
      exact (congrArg SSet.PreservesSmallColimits.{w}
        (piSSetInsert_proj_self (X := fun l : {l // keep i l = some k} => (C l.1).carrier) _ x)).mpr
          (PresentableObj.preservesSmallColimits_id _)

/-- The morphism to a member is strictly coCartesian. -/
theorem isStrictlyCoCartesian_memberHom :
    CoherentNerve.IsStrictlyCoCartesian indexFunctor.{w, u} (memberHom C i) := by
  intro Z β d x hx
  obtain ⟨⟨γ, s⟩, hs⟩ := x
  obtain rfl : γ = CatFamily.compIndex (keep i) β := hx 0
  let src : ∀ k (p : {j : Fin 1 // β j = some k}),
      {l : Fin n // CatFamily.compIndex (keep i) β l = some k} := fun k p => ⟨i, by
    change (keep i i).bind β = some k
    rw [(keep_eq_some_iff i i p.1).2 rfl]
    exact p.2⟩
  have hex : ∀ k (l : {l : Fin n // CatFamily.compIndex (keep i) β l = some k}),
      ∃ p : {j : Fin 1 // β j = some k}, l = src k p := fun k l => by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 l.2
    exact ⟨⟨j, hk⟩, Subtype.ext ((keep_eq_some_iff i l.1 j).1 hj)⟩
  have hbij : ∀ k, Function.Bijective (src k) := fun k =>
    ⟨fun p q _ => Subtype.ext (Subsingleton.elim _ _),
      fun l => (hex k l).imp fun _ h => h.symm⟩
  choose σ hσ using hex
  let R : ∀ k, (toFamily (fun _ : Fin 1 => C i)).inputs β k ⟶
      (toFamily C).inputs (CatFamily.compIndex (keep i) β) k := fun k =>
    piSSetLift fun l => piSSetProj (X := fun _ : {j : Fin 1 // β j = some k} => (C i).carrier)
      (σ k l) ≫ eqToHom (congrArg (fun m : {m : Fin n //
        CatFamily.compIndex (keep i) β m = some k} => (C m.1).carrier) (hσ k l).symm)
  have hcore : ∀ k, (CatFamily.precompSimplices (R k) _).app d (s k).1 ∈
      (core (sHom ((toFamily (fun _ : Fin 1 => C i)).inputs β k)
        ((PresentableFamily.toCatFamily Z).member k))).obj d := fun k e => by
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_edge_eq
      (f' := Edge.mk' ((sHom _ _).map e.op (s k).1)) rfl ((s k).2 e)).map
        (CatFamily.precompSimplices (R k) _))
    exact NatTrans.naturality_apply (CatFamily.precompSimplices (R k) _) e.op _
  have hσ' : ∀ k (p : {j : Fin 1 // β j = some k}), σ k (src k p) = p := fun k p =>
    Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)
  have heq : ∀ k (l : {l : Fin n // CatFamily.compIndex (keep i) β l = some k})
      (p : {j : Fin 1 // β j = some k}), l = src k p := fun k l p =>
    (hσ k l).trans (congrArg (src k) (show σ k l = p from
      Subtype.ext (Subsingleton.elim (α := Fin 1) _ _)))
  have hR : ∀ k (c : SimplexCategoryᵒᵖ) (y : ((toFamily (fun _ : Fin 1 => C i)).inputs β k).obj c)
      (p : {j : Fin 1 // β j = some k}), (R k).app c y (src k p) = y p := fun k c y p =>
    (by
      have h := hσ' k p
      change (eqToHom rfl : (C i).carrier ⟶ (C i).carrier).app c (y (σ k (src k p))) = y p
      generalize σ k (src k p) = q at h ⊢
      subst h
      rfl)
  refine ⟨⟨⟨β, fun k => ⟨_, hcore k⟩⟩, fun v => ?_⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro k
    have hv := hs v k
    rw [homEquiv'_symm_catFamily] at hv
    rw [homEquiv'_symm_catFamily]
    refine (congrArg PreservesColimitsSeparately.{w}
      (homEquiv'_symm_precomp (R k) v (s k).1)).mpr fun p x => ?_
    let y : ∀ l, l ≠ src k p → ((toFamily C).member l.1) _⦋0⦌ := fun l hl =>
      absurd (heq k l p) hl
    have h := hv (src k p) y
    refine (congrArg SSet.PreservesSmallColimits.{w} ?_).mpr h
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (piSSet_hom_ext fun l => ?_))
    obtain rfl : l = src k p := heq k l p
    refine NatTrans.ext (funext fun c => ConcreteCategory.hom_ext _ _ fun z => ?_)
    change (R k).app c ((piSSetInsert p x).app c z) (src k p) =
      (piSSetInsert (src k p) y ≫ piSSetProj (src k p)).app c z
    refine (hR k c _ p).trans ?_
    exact (ConcreteCategory.congr_hom (congr_app (piSSetInsert_proj_self p x) c) z).trans
      (ConcreteCategory.congr_hom (congr_app (piSSetInsert_proj_self (src k p) y) c) z).symm
  · refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c f z => ?_)
    refine congrArg (CatFamily.evalSimplex (s k).1 c f) (funext fun l => ?_)
    change (R k).app c (fun p => z (src k p)) l = z l
    obtain ⟨p, rfl⟩ := (hbij k).2 l
    exact hR k c (fun p => z (src k p)) p
  · rintro ⟨⟨β', t⟩, ht'⟩ ⟨hβ, ht⟩
    obtain rfl : β' = β := hβ 0
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c f y => ?_)
    have h := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ht)).2) k
    refine Eq.trans ?_ (congrArg (fun r => CatFamily.evalSimplex r.1 c f ((R k).app c y)) h)
    refine congrArg (CatFamily.evalSimplex (t k).1 c f) (funext fun p => ?_)
    exact (hR k c y p).symm

/-- The edge of the morphism to a member is coCartesian. -/
theorem isCoCartesianEdge_memberHom :
    IsCoCartesianEdge PrLTensor.proj.{w, u}
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app _
        (ComposableArrows.mk₁ (memberHom C i))) := by
  have : ∀ Z : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom (family C) Z) :=
    fun Z => MeetAlgebra.kanComplex_fullSubcomplex (K := sHom (toFamily C)
      (PresentableFamily.toCatFamily Z)) _
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor.{w, u}
    isConstantOnEdges_indexFunctor PrLTensor.proj.{w, u} (fun _ _ => rfl) _
    (isStrictlyCoCartesian_memberHom C i)

/-- The functor under the edge of a morphism of families is the product of its operations. -/
theorem mapOf_homEdge {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    (CatInfty.mapOf ((PrLTensor.inclusion ≫ CatInftyTimes.product).app (op ⦋1⦌)
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)))).hom =
      CatFamily.productHom (show PresentableFamily.toCatFamily X ⟶
        PresentableFamily.toCatFamily Y from f.1) :=
  (CatInftyTimes.mapOf_product _).trans (congrArg CatFamily.productHom
    ((CoherentNerve.underlying_comp_map _ _ _).trans
      ((congrArg (CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion).map
        (CoherentNerve.underlying_ofOrderFunctor_map_edgePath _ _ _ _)).trans
          (underlying_inclusion_map _))))

/-- The edge of a morphism in the Cartesian operad. -/
theorem inclusion_homEdge {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    PrLTensor.inclusion.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) =
      (CoherentNerve.ofNerve CatFamily.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f.1) := by
  refine (CoherentNerve.ofOrderFunctor_comp_enriched
    PresentableFamily.subcategory.{w, u}.inclusion _).trans ?_
  refine congrArg CoherentNerve.ofOrderFunctor
    (congrArg (fun z : ComposableArrows CatFamily.{u} 1 => CoherentNerve.down 1 ⋙ z)
      (a₁ := ComposableArrows.mk₁ f ⋙
        CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion) ?_)
  exact ComposableArrows.ext₁ rfl rfl ((underlying_inclusion_map f).trans
    ((Category.comp_id _).symm.trans (Category.id_comp _).symm))

/-- The edge of a morphism lies over the map of its indices. -/
theorem proj_homEdge {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    PrLTensor.proj.app (op ⦋1⦌)
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ (indexFunctor.{w, u}.map f) := by
  refine (congrArg (CatInftyTimes.proj.app (op ⦋1⦌)) (inclusion_homEdge f)).trans ?_
  refine (CoherentNerve.toNerveApp_ofOrderFunctor CatFamily.isConstantOnEdges_indexFunctor 1
    _).trans ?_
  exact ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)

/-- The source of the edge of a morphism is the vertex of its source. -/
theorem δ_one_homEdge {X Y : PresentableFamily.subcategory.{w, u}.Obj} (f : X ⟶ Y) :
    PrLTensor.{w, u}.δ 1 ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app
        (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋0⦌)
        (nerveEquiv.symm X) :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve _) 1 (ComposableArrows.mk₁ f)).symm.trans
    (congrArg _ (ComposableArrows.ext₀ rfl))

/-- An edge that is coCartesian over a projection gives a projection followed by an equivalence. -/
theorem exists_isEquivalence_of_rho {x y : PrLTensor.{w, u} _⦋0⦌} (e : Edge x y)
    (he : IsCoCartesianEdge PrLTensor.proj.{w, u} e.edge)
    (hp : PrLTensor.proj.{w, u}.app _ e.edge = (NFin.rho.{u + 1} n i).edge) :
    ∃ (C : Fin n → PresentableObj.{w, u}) (E : (C i).carrier ⟶
        (CatInfty.obj ((PrLTensor.inclusion ≫ CatInftyTimes.product).app _ y)).obj)
      (G : piSSet (fun l => (C l).carrier) ⟶
        (CatInfty.obj ((PrLTensor.inclusion ≫ CatInftyTimes.product).app _ y)).obj),
      IsEquivalence E ∧
      HEq (CatInfty.mapOf ((PrLTensor.inclusion ≫ CatInftyTimes.product).app (op ⦋1⦌)
        e.edge)).hom G ∧
      AreNaturallyEquivalent G (piSSetProj i ≫ E) := by
  have : ∀ X Y : PresentableFamily.subcategory.{w, u}.Obj, KanComplex (sHom X Y) := fun X Y =>
    MeetAlgebra.kanComplex_fullSubcomplex (K := sHom (PresentableFamily.toCatFamily X)
      (PresentableFamily.toCatFamily Y)) _
  have : PrLTensor.{w, u}.Quasicategory := inferInstanceAs
    (SSet.Quasicategory (SimplicialNerve PresentableFamily.subcategory.{w, u}.Obj))
  obtain ⟨s, rfl, rfl⟩ := e
  obtain ⟨X, Y, f, rfl⟩ : ∃ (X Y : PresentableFamily.subcategory.{w, u}.Obj) (f : X ⟶ Y),
      s = (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) :=
    ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ s⟩
  obtain ⟨m, C⟩ := X
  obtain rfl : m = n := congrArg (fun z : ComposableArrows FinPtd.{u + 1} 1 => (z.obj 0).card)
    ((proj_homEdge f).symm.trans hp)
  let K := PrLTensor.inclusion.{w, u} ≫ CatInftyTimes.product
  let mem : PrLTensor.{w, u} _⦋1⦌ := (CoherentNerve.ofNerve _).app (op ⦋1⦌)
    (ComposableArrows.mk₁ (memberHom C i))
  let e₀ : Edge (PrLTensor.{w, u}.δ 1 ((CoherentNerve.ofNerve _).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f))) (PrLTensor.{w, u}.δ 0 mem) :=
    Edge.mk mem ((δ_one_homEdge _).trans (δ_one_homEdge f).symm) rfl
  have hmem : PrLTensor.proj.app (op ⦋1⦌) mem = (NFin.rho.{u + 1} m i).edge :=
    (proj_homEdge _).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  obtain ⟨_, r, -, hr, hiso⟩ := IsCoCartesianEdge.exists_comparison (p := PrLTensor.proj.{w, u})
    (e := e₀) (isCoCartesianEdge_memberHom C i) (e₁ := Edge.mk _ rfl rfl) he (hmem.trans hp.symm)
  obtain ⟨c⟩ := (TwoCells.nonempty_compStruct_iff e₀ r _).2 hr
  have hr' : IsInvertibleEdge (r.map K) :=
    ((isInvertibleEdge_iff_edge r).2 ((SSet.isInvertibleEdge_iff_isIso_homMk r).2 hiso)).map K
  let δ : (C i).carrier ⟶ piSSet (fun _ : Fin 1 => (C i).carrier) := piSSetLift fun _ => 𝟙 _
  have : IsIso δ := ⟨piSSetProj (0 : Fin 1), piSSetLift_proj _ _, piSSet_hom_ext fun k => by
    obtain rfl : k = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    rfl⟩
  refine ⟨C, δ ≫ (CatInfty.functor (r.map K)).hom, _,
    (isEquivalence_of_isIso δ).comp (CatTransfer.isEquivalence_functor hr'), HEq.rfl, ?_⟩
  have hc := CatTransfer.areNaturallyEquivalent_functor_compStruct (c.map K)
  have hm : (CatInfty.functor (e₀.map K)).hom =
      piSSetProj (X := fun l => (C l).carrier) i ≫ δ := by
    refine (mapOf_homEdge (memberHom C i)).trans (piSSet_hom_ext fun k => ?_)
    refine (piSSetLift_proj _ k).trans ?_
    refine (congrArg (_ ≫ ·) (CatFamily.operation_homMk (X := toFamily C)
      (Y := toFamily fun _ : Fin 1 => C i) (keep i) _ k)).trans ?_
    rfl
  have key := (congrArg (· ≫ (CatInfty.functor (r.map K)).hom) hm).trans (Category.assoc _ _ _)
  exact key ▸ hc

/-- For an algebra the functor of the diagram at `ρ^i` is, up to natural equivalence, the
projection to the member `i` followed by an equivalence with the value at `{*, 1}`. -/
theorem exists_isEquivalence_rho (A : (InfinityCat.operadAlgebras (𝟙 NFin.{u + 1})
    PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ (C : Fin n → PresentableObj.{w, u}) (E : (C i).carrier ⟶
        (CatInfty.obj ((PrLTensor.algebraDiagram A).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj)
      (G : piSSet (fun l => (C l).carrier) ⟶
        (CatInfty.obj ((PrLTensor.algebraDiagram A).app (op ⦋0⦌) ⟨NFin.pt 1⟩)).obj),
      IsEquivalence E ∧
      HEq (CatInfty.mapOf ((PrLTensor.algebraDiagram A).app (op ⦋1⦌)
        ⟨(NFin.rho.{u} n i).edge⟩)).hom G ∧
      AreNaturallyEquivalent G (piSSetProj i ≫ E) := by
  have hA := isOperadMap_algebraSection PrLTensor.proj.{w, u} A
  let e := ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj NFin.{u})
    (ULift.up (NFin.rho.{u} n i).edge)
    (congrArg ULift.up (NFin.rho.{u} n i).src_eq)
    (congrArg ULift.up (NFin.rho.{u} n i).tgt_eq)).map NFin.ofULift).map
      (algebraSection PrLTensor.proj A)
  have hρ : NFin.ofULift.app (op ⦋1⦌) ⟨(NFin.rho.{u} n i).edge⟩ =
      (NFin.rho.{u + 1} n i).edge :=
    ComposableArrows.ext₁ rfl rfl ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  have hp : PrLTensor.proj.{w, u}.app _ e.edge = (NFin.rho.{u + 1} n i).edge :=
    (ConcreteCategory.congr_hom (congr_app hA.1 (op ⦋1⦌)) _).trans hρ
  have hc := (hA.2 (NFin.ofULift.app (op ⦋1⦌) ⟨(NFin.rho.{u} n i).edge⟩)
    ⟨hρ.symm ▸ (fun j => ⟨i, (keep_eq_some_iff i i j).2 rfl,
      fun l hl => (keep_eq_some_iff i l j).1 hl⟩ : FinPtd.IsInert (FinPtd.rho.{u + 1} n i)),
      isCoCartesianEdge_id _⟩).2
  exact exists_isEquivalence_of_rho i e hc hp

end FurtherTheory.PrLAlgebra
