import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OfOrderFunctorComp
import Canon.Lemmas.Quasicategory.InitialVertex
import Canon.Lemmas.SSet.MapsToColimitNerve

/-!
# The commutative algebra of the truth values with conjunction

The truth values with conjunction are a commutative algebra among presentable infinity-categories:
conjunction commutes with disjunctions and the unit is truth.  The section takes `{*, 1, …, n}`
to `n` copies of the nerve of the truth values and a pointed map to conjunctions; over an inert
map these are projections, so the edge is coCartesian.

## Main definitions

* `InfinityCat.MeetAlgebra.propObj`: the presentable infinity-category of the truth values.
* `InfinityCat.MeetAlgebra.meetSection`: the section.
* `InfinityCat.MeetAlgebra.meetAlgebra`: the algebra.
-/

namespace InfinityCat.MeetAlgebra

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet

/-- The nerve of the truth values as a presentable infinity-category. -/
def propObj : PresentableObj.{1, 0} :=
  ⟨nerve Prop, inferInstance,
    isPresentable_nerve_of_forall_exists_le (fun S => ⟨sSup S, isLUB_sSup S⟩)
      fun x S b ⟨y, hy⟩ hb hxb => by
        by_contra hne
        have hall : ∀ z ∈ S, ¬ x ≤ z := fun z hz hle => hne ⟨z, hz, hle⟩
        have hx : x := by
          by_contra hx
          exact hall y hy fun h => absurd h hx
        exact hb.2 (show False ∈ upperBounds S from fun z hz h => hall z hz fun _ => h) (hxb hx)⟩

/-- The family of infinity-categories under a family of presentable ones. -/
abbrev toFamily {n : ℕ} (C : Fin n → PresentableObj.{w, u}) : CatFamily.{u} :=
  PresentableFamily.toCatFamily ⟨n, C⟩

/-- Every morphism of families is given by its map and its operations. -/
theorem homMk_operation {X Y : CatFamily.{u}} (f : X ⟶ Y) :
    CatFamily.homMk X Y (CatFamily.index f) (CatFamily.operation f) = f := by
  obtain ⟨α, s⟩ := f
  exact Sigma.ext rfl (heq_of_eq (funext fun j =>
    Subtype.ext ((homEquiv' _ _).apply_symm_apply (s j).1)))

/-! ### The meet of any family -/

/-- Two simplices of the nerve of the truth values with the same vertices are equal. -/
theorem nerve_prop_ext {d : SimplexCategoryᵒᵖ} {x y : (nerve Prop).obj d}
    (h : ∀ k, x.obj k = y.obj k) : x = y :=
  CategoryTheory.Functor.ext h fun _ _ _ => Subsingleton.elim _ _

/-- The meet of a family of elements, on the product of nerves of the truth values. -/
noncomputable def meetOp (ι : Type) : piSSet (fun _ : ι => nerve Prop) ⟶ nerve Prop where
  app _ := ↾fun x =>
    Monotone.functor (f := fun k => ⨅ q, (x q).obj k)
      fun _ _ h => iInf_mono fun q => leOfHom ((x q).map (homOfLE h))
  naturality _ _ _ := by
    ext x
    rfl

/-- The meet preserves small colimits in each variable. -/
theorem preservesColimitsSeparately_meetOp (ι : Type) [DecidableEq ι] :
    PreservesColimitsSeparately.{1} (meetOp ι) := by
  intro i x K _ p c hc
  refine (mapsToColimit_nerve_iff_isLUB _ p c).2 ?_
  let r : Prop := ⨅ (q : ι) (h : q ≠ i), nerveEquiv (x q h)
  have key : ∀ v : (nerve Prop) _⦋0⦌,
      nerveEquiv ((piSSetInsert i x ≫ meetOp ι).app (op ⦋0⦌) v) = (nerveEquiv v ⊓ r) := by
    intro v
    change (⨅ q, nerveEquiv ((piSSetInsert i x ≫ piSSetProj q).app (op ⦋0⦌) v)) = _
    rw [iInf_split_single _ i]
    refine congrArg₂ _ ?_ (iInf_congr fun q => iInf_congr fun hq => ?_)
    · rw [piSSetInsert_proj_self]
      rfl
    · rw [piSSetInsert_proj_of_ne _ _ hq]
      exact congrArg nerveEquiv (InitialVertex.const_app_zero _ _)
  have hl := (isColimitCocone_nerve_iff_isLUB p c).1 hc
  change IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv ((piSSetInsert i x ≫ meetOp ι).app (op ⦋0⦌)
    (p.app (op ⦋0⦌) k))) (nerveEquiv ((piSSetInsert i x ≫ meetOp ι).app (op ⦋0⦌) (coconeApex c)))
  rw [key, funext fun k => key (p.app (op ⦋0⦌) k), ← IsLUB.sSup_eq hl, sSup_range, iSup_inf_eq]
  exact isLUB_iSup

/-- A meet over one index is the member at that index. -/
theorem meetOp_eq_proj {ι : Type} (i : ι) (h : ∀ q, q = i) :
    meetOp ι = piSSetProj (X := fun _ : ι => nerve Prop) i := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine nerve_prop_ext fun k => ?_
  change (⨅ q, (x q).obj k) = (x i).obj k
  exact le_antisymm (iInf_le _ i) (le_iInf fun q => le_of_eq (by rw [h q]))

/-! ### The algebra -/

/-- `n` copies of the nerve of the truth values. -/
abbrev copies (n : ℕ) : Fin n → PresentableObj.{1, 0} := fun _ => propObj

/-- The morphism of copies given by a map of pointed sets and meets. -/
noncomputable def meetHom {m n : ℕ} (α : Fin m → Option (Fin n)) :
    (show PresentableFamily.subcategory.{1, 0}.Obj from ⟨m, copies m⟩) ⟶
      (show PresentableFamily.subcategory.{1, 0}.Obj from ⟨n, copies n⟩) :=
  PrLTensor.familyHom (copies m) (copies n) α (fun j => meetOp {i : Fin m // α i = some j})
    fun _ => preservesColimitsSeparately_meetOp _

/-- A morphism out of copies is the meet morphism as soon as its operations are meets. -/
theorem meetHom_eq {m n : ℕ}
    (g : (show PresentableFamily.subcategory.{1, 0}.Obj from ⟨m, copies m⟩) ⟶
      (show PresentableFamily.subcategory.{1, 0}.Obj from ⟨n, copies n⟩))
    (h : ∀ j, CatFamily.operation g.1 j = meetOp {i : Fin m // CatFamily.index g.1 i = some j}) :
    meetHom (CatFamily.index g.1) = g :=
  Subtype.ext ((congrArg (CatFamily.homMk (toFamily (copies m)) (toFamily (copies n))
    (CatFamily.index g.1)) (funext fun j => (h j).symm)).trans
      (homMk_operation g.1))

/-- The functor that takes a pointed set to its copies and a map to its meets. -/
noncomputable def meetFunctor : FinPtd.{1} ⥤ PresentableFamily.subcategory.{1, 0}.Obj where
  obj n := ⟨n.card, copies n.card⟩
  map α := meetHom α
  map_id n := by
    exact meetHom_eq (𝟙 _) fun j => (CatFamily.operation_id _ j).trans
      (meetOp_eq_proj _ fun q => Subtype.ext (Option.some.inj q.2)).symm
  map_comp {l m n} α β := by
    refine meetHom_eq (meetHom α ≫ meetHom β) fun k => (CatFamily.operation_comp _ _ k).trans ?_
    simp only [meetHom, PrLTensor.familyHom]
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    refine nerve_prop_ext fun t => le_antisymm (le_iInf fun i => ?_)
      (le_iInf fun p => le_iInf fun q => iInf_le _ _)
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
    exact (iInf_le _ (⟨j, hk⟩ : {j : Fin m.card // β j = some k})).trans
      (iInf_le _ (⟨i.1, hj⟩ : {i : Fin l.card // α i = some j}))

/-- The section of the operad given by the meets. -/
noncomputable def meetSection : NFin.{1} ⟶ PrLTensor.{1, 0} :=
  nerveMap meetFunctor ≫ CoherentNerve.ofNerve PresentableFamily.subcategory.{1, 0}.Obj

/-- The index functor of the families of presentable infinity-categories. -/
noncomputable def indexFunctor :
    PresentableFamily.subcategory.{w, u}.Obj ⥤ FinPtd.{u + 1} where
  obj X := CatFamily.indexFunctor.obj (PresentableFamily.toCatFamily X)
  map f := CatFamily.indexFunctor.map f.1

theorem isConstantOnEdges_indexFunctor :
    CoherentNerve.IsConstantOnEdges indexFunctor.{w, u} := fun X Y e =>
  CatFamily.isConstantOnEdges_indexFunctor (X := PresentableFamily.toCatFamily X)
    (Y := PresentableFamily.toCatFamily Y) e.1

/-- The inclusion takes a morphism to its morphism of families. -/
theorem underlying_inclusion_map {X Y : PresentableFamily.subcategory.{w, u}.Obj} (g : X ⟶ Y) :
    (CoherentNerve.underlying PresentableFamily.subcategory.{w, u}.inclusion).map g = g.1 :=
  (homEquiv' _ _).symm_apply_apply g.1

/-- The section lies over the identity. -/
theorem meetSection_proj : meetSection ≫ PrLTensor.proj.{1, 0} = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change CatInftyTimes.proj.app d ((EnrichedFunctor.comp SSet (CoherentNerve.ofOrderFunctor
    (CoherentNerve.down.{0} _ ⋙ ((nerveMap meetFunctor).app d x)))
      PresentableFamily.subcategory.{1, 0}.inclusion)) = x
  rw [CoherentNerve.ofOrderFunctor_comp_enriched]
  refine (CoherentNerve.toNerveApp_ofOrderFunctor CatFamily.isConstantOnEdges_indexFunctor _
    ((nerveMap meetFunctor).app d x ⋙
      CoherentNerve.underlying PresentableFamily.subcategory.{1, 0}.inclusion)).trans ?_
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => ?_
  refine Eq.trans ?_ ((Category.comp_id _).symm.trans (Category.id_comp _).symm)
  exact congrArg CatFamily.indexFunctor.map (underlying_inclusion_map (((nerveMap meetFunctor).app d x).map f))

/-- A reindexing along an injective map preserves the condition. -/
theorem preservesColimitsSeparately_reindex {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    {X : ι → SSet.{u}} {T : SSet.{u}} (σ : κ → ι) (hσ : Function.Bijective σ)
    {f : piSSet (fun q => X (σ q)) ⟶ T} (hf : PreservesColimitsSeparately.{w} f) :
    PreservesColimitsSeparately.{w} (piSSetLift (fun q => piSSetProj (σ q)) ≫ f) := by
  intro i x
  obtain ⟨q, rfl⟩ := hσ.2 i
  rw [← Category.assoc, piSSetInsert_comp_reindex σ hσ.1]
  exact hf q _

/-- A vertex of the mapping object of families is the morphism that it gives. -/
theorem homEquiv'_symm_catFamily {X Y : CatFamily.{u}} (v : (sHom X Y) _⦋0⦌) :
    (homEquiv' X Y).symm v = v :=
  (SSet.unitHomEquiv (CatFamily.mapObj X Y)).apply_symm_apply v

/-- The functor of a vertex precomposed with a map of sources. -/
theorem homEquiv'_symm_precomp {A A' B : SSet.{u}} (R : A' ⟶ A) {d : SimplexCategoryᵒᵖ}
    (v : ⦋0⦌ ⟶ d.unop) (t : (sHom A B).obj d) :
    (homEquiv' A' B).symm ((sHom A' B).map v.op ((CatFamily.precompSimplices R B).app d t)) =
      R ≫ (homEquiv' A B).symm ((sHom A B).map v.op t) := by
  rw [← NatTrans.naturality_apply (CatFamily.precompSimplices R B) v.op]
  ext c z
  rfl

section Inert

variable {m n : ℕ} {α : Fin m → Option (Fin n)} (hα : ∀ j, ∃! i, α i = some j)

/-- The one index over `j` of an inert map. -/
noncomputable def inertPre (j : Fin n) : {i : Fin m // α i = some j} :=
  ⟨(hα j).choose, (hα j).choose_spec.1⟩

include hα in
theorem eq_inertPre (j : Fin n) (q : {i : Fin m // α i = some j}) : q = inertPre hα j :=
  Subtype.ext ((hα j).choose_spec.2 q.1 q.2)

/-- The morphism of the projections over an inert map. -/
noncomputable def inertHom :
    (show PresentableFamily.subcategory.{1, 0}.Obj from ⟨m, copies m⟩) ⟶
      (show PresentableFamily.subcategory.{1, 0}.Obj from ⟨n, copies n⟩) :=
  PrLTensor.familyHom (copies m) (copies n) α (fun j => piSSetProj (inertPre hα j)) fun j => by
    have h := meetOp_eq_proj (inertPre hα j) (eq_inertPre hα j)
    exact h ▸ preservesColimitsSeparately_meetOp _

/-- Over an inert map the meets are the projections. -/
theorem inertHom_eq : inertHom hα = meetHom α := by
  refine Subtype.ext ?_
  change CatFamily.homMk _ _ α (fun j => piSSetProj (inertPre hα j)) =
    CatFamily.homMk (toFamily (copies m)) (toFamily (copies n)) α fun j => meetOp _
  exact congrArg (CatFamily.homMk (toFamily (copies m)) (toFamily (copies n)) α)
    (funext fun j => (meetOp_eq_proj (inertPre hα j) (eq_inertPre hα j)).symm)

/-- The projections over an inert map are strictly coCartesian. -/
theorem isStrictlyCoCartesian_inertHom :
    CoherentNerve.IsStrictlyCoCartesian indexFunctor.{1, 0} (inertHom hα) := by
  intro Z β d x hx
  obtain ⟨⟨γ, s⟩, hs⟩ := x
  obtain rfl : γ = CatFamily.compIndex α β := hx 0
  have hex : ∀ k (i : {i : Fin m // CatFamily.compIndex α β i = some k}),
      ∃ j : {j : Fin n // β j = some k}, α i.1 = some j.1 := fun k i => by
    obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
    exact ⟨⟨j, hk⟩, hj⟩
  choose σ hσ using hex
  have hbij : ∀ k, Function.Bijective (σ k) := fun k =>
    ⟨fun a b e => Subtype.ext ((congrArg Subtype.val
        (eq_inertPre hα (σ k a).1 ⟨a.1, hσ k a⟩)).trans
      (congrArg Subtype.val (eq_inertPre hα (σ k a).1 ⟨b.1, e ▸ hσ k b⟩)).symm),
     fun p => ⟨⟨(inertPre hα p.1).1, by
        change (α _).bind β = some k
        rw [(inertPre hα p.1).2]
        exact p.2⟩, Subtype.ext (Option.some.inj ((hσ k _).symm.trans (inertPre hα p.1).2))⟩⟩
  let R : ∀ k, (toFamily (copies n)).inputs β k ⟶
      (toFamily (copies m)).inputs (CatFamily.compIndex α β) k := fun k =>
    piSSetLift fun i => piSSetProj
      (X := fun _ : {j : Fin n // β j = some k} => propObj.carrier) (σ k i)
  have hcore : ∀ k, (CatFamily.precompSimplices (R k) _).app d (s k).1 ∈
      (core (sHom ((toFamily (copies n)).inputs β k)
        ((PresentableFamily.toCatFamily Z).member k))).obj d := fun k e => by
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_edge_eq
      (f' := Edge.mk' ((sHom _ _).map e.op (s k).1)) rfl ((s k).2 e)).map
        (CatFamily.precompSimplices (R k) _))
    exact NatTrans.naturality_apply (CatFamily.precompSimplices (R k) _) e.op _
  refine ⟨⟨⟨β, fun k => ⟨_, hcore k⟩⟩, fun v => ?_⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro k
    have hv := hs v k
    rw [homEquiv'_symm_catFamily] at hv
    rw [homEquiv'_symm_catFamily]
    exact (congrArg PreservesColimitsSeparately.{1}
      (homEquiv'_symm_precomp (R k) v (s k).1)).mpr
        (preservesColimitsSeparately_reindex (X := fun _ => propObj.carrier) (σ k) (hbij k) hv)
  · refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c f z => ?_)
    refine congrArg (CatFamily.evalSimplex (s k).1 c f) (funext fun i => ?_)
    refine congrArg z (Subtype.ext ?_)
    exact ((congrArg Subtype.val (eq_inertPre hα _ ⟨i.1, hσ k i⟩))).symm
  · rintro ⟨⟨β', t⟩, ht'⟩ ⟨hβ, ht⟩
    obtain rfl : β' = β := hβ 0
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c f y => ?_)
    have h := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ht)).2) k
    refine Eq.trans ?_ (congrArg (fun r => CatFamily.evalSimplex r.1 c f ((R k).app c y)) h)
    refine congrArg (CatFamily.evalSimplex (t k).1 c f) (funext fun p => ?_)
    exact congrArg y (Subtype.ext (Option.some.inj
      ((inertPre hα p.1).2.symm.trans (hσ k ⟨(inertPre hα p.1).1, by
        change (α _).bind β' = some k
        rw [(inertPre hα p.1).2]
        exact p.2⟩))))

end Inert

/-- The simplices of a Kan complex on chosen vertices form a Kan complex. -/
theorem kanComplex_fullSubcomplex {K : SSet.{u}} [KanComplex K] (S : Set (K _⦋0⦌)) :
    KanComplex (fullSubcomplex K S : SSet.{u}) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  rcases n with - | n
  · obtain ⟨j₀, hj₀⟩ := exists_ne i
    refine ⟨SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 1)) ≫ f j₀ hj₀, fun j hj => ?_⟩
    have hjj : j = j₀ := by
      have key : ∀ i j j₀ : Fin 2, j ≠ i → j₀ ≠ i → j = j₀ := by decide
      exact key i j j₀ hj hj₀
    subst hjj
    rw [← Category.assoc]
    refine (congrArg (· ≫ f j hj₀) ?_).trans (Category.id_comp _)
    refine (SSet.stdSimplex.map_comp (SimplexCategory.δ j) (SimplexCategory.σ (0 : Fin 1))).symm.trans ?_
    refine (congrArg (fun g => SSet.stdSimplex.map g)
      (Subsingleton.elim _ (𝟙 (⦋0⦌ : SimplexCategory)))).trans ?_
    exact SSet.stdSimplex.map_id _
  obtain ⟨σ, hσ⟩ := KanComplex.hornFilling (hf.desc ≫ (fullSubcomplex K S).ι)
  have hface : ∀ j hj, stdSimplex.δ j ≫ σ = f j hj ≫ (fullSubcomplex K S).ι := fun j hj => by
    rw [← horn.ι_ι i j hj, Category.assoc, ← hσ, ← Category.assoc, hf.ι_desc]
  have hle : Subcomplex.range σ ≤ fullSubcomplex K S := range_le_fullSubcomplex σ fun y => by
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
    obtain ⟨j, hjk, hji⟩ : ∃ j : Fin (n + 3), j ≠ k ∧ j ≠ i := by
      by_contra h
      have h' : (Finset.univ : Finset (Fin (n + 3))) ⊆ {k, i} := fun j _ => by
        by_cases hj : j = k
        · simp [hj]
        · simp [show j = i from by_contra fun hi => h ⟨j, hj, hi⟩]
      have := (Finset.card_le_card h').trans Finset.card_le_two
      simp at this
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hjk.symm
    have h := ConcreteCategory.congr_hom (congr_app (hface j hji) (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm k')
    refine (vertex_mem_fullSubcomplex_iff (P := S) _).1 ?_
    exact h ▸ ((f j hji).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k')).2
  refine ⟨Subcomplex.lift σ hle, fun j hj => ?_⟩
  rw [← cancel_mono (fullSubcomplex K S).ι, Category.assoc, Subcomplex.lift_ι]
  exact hface j hj

/-- The section takes inert maps to coCartesian edges. -/
theorem isCoCartesianEdge_meetSection {m n : FinPtd.{1}} (α : m ⟶ n) (hα : FinPtd.IsInert α) :
    IsCoCartesianEdge PrLTensor.proj.{1, 0}
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{1, 0}.Obj).app _
        (ComposableArrows.mk₁ (meetFunctor.map α))) := by
  have : ∀ Z : PresentableFamily.subcategory.{1, 0}.Obj,
      KanComplex (sHom (meetFunctor.obj m) Z) :=
    fun Z => kanComplex_fullSubcomplex (K := sHom
      (PresentableFamily.toCatFamily (meetFunctor.obj m)) (PresentableFamily.toCatFamily Z)) _
  refine CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor.{1, 0}
    isConstantOnEdges_indexFunctor PrLTensor.proj.{1, 0} (fun _ _ => rfl) _ ?_
  change CoherentNerve.IsStrictlyCoCartesian indexFunctor.{1, 0} (meetHom α)
  rw [← inertHom_eq hα]
  exact isStrictlyCoCartesian_inertHom hα

/-- The section is a map of operads. -/
theorem isOperadMap_meetSection :
    IsOperadMap (𝟙 NFin.{1}) PrLTensor.proj.{1, 0} meetSection := by
  refine ⟨meetSection_proj, fun e he => ⟨?_, ?_⟩⟩
  · rw [← CategoryTheory.NatTrans.comp_app_apply, meetSection_proj]
    exact he.1
  · obtain ⟨m, n, α, rfl⟩ := ComposableArrows.mk₁_surjective e
    exact (congrArg (fun y => IsCoCartesianEdge PrLTensor.proj.{1, 0}
      ((CoherentNerve.ofNerve PresentableFamily.subcategory.{1, 0}.Obj).app _ y))
        (nerveMap_app_mk₁ meetFunctor α)).mpr (isCoCartesianEdge_meetSection α he.1)

/-- Example: the truth values with conjunction, a commutative algebra among presentable infinity-categories. -/
noncomputable def meetAlgebra :
    (operadAlgebras (𝟙 NFin.{1}) PrLTensor.proj.{1, 0} : SSet.{1}) _⦋0⦌ :=
  ⟨homVertexEquiv NFin.{1} _ meetSection,
    (vertex_mem_fibre_iff _ _ _).2 (congrArg (homVertexEquiv NFin.{1} _) meetSection_proj),
    (vertex_mem_fullSubcomplex_iff _).2 (by
      change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ meetSection))
      rw [Equiv.symm_apply_apply]
      exact isOperadMap_meetSection)⟩

theorem algebraSection_meetAlgebra :
    algebraSection PrLTensor.proj.{1, 0} meetAlgebra = meetSection :=
  (homVertexEquiv _ _).symm_apply_apply _

end InfinityCat.MeetAlgebra
