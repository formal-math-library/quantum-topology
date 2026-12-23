import Canon.InfinityCat.PrLAlgebra
import Canon.Lemmas.InfinityCat.CommutativeModules.InitialFamily
import Canon.Lemmas.InfinityCat.CommutativeModules.SimplexMaps
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionRegular

/-!
# Conjunction with false as an endomorphism of the regular module

Over a chain of pointed finite sets a map of semi-inert maps crosses at a point of its target
when it goes to a higher position and the point lies in the image of the chain.  The conjunctions,
with the constant false at the crossings, are functorial.  Over the constant chain at one point
they give the endomorphism of the algebra of truth values, as a module over itself, that is the
conjunction with false.

## Main definitions and results

* `InfinityCat.Conjunction.falseEndo`: the endomorphism.
* `InfinityCat.Conjunction.productHom_crossHom`: at a crossing the functor of products is false.
-/

universe w u

open CategoryTheory SSet Simplicial Opposite SimplicialCategory

noncomputable section

namespace InfinityCat.Conjunction

open SemiInertOver

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u + 1} n}

/-- The map goes to a higher position and the point is in the image of the chain. -/
def Crossed {a b : SemiInertOver σ} (_g : a ⟶ b) (j : Fin b.obj.right.card) : Prop :=
  lev a < lev b ∧ ∃ i, b.obj.hom i = some j

/-- A map between objects at one position crosses nowhere. -/
theorem not_crossed_of_lev_eq {a b : SemiInertOver σ} (g : a ⟶ b) (h : lev a = lev b)
    (j : Fin b.obj.right.card) : ¬ Crossed g j :=
  fun hc => hc.1.ne h

/-- A composite crosses exactly at the crossings of its parts. -/
theorem crossed_comp {a b c : SemiInertOver σ} (g : a ⟶ b) (g' : b ⟶ c)
    (k : Fin c.obj.right.card) :
    Crossed (g ≫ g') k ↔ Crossed g' k ∨ ∃ j, g'.hom.right j = some k ∧ Crossed g j := by
  have h₁ : lev a ≤ lev b := leOfHom g.hom.left
  have h₂ : lev b ≤ lev c := leOfHom g'.hom.left
  constructor
  · rintro ⟨hac, i, hi⟩
    by_cases hbc : lev b < lev c
    · exact Or.inl ⟨hbc, i, hi⟩
    have e : lev b = lev c := le_antisymm h₂ (not_lt.1 hbc)
    have key : ∀ {p p' : Fin (n + 1)} (φ : p ⟶ p'), p = p' →
        ∀ y : Fin (σ.obj p').card, ∃ x, σ.map φ x = some y := by
      rintro p _ φ rfl y
      refine ⟨y, ?_⟩
      rw [Subsingleton.elim φ (𝟙 p), σ.map_id]
      rfl
    obtain ⟨x, hx⟩ := key g'.hom.left e i
    have hw : (σ.map g'.hom.left x).bind c.obj.hom = (b.obj.hom x).bind g'.hom.right :=
      congrFun g'.hom.w x
    rw [hx, Option.bind_some, hi] at hw
    obtain ⟨j, hj, hjk⟩ := Option.bind_eq_some_iff.1 hw.symm
    exact Or.inr ⟨j, hjk, lt_of_lt_of_le hac e.ge, x, hj⟩
  · rintro (⟨hbc, i, hi⟩ | ⟨j, hjk, hab, x, hx⟩)
    · exact ⟨lt_of_le_of_lt h₁ hbc, i, hi⟩
    · refine ⟨lt_of_lt_of_le hab h₂, ?_⟩
      have hw : (σ.map g'.hom.left x).bind c.obj.hom = (b.obj.hom x).bind g'.hom.right :=
        congrFun g'.hom.w x
      rw [hx, Option.bind_some, hjk] at hw
      obtain ⟨i, -, hi⟩ := Option.bind_eq_some_iff.1 hw
      exact ⟨i, hi⟩

/-- The vertex of false. -/
abbrev falseVertex : (nerve Truth.{u}) _⦋0⦌ :=
  nerveEquiv.symm (ULift.up false)

/-- The constant false preserves colimits separately. -/
theorem preservesColimitsSeparately_false {ι : Type} [DecidableEq ι] :
    PreservesColimitsSeparately.{w} (X := fun _ : ι => nerve Truth.{u})
      (SSet.const falseVertex.{u}) := by
  intro i x
  have hg : Monotone fun _ : Truth.{u} => (ULift.up false : Truth.{u}) := fun _ _ _ => le_rfl
  rw [SSet.comp_const, show SSet.const falseVertex.{u} =
    nerveMap hg.functor from nerve_hom_ext fun v => ComposableArrows.ext₀ rfl]
  refine OrderedMonoidModule.preservesSmallColimits_nerveMap hg fun S b _ => (isLUB_iff _ _).2 ?_
  simp

/-- The operation at a point: false at a crossing, else the conjunction. -/
def crossOp {a b : SemiInertOver σ} (g : a ⟶ b) (j : Fin b.obj.right.card) :
    piSSet (fun _ : {i : Fin a.obj.right.card // g.hom.right i = some j} => nerve Truth.{u}) ⟶
      nerve Truth.{u} :=
  haveI := Classical.dec (Crossed g j)
  if Crossed g j then SSet.const falseVertex else all

/-- The value of the operation at a vertex. -/
theorem crossOp_app_zero {a b : SemiInertOver σ} (g : a ⟶ b) (j : Fin b.obj.right.card)
    (x : (piSSet fun _ : {i : Fin a.obj.right.card // g.hom.right i = some j} =>
      nerve Truth.{u}) _⦋0⦌) :
    (nerveEquiv ((crossOp g j).app _ x)).down = true ↔
      ¬ Crossed g j ∧ ∀ i, (nerveEquiv (x i)).down = true := by
  unfold crossOp
  split_ifs with h
  · exact ⟨fun h' => absurd h' (show ¬ (ULift.up false : Truth.{u}).down = true from
      Bool.false_ne_true), fun h' => absurd h h'.1⟩
  · simp [h, all_app_zero]

/-- The morphism of families under a map of semi-inert maps. -/
def crossHom {a b : SemiInertOver σ} (g : a ⟶ b) :
    family.{w, u} a.obj.right.card ⟶ family b.obj.right.card :=
  PrLTensor.familyHom (fun _ => truth) (fun _ => truth) g.hom.right (crossOp g) fun j => by
    unfold crossOp
    split_ifs
    · exact preservesColimitsSeparately_false
    · exact preservesColimitsSeparately_all

/-- Away from the crossings the morphism is that of conjunctions. -/
theorem crossHom_eq {a b : SemiInertOver σ} (g : a ⟶ b) (h : ∀ j, ¬ Crossed g j) :
    crossHom.{w, u} g = hom g.hom.right := by
  have e : crossOp g = fun j => all (ι := {i : Fin a.obj.right.card // g.hom.right i = some j}) :=
    funext fun j => by rw [crossOp, if_neg (h j)]
  unfold crossHom hom
  congr 1

/-- The conjunctions with false at the crossings, as a functor. -/
def crossFunctor : SemiInertOver σ ⥤ PresentableFamily.subcategory.{w, u}.Obj where
  obj a := family a.obj.right.card
  map g := crossHom g
  map_id a := (crossHom_eq _ (not_crossed_of_lev_eq _ rfl)).trans
    (functor.{w, u}.map_id a.obj.right)
  map_comp {a b c} g g' := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun k => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_comp (crossHom.{w, u} g).1 (crossHom.{w, u} g').1 k).symm)
    refine nerve_hom_ext fun x => ComposableArrows.ext₀ (ULift.ext _ _ (Bool.eq_iff_iff.2 ?_))
    refine (crossOp_app_zero _ k x).trans ?_
    have hop : ∀ p, CatFamily.operation (crossHom.{w, u} g).1 p = crossOp g p := fun p =>
      CatFamily.operation_homMk _ _ p
    have hop' : CatFamily.operation (crossHom.{w, u} g').1 k = crossOp g' k :=
      CatFamily.operation_homMk _ _ k
    rw [hop']
    simp only [hop]
    refine Iff.trans ?_ (crossOp_app_zero g' k _).symm
    refine Iff.trans (and_congr_left' (not_congr (crossed_comp g g' k))) ?_
    constructor
    · exact fun h => ⟨fun h' => h.1 (Or.inl h'), fun p => (crossOp_app_zero g p.1 _).2
        ⟨fun h' => h.1 (Or.inr ⟨p.1, p.2, h'⟩),
          fun q => h.2 ⟨q.1, Option.bind_eq_some_iff.2 ⟨p.1, q.2, p.2⟩⟩⟩⟩
    · rintro ⟨hc, h⟩
      refine ⟨?_, fun i => ?_⟩
      · rintro (h' | ⟨j, hj, h'⟩)
        · exact hc h'
        · exact ((crossOp_app_zero g j _).1 (h ⟨j, hj⟩)).1 h'
      · obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
        exact ((crossOp_app_zero g j _).1 (h ⟨j, hk⟩)).2 ⟨i.1, hj⟩

variable (σ) in
/-- The map on semi-inert maps given by the functor. -/
def crossMap : nerve (SemiInertOver σ) ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun z => (z : (nerve (SemiInertOver σ)).obj d) ⋙ crossFunctor
     naturality := fun _ _ _ => rfl } :
    nerve (SemiInertOver σ) ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

/-- Away from the crossings it is the algebra at the targets. -/
theorem crossMap_app_of_not_crossed {d : SimplexCategoryᵒᵖ}
    (z : (nerve (SemiInertOver σ)).obj d)
    (h : ∀ (k l : Fin (d.unop.len + 1)) (f : k ⟶ l) j,
      ¬ Crossed ((z : ComposableArrows (SemiInertOver σ) d.unop.len).map f) j) :
    (crossMap.{w, u} σ).app d z = (algebraPart (SSet.const algebra.{w, u})).app d z := by
  change _ = ((target σ) ≫ algebraSection PrLTensor.proj.{w, u} algebra.{w, u}).app d z
  rw [algebraSection, section_algebra]
  refine congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app d) ?_
  exact CategoryTheory.Functor.hext (fun _ => rfl) fun k l f => heq_of_eq (crossHom_eq _ (h k l f))

/-- It preserves inert arrows. -/
theorem isInertPreserving_crossMap : IsInertPreserving σ PrLTensor.proj (crossMap.{w, u} σ) := by
  refine ⟨?_, fun a b g e hg => ?_⟩
  · ext d z
    refine (proj_app d _).trans ?_
    exact (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_index _ _).trans rfl
  · rw [crossMap_app_of_not_crossed (nerve.edgeMk g).edge ?_]
    · exact commutativeModules.isCoCartesianEdge_algebraPart _ g e hg
    · intro k l f j
      refine not_crossed_of_lev_eq _ ?_ j
      fin_cases k <;> fin_cases l <;> first | rfl | (exact e) | (exact e.symm)

/-- At a crossing the functor of products is false. -/
theorem productHom_crossHom {a b : SemiInertOver σ} (g : a ⟶ b) {j : Fin b.obj.right.card}
    (h : Crossed g j) (y : (piSSet fun _ : Fin a.obj.right.card => nerve Truth.{u}) _⦋0⦌) :
    (CatFamily.productHom (crossHom.{w, u} g).1).app (op ⦋0⦌) y j = falseVertex := by
  have hop : CatFamily.operation (crossHom.{w, u} g).1 j = crossOp g j :=
    CatFamily.operation_homMk (X := PresentableFamily.toCatFamily (family.{w, u} a.obj.right.card))
      (Y := PresentableFamily.toCatFamily (family.{w, u} b.obj.right.card)) g.hom.right (crossOp g) j
  change (CatFamily.operation (crossHom.{w, u} g).1 j).app (op ⦋0⦌) (fun i => y i.1) = _
  rw [hop]
  exact ComposableArrows.ext₀ (ULift.ext _ _ (Bool.eq_false_iff.2 fun h' =>
    ((crossOp_app_zero g j _).1 h').1 h))

/-- The constant chain at one point. -/
abbrev pointChain : ComposableArrows FinPtd.{u + 1} 1 :=
  NFin.{u + 1}.σ 0 (NFin.pt 1)

/-- The simplex of modules of the conjunctions with false at the crossings. -/
def falseSimplex : CommutativeModuleSimplex PrLTensor.proj.{w, u} ⦋1⦌ :=
  CommutativeModuleSimplex.ofNerve (SSet.const algebra.{w, u}) (crossMap pointChain.{u})
    isInertPreserving_crossMap fun m z hz =>
      crossMap_app_of_not_crossed z fun k l f j hc => by
        obtain ⟨i, hi⟩ := hc.2
        exact nomatch (hz l i).symm.trans hi

/-- It is the regular module at both ends. -/
theorem delta_falseSimplex (i : Fin 2) :
    (commutativeModules PrLTensor.proj.{w, u}).δ i falseSimplex =
      regularModuleSimplex PrLTensor.proj algebra.{w, u} := by
  refine CommutativeModuleSimplex.ext ?_ ?_ fun Δ p p' hp => ?_
  · refine SSet.yonedaEquiv.injective ?_
    refine ((SSet.δ_naturality_apply (commutativeModules.toFinPointed PrLTensor.proj.{w, u}) i
      falseSimplex).trans ?_).trans (yonedaEquiv_const _).symm
    exact (congrArg (NFin.{u + 1}.δ i) (SSet.yonedaEquiv.apply_symm_apply _)).trans
      (by
        fin_cases i
        exacts [δ_comp_σ_self_apply 0 (NFin.pt.{u + 1} 1),
          δ_comp_σ_succ_apply 0 (NFin.pt.{u + 1} 1)])
  · exact comp_const _ _
  · refine (crossMap_app_of_not_crossed _ ?_).trans ?_
    · intro k l f j
      exact not_crossed_of_lev_eq _ (congrArg ((SimplexCategory.δ i).toOrderHom)
        (Subsingleton.elim (α := Fin 1) _ _)) j
    · exact congrArg (fun r => (semiInertArrows.target ≫
        algebraSection PrLTensor.proj algebra.{w, u}).app Δ r.2) hp

/-- The endomorphism of the regular module that is the conjunction with false. -/
def falseEndo : Edge (regularModule PrLTensor.proj algebra.{w, u})
    (regularModule PrLTensor.proj algebra.{w, u}) :=
  Edge.mk
    ⟨⟨falseSimplex, (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0,
      congrArg (fun φ : ⦋1⦌ ⟶ ⦋0⦌ => (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} :
        SSet.{u + 1}).map φ.op algebra) (Subsingleton.elim _ _)⟩⟩,
      (Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ 0,
        ((show SSet.yonedaEquiv (SSet.yonedaEquiv.symm pointChain.{u} :
          (Δ[1] : SSet.{u + 1}) ⟶ NFin.{u + 1}) = pointChain.{u} from
            Equiv.apply_symm_apply _ _)).symm⟩⟩
    (Subtype.ext (Subtype.ext (delta_falseSimplex 1)))
    (Subtype.ext (Subtype.ext (delta_falseSimplex 0)))

end InfinityCat.Conjunction
