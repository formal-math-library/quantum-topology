import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.PrLTensor
import Canon.Lemmas.InfinityCat.CatInftyTimes.CoCartesian
import Canon.Lemmas.InfinityCat.FiniteChainPresentable
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.OrderedMonoidModule

/-!
# The two truth values as a commutative algebra among presentable infinity-categories

The nerve of the ordered set of the two truth values is presentable, and conjunction of finitely
many of them preserves least upper bounds in each variable.  The families all of whose members
are this nerve, with the conjunctions as operations, are a commutative algebra in the operad of
presentable infinity-categories.

## Main definitions

* `InfinityCat.Conjunction.truth`: the presentable infinity-category of the two truth values.
* `InfinityCat.Conjunction.algebra`: the algebra.
-/

universe w u

open CategoryTheory MonoidalCategory SimplicialCategory Simplicial Opposite SSet

noncomputable section

namespace InfinityCat

/-- A full simplicial subset of a Kan complex is a Kan complex. -/
theorem kanComplex_fullSubcomplex {X : SSet.{u}} [KanComplex X] (P : Set (X _⦋0⦌)) :
    KanComplex (fullSubcomplex X P : SSet.{u}) := by
  refine KanComplex.iff.2 fun n i f hf => ?_
  rcases n with - | n
  · obtain ⟨j₀, hj₀⟩ := exists_ne i
    refine ⟨stdSimplex.isTerminalObj₀.from _ ≫ f j₀ hj₀, fun j hj => ?_⟩
    have key : ∀ i j j₀ : Fin 2, j ≠ i → j₀ ≠ i → j = j₀ := by decide
    obtain rfl := key i j j₀ hj hj₀
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ j ≫ _) (𝟙 _),
      Category.id_comp]
  · have hf' : horn.IsCompatible fun j hj => f j hj ≫ (fullSubcomplex X P).ι := by
      intro j k hj hk hjk
      rw [← Category.assoc, ← Category.assoc, hf j k hj hk hjk]
    obtain ⟨φ, hφ⟩ := KanComplex.iff.1 inferInstance _ hf'
    refine ⟨Subcomplex.lift φ (range_le_fullSubcomplex φ fun y => ?_), fun j hj => ?_⟩
    · obtain ⟨x, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      obtain ⟨j, hj, hjx⟩ : ∃ j, j ≠ i ∧ j ≠ x := by
        by_contra h
        push Not at h
        have h' : Fintype.card (Fin (n + 3)) ≤ ({i, x} : Finset (Fin (n + 3))).card :=
          Finset.card_le_card fun j _ => by
            by_cases hji : j = i
            · simp [hji]
            · simp [h j hji]
        have := h'.trans Finset.card_le_two
        simp at this
      obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hjx.symm
      have hy := ((f j hj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm y)).2
      rw [vertex_mem_fullSubcomplex_iff] at hy
      have he : φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm (j.succAbove y)) =
          ((f j hj).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm y)).1 := by
        refine Eq.trans ?_ (congrArg (fun ψ : Δ[n + 1] ⟶ X =>
          ψ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm y)) (hφ j hj))
        rfl
      rw [he]
      exact hy
    · rw [← cancel_mono (fullSubcomplex X P).ι, Category.assoc, Subcomplex.lift_ι]
      exact hφ j hj

namespace PresentableFamily

instance kanComplex_hom (X Y : subcategory.{w, u}.Obj) : KanComplex (sHom X Y) :=
  kanComplex_fullSubcomplex _

end PresentableFamily

namespace Conjunction

/-- The two truth values. -/
abbrev Truth : Type u := ULift.{u} Bool

/-- The false truth value is least. -/
theorem false_le (a : Truth.{u}) : ULift.up false ≤ a :=
  Bool.false_le _

/-- A least upper bound of a set of truth values is true exactly when a member is. -/
theorem isLUB_iff (S : Set Truth.{u}) (b : Truth.{u}) :
    IsLUB S b ↔ (b.down = true ↔ ∃ s ∈ S, s.down = true) := by
  constructor
  · rintro ⟨hub, hlub⟩
    constructor
    · intro hb
      by_contra h
      have := hlub (show ULift.up false ∈ upperBounds S from fun s hs => by
        rcases s with ⟨_ | _⟩
        · exact le_rfl
        · exact absurd ⟨_, hs, rfl⟩ h)
      rcases b with ⟨_ | _⟩
      · exact absurd hb (by decide)
      · exact absurd this (show ¬ (ULift.up true : Truth.{u}) ≤ ULift.up false by decide)
    · rintro ⟨s, hs, h⟩
      exact Bool.eq_true_of_true_le (h ▸ (hub hs : s.down ≤ b.down))
  · intro h
    refine ⟨fun s hs => ?_, fun c hc => ?_⟩
    · change s.down ≤ b.down
      cases hd : s.down
      · exact Bool.false_le _
      · rw [h.2 ⟨s, hs, hd⟩]
    · change b.down ≤ c.down
      cases hd : b.down
      · exact Bool.false_le _
      · obtain ⟨s, hs, hsd⟩ := h.1 hd
        exact hsd ▸ (hc hs : s.down ≤ c.down)

/-- The nerve of the two truth values is presentable. -/
theorem isPresentable_nerve : IsPresentable.{w} (nerve Truth.{u}) := by
  classical
  refine isPresentable_nerve_of_forall_exists_le (fun S => ⟨⟨decide (∃ s ∈ S, s.down = true)⟩,
    (isLUB_iff _ _).2 (by simp)⟩) fun x S b hne hb hx => ?_
  cases hd : x.down
  · obtain ⟨y, hy⟩ := hne
    exact ⟨y, hy, show x.down ≤ y.down from hd ▸ Bool.false_le _⟩
  · obtain ⟨y, hy, hyd⟩ :=
      ((isLUB_iff S b).1 hb).1 (Bool.eq_true_of_true_le (hd ▸ (hx : x.down ≤ b.down)))
    exact ⟨y, hy, show x.down ≤ y.down from hyd ▸ Bool.le_true _⟩

/-- The presentable infinity-category of the two truth values. -/
def truth : PresentableObj.{w, u} :=
  ⟨nerve Truth.{u}, inferInstance, isPresentable_nerve⟩

/-- Maps to the nerve of the truth values are determined by their values at vertices. -/
theorem nerve_hom_ext {A : SSet.{u}} {f g : A ⟶ nerve Truth.{u}}
    (h : ∀ v : A _⦋0⦌, f.app _ v = g.app _ v) : f = g := by
  refine NatTrans.ext (funext fun ⟨d⟩ => ConcreteCategory.hom_ext _ _ fun s => ?_)
  refine CategoryTheory.Functor.ext
    (F := ((f.app _ s : (nerve Truth.{u}).obj (op d)) : ComposableArrows Truth.{u} d.len))
    (fun i => ?_) fun i j _ => Subsingleton.elim _ _
  have hf := NatTrans.naturality_apply f (SimplexCategory.const ⦋0⦌ d i).op s
  have hg := NatTrans.naturality_apply g (SimplexCategory.const ⦋0⦌ d i).op s
  exact congrArg (fun t : ComposableArrows Truth.{u} 0 => t.obj 0)
    (hf.symm.trans ((h _).trans hg))

/-- The conjunction of a family of truth values. -/
def all {ι : Type} [Fintype ι] : piSSet (fun _ : ι => nerve Truth.{u}) ⟶ nerve Truth.{u} where
  app _ := ↾fun x => Monotone.functor
    (f := fun t => ULift.up (decide (∀ i, ((x i).obj t).down = true)))
    fun s t hst => show decide _ ≤ decide _ from Bool.le_iff_imp.2 fun h => decide_eq_true fun i =>
      Bool.eq_true_of_true_le ((of_decide_eq_true h i) ▸
        (show ((x i).obj s).down ≤ ((x i).obj t).down from
        (leOfHom ((x i).map (homOfLE hst)) : ((x i).obj s : Truth.{u}) ≤ (x i).obj t)))
  naturality _ _ _ := rfl

/-- The value of the conjunction at a vertex. -/
theorem all_app_zero {ι : Type} [Fintype ι] (x : (piSSet (fun _ : ι => nerve Truth.{u})) _⦋0⦌) :
    ((nerveEquiv (all.app _ x)).down = true) ↔ ∀ i, (nerveEquiv (x i)).down = true :=
  decide_eq_true_iff

/-- The conjunction preserves small colimits in each variable. -/
theorem preservesColimitsSeparately_all {ι : Type} [Fintype ι] [DecidableEq ι] :
    PreservesColimitsSeparately.{w} (all.{u} (ι := ι)) := by
  intro i x
  let g : Truth.{u} → Truth.{u} := fun v =>
    ULift.up (v.down && decide (∀ i' h, (nerveEquiv (x i' h)).down = true))
  have hg : Monotone g := fun a b hab => by
    change (_ && _) ≤ (_ && _)
    exact Bool.le_iff_imp.2 fun h => by
      rw [Bool.and_eq_true] at h ⊢
      exact ⟨Bool.eq_true_of_true_le (h.1 ▸ (hab : a.down ≤ b.down)), h.2⟩
  have e : piSSetInsert (X := fun _ : ι => nerve Truth.{u}) i x ≫ all = nerveMap hg.functor := by
    refine nerve_hom_ext fun v => ?_
    refine ComposableArrows.ext₀ (ULift.ext _ _ (Bool.eq_iff_iff.2 ?_))
    refine (all_app_zero _).trans (Iff.trans ?_
      (show (nerveEquiv v).down = true ∧
          decide (∀ i' h, (nerveEquiv (x i' h)).down = true) = true ↔
            (g (nerveEquiv v)).down = true from (Bool.and_eq_true _ _).to_iff.symm))
    have hi : ∀ i', ((piSSetInsert (X := fun _ : ι => nerve Truth.{u}) i x).app (op ⦋0⦌) v) i' =
        if h : i' = i then v else x i' h := by
      intro i'
      change ((piSSetInsert (X := fun _ : ι => nerve Truth.{u}) i x) ≫ piSSetProj i').app _ v = _
      by_cases h : i' = i
      · subst h
        rw [dif_pos rfl, piSSetInsert_proj_self]
        rfl
      · rw [dif_neg h, piSSetInsert_proj_of_ne i x h]
        simp
    rw [decide_eq_true_iff]
    constructor
    · intro h
      refine ⟨(congrArg (fun t => (nerveEquiv t).down = true)
          ((hi i).trans (dif_pos rfl))).mp (h i),
        fun i' hi' => (congrArg (fun t => (nerveEquiv t).down = true)
          ((hi i').trans (dif_neg hi'))).mp (h i')⟩
    · rintro ⟨h, h'⟩ i'
      by_cases hi' : i' = i
      · exact (congrArg (fun t => (nerveEquiv t).down = true) ((hi i').trans (dif_pos hi'))).mpr h
      · exact (congrArg (fun t => (nerveEquiv t).down = true)
          ((hi i').trans (dif_neg hi'))).mpr (h' i' hi')
  rw [e]
  refine OrderedMonoidModule.preservesSmallColimits_nerveMap hg fun S b hb => (isLUB_iff _ _).2 ?_
  rw [isLUB_iff] at hb
  simp only [g, Set.exists_mem_image, Bool.and_eq_true, hb]
  exact ⟨fun ⟨⟨s, hs, h⟩, h'⟩ => ⟨s, hs, h, h'⟩, fun ⟨s, hs, h, h'⟩ => ⟨⟨s, hs, h⟩, h'⟩⟩

/-- The family of `n` copies of the truth values. -/
abbrev family (n : ℕ) : PresentableFamily.subcategory.{w, u}.Obj := ⟨n, fun _ => truth⟩

/-- The morphism of conjunctions over a pointed map. -/
def hom {m n : ℕ} (f : Fin m → Option (Fin n)) : family.{w, u} m ⟶ family n :=
  PrLTensor.familyHom (fun _ => truth) (fun _ => truth) f
    (fun j => all (ι := {i // f i = some j})) fun _ => preservesColimitsSeparately_all

/-- The families of truth values with the conjunctions, as a functor. -/
def functor : FinPtd.{u + 1} ⥤ PresentableFamily.subcategory.{w, u}.Obj where
  obj n := family n.card
  map f := hom f
  map_id n := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq (funext fun j => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_id
        (PresentableFamily.toCatFamily (family.{w, u} n.card)) j).symm)
    refine nerve_hom_ext fun x => ComposableArrows.ext₀ (ULift.ext _ _ (Bool.eq_iff_iff.2 ?_))
    refine (all_app_zero x).trans ?_
    constructor
    · exact fun h => h ⟨j, rfl⟩
    · rintro h ⟨i, hi⟩
      obtain rfl : i = j := Option.some.inj hi
      exact h
  map_comp {l m n} f g := by
    refine Subtype.ext (Sigma.ext (Eq.trans (b := f ≫ g) rfl rfl)
      (heq_of_eq (funext fun k => Subtype.ext ?_)))
    apply (homEquiv' _ _).symm.injective
    refine ((homEquiv' _ _).symm_apply_apply _).trans
      (Eq.trans ?_ (CatFamily.operation_comp (hom.{w, u} f).1 (hom.{w, u} g).1 k).symm)
    refine nerve_hom_ext fun x => ComposableArrows.ext₀ (ULift.ext _ _ (Bool.eq_iff_iff.2 ?_))
    refine (all_app_zero x).trans ?_
    have hop : ∀ p, CatFamily.operation (hom.{w, u} f).1 p = all := fun p =>
      CatFamily.operation_homMk _ _ p
    have hop' : CatFamily.operation (hom.{w, u} g).1 k = all :=
      CatFamily.operation_homMk _ _ k
    rw [hop']
    simp only [hop]
    refine Iff.trans ?_ (all_app_zero _).symm
    constructor
    · exact fun h p => (all_app_zero _).2 fun q =>
        h ⟨q.1, Option.bind_eq_some_iff.2 ⟨p.1, q.2, p.2⟩⟩
    · intro h i
      obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
      exact (all_app_zero _).1 (h ⟨j, hk⟩) ⟨i.1, hj⟩

/-- The section of the operad given by the conjunctions. -/
def sectionMap : NFin.{u + 1} ⟶ PrLTensor.{w, u} :=
  ({ app := fun d => ↾fun x => (x : (nerve FinPtd.{u + 1}).obj d) ⋙ functor
     naturality := fun _ _ _ => rfl } :
    NFin.{u + 1} ⟶ nerve PresentableFamily.subcategory.{w, u}.Obj) ≫
      CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj

/-- The map of pointed finite sets of a morphism of families of presentable
infinity-categories. -/
def index : PresentableFamily.subcategory.{w, u}.Obj ⥤ FinPtd.{u + 1} where
  obj X := CatFamily.indexFunctor.obj (PresentableFamily.toCatFamily X)
  map f := CatFamily.indexFunctor.map f.1

/-- A functor that is constant on edges is so on a simplicial subcategory. -/
private theorem isConstantOnEdges_restrict {C O D : Type*} [Category* C] [SimplicialCategory C]
    [Category* D] (P : SimplicialSubcategory C O) {G : C ⥤ D}
    (hG : CoherentNerve.IsConstantOnEdges G) :
    CoherentNerve.IsConstantOnEdges (C := P.Obj)
      { obj := fun X => G.obj (P.obj X)
        map := fun f => G.map f.1
        map_id := fun X => G.map_id (P.obj X)
        map_comp := fun f g => G.map_comp f.1 g.1 } := by
  intro X Y e
  have h (v : (P.hom X Y : SSet) _⦋0⦌) :
      G.map ((homEquiv' X Y).symm v).1 = G.map ((homEquiv' (P.obj X) (P.obj Y)).symm v.1) :=
    congrArg (fun w : (P.hom X Y : SSet) _⦋0⦌ => G.map ((homEquiv' _ _).symm w.1))
      ((P.hom X Y : SSet).unitHomEquiv.apply_symm_apply v)
  exact (h _).trans ((hG e.1).trans (h ((P.hom X Y : SSet).δ 0 e)).symm)

/-- It is constant on edges. -/
theorem isConstantOnEdges_index : CoherentNerve.IsConstantOnEdges index.{w, u} :=
  isConstantOnEdges_restrict PresentableFamily.subcategory CatFamily.isConstantOnEdges_indexFunctor

/-- The projection of the operad is the one that the maps of pointed sets give. -/
theorem proj_app (d : SimplexCategoryᵒᵖ) (S : PrLTensor.{w, u}.obj d) :
    PrLTensor.proj.app d S = CoherentNerve.toNerveApp isConstantOnEdges_index d.unop.len S :=
  rfl

/-- The section lies over pointed finite sets. -/
theorem sectionMap_proj : sectionMap.{w, u} ≫ PrLTensor.proj = 𝟙 _ := by
  ext d x
  refine (proj_app d _).trans ?_
  exact (CoherentNerve.toNerveApp_ofOrderFunctor isConstantOnEdges_index _ _).trans rfl

/-- The member over which the inputs of a composite lie. -/
theorem exists_index {m n l : ℕ} {f : Fin m → Option (Fin n)} {β : Fin n → Option (Fin l)}
    {k : Fin l} (i : {i // CatFamily.compIndex f β i = some k}) :
    ∃ j : {j // β j = some k}, f i.1 = some j.1 := by
  obtain ⟨j, hj, hk⟩ := Option.bind_eq_some_iff.1 i.2
  exact ⟨⟨j, hk⟩, hj⟩

/-- Over an inert map the conjunctions are strictly coCartesian. -/
theorem isStrictlyCoCartesian_hom {m n : ℕ} (f : Fin m → Option (Fin n))
    (hf : FinPtd.IsInert.{u + 1} (show FinPtd.of m ⟶ FinPtd.of n from f)) :
    CoherentNerve.IsStrictlyCoCartesian index.{w, u} (hom f) := by
  intro Z β d x hx
  obtain ⟨⟨γ, s⟩, hs⟩ := x
  obtain rfl : γ = CatFamily.compIndex f β := hx 0
  choose σ hσ using fun k => exists_index (f := f) (β := β) (k := k)
  let R : ∀ k, (PresentableFamily.toCatFamily (family.{w, u} n)).inputs β k ⟶
      (PresentableFamily.toCatFamily (family.{w, u} m)).inputs (CatFamily.compIndex f β) k :=
    fun k => piSSetLift fun i => piSSetProj
      (X := fun _ : {j // β j = some k} => nerve Truth.{u}) (σ k i)
  have hcore : ∀ k, (CatFamily.precompSimplices (R k) _).app d (s k).1 ∈ (core _).obj d :=
    fun k e => by
    refine isInvertibleEdge_of_edge_eq ?_ ((isInvertibleEdge_of_edge_eq
      (f' := Edge.mk' ((sHom ((PresentableFamily.toCatFamily (family.{w, u} m)).inputs
        (CatFamily.compIndex f β) k) ((PresentableFamily.toCatFamily Z).member k)).map e.op
          (s k).1)) rfl ((s k).2 e)).map (CatFamily.precompSimplices (R k) _))
    exact NatTrans.naturality_apply (CatFamily.precompSimplices (R k) _) e.op _
  let t : (CatFamily.mapObj (PresentableFamily.toCatFamily (family.{w, u} n))
      (PresentableFamily.toCatFamily Z)).obj d := ⟨β, fun k => ⟨_, hcore k⟩⟩
  have hmem : t ∈ (PresentableFamily.subcategory.{w, u}.hom (family n) Z).obj d := by
    intro v k
    have hk := hs v k
    have hinj : Function.Injective (σ k) := fun i i' h => Subtype.ext
      ((hf (σ k i).1).unique (hσ k i) (h ▸ hσ k i'))
    intro q y
    obtain ⟨i, hi, -⟩ := hf q.1
    obtain ⟨i', rfl⟩ : ∃ i', σ k i' = q := ⟨⟨i, by
      change (f i).bind β = some k
      rw [hi]
      exact q.2⟩, Subtype.ext (Option.some.inj ((hσ k _).symm.trans hi))⟩
    have hop : CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily (family.{w, u} n))
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op t)) k =
        R k ≫ CatFamily.operation ((homEquiv' (PresentableFamily.toCatFamily (family.{w, u} m))
          (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
            ⟨CatFamily.compIndex f β, s⟩)) k := by
      rfl
    rw [hop]
    exact (congrArg SSet.PreservesSmallColimits.{w} ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ CatFamily.operation ((homEquiv'
        (PresentableFamily.toCatFamily (family.{w, u} m))
        (PresentableFamily.toCatFamily Z)).symm ((sHom _ _).map v.op
          ⟨CatFamily.compIndex f β, s⟩)) k) (piSSetInsert_comp_reindex
            (X := fun _ : {j // β j = some k} => nerve Truth.{u}) (σ k) hinj i' y)))).mpr
      (hk i' _)
  have hone : ∀ (j : Fin n) (i : {i // f i = some j}),
      all.{u} (ι := {i // f i = some j}) =
        piSSetProj (X := fun _ : {i // f i = some j} => nerve Truth.{u}) i := fun j i => by
    refine nerve_hom_ext fun y => ComposableArrows.ext₀ (ULift.ext _ _ (Bool.eq_iff_iff.2 ?_))
    refine (all_app_zero y).trans ⟨fun h => h i, fun h i' => ?_⟩
    obtain rfl : i' = i := Subtype.ext ((hf j).unique i'.2 i.2)
    exact h
  refine ⟨⟨t, hmem⟩, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g z => ?_)
    refine congrArg (CatFamily.evalSimplex (s k).1 c g) (funext fun q => ?_)
    exact congrArg (fun φ => φ.app c ((CatFamily.restrictInputs
      (PresentableFamily.toCatFamily (family.{w, u} m)) f β k (σ k q)).app c z))
        (hone (σ k q).1 ⟨q.1, hσ k q⟩)
  · rintro ⟨⟨β', t'⟩, ht'⟩ ⟨hβ, ht⟩
    obtain rfl : β' = β := hβ 0
    refine Subtype.ext (CatFamily.mapObj_ext rfl fun k c g y => ?_)
    have h := congrFun (eq_of_heq (Sigma.mk.inj (congrArg Subtype.val ht)).2) k
    refine Eq.trans ?_ (congrArg (fun r => CatFamily.evalSimplex r.1 c g ((R k).app c y)) h)
    refine congrArg (CatFamily.evalSimplex (t' k).1 c g) (funext fun p => ?_)
    obtain ⟨i, hi, -⟩ := hf p.1
    refine Eq.trans ?_ (congrArg (fun φ => φ.app c ((CatFamily.restrictInputs
      (PresentableFamily.toCatFamily (family.{w, u} m)) f β' k p).app c ((R k).app c y)))
        (hone p.1 ⟨i, hi⟩)).symm
    exact congrArg y (Subtype.ext (Option.some.inj (hi.symm.trans (hσ k ⟨i, by
      change (f i).bind β' = some k
      rw [hi]
      exact p.2⟩))))

/-- The section is a map of operads. -/
theorem isOperadMap_sectionMap : IsOperadMap (𝟙 NFin.{u + 1}) PrLTensor.proj sectionMap.{w, u} := by
  refine ⟨sectionMap_proj, fun e he => ⟨?_, ?_⟩⟩
  · have h := ConcreteCategory.congr_hom (congr_app sectionMap_proj.{w, u} (op ⦋1⦌)) e
    exact h.symm ▸ he.1
  · obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
    have hf : FinPtd.IsInert f := he.1
    have h := CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ index isConstantOnEdges_index
      PrLTensor.proj.{w, u} proj_app _ (isStrictlyCoCartesian_hom f hf)
    have e' : sectionMap.{w, u}.app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        (CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (hom f)) :=
      congrArg ((CoherentNerve.ofNerve PresentableFamily.subcategory.{w, u}.Obj).app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
    exact e'.symm ▸ h

/-- The two truth values with conjunction, a commutative algebra among presentable
infinity-categories. -/
def algebra : (operadAlgebras (𝟙 NFin.{u + 1}) PrLTensor.proj.{w, u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨homVertexEquiv _ _ sectionMap, by
    refine ⟨(vertex_mem_fibre_iff _ _ _).2 ?_, (vertex_mem_fullSubcomplex_iff _).2 ?_⟩
    · exact congrArg (homVertexEquiv _ _) sectionMap_proj
    · change IsOperadMap _ _ ((homVertexEquiv _ _).symm (homVertexEquiv _ _ sectionMap))
      rw [Equiv.symm_apply_apply]
      exact isOperadMap_sectionMap⟩

/-- The section of the algebra. -/
theorem section_algebra :
    (homVertexEquiv NFin.{u + 1} PrLTensor.{w, u}).symm algebra.{w, u}.1 = sectionMap :=
  Equiv.symm_apply_apply _ _

end Conjunction

end InfinityCat
