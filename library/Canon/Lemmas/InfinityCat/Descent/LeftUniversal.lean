import Canon.Lemmas.InfinityCat.Descent.Coaugmentation
import Canon.Lemmas.InfinityCat.Descent.CofacePasting
import Canon.Lemmas.InfinityCat.Descent.EdgeModels
import Canon.Lemmas.InfinityCat.Descent.InitialArrows

/-!
# Initial arrows into the values of coCartesian sections

When the squares of bottom cofaces are left adjointable, every object over `[n]` has an initial
arrow into the values of the coCartesian sections over the augmented simplex category, and
pushing along the last coface carries it to an initial arrow into the values of the sections over
the orders with a marked greatest element (Lurie, *Higher algebra*, proof of Corollary 4.7.5.3).

## Main results

* `InfinityCat.exists_isStronglyInitial_augmentedEval`: the initial arrows.
* `InfinityCat.isStronglyInitial_lastShiftEval`: pushed ones are initial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat.AugDelta (ofLen ofHom fromPoint)
open InfinityCat.LastCoface (add base forget homotopy addObj toAdd)
open InfinityCat.LocalizationExistence (pairEdge)
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

attribute [local instance] TwoCells.homCategoryQCat

variable {X : SSet.{u}} {p : X ⟶ nerve AugDelta.{u}}

/-- The vertex `[n]` of the nerve of the simplex category lies over `[n]`. -/
theorem inclusion_app_mk (n : ℕ) :
    AugDelta.inclusion.app (op ⦋0⦌) (nerveEquiv.symm (AsSmall.up.obj ⦋n⦌)) =
      nerveEquiv.symm (ofLen.{u} n) :=
  nerveMap_app_mk₀ ..

/-- The order `[n] ⋆ [0]` lies over `[n + 1]`. -/
theorem inclusion_app_addObj (n : ℕ) :
    (forget ≫ AugDelta.inclusion).app (op ⦋0⦌) (nerveEquiv.symm (addObj.{u} n)) =
      nerveEquiv.symm (ofLen.{u} (n + 1)) :=
  rfl

/-- The values of the sections over the augmented simplex category at a vertex. -/
theorem lift_const_augmentedEval (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌) :
    lift (𝟙 _) (SSet.const i) ≫ augmentedEval p =
      lift (𝟙 _) (SSet.const (AugDelta.inclusion.app _ i)) ≫
        sectionsEval p (fst (nerve AugDelta.{u}) Δ[0]) := by
  rw [augmentedEval, lift_whiskerLeft_assoc, const_comp]

/-- A square of arrows gives a commutative square in the homotopy category. -/
theorem homMk_square_of_cylinder [Quasicategory X] (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X)
    {a b a' b' : X _⦋0⦌} (k : Edge a b) (χb : Edge b b') (χc : Edge a a') (k' : Edge a' b')
    (hk : k.edge = cylinderEdge ((Δ[1] : SSet.{u}) ◁ endIncl 0 Δ[0] ≫ L)
      (stdSimplex.obj₀Equiv.symm 0))
    (hk' : k'.edge = cylinderEdge ((Δ[1] : SSet.{u}) ◁ endIncl 1 Δ[0] ≫ L)
      (stdSimplex.obj₀Equiv.symm 0))
    (hc : χc.edge = cylinderEdge (endIncl 0 _ ≫ L) (stdSimplex.obj₀Equiv.symm 0))
    (hb : χb.edge = cylinderEdge (endIncl 1 _ ≫ L) (stdSimplex.obj₀Equiv.symm 0)) :
    HomotopyCategory.homMk χc.toTruncated ≫ HomotopyCategory.homMk k'.toTruncated =
      HomotopyCategory.homMk k.toTruncated ≫ HomotopyCategory.homMk χb.toTruncated := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let sq : Δ[1] ⊗ Δ[1] ⟶ X := lift (fst _ _) (lift (snd _ _) (SSet.const pt)) ≫ L
  let e₀₁ : Edge ((stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 1) := (edgeOfHom (𝟙 (Δ[1] : SSet.{u}))).ofEq rfl rfl
  have hfst : ∀ ε : Fin 2,
      ((pairEdge e₀₁ (Edge.id (stdSimplex.obj₀Equiv.symm ε : (Δ[1] : SSet.{u}) _⦋0⦌))).map
        sq).edge = cylinderEdge ((Δ[1] : SSet.{u}) ◁ endIncl ε Δ[0] ≫ L) pt := fun ε => by
    rw [cylinderEdge_eq_app]
    refine congrArg (L.app (op ⦋1⦌)) (Prod.ext rfl (Prod.ext ?_ ?_))
    · exact (Edge.id_edge (stdSimplex.obj₀Equiv.symm ε : (Δ[1] : SSet.{u}) _⦋0⦌)).trans
        (const_app_one (A := (Δ[0] : SSet.{u})) _ ((Δ[0] : SSet.{u}).σ 0 pt)).symm
    · exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  have hsnd : ∀ ε : Fin 2,
      ((pairEdge (Edge.id (stdSimplex.obj₀Equiv.symm ε : (Δ[1] : SSet.{u}) _⦋0⦌)) e₀₁).map
        sq).edge = cylinderEdge (endIncl ε _ ≫ L) pt := fun ε => by
    rw [cylinderEdge_eq_app]
    refine congrArg (L.app (op ⦋1⦌)) (Prod.ext ?_ (Prod.ext rfl ?_))
    · exact (Edge.id_edge (stdSimplex.obj₀Equiv.symm ε : (Δ[1] : SSet.{u}) _⦋0⦌)).trans
        (const_app_one (A := (Δ[1] ⊗ Δ[0] : SSet.{u})) _
          (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})), (Δ[0] : SSet.{u}).σ 0 pt)).symm
    · exact stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  exact (homMk_square_congr ((hfst 0).trans hk.symm) ((hsnd 1).trans hb.symm)
    ((hsnd 0).trans hc.symm) ((hfst 1).trans hk'.symm)
    (InfinityCat.LocalizationExistence.homMk_square sq e₀₁ e₀₁)).symm

/-- The two partial values of a family at a pair of vertices agree. -/
theorem lift_const_family_app_vertex {A B : SSet.{u}} (ev : A ⊗ B ⟶ X) (a : A _⦋0⦌) (x : B _⦋0⦌) :
    (lift (𝟙 A) (SSet.const x) ≫ ev).app _ a = (lift (SSet.const a) (𝟙 B) ≫ ev).app _ x :=
  congrArg (fun z => ev.app _ z)
    (Prod.ext (const_app_vertex a x).symm (const_app_vertex x a))

/-- The value of a family at a pair of vertices. -/
theorem lift_const_family_app {A B : SSet.{u}} (ev : A ⊗ B ⟶ X) (a : A _⦋0⦌) (x : B _⦋0⦌) :
    (lift (𝟙 A) (SSet.const x) ≫ ev).app _ a = ev.app _ (a, x) :=
  congrArg (fun z => ev.app _ z) (Prod.ext rfl (const_app_vertex x a))

variable [InnerFibration p]

variable (hp : IsCoCartesianFibration p)
  (h : ∀ ⦃m n : AugDelta.{u}⦄ (α : m ⟶ n),
    IsLeftAdjointableAlong p (AugDelta.bottomCoface m) α (AugDelta.bottomShift.map α)
      (AugDelta.bottomCoface n))
  {d : nerve (AsSmall.{u} SimplexCategory) ⟶ X} (hd : d ≫ p = AugDelta.inclusion)
include hp h hd

/-- **Initial arrows exist** into the values of the sections over the augmented category. -/
theorem exists_isStronglyInitial_augmentedEval (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌) :
    ∃ w : (vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X)
      (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)) _⦋0⦌, IsStronglyInitial w := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective i
  induction n with | _ n
  have : Quasicategory (coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0]) : SSet.{u}) :=
    quasicategory_coCartesianSections_point p _
  obtain ⟨M, hMp, hMc, hM₀, hM₁, -⟩ := exists_edgeModel (p := p) sectionsEval_fst_comp
    isCoCartesianEdge_sectionsEval (nerve.edgeMk (fromPoint.{u} n))
  obtain ⟨t, L, ⟨adj⟩⟩ := AugDelta.exists_leftAdjoint_fromPoint hp h n
  let vn : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj ⦋n⦌)
  let yn : (nerve AugDelta.{u}) _⦋0⦌ := nerveEquiv.symm (ofLen.{u} n)
  have hyn : AugDelta.inclusion.app _ vn = yn := inclusion_app_mk n
  have hc : p.app _ (d.app _ vn) = yn := by
    rw [← NatTrans.comp_app_apply, hd, hyn]
  have key := vertArrows.exists_isStronglyInitial (e := M) hp t adj hMp hMc (evalPoint p).hom
    (evalPoint_ι.trans hM₀.symm) (isEquivalence_evalPoint p hp) (c := d.app _ vn) hc
  have hend : endIncl 1 _ ≫ M = lift (𝟙 _) (SSet.const vn) ≫ augmentedEval p := by
    rw [lift_const_augmentedEval, hyn]
    exact hM₁
  rw [hend] at key
  exact key

omit hp h hd in
/-- Squares that preserve universal pairs carry initial arrows to initial arrows, the ends of the
models being given by equal maps. -/
theorem isStronglyInitial_of_square {x y x' y' : AugDelta.{u}} {f : x ⟶ y} {f' : x' ⟶ y'}
    {u' : x ⟶ x'} {v' : y ⟶ y'} {B B' : SSet.{u}} [Quasicategory B] [Quasicategory B']
    {e : Δ[1] ⊗ B ⟶ X} {e' : Δ[1] ⊗ B' ⟶ X} (hp : IsCoCartesianFibration p)
    (hP : (indexFunctor p).PreservesUniversalAlong f u' v' f')
    (t' : Transport p f') {L' : fibreQCat p y' ⟶ fibreQCat p x'}
    (adj' : Bicategory.Adjunction L' t'.functor)
    (he : e ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f).edge)
    (hco : ∀ b, IsCoCartesianEdge p (cylinderEdge e b))
    {e₀ : B ⟶ (fibre p (nerveEquiv.symm x) : SSet.{u})}
    (he₀ : e₀ ≫ (fibre p (nerveEquiv.symm x)).ι = endIncl 0 B ≫ e) (heq : IsEquivalence e₀)
    (he' : e' ≫ p = fst _ _ ≫ SSet.yonedaEquiv.symm (nerve.edgeMk f').edge)
    (hco' : ∀ b, IsCoCartesianEdge p (cylinderEdge e' b))
    {e₀' : B' ⟶ (fibre p (nerveEquiv.symm x') : SSet.{u})}
    (he₀' : e₀' ≫ (fibre p (nerveEquiv.symm x')).ι = endIncl 0 B' ≫ e') (heq' : IsEquivalence e₀')
    {G : B ⟶ X} (hG : endIncl 1 B ≫ e = G) {G' : B' ⟶ X} (hG' : endIncl 1 B' ≫ e' = G')
    {c c' : X _⦋0⦌} (hc : p.app _ c = nerveEquiv.symm y)
    {η : (vertArrows p (SSet.const c : Δ[0] ⟶ X) G) _⦋0⦌} (hη : IsStronglyInitial η)
    (η' : (vertArrows p (SSet.const c' : Δ[0] ⟶ X) G') _⦋0⦌)
    {a b a₁ b₁ : X _⦋0⦌} (φ : Edge a b) (k : Edge c b) (φ' : Edge a₁ b₁) (k' : Edge c' b₁)
    (hφ : φ.edge = cylinderEdge e ((vertArrows.π₁ p (SSet.const c : Δ[0] ⟶ X) G).app _ η))
    (hk : k.edge = (vertArrows.arrowEdgeAt η).edge)
    (hφ' : φ'.edge =
      cylinderEdge e' ((vertArrows.π₁ p (SSet.const c' : Δ[0] ⟶ X) G').app _ η'))
    (hk' : k'.edge = (vertArrows.arrowEdgeAt η').edge)
    (χa : Edge a a₁) (χb : Edge b b₁) (χc : Edge c c')
    (hua : IsCoCartesianEdge p χa.edge) (hua' : p.app _ χa.edge = (nerve.edgeMk u').edge)
    (hvb : IsCoCartesianEdge p χb.edge) (hvb' : p.app _ χb.edge = (nerve.edgeMk v').edge)
    (hvc : IsCoCartesianEdge p χc.edge) (hvc' : p.app _ χc.edge = (nerve.edgeMk v').edge)
    (hsq : HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk χb.toTruncated =
      HomotopyCategory.homMk χa.toTruncated ≫ HomotopyCategory.homMk φ'.toTruncated)
    (hsq' : HomotopyCategory.homMk χc.toTruncated ≫ HomotopyCategory.homMk k'.toTruncated =
      HomotopyCategory.homMk k.toTruncated ≫ HomotopyCategory.homMk χb.toTruncated) :
    IsStronglyInitial η' := by
  subst hG hG'
  exact vertArrows.isStronglyInitial_of_preservesUniversalAlong hp hP t' adj' he hco he₀ heq he'
    hco' he₀' heq' hc hη η' φ k φ' k' hφ hk hφ' hk' χa χb χc hua hua' hvb hvb' hvc hvc' hsq hsq'

/-- **Pushing carries initial arrows to initial arrows.** -/
theorem isStronglyInitial_lastShiftEval (hdc : ∀ f, IsCoCartesianEdge p (d.app _ f))
    (i : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌)
    (w : (Δ[0] : SSet.{u}) ⟶ vertArrows p (SSet.const (d.app _ i) : Δ[0] ⟶ X)
      (lift (𝟙 _) (SSet.const i) ≫ augmentedEval p)) (L : Δ[1] ⊗ (Δ[1] ⊗ Δ[0]) ⟶ X)
    (hw : IsStronglyInitial (w.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hL₀ : endIncl 0 _ ≫ L = pushTarget d homotopy (SSet.const i : Δ[0] ⟶ _))
    (hL₁ : endIncl 1 _ ≫ L = pushSource (augmentedEval p) homotopy (w ≫ vertArrows.π₁ _ _ _)
      (SSet.const i))
    (hLw : (Δ[1] : SSet.{u}) ◁ endIncl 0 _ ≫ L = vertArrows.arrow w)
    (w' : (Δ[0] : SSet.{u}) ⟶ vertArrows p
      (SSet.const ((forget ≫ d).app _ (add.app _ i)) : Δ[0] ⟶ X)
      (lift (𝟙 _) (SSet.const (add.app _ i)) ≫ lastShiftEval p))
    (hw'₁ : w' ≫ vertArrows.π₁ _ _ _ = (w ≫ vertArrows.π₁ _ _ _) ≫ toLastShiftSections p)
    (hw'a : vertArrows.arrow w' = (Δ[1] : SSet.{u}) ◁ endIncl 1 _ ≫ L) :
    IsStronglyInitial (w'.app _ (stdSimplex.obj₀Equiv.symm 0)) := by
  obtain ⟨⟨n⟩, rfl⟩ := nerveEquiv.symm.surjective i
  induction n with | _ n
  have : Quasicategory X := quasicategory_of_innerFibration p
  let A : SSet.{u} := coCartesianSections p (fst (nerve AugDelta.{u}) Δ[0])
  have : Quasicategory A := quasicategory_coCartesianSections_point p _
  let A' : SSet.{u} := lastShiftSections p
  have : Quasicategory A' := quasicategory_coCartesianSections_point p _
  let vn : (nerve (AsSmall.{u} SimplexCategory)) _⦋0⦌ := nerveEquiv.symm (AsSmall.up.obj ⦋n⦌)
  let yn : (nerve AugDelta.{u}) _⦋0⦌ := nerveEquiv.symm (ofLen.{u} n)
  let yn' : (nerve AugDelta.{u}) _⦋0⦌ := nerveEquiv.symm (ofLen.{u} (n + 1))
  let kn : (nerve (AsSmall.{u} TopDelta.{u})) _⦋0⦌ := nerveEquiv.symm (addObj.{u} n)
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let η := w.app _ pt
  let η' := w'.app _ pt
  let b : A _⦋0⦌ := (w ≫ vertArrows.π₁ _ _ _).app _ pt
  have hyn : AugDelta.inclusion.app _ vn = yn := inclusion_app_mk n
  have hkn : add.app _ vn = kn := LastCoface.add_app_mk n
  have hyn' : (forget ≫ AugDelta.inclusion).app _ kn = yn' := inclusion_app_addObj n
  have hsym : ∀ {V : SSet.{u}} (f : (Δ[0] : SSet.{u}) ⟶ V),
      SSet.yonedaEquiv.symm (f.app _ pt) = f := fun f => by
    refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
    exact congrArg (f.app _) (stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))
  -- the value family at `b`
  let ψ : nerve AugDelta.{u} ⟶ X := lift (SSet.const b) (𝟙 _) ≫ sectionsEval p (fst _ _)
  have hψp : ψ ≫ p = 𝟙 _ := by
    rw [Category.assoc, sectionsEval_fst_comp, lift_snd_assoc, Category.id_comp]
  have hψ₁ : ∀ g, ψ.app (op ⦋1⦌) g = (sectionsEval p (fst _ _)).app _ (A.σ 0 b, g) := fun g =>
    congrArg (fun z => (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0])).app _ (z, g))
      (const_app_one b g)
  have hψ₀ : ∀ x : (nerve AugDelta.{u}) _⦋0⦌,
      (lift (𝟙 A) (SSet.const x) ≫ sectionsEval p (fst _ _)).app _ b = ψ.app _ x := fun x =>
    lift_const_family_app_vertex (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0])) b x
  have hψc : ∀ g, IsCoCartesianEdge p (ψ.app (op ⦋1⦌) g) := fun g =>
    hψ₁ g ▸ isCoCartesianEdge_sectionsEval b g
  have hψp₁ : ∀ g, p.app _ (ψ.app (op ⦋1⦌) g) = g := fun g => by
    rw [← NatTrans.comp_app_apply, hψp]
    rfl
  -- the models
  obtain ⟨M, hMp, hMc, hM₀, hM₁, hMv⟩ := exists_edgeModel (p := p) sectionsEval_fst_comp
    isCoCartesianEdge_sectionsEval (nerve.edgeMk (fromPoint.{u} n))
  obtain ⟨M', hM'p, hM'c, hM'₀, hM'₁, hM'v⟩ := exists_edgeModel (p := p) (ev := lastShiftEval p)
    lastShiftEval_comp isCoCartesianEdge_sectionsEval (nerve.edgeMk (toAdd.{u} n))
  rw [LastCoface.inclusion_toAdd] at hM'p
  obtain ⟨t', L', ⟨adj'⟩⟩ := AugDelta.exists_leftAdjoint_const_last hp h (n + 1)
  have hP := AugDelta.preservesUniversalAlong_fromPoint hp h n
  have hc : p.app _ (d.app _ vn) = yn := by
    rw [← NatTrans.comp_app_apply, hd, hyn]
  have hend : endIncl 1 _ ≫ M = lift (𝟙 A) (SSet.const vn) ≫ augmentedEval p := by
    rw [lift_const_augmentedEval, hyn]
    exact hM₁
  have hend' : endIncl 1 _ ≫ M' = lift (𝟙 A') (SSet.const (add.app _ vn)) ≫ lastShiftEval p := by
    rw [hkn]
    exact hM'₁
  have hvδ : AugDelta.inclusion.app _ (cylinderEdge homotopy vn) =
      (nerve.edgeMk (ofHom.{u} (SimplexCategory.δ (Fin.last (n + 1))))).edge :=
    inclusion_cylinderEdge_homotopy n
  -- the edges of the sections
  let χc : Edge (d.app _ vn) ((forget ≫ d).app _ (add.app _ vn)) :=
    Edge.mk (d.app _ (cylinderEdge homotopy vn))
      (by
        rw [← δ_naturality_apply, δ_one_cylinderEdge, LastCoface.endIncl_zero_homotopy]
        rfl)
      (by
        rw [← δ_naturality_apply, δ_zero_cylinderEdge, LastCoface.endIncl_one_homotopy]
        rfl)
  have hη'b : (vertArrows.π₁ p (SSet.const ((forget ≫ d).app _ (add.app _ vn)) : Δ[0] ⟶ X)
      (lift (𝟙 A') (SSet.const (add.app _ vn)) ≫ lastShiftEval p)).app _ η' =
        (toLastShiftSections p).app _ b :=
    congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ A' => f.app _ pt) hw'₁
  have hres : ∀ {m} (z : A.obj m) (x : (nerve (AsSmall.{u} TopDelta.{u})).obj m),
      (lastShiftEval p).app m ((toLastShiftSections p).app m z, x) =
        (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0])).app m
          (z, (forget ≫ AugDelta.inclusion).app m x) := fun z x =>
    congrArg (fun f : A ⊗ nerve (AsSmall.{u} TopDelta.{u}) ⟶ X => f.app _ (z, x))
      toLastShiftSections_eval
  let χa := (nerve.edgeMk (fromPoint.{u} 0)).map ψ
  let χb := (nerve.edgeMk (ofHom.{u} (SimplexCategory.δ (Fin.last (n + 1))))).map ψ
  let φ := (nerve.edgeMk (fromPoint.{u} n)).map ψ
  let φ' := (nerve.edgeMk (AugDelta.toLast.{u} n)).map ψ
  have hkt : (lift (𝟙 A) (SSet.const vn) ≫ augmentedEval p).app _ b = ψ.app _ yn := by
    rw [lift_const_augmentedEval, hyn]
    exact hψ₀ yn
  let k : Edge (d.app _ vn) (ψ.app _ yn) := (vertArrows.arrowEdgeAt η).ofEq rfl hkt
  have hk't : (lift (𝟙 A') (SSet.const (add.app _ vn)) ≫ lastShiftEval p).app _
      ((toLastShiftSections p).app _ b) = ψ.app _ yn' := by
    rw [hkn, ← hψ₀ yn', ← hyn']
    exact (lift_const_family_app (lastShiftEval p) _ kn).trans ((hres b kn).trans
      (lift_const_family_app (sectionsEval p (fst (nerve AugDelta.{u}) Δ[0])) b _).symm)
  let k' : Edge ((forget ≫ d).app _ (add.app _ vn)) (ψ.app _ yn') :=
    (vertArrows.arrowEdgeAt η').ofEq rfl
      ((congrArg ((lift (𝟙 A') (SSet.const (add.app _ vn)) ≫ lastShiftEval p).app _) hη'b).trans
        hk't)
  have hkL : k.edge = cylinderEdge ((Δ[1] : SSet.{u}) ◁ endIncl 0 Δ[0] ≫ L) pt := by
    rw [hLw]
    exact congrArg (fun f => cylinderEdge (vertArrows.arrow f) pt) (hsym w)
  have hk'L : k'.edge = cylinderEdge ((Δ[1] : SSet.{u}) ◁ endIncl 1 Δ[0] ≫ L) pt := by
    rw [← hw'a]
    exact congrArg (fun f => cylinderEdge (vertArrows.arrow f) pt) (hsym w')
  have hχcL : χc.edge = cylinderEdge (endIncl 0 _ ≫ L) pt := by
    rw [hL₀, pushTarget, cylinderEdge_whiskerLeft, cylinderEdge_comp]
    exact (congrArg (fun z => d.app (op ⦋1⦌) (cylinderEdge homotopy z))
      (const_app_vertex vn pt)).symm
  have hχbL : χb.edge = cylinderEdge (endIncl 1 _ ≫ L) pt := by
    rw [hL₁, pushSource, cylinderEdge_comp]
    refine (hψ₁ _).trans (congrArg (fun z => (sectionsEval p (fst _ _)).app _ z) (Prod.ext ?_ ?_))
    · exact (cylinderEdge_snd (w ≫ vertArrows.π₁ _ _ _) pt).symm
    · exact hvδ.symm.trans (congrArg (AugDelta.inclusion.app (op ⦋1⦌))
        ((cylinderEdge_whiskerLeft (SSet.const vn) homotopy pt).trans
          (congrArg (cylinderEdge homotopy) (const_app_vertex vn pt))).symm)
  have hφe : φ.edge = cylinderEdge M b := (hψ₁ _).trans (hMv b).symm
  have hφ'e : φ'.edge = cylinderEdge M' ((toLastShiftSections p).app _ b) := by
    rw [hM'v, ← σ_naturality_apply, hres]
    refine (hψ₁ _).trans (congrArg (fun z => (sectionsEval p (fst _ _)).app _ (A.σ 0 b, z)) ?_)
    exact (LastCoface.inclusion_toAdd n).symm
  have hsq : HomotopyCategory.homMk φ.toTruncated ≫ HomotopyCategory.homMk χb.toTruncated =
      HomotopyCategory.homMk χa.toTruncated ≫ HomotopyCategory.homMk φ'.toTruncated :=
    (HomotopyCategory.homMk_comp_homMk (((nerve.nonempty_compStruct_iff _ _ _).2
      rfl).some.map ψ).toTruncated).trans
      (HomotopyCategory.homMk_comp_homMk (((nerve.nonempty_compStruct_iff _ _
        (fromPoint.{u} n ≫ ofHom (SimplexCategory.δ (Fin.last (n + 1))))).2
        (AugDelta.point_hom_ext _ _)).some.map ψ).toTruncated).symm
  have hpc : p.app _ χc.edge =
      (nerve.edgeMk (ofHom.{u} (SimplexCategory.δ (Fin.last (n + 1))))).edge := by
    change p.app _ (d.app _ _) = _
    rw [← NatTrans.comp_app_apply, hd]
    exact hvδ
  exact isStronglyInitial_of_square hp hP t' adj' hMp hMc (evalPoint_ι.trans hM₀.symm)
    (isEquivalence_evalPoint p hp) hM'p hM'c (evalBase_ι.trans hM'₀.symm)
    (isEquivalence_evalBase hp) hend hend' hc hw η' φ k φ' k' hφe rfl
    (hφ'e.trans (congrArg (cylinderEdge M') hη'b).symm) rfl χa χb χc (hψc _) (hψp₁ _) (hψc _)
    (hψp₁ _) (hdc _) hpc hsq (homMk_square_of_cylinder L k χb χc k' hkL hk'L hχcL hχbL)

end InfinityCat
