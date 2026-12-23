import Canon.InfinityCat.MarkedFinSet
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.CoCartesianSectionsEquivalentFamilies
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.PresentableFibrationCriterion
import Canon.Lemmas.InfinityCat.Proofs.CutsCriterion
import Canon.Lemmas.InfinityCat.Proofs.RightCofinalSections
import Canon.Lemmas.InfinityCat.Stable.IndOfRightExact
import Canon.Lemmas.FurtherNotions.ModuleTensor.InvertingSections

/-!
# Inverting coCartesian edges over a cofinal map

For a coCartesian fibration `p : X ⟶ S` and a cofinal map `j : K ⟶ S` restriction to the pullback of
`p` is an equivalence between the functors that invert coCartesian edges: both are the colimit of
the fibres.  The cuts of intervals with one marked point are such a map, so values of modules over
finite sets are computed by bar constructions.

See more: Lurie, *Higher topos theory*, Corollary 3.3.4.3; *Higher algebra*, Section 4.5.2.

## Main results

* `FurtherNotions.CofinalInverting.isEquivalence_of_isRightCofinal`: Cartesian fibrations.
* `FurtherNotions.CofinalInverting.isEquivalence_of_isLeftCofinal`: coCartesian fibrations.
* `FurtherNotions.CofinalInverting.isLeftCofinal_cut`: cuts of intervals.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherNotions.CofinalInverting

open SatakeTheory SatakeTheory.SectionFamily SectionsAlong InvertingSections

variable {S T T' K E : SSet.{u}} {t : T ⟶ S} {j : K ⟶ S} {u : T' ⟶ T} {v : T' ⟶ K}

/-- **Inverting Cartesian edges over a right cofinal map.** -/
theorem isEquivalence_of_isRightCofinal [Quasicategory S] [Quasicategory T] [Quasicategory E]
    (ht : InfinityCat.IsCartesianFibration t) (hj : IsRightCofinal j) (sq : IsPullback u v t j)
    {W : Set (T _⦋1⦌)} (hW : ∀ x, x ∈ W ↔ IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm x))
    {W' : Set (T' _⦋1⦌)} (hW' : ∀ x, x ∈ W' ↔ u.app _ x ∈ W)
    {R : (InfinityCat.fullSubcomplex ((ihom T).obj E) (invertingFunctors W E) : SSet.{u}) ⟶
      InfinityCat.fullSubcomplex ((ihom T').obj E) (invertingFunctors W' E)}
    (hR : R ≫ (InfinityCat.fullSubcomplex _ _).ι =
      (InfinityCat.fullSubcomplex _ _).ι ≫ (pre u).app E) : IsEquivalence R := by
  obtain rfl : W = {x | IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm x)} := Set.ext hW
  obtain rfl : W' = {x | IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm (u.app _ x))} :=
    Set.ext hW'
  have := HomInitial.quasicategory_point.{u}
  have sq₀ : IsPullback (𝟙 T) t t (𝟙 S) := .of_horiz_isIso ⟨by simp⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) : SSet.{u}) ≅
      InfinityCat.fullSubcomplex ((ihom T).obj E) (invertingFunctors
        {x | IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm x)} E),
      Θ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι = curry (functorOf sq₀.w (𝟙 _)) :=
    exists_iso ht sq₀
  obtain ⟨Θ', hΘ'⟩ := exists_iso (E := E) ht sq
  have hg : j ▷ Δ[0] ≫ fst S Δ[0] ≫ 𝟙 S = fst K Δ[0] ≫ j := by simp
  let r := coCartesianSectionsRestrictTo (proj t (snd E T)) j hg
  have hr : IsEquivalence r := (isEquivalence_coCartesianSectionsRestrictTo_iff _ hg).2
    (hj.isEquivalence_coCartesianSectionsRestrict
      (isCoCartesianFibration_proj ht (isCoCartesianFibration_snd E T)) _)
  have key : Θ.hom ≫ R = r ≫ Θ'.hom := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ _).ι, Category.assoc, hR, reassoc_of% hΘ,
      Category.assoc, hΘ', MonoidalClosed.curry_pre_app, ← MonoidalClosed.curry_natural_left,
      ← functorOf_comp, Category.comp_id r]
    refine congrArg curry (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z =>
      congrArg Prod.fst ?_)
    have e : u ▷ _ ≫ t ▷ _ ≫ uncurry (𝟙 _ ≫ (coCartesianSections (proj t (snd E T))
        (fst S Δ[0] ≫ 𝟙 S)).ι ≫ fst _ _) = v ▷ _ ≫ uncurry (r ≫ (coCartesianSections _ _).ι ≫
          fst _ _) := by
      rw [reassoc_of% (coCartesianSectionsRestrictTo_ι j hg), whiskerRight_fst,
        ← Category.assoc (coCartesianSections _ _).ι, MonoidalClosed.uncurry_pre_app,
        Category.id_comp, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, sq.w]
    exact eval_congr (congrArg (fun f => f.app n z) e) rfl
      (app_eq_of_comp_eq (family_comp sq₀.w _) ((u ▷ _).app n z))
      (app_eq_of_comp_eq (family_comp sq.w r) z)
  have := hr.1
  have := hr.2.1
  exact (isEquivalence_of_isIso Θ.hom).of_comp_left (key ▸ hr.comp (isEquivalence_of_isIso Θ'.hom))

section Opposite

variable {X X' : SSet.{u}}

/-- The opposite of the functors that invert a class of edges. -/
theorem exists_op_inverting_iso [Quasicategory E] (W : Set (X _⦋1⦌)) :
    ∃ e : (InfinityCat.fullSubcomplex ((ihom X).obj E) (invertingFunctors W E) : SSet.{u}).op ≅
        InfinityCat.fullSubcomplex ((ihom X.op).obj E.op)
          (invertingFunctors {x | opObjEquiv x ∈ W} E.op),
      e.hom ≫ (InfinityCat.fullSubcomplex _ _).ι =
        opFunctor.map (InfinityCat.fullSubcomplex _ _).ι ≫ (ihomOpIso X E).hom := by
  refine exists_op_fullSubcomplex_iso (ihomOpIso X E) fun a => ?_
  have h := homOfVertex_ihomOpIso X E a
  change (∀ e ∈ W, InvertsEdge (homOfVertex a) e) ↔
    ∀ e ∈ {x | opObjEquiv x ∈ W}, InvertsEdge (homOfVertex _) e
  rw [h]
  have key : ∀ e : X _⦋1⦌, InvertsEdge (homOfVertex a) e ↔
      InvertsEdge (opFunctor.map (homOfVertex a)) (opObjEquiv.symm e) := fun e => by
    have := SSet.JoyalHorn.quasicategory_op (S := E)
    rw [InvertsEdge, InvertsEdge, ← isInvertibleEdge_opEdge_iff, isInvertibleEdge_iff_edge,
      isInvertibleEdge_iff_edge]
    rfl
  exact ⟨fun h e he => (key _).1 (h _ he), fun h e he => (key e).2 (h _ he)⟩

/-- Restriction of functors commutes with opposites. -/
theorem opFunctor_map_pre (i : X' ⟶ X) :
    opFunctor.map ((pre i).app E) ≫ (ihomOpIso X' E).hom =
      (ihomOpIso X E).hom ≫ (pre (opFunctor.map i)).app E.op := by
  have h := congrArg (fun w => w.natTrans.app E) (expComparison_whiskerLeft opFunctor.{u} i)
  simpa [ihomOpIso] using h.symm

/-- The opposite of a left cofinal map is right cofinal. -/
theorem isRightCofinal_op (hj : IsLeftCofinal j) : IsRightCofinal (opFunctor.map j) := by
  have e : opFunctor.map (opFunctor.map j) ≫ (opFunctorCompOpFunctorIso.app S).hom =
      (opFunctorCompOpFunctorIso.app K).hom ≫ j :=
    opFunctorCompOpFunctorIso.hom.naturality j
  change InfinityCat.IsCofinal (opFunctor.map (opFunctor.map j))
  rw [← isCofinal_comp_iso_iff _ (opFunctorCompOpFunctorIso.{u}.app S), e, isCofinal_iso_comp_iff]
  exact hj

/-- A map of quasicategories is an equivalence if its opposite is. -/
theorem isEquivalence_of_op [Quasicategory X] [Quasicategory X'] {f : X ⟶ X'}
    (hf : IsEquivalence (opFunctor.map f)) : IsEquivalence f := by
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj X') := hf.op.2.1
  have h := hf.op.comp (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.hom.app X'))
  have e : (opFunctor ⋙ opFunctor).map f ≫ _ = _ := opFunctorCompOpFunctorIso.hom.naturality f
  have : Quasicategory ((opFunctor ⋙ opFunctor).obj X) := hf.op.1
  exact (isEquivalence_of_isIso (opFunctorCompOpFunctorIso.hom.app X)).of_comp_left (e ▸ h)

/-- **Inverting coCartesian edges over a cofinal map.** -/
theorem isEquivalence_of_isLeftCofinal [Quasicategory S] [Quasicategory X] [Quasicategory E]
    {p : X ⟶ S} (hp : IsCoCartesianFibration p) (hj : IsLeftCofinal j) {u : X' ⟶ X} {v : X' ⟶ K}
    (sq : IsPullback u v p j)
    {R : (InfinityCat.fullSubcomplex ((ihom X).obj E) (invertingFunctors
        {x | IsCoCartesianEdge p x} E) : SSet.{u}) ⟶
      InfinityCat.fullSubcomplex ((ihom X').obj E) (invertingFunctors
        {x | IsCoCartesianEdge v x} E)}
    (hR : R ≫ (InfinityCat.fullSubcomplex _ _).ι =
      (InfinityCat.fullSubcomplex _ _).ι ≫ (pre u).app E) : IsEquivalence R := by
  have := SSet.JoyalHorn.quasicategory_op (S := S)
  have := SSet.JoyalHorn.quasicategory_op (S := X)
  have := SSet.JoyalHorn.quasicategory_op (S := E)
  have hpo : InfinityCat.IsCartesianFibration (opFunctor.map p) := by
    have := hp.1
    have := SSet.JoyalHorn.innerFibration_op (F := p)
    exact isCartesianFibration_of_isCoCartesianFibration_op (hp.of_isPullback
      (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩))
  have := SSet.opFunctor_isEquivalence.{u}
  obtain ⟨e, he⟩ := exists_op_inverting_iso (E := E) {x | IsCoCartesianEdge p x}
  obtain ⟨e', he'⟩ := exists_op_inverting_iso (E := E) {x | IsCoCartesianEdge v x}
  have h : IsEquivalence (e.inv ≫ opFunctor.map R ≫ e'.hom) := by
    refine isEquivalence_of_isRightCofinal hpo (isRightCofinal_op hj) (sq.map opFunctor)
      (fun x => ?_) (fun x => ?_) ?_
    · exact Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
        (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality p).symm⟩) (opObjEquiv.symm x)
    · exact (Straightening.isCoCartesianEdge_app_iff_of_isPullback hp sq _).symm
    · rw [Category.assoc, Category.assoc, he', ← Functor.map_comp_assoc, hR,
        Functor.map_comp_assoc, opFunctor_map_pre, ← reassoc_of% he, e.inv_hom_id_assoc]
  have := SSet.JoyalHorn.quasicategory_op (S := InfinityCat.fullSubcomplex ((ihom X).obj E)
    (invertingFunctors {x | IsCoCartesianEdge p x} E))
  have := SSet.JoyalHorn.quasicategory_op (S := InfinityCat.fullSubcomplex ((ihom X').obj E)
    (invertingFunctors {x | IsCoCartesianEdge v x} E))
  have h' : IsEquivalence (opFunctor.map R) :=
    (isEquivalence_of_isIso e'.hom).of_comp_right
      ((isEquivalence_of_isIso e.inv).of_comp_left h)
  exact isEquivalence_of_op h'

end Opposite

section Cuts

/-- The place of a point of a set of steps in the interval: the base point comes first, the marked
point last. -/
def placeOf {m n : ℕ} (e : Fin m ≃ Fin n) (x : MarkedPos Unit m) : Fin (n + 2) :=
  Option.elim x 0 (Sum.elim (fun _ => Fin.last _) fun i => (e i).succ.castSucc)

/-- Places are in bijection with the points. -/
theorem placeOf_bijective {m n : ℕ} (e : Fin m ≃ Fin n) : Function.Bijective (placeOf e) := by
  constructor
  · rintro (_ | _ | i) (_ | _ | k) h
    · rfl
    · exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _).symm
    · exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _).symm
    · exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _)
    · rfl
    · exact absurd h (Fin.castSucc_lt_last _).ne'
    · exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero _)
    · exact absurd h (Fin.castSucc_lt_last _).ne
    · rw [e.injective (Fin.succ_injective _ (Fin.castSucc_injective _ h))]
  · intro x
    induction x using Fin.lastCases with
    | last => exact ⟨.marked (), rfl⟩
    | cast x =>
      induction x using Fin.cases with
      | zero => exact ⟨.base, rfl⟩
      | succ x => exact ⟨.elem (e.symm x), by simp [placeOf]⟩

/-- The steps of an interval. -/
def stepEquiv (X : DeltaN.{u} 1) : Fin (DeltaN.numCells X.shape) ≃ Fin (X.shape 0).len :=
  (DeltaN.cellEquiv X.shape).symm.trans (Equiv.piUnique fun k => Fin (X.shape k).len)

/-- The place of a step follows the maps of intervals. -/
theorem placeOf_cutPos {X Y : DeltaN.{u} 1} (f : Y ⟶ X)
    (x : MarkedPos Unit (DeltaN.numCells X.shape)) :
    placeOf (stepEquiv Y)
        (x.bind fun i => MarkedFin.cutPos f ((DeltaN.cellEquiv X.shape).symm i)) =
      SimplexCategory.II.map' (f 0).toOrderHom (placeOf (stepEquiv X) x) := by
  rcases x with _ | _ | i
  · exact (SimplexCategory.II.map'_zero _).symm
  · exact (SimplexCategory.II.map'_last _).symm
  let c := (DeltaN.cellEquiv X.shape).symm i
  change placeOf (stepEquiv Y) (MarkedFin.cutPos f c) =
    SimplexCategory.II.map' (f 0).toOrderHom (c 0).succ.castSucc
  rw [MarkedFin.cutPos]
  cases h : DeltaN.cutCell f c with
  | some d =>
    obtain ⟨h₁, h₂⟩ := MarkedFin.lt_of_cutCell_eq_some f h
    have e : stepEquiv Y (DeltaN.cellEquiv Y.shape d) = d 0 :=
      congrFun ((DeltaN.cellEquiv Y.shape).symm_apply_apply d) 0
    refine (congrArg (fun a => a.succ.castSucc) e).trans
      ((SimplexCategory.II.map'_eq_castSucc_iff _ _ _).2
        ⟨Fin.castSucc_le_castSucc_iff.2 h₂, fun k hk => ?_⟩).symm
    exact Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_lt ((f 0).toOrderHom.monotone
      (Fin.le_castSucc_iff.2 hk)) (lt_of_le_of_lt h₁ Fin.castSucc_lt_succ))
  | none =>
    dsimp only
    split_ifs with hc
    · refine ((SimplexCategory.II.map'_eq_last_iff _ _).2 fun k => ?_).symm
      exact Fin.castSucc_lt_castSucc_iff.2 (lt_of_le_of_lt (((f 0).toOrderHom.monotone
        (Fin.le_last k)).trans hc) Fin.castSucc_lt_succ)
    · exact ((SimplexCategory.II.map'_eq_castSucc_iff _ _ 0).2
        ⟨Fin.castSucc_le_castSucc_iff.2 ((MarkedFin.le_of_cutCell_eq_none f h).resolve_right hc),
          fun k hk => absurd hk (Fin.not_lt_zero k)⟩).symm

/-- **Cuts of intervals are cofinal** among finite sets with one marked point. -/
theorem isLeftCofinal_cut : IsLeftCofinal NMarked.cut.{u} := by
  have : Small.{0} (MarkedFin.{u} Unit) := inferInstanceAs (Small.{0} (ULift.{u} ℕ))
  refine isCofinal_nerveMap_of_cutPoints MarkedFin.cut fun a => ⟨Fin a.card, inferInstance,
    fun X => Equiv.arrowCongr (Equiv.refl _)
      (Equiv.ofBijective _ (placeOf_bijective (stepEquiv X.unop))), fun f g p => ?_⟩
  exact placeOf_cutPos f.unop (g p)

end Cuts

end FurtherNotions.CofinalInverting
