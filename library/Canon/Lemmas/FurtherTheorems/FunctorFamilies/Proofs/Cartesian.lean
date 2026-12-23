import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Fibres
import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.Parts
import Canon.Lemmas.SatakeTheory.Existence.Proofs.PresentedSections

/-!
# Functors that invert Cartesian edges, fibre by fibre

Let `u` be a map of Cartesian fibrations over `S` that keeps Cartesian edges.  Functors that invert
the Cartesian edges are coCartesian sections of the family of functors from the fibres.  So
restriction along `u` is an equivalence between those that lie on the fibres in given classes, as
soon as it is one on every fibre.

See more: Lurie, *Higher topos theory*, Corollaries 3.2.2.13 and 3.3.4.3.

## Main results

* `FurtherTheorems.FunctorFamilies.exists_sections_isEquivalenceBetween`: functors as sections.
* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_pre_of_cartesian`: restriction, fibre by fibre.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.FunctorFamilies

open SatakeTheory SatakeTheory.SectionFamily FurtherNotions.SectionsAlong FurtherNotions.InvertingSections

variable {S T T' E K : SSet.{u}} {t : T ⟶ S} {t' : T' ⟶ S} {u : T' ⟶ T}
  {P : ∀ s : S _⦋0⦌, Set (((ihom (fibre t s : SSet.{u})).obj E) _⦋0⦌)}
  {Q : ∀ s : S _⦋0⦌, Set (((ihom (fibre t' s : SSet.{u})).obj E) _⦋0⦌)}

/-- The value of the coCartesian sections at a vertex, in the fibre. -/
def evalFibre (t : T ⟶ S) (E : SSet.{u}) (k : S _⦋0⦌) :
    (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) : SSet.{u}) ⟶
      (fibre (proj t (snd E T)) k : SSet.{u}) :=
  Subcomplex.lift (coCartesianSectionsEval (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) k)
    (range_le_fibre _ _ _ (by
      rw [coCartesianSectionsEval_comp, lift_fst_assoc]
      exact Category.comp_id _))

/-- The functor on a fibre of a coCartesian section is the restriction of its functor. -/
theorem evalFibre_toFunctors (k : S _⦋0⦌) :
    evalFibre t E k ≫ toFunctors t E k =
      curry (functorOf (u := 𝟙 T) (v := t) (j := 𝟙 S) (by simp) (𝟙 _)) ≫
        (pre (fibre t k).ι).app E := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre_app, toFunctors,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_curry]
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨y, x⟩ => ?_
  let f := (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S)).ι ≫ fst _ _
  have hk : t.app n y.1 = (SSet.const k :
      (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) : SSet.{u}) ⟶ S).app n x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (fibre_ι_comp t k) n) y
  have hx := ConcreteCategory.congr_hom
    (NatTrans.congr_app (fibre_ι_comp (proj t (snd E T)) k) n) ((evalFibre t E k).app n x)
  have e : ((evalFibre t E k).app n x).1 = (uncurry f).app n (t.app n y.1, x) :=
    congrArg (fun z => (uncurry f).app n (z, x)) hk.symm
  exact congrArg Prod.fst (eval_congr e rfl (hk.trans hx.symm)
    ((hk.trans hx.symm).trans (congrArg ((proj t (snd E T)).app n) e)))

/-- The Cartesian edges, in the form of coCartesian edges of the opposite. -/
def cartesianEdges (t : T ⟶ S) : Set (T _⦋1⦌) :=
  {x | IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm x)}

/-- The functors that invert given edges and lie on the fibres in given classes. -/
def functorsWithin (t : T ⟶ S) (W : Set (T _⦋1⦌))
    (P : ∀ s : S _⦋0⦌, Set (((ihom (fibre t s : SSet.{u})).obj E) _⦋0⦌)) :
    Set (((ihom T).obj E) _⦋0⦌) :=
  {G | G ∈ invertingFunctors W E ∧ ∀ s, ((pre (fibre t s).ι).app E).app _ G ∈ P s}

/-- The coCartesian sections with values in a class are the functors that invert the Cartesian
edges and lie in the class. -/
theorem exists_sections_isEquivalenceBetween [Quasicategory S] [Quasicategory T] [Quasicategory E]
    (ht : InfinityCat.IsCartesianFibration t) :
    IsEquivalenceBetween (curry (functorOf (u := 𝟙 T) (v := t) (j := 𝟙 S) (by simp)
        (𝟙 (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) : SSet.{u}))))
      (sectionsWithValues (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) (members t E P))
      (functorsWithin t (cartesianEdges t) P) := by
  have := HomInitial.quasicategory_point.{u}
  have sq₀ : IsPullback (𝟙 T) t t (𝟙 S) := .of_horiz_isIso ⟨by simp⟩
  obtain ⟨Θ, hΘ⟩ := exists_iso (E := E) ht sq₀
  have hq := (isCoCartesianFibration_proj ht (isCoCartesianFibration_snd E T)).1
  have : Quasicategory (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) : SSet.{u}) :=
    quasicategory_coCartesianSections_of_innerFibration _ _
  rw [← hΘ]
  refine isEquivalenceBetween_comp_ι Θ (fun y hy => hy.1) fun x => ?_
  have hx : (Θ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι).app _ x ∈ invertingFunctors
      {x | IsCoCartesianEdge (opFunctor.map t) (opObjEquiv.symm ((𝟙 T : T ⟶ T).app _ x))} E :=
    (vertex_mem_fullSubcomplex_iff _).1 (Θ.hom.app _ x).2
  refine (forall_congr' fun k => ?_).trans (and_iff_right hx).symm
  rw [hΘ]
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (evalFibre_toFunctors (E := E) (t := t) k) _) x
  refine (mem_members_iff ((evalFibre t E k).app _ x)).trans (iff_of_eq (congrArg (· ∈ P k) h))

/-- The functor of a restricted coCartesian section is the restricted functor. -/
theorem functorOf_restrict (hu : u ≫ t = t')
    {U : (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S) : SSet.{u}) ⟶
      coCartesianSections (proj t' (snd E T')) (fst S Δ[0] ≫ 𝟙 S)}
    (hU : U ≫ (coCartesianSections (proj t' (snd E T')) (fst S Δ[0] ≫ 𝟙 S)).ι =
      (coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S)).ι ≫
        (ihom S).map (restrict hu E) ▷ Δ[0]) :
    curry (functorOf (u := 𝟙 T) (v := t) (j := 𝟙 S) (by simp) (𝟙 _)) ≫ (pre u).app E =
      U ≫ curry (functorOf (u := 𝟙 T') (v := t') (j := 𝟙 S) (by simp) (𝟙 _)) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  let Z := coCartesianSections (proj t (snd E T)) (fst S Δ[0] ≫ 𝟙 S)
  let f := Z.ι ≫ fst _ _
  let f' := (coCartesianSections (proj t' (snd E T')) (fst S Δ[0] ≫ 𝟙 S)).ι ≫ fst _ _
  have hUf : S ◁ U ≫ uncurry f' = uncurry f ≫ restrict hu E := by
    rw [← MonoidalClosed.uncurry_natural_left, ← MonoidalClosed.uncurry_natural_right]
    refine congrArg uncurry ?_
    have h := congrArg (· ≫ fst _ _) hU
    simp only [Category.assoc, whiskerRight_fst] at h
    rw [Category.assoc]
    exact h
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun ⟨y, x⟩ => ?_
  have hy : t'.app n y = t.app n (u.app n y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hu n) y).symm
  let a := (uncurry f).app n (t.app n (u.app n y), x)
  have e : (uncurry f').app n (t'.app n y, U.app n x) = (restrict hu E).app n a :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hUf n)
      ((t'.app n y, x) : (S ⊗ (Z : SSet.{u}) : SSet.{u}).obj n)).trans
      (congrArg (fun s => (restrict hu E).app n ((uncurry f).app n (s, x))) hy)
  have h₁ : t.app n (u.app n y) = (proj t (snd E T)).app n a :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (uncurry_coCartesianSections_comp (q := proj t (snd E T)) (g := fst S Δ[0] ≫ 𝟙 S) (𝟙 _)) n)
      ((t.app n (u.app n y), x) : (S ⊗ (Z : SSet.{u}) : SSet.{u}).obj n)).symm
  have h₂ : t'.app n y = (proj t' (snd E T')).app n ((restrict hu E).app n a) := hy.trans h₁
  exact congrArg Prod.fst ((eval_restrict hu a y h₂ h₁).symm.trans
    (eval_congr e.symm rfl h₂ (h₂.trans (congrArg _ e.symm))))

/-- **Restriction of functors that invert Cartesian edges, fibre by fibre.** -/
theorem isEquivalenceBetween_pre_of_cartesian [Quasicategory S] [Quasicategory T] [Quasicategory T']
    [Quasicategory E] (hu : u ≫ t = t') (ht : InfinityCat.IsCartesianFibration t)
    (ht' : InfinityCat.IsCartesianFibration t')
    (hc : ∀ y ∈ cartesianEdges t', u.app _ y ∈ cartesianEdges t)
    (hP : IsPushforwardClosed (proj t (snd E T)) (members t E P))
    (hQ : IsPushforwardClosed (proj t' (snd E T')) (members t' E Q))
    (hfib : ∀ s, IsEquivalenceBetween ((pre (fibreMap u hu s)).app E) (P s) (Q s)) :
    IsEquivalenceBetween ((pre u).app E) (functorsWithin t (cartesianEdges t) P)
      (functorsWithin t' (cartesianEdges t') Q) := by
  have := HomInitial.quasicategory_point.{u}
  have hq := isCoCartesianFibration_proj ht (isCoCartesianFibration_snd E T)
  have hq' := isCoCartesianFibration_proj ht' (isCoCartesianFibration_snd E T')
  have hF : ∀ e, IsCoCartesianEdge (restrict hu E ≫ proj t' (snd E T')) e →
      IsCoCartesianEdge (proj t' (snd E T')) ((restrict hu E).app _ e) := fun e he =>
    isCoCartesianEdge_restrict hu ht ht' hc he
  obtain ⟨U, hU⟩ := exists_coCartesianSections_map (g := fst S Δ[0] ≫ 𝟙 S) hF
  refine isEquivalenceBetween_of_square_left (functorOf_restrict hu hU)
    (exists_sections_isEquivalenceBetween ht) (exists_sections_isEquivalenceBetween ht')
    (isEquivalenceBetween_coCartesianSections_map (P := members t E P) (Q := members t' E Q)
      hq' hq (fun e he _ => hF e he) hP hQ (fun s => ?_) hU) fun G hG => ⟨?_, fun s => ?_⟩
  · have := hq.1
    have := hq'.1
    have := ht.1
    have := ht'.1
    have : Quasicategory (fibre (proj t (snd E T)) s : SSet.{u}) := quasicategory_fibre _ s
    have : Quasicategory (fibre (proj t' (snd E T')) s : SSet.{u}) := quasicategory_fibre _ s
    have : IsIso (toFunctors t E s) := (functorsIso t E s).isIso_hom
    have : IsIso (toFunctors t' E s) := (functorsIso t' E s).isIso_hom
    refine isEquivalenceBetween_of_square (fibreMap_restrict_toFunctors hu s).symm
      (isEquivalenceBetween_preimage_of_isIso (toFunctors t E s) mem_members_iff)
      (isEquivalenceBetween_preimage_of_isIso (toFunctors t' E s) mem_members_iff) (hfib s)
      fun x hx => (mem_members_iff _).2 ?_
    rw [app_app_eq (fibreMap_restrict_toFunctors hu s) x]
    exact app_mem_of_isEquivalenceBetween (hfib s) ((mem_members_iff x).1 hx)
  · rw [CatTransfer.mem_invertingFunctors_iff]
    exact fun y hy => (CatTransfer.mem_invertingFunctors_iff _ _).1 hG.1 _ (hc y hy)
  · have h : (pre u).app E ≫ (pre (fibre t' s).ι).app E =
        (pre (fibre t s).ι).app E ≫ (pre (fibreMap u hu s)).app E := by
      simp only [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
      rfl
    rw [app_app_eq h G]
    exact app_mem_of_isEquivalenceBetween (hfib s) (hG.2 s)

end FurtherTheorems.FunctorFamilies
