import Canon.Lemmas.Bordism.Higher.Looped.Functors
import Canon.Lemmas.Bordism.Higher.ShiftPath
import Canon.Lemmas.FurtherTheory.BordismLooping.CellLift
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Tuples of disjoint bordisms shifted along the line

The bordisms of a tuple lie in `ℝ^∞ × ℝ^d`. Shifting all of them by a number of coordinates `c` in
front of the sequence in `ℝ^∞` is homotopic to the identity.

## Main definitions

* `FurtherTheory.shiftPower c K j`: all tuples of a level shifted by `j` coordinates `c`.
* `FurtherTheory.shiftGamma c n d`: the map of `Γ`-objects that shifts tuples by a coordinate `c`.
* `FurtherTheory.shiftsGamma c n d j`: the map that shifts them by `j` coordinates `c`.
* `FurtherTheory.shiftPaths c n d`: the map of `Γ`-objects that moves tuples to their shifts.

## Main results

* `FurtherTheory.mk_shiftPower`
* `FurtherTheory.isWeakEquivalence_shiftGamma`
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord HigherBord.PBordGamma

noncomputable section

namespace FurtherTheory

variable {n d l m : ℕ} {k : Fin d → ℕ}

/-- Two disjoint families stay disjoint when both are moved towards their shifts by `c`. -/
theorem disjoint_shiftSet_self {r : ℕ} (w : Fin (l + 1) → ℝ) (c : ℝ) {M M' : Set (Total r d l)}
    (h : Disjoint M M') :
    Disjoint (shiftSet w c (Total.toInf '' M)) (shiftSet w c (Total.toInf '' M')) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩ ⟨_, ⟨y', hy', rfl⟩, heq⟩
  have h2 : y'.2 = y.2 := congrArg (fun z : TotalInf d l => z.2) heq
  have h1 : shiftPath (ExtSimplex.stepTime w y'.2.2) c (extendZero r y'.1) =
      shiftPath (ExtSimplex.stepTime w y.2.2) c (extendZero r y.1) :=
    congrArg (fun z : TotalInf d l => z.1) heq
  rw [h2] at h1
  have h3 : y'.1 = y.1 := by
    by_cases ht : ExtSimplex.stepTime w y.2.2 = 0
    · rw [ht, shiftPath_zero, shiftPath_zero] at h1
      exact extendZero_injective r h1
    · exact (shiftPath_injective ht h1).2
  exact Set.disjoint_left.1 h hy ((Prod.ext h3 h2 : y' = y) ▸ hy')

/-- A tuple of disjoint bordisms, all moved towards their shifts by `c`. -/
theorem isPBordTuple_shiftSet {I : ∀ i : Fin d, IntSimplex (k i) l}
    {M : Fin m → Set (TotalInf d l)} (h : IsPBordTuple n I M) (w : Fin (l + 1) → ℝ) (c : ℝ) :
    IsPBordTuple n I fun β => shiftSet w c (M β) := by
  obtain ⟨⟨r, hr⟩, hd⟩ := h
  refine ⟨⟨r + 1, fun β => ?_⟩, fun β β' hne => ?_⟩
  · obtain ⟨σ, hI, hM⟩ := hr β
    obtain ⟨ρ, hρI, hρM⟩ := σ.exists_shiftSet w c
    exact ⟨ρ, hρI.trans hI, by rw [hρM, hM]⟩
  · obtain ⟨σ, -, hM⟩ := hr β
    obtain ⟨σ', -, hM'⟩ := hr β'
    show Disjoint (shiftSet w c (M β)) (shiftSet w c (M β'))
    rw [← hM, ← hM']
    refine disjoint_shiftSet_self w c (Disjoint.of_image (f := Total.toInf) ?_)
    rw [hM, hM']
    exact hd hne

section Shift

variable (c : ℝ) (K : (Fin d → SimplexCategory)ᵒᵖ)

/-- Tuples of disjoint bordisms, moved towards their shifts by `c`. -/
def shiftMotion : Δ[1] ⊗ ((PBordGamma n d).obj m).obj K ⟶ ((PBordGamma n d).obj m).obj K where
  app L := TypeCat.ofHom fun q =>
    ⟨(q.2.1.1, fun β => shiftSet (edgeValues q.1) c (q.2.1.2 β)),
      isPBordTuple_shiftSet q.2.2 (edgeValues q.1) c⟩
  naturality L L' f := by
    ext q : 3
    exact Subtype.ext (Prod.ext rfl
      (funext fun β => (preimage_map_shiftSet f.unop.toOrderHom (edgeValues q.1) c _).symm))

/-- The motion starts at the identity. -/
theorem incl_zero_shiftMotion :
    pathSpace.incl _ 0 ≫ shiftMotion (n := n) (m := m) c K = 𝟙 _ := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  refine Subtype.ext (Prod.ext rfl (funext fun β => ?_))
  exact (congrArg (fun w => shiftSet w c (total p β)) (funext fun _ => Nat.cast_zero)).trans
    (shiftSet_zero c _)

/-- Tuples of disjoint bordisms, all shifted by `j` coordinates `c`. -/
def shiftPower : ℕ → (((PBordGamma n d).obj m).obj K ⟶ ((PBordGamma n d).obj m).obj K)
  | 0 => 𝟙 _
  | j + 1 => shiftPower j ≫ pathSpace.incl _ 1 ≫ shiftMotion c K

/-- Shifting by coordinates `c` is homotopic to the identity. -/
theorem mk_shiftPower : ∀ j : ℕ,
    HomotopyClass.mk (shiftPower (n := n) (m := m) c K j) = HomotopyClass.mk (𝟙 _)
  | 0 => rfl
  | j + 1 => by
    refine (HomotopyClass.mk_comp_congr_right _ ((mk_incl_comp_eq _).symm.trans
      (congrArg HomotopyClass.mk (incl_zero_shiftMotion c K)))).trans ?_
    rw [Category.comp_id, mk_shiftPower j]

/-- The intervals of a shifted tuple. -/
theorem intervals_shiftPower {L : SimplexCategoryᵒᵖ} (p : (((PBordGamma n d).obj m).obj K).obj L) :
    ∀ j : ℕ, intervals ((shiftPower c K j).app L p) = intervals p
  | 0 => rfl
  | j + 1 => intervals_shiftPower p j

/-- The manifolds of a shifted tuple. -/
theorem total_shiftPower {L : SimplexCategoryᵒᵖ} (p : (((PBordGamma n d).obj m).obj K).obj L)
    (β : Fin m) : ∀ j : ℕ, total ((shiftPower c K j).app L p) β =
      (fun x => ((shiftInf c)^[j] x.1, x.2)) '' total p β
  | 0 => (Set.image_id _).symm
  | j + 1 => by
    have h : total ((shiftPower c K (j + 1)).app L p) β =
        shiftSet (fun _ => 1) c (total ((shiftPower c K j).app L p) β) :=
      congrArg (fun w => shiftSet w c (total ((shiftPower c K j).app L p) β))
        (funext fun _ => Nat.cast_one)
    rw [h, shiftSet_one, total_shiftPower p β j, Set.image_image]
    simp only [Function.iterate_succ_apply']

end Shift

/-- Shifting all `n`-dimensional bordisms, cut along `d` directions, by a coordinate `c`. -/
def shiftGamma (c : ℝ) (n d : ℕ) : PBordGamma n d ⟶ PBordGamma n d where
  app m :=
    { app := fun K => shiftPower c K 1
      naturality := fun K K' g => by
        refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
        refine PBordGamma.ext rfl (funext fun β => (total_shiftPower c K' _ β 1).trans ?_)
        exact (Set.image_inter_preimage (fun x => ((shiftInf c)^[1] x.1, x.2)) (total p β)
          (Prod.snd ⁻¹' boxFamily fun i => (intervals p i).reindex (g.unop i).toOrderHom)).trans
            (congrArg (· ∩ _) (total_shiftPower c K p β 1).symm) }
  naturality m m' f := by
    refine NatTrans.ext (funext fun K => SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _
      fun p => ?_)
    refine PBordGamma.ext rfl (funext fun j => (total_shiftPower c K _ j 1).trans ?_)
    exact (Set.image_iUnion₂ _ _).trans
      (Set.iUnion₂_congr fun β _ => (total_shiftPower c K p β 1).symm)

/-- Shifting bordisms is a weak homotopy equivalence at every level. -/
theorem isWeakEquivalence_shiftGamma (c : ℝ) (n d m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((shiftGamma c n d).app m).app K) :=
  isWeakEquivalence_of_homotopyInverse _ (𝟙 _) (mk_shiftPower c K 1) (mk_shiftPower c K 1)

/-- Shifting all bordisms by `j` coordinates `c`. -/
def shiftsGamma (c : ℝ) (n d : ℕ) : ℕ → (PBordGamma n d ⟶ PBordGamma n d)
  | 0 => 𝟙 _
  | j + 1 => shiftsGamma c n d j ≫ shiftGamma c n d

/-- Shifting bordisms by `j` coordinates in every level. -/
theorem shiftsGamma_app (c : ℝ) (m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    ∀ j : ℕ, ((shiftsGamma c n d j).app m).app K = shiftPower c K j
  | 0 => rfl
  | j + 1 => congrArg (· ≫ shiftPower c K 1) (shiftsGamma_app c m K j)

/-- The motion of tuples commutes with the selection of intervals. -/
theorem shiftMotion_map (c : ℝ) {K K' : (Fin d → SimplexCategory)ᵒᵖ} (g : K ⟶ K') :
    Δ[1] ◁ ((PBordGamma n d).obj m).map g ≫ shiftMotion c K' =
      shiftMotion c K ≫ ((PBordGamma n d).obj m).map g := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun q => ?_
  refine PBordGamma.ext rfl (funext fun β => ?_)
  exact Set.image_inter_preimage (fun x => (shiftPath (ExtSimplex.stepTime (edgeValues q.1) x.2.2) c
    x.1, x.2)) (total q.2 β)
      (Prod.snd ⁻¹' boxFamily fun i => (intervals q.2 i).reindex (g.unop i).toOrderHom)

/-- The motion of tuples commutes with unions. -/
theorem shiftMotion_gamma (c : ℝ) (K : (Fin d → SimplexCategory)ᵒᵖ) {m m' : SegalGamma}
    (f : m ⟶ m') :
    Δ[1] ◁ ((PBordGamma n d).map f).app K ≫ shiftMotion c K =
      shiftMotion c K ≫ ((PBordGamma n d).map f).app K := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun q => ?_
  exact PBordGamma.ext rfl (funext fun β => Set.image_iUnion₂ _ _)

/-- The paths from all tuples of bordisms to their shifts by a coordinate `c`. -/
def shiftPaths (c : ℝ) (n d : ℕ) : PBordGamma n d ⟶ pathGamma (PBordGamma n d) where
  app m :=
    { app := fun K => MonoidalClosed.curry (shiftMotion c K)
      naturality := fun K K' g => by
        refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
        rw [shiftMotion_map]
        exact MonoidalClosed.curry_natural_right _ _ }
  naturality m m' f := by
    ext K : 2
    refine (MonoidalClosed.curry_natural_left _ _).symm.trans ?_
    rw [shiftMotion_gamma]
    exact MonoidalClosed.curry_natural_right _ _

/-- The paths start at the tuples. -/
theorem shiftPaths_ev_zero (c : ℝ) (n d : ℕ) :
    shiftPaths c n d ≫ pathGamma.ev (PBordGamma n d) 0 = 𝟙 _ := by
  ext m K : 4
  refine (pathSpace.comp_ev _ 0).trans ?_
  rw [shiftPaths, MonoidalClosed.uncurry_curry]
  exact incl_zero_shiftMotion c K

/-- The paths end at the shifted tuples. -/
theorem shiftPaths_ev_one (c : ℝ) (n d : ℕ) :
    shiftPaths c n d ≫ pathGamma.ev (PBordGamma n d) 1 = shiftGamma c n d := by
  ext m K : 4
  refine (pathSpace.comp_ev _ 1).trans ?_
  rw [shiftPaths, MonoidalClosed.uncurry_curry]
  exact (Category.id_comp _).symm

end FurtherTheory
