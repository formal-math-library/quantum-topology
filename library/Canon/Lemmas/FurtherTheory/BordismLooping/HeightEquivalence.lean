import Canon.FurtherTheory.ForgetIntervals
import Canon.Lemmas.FurtherTheory.BordismLooping.CoherentMorphism

/-!
# Bordisms cut along fewer directions as a looping

The `Γ`-object of `n`-dimensional bordisms cut along `d` directions is weakly equivalent, in every
level and for every number of bordisms, to the `k`-fold looping at the empty bordism of those cut
along `d + k` directions: this is Theorem 7.4 of Calaque and Scheimbauer. Forgetting the intervals
of looped bordisms in the new directions is such an equivalence. Its inverses are the maps that hold
bordisms at height `0` in the new directions; any two of them are homotopic.

## Main definitions

* `FurtherTheory.IsHeightEquivalence s`: the map `s` into the looping is an equivalence that holds
  bordisms at height `0`.
* `FurtherTheory.heightMap n d k`: a map that holds bordisms at height `0`.
* `FurtherTheory.foldLooping n d k`: the map that folds looped bordisms linearly.

## Main results

* `FurtherTheory.isWeakEquivalence_forgetIntervals`: Theorem 7.4.
* `FurtherTheory.isHeightEquivalence_iff`, `FurtherTheory.isHeightEquivalence_heightMap`
* `FurtherTheory.IsHeightEquivalence.π₀_mk_precomp`: two such equivalences are homotopic.
* `FurtherTheory.IsHeightEquivalence.π₀_mk_precomp_forgetIntervals`: they are inverse to forgetting
  intervals.
-/

open CategoryTheory Opposite Simplicial
open HigherCat HigherCat.NUpleSimplicialSpace HigherBord

noncomputable section

namespace FurtherTheory

/-- The map `s` from the `n`-dimensional bordisms cut along `d` directions to the `k`-fold looping,
at the empty bordism, of those cut along `d + k` directions is an equivalence that holds bordisms at
height `0`: in every level and for any number of bordisms it is a weak homotopy equivalence, and the
cell under the image of a tuple is that tuple at height `0` in the new directions. -/
def IsHeightEquivalence {n d k : ℕ} (s : PBordGamma n d ⟶
    loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)) : Prop :=
  ∀ (m : ℕ) (K : Fin d → SimplexCategory), IsWeakEquivalence ((s.app m).app (op K)) ∧
    ∀ (L : SimplexCategoryᵒᵖ) (p : (((PBordGamma n d).obj m).obj (op K)).obj L),
      IsAtHeightZero p (((s.app m).app (op K) ≫ iteratedLooping.toCell k _ _ K).app L p)

section

variable (n d k : ℕ)

/-- Bordisms cut along `d` directions, held at height `0` in `k` new directions, as looped
bordisms. -/
abbrev heightMap : PBordGamma n d ⟶
    loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0) :=
  heightCells n d k ≫ cellLooping n d k

/-- Looped bordisms, folded to bordisms cut along `d` directions. -/
def foldLooping :
    loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0) ⟶ PBordGamma n d :=
  inv (emptyLooping n d k) ≫ loopGammaCells k _ _ ≫ foldCells n d k

end

variable {n d k : ℕ}

/-- Folding inverts every map that holds bordisms at height `0`, up to a shift. -/
theorem comp_foldLooping {s : PBordGamma n d ⟶
      loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)} {m : ℕ}
    {K : Fin d → SimplexCategory} (hs : ∀ (L : SimplexCategoryᵒᵖ)
      (p : (((PBordGamma n d).obj m).obj (op K)).obj L), IsAtHeightZero p
        (((s.app m).app (op K) ≫ iteratedLooping.toCell k _ _ K).app L p)) :
    (s.app m).app (op K) ≫ ((foldLooping n d k).app m).app (op K) = shiftPower 0 (op K) k := by
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  let x := ((s.app m).app (op K)).app L p
  let q := (((inv (emptyLooping n d k)).app m).app (op K)).app L x
  have hq : (((emptyLooping n d k).app m).app (op K)).app L q = x :=
    congrArg (fun f => ((f.app (m : SegalGamma)).app (op K)).app L x)
      (IsIso.inv_hom_id (emptyLooping n d k))
  exact foldTuple_of_isAtHeightZero (((congrArg ((iteratedLooping.toCell k _ _ K).app L)
    hq).symm.trans (toCell_emptyLooping q)).subst (motive := IsAtHeightZero p) (hs L p))

/-- Bordisms held at height `0` are at height `0`. -/
theorem isAtHeightZero_heightMap {m : ℕ} {K : Fin d → SimplexCategory} (L : SimplexCategoryᵒᵖ)
    (p : (((PBordGamma n d).obj m).obj (op K)).obj L) : IsAtHeightZero p
      ((((heightMap n d k).app m).app (op K) ≫ iteratedLooping.toCell k _ _ K).app L p) :=
  (toCell_cellLooping (heightTuple k p)).symm.subst (motive := IsAtHeightZero p)
    (isAtHeightZero_heightTuple p)

/-- Bordisms cut along `d` directions are, by holding them at height `0` in `k` new directions,
equivalent to the looping of those cut along `d + k` directions. -/
theorem isHeightEquivalence_heightMap (n d k : ℕ) : IsHeightEquivalence (heightMap n d k) :=
  fun m K => ⟨(isWeakEquivalence_heightCells n d k m (op K)).comp ((isWeakEquivalence_cellLift _ m
    (op K)).comp (isWeakEquivalence_of_isIso _)), isAtHeightZero_heightMap⟩

section Points

variable {l : ℕ} {N : Fin (d + k) → ℕ} {I : ∀ i, IntSimplex (N i) l}

/-- The points that come to lie at height `0` when the intervals that `I` spans in the new
directions are symmetric. -/
theorem splitPoint_shiftInf (hI : ∀ i : Fin (d + k), (i : ℕ) < k → ∀ s, ofLine (I i) s 0 = 0)
    (x : TotalInf d l) : splitPoint I ((shiftInf 0)^[k] x.1, x.2) = atHeightZero k x := by
  rw [← foldVec_zero 0]
  refine Prod.ext (funext fun a => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · exact (dif_neg (by omega)).trans (congrArg x.1 (Nat.add_sub_cancel a k))
  · by_cases hi : (i : ℕ) < k
    · refine (splitPoint_of_lt _ hi).trans (Eq.trans ?_ (atHeightZero_of_lt x hi).symm)
      exact (congrArg (ofLine (I i) x.2.2) ((dif_pos (by omega)).trans (mul_zero _))).trans
        (hI i hi _)
    · obtain ⟨j, rfl⟩ := exists_eq_addNat hi
      exact (splitPoint_addNat _ j).trans (atHeightZero_addNat x j).symm

/-- The preimage of a set of points held at height `0`. -/
theorem splitPoint_preimage_atHeightZero
    (hI : ∀ i : Fin (d + k), (i : ℕ) < k → ∀ s, ofLine (I i) s 0 = 0) (M : Set (TotalInf d l)) :
    splitPoint I ⁻¹' (atHeightZero k '' M) = (fun x => ((shiftInf 0)^[k] x.1, x.2)) '' M := by
  rw [← Set.image_congr fun x _ => splitPoint_shiftInf hI x]
  refine (congrArg (splitPoint I ⁻¹' ·) (Set.image_image (splitPoint I) _ M).symm).trans ?_
  exact Set.preimage_image_eq _ (splitPoint_injective I)

end Points

/-- Forgetting intervals gives bordisms held at height `0` back, shifted by `k` coordinates `0`. -/
theorem heightMap_comp_forgetIntervals (n d k : ℕ) :
    heightMap n d k ≫ forgetIntervals n d k = shiftsGamma 0 n d k := by
  refine NatTrans.ext (funext fun m => NatTrans.ext (funext fun K =>
    Eq.trans ?_ (shiftsGamma_app 0 m K k).symm))
  refine SSet.hom_ext fun L => ConcreteCategory.hom_ext _ _ fun p => ?_
  have h := congrArg withoutFirst (toCell_cellLooping (K := K.unop) (heightTuple k p))
  refine PBordGamma.ext (((congrArg Prod.fst h).trans (funext fun j => ?_)).trans
    (intervals_shiftPower 0 K p k).symm) ((congrArg Prod.snd h).trans (funext fun β => ?_))
  · exact congrArg (IntSimplex.reindex _)
      (newIntervals_addNat (k := k) K.unop (PBordGamma.intervals p) j)
  · refine (splitPoint_preimage_atHeightZero (fun i hi s => (ofLine_zero _ s).trans ?_) _).trans
      (total_shiftPower 0 K p β k).symm
    refine (congrArg (fun J : IntSimplex _ _ => (J.a 0 s + J.b (Fin.last _) s) / 2)
      (newIntervals_of_lt K.unop (PBordGamma.intervals p) i hi)).trans ?_
    simp [IntSimplex.gap]

/-- Shifting by coordinates `0` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_shiftPower (c : ℝ) {m : ℕ} (K : (Fin d → SimplexCategory)ᵒᵖ) (j : ℕ) :
    IsWeakEquivalence (shiftPower (n := n) (m := m) c K j) :=
  isWeakEquivalence_of_homotopyInverse _ (𝟙 _) (mk_shiftPower c K j) (mk_shiftPower c K j)

/-- Forgetting the intervals of looped bordisms in the new directions is an equivalence: in every
level and for any number of bordisms it is a weak homotopy equivalence. -/
theorem isWeakEquivalence_forgetIntervals (n d k m : ℕ) (K : (Fin d → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (((forgetIntervals n d k).app m).app K) :=
  IsWeakEquivalence.of_comp_left (isHeightEquivalence_heightMap n d k m K.unop).1 (by
    refine (congrArg IsWeakEquivalence (Eq.trans ?_ (shiftsGamma_app 0 m K k))).mpr
      (isWeakEquivalence_shiftPower 0 K k)
    exact congrArg (fun f => (f.app (m : SegalGamma)).app K) (heightMap_comp_forgetIntervals n d k))

/-- Folding looped bordisms is a weak homotopy equivalence. -/
theorem isWeakEquivalence_foldLooping (m : ℕ) (K : Fin d → SimplexCategory) :
    IsWeakEquivalence (((foldLooping n d k).app m).app (op K)) :=
  IsWeakEquivalence.of_comp_left (isHeightEquivalence_heightMap n d k m K).1
    (by rw [comp_foldLooping isAtHeightZero_heightMap]; exact isWeakEquivalence_shiftPower 0 _ k)

section

variable {s s' : PBordGamma n d ⟶ loopGamma k (PBordGamma n (d + k)) (PBordGamma.empty n (d + k) 0)}

/-- Every map that holds bordisms at height `0` is an equivalence. -/
theorem isHeightEquivalence_iff : IsHeightEquivalence s ↔
    ∀ (m : ℕ) (K : Fin d → SimplexCategory) (L : SimplexCategoryᵒᵖ)
      (p : (((PBordGamma n d).obj m).obj (op K)).obj L), IsAtHeightZero p
        (((s.app m).app (op K) ≫ iteratedLooping.toCell k _ _ K).app L p) :=
  ⟨fun h m K => (h m K).2, fun h m K => ⟨IsWeakEquivalence.of_comp_right
    (isWeakEquivalence_foldLooping m K) (by
      rw [comp_foldLooping (h m K)]
      exact isWeakEquivalence_shiftPower 0 _ k), h m K⟩⟩

/-- Two equivalences that hold bordisms at height `0` are homotopic: the restrictions along them of
a symmetric monoidal functor, to a `Γ`-object with Kan levels, lie in one path component. -/
theorem IsHeightEquivalence.π₀_mk_precomp (hs : IsHeightEquivalence s)
    (hs' : IsHeightEquivalence s') {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (W : (symmMonoidalFun (loopGamma k _ _) T).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordGamma n d) T).core)
      (objMap (symmMonoidalFun.precomp s T) W) =
        SSet.π₀.mk (objMap (symmMonoidalFun.precomp s' T) W) := by
  obtain ⟨q, hq⟩ := (isWeakEquivalence_precomp_app (foldLooping n d k)
    (fun m K => isWeakEquivalence_foldLooping m K.unop) kT (op (zeroIndex d))).bijective_mapπ₀.2
      (SSet.π₀.mk W)
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective q
  have h : ∀ t : PBordGamma n d ⟶ _, SSet.π₀.mk (X := (symmMonoidalFun (PBordGamma n d) T).core)
      (objMap (symmMonoidalFun.precomp t T) W) =
        SSet.π₀.mk (objMap (symmMonoidalFun.precomp (t ≫ foldLooping n d k) T) v) := fun t =>
    congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp t T).app (op (zeroIndex d)))) hq.symm
  have e : s ≫ foldLooping n d k = s' ≫ foldLooping n d k :=
    NatTrans.ext (funext fun m => NatTrans.ext (funext fun K =>
      (comp_foldLooping (hs m K.unop).2).trans (comp_foldLooping (hs' m K.unop).2).symm))
  exact (h s).trans ((congrArg (fun f => SSet.π₀.mk (objMap (symmMonoidalFun.precomp f T) v))
    e).trans (h s').symm)

/-- Restricting along the shift of all bordisms by `j` coordinates `0` keeps the path component of a
symmetric monoidal functor. -/
theorem π₀_mk_precomp_shiftsGamma {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}
    (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K)) (Z : (symmMonoidalFun (PBordGamma n d) T).Obj) :
    ∀ j : ℕ, SSet.π₀.mk (X := (symmMonoidalFun (PBordGamma n d) T).core)
      (objMap (symmMonoidalFun.precomp (shiftsGamma 0 n d j) T) Z) = SSet.π₀.mk Z
  | 0 => rfl
  | j + 1 => by
    have h := π₀_mk_precomp_ev (shiftPaths 0 n d) Z kT
    rw [shiftPaths_ev_zero, shiftPaths_ev_one] at h
    exact (congrArg (SSet.mapπ₀ ((symmMonoidalFun.precomp (shiftsGamma 0 n d j) T).app
      (op (zeroIndex d)))) h.symm).trans (π₀_mk_precomp_shiftsGamma kT Z j)

/-- The equivalences that hold bordisms at height `0` are inverse to forgetting intervals, up to
homotopy: restricting along both keeps the path component of a symmetric monoidal functor. -/
theorem IsHeightEquivalence.π₀_mk_precomp_forgetIntervals (hs : IsHeightEquivalence s)
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} d} (kT : ∀ m K, SSet.KanComplex ((T.obj m).obj K))
    (Z : (symmMonoidalFun (PBordGamma n d) T).Obj) :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordGamma n d) T).core)
      (objMap (symmMonoidalFun.precomp (s ≫ forgetIntervals n d k) T) Z) = SSet.π₀.mk Z := by
  refine (hs.π₀_mk_precomp (isHeightEquivalence_heightMap n d k) kT
    (objMap (symmMonoidalFun.precomp (forgetIntervals n d k) T) Z)).trans ?_
  rw [objMap_precomp_comp, heightMap_comp_forgetIntervals]
  exact π₀_mk_precomp_shiftsGamma kT Z k

end

end FurtherTheory
