import Canon.Lemmas.FurtherTheory.IntervalModules.Placement
import Canon.Lemmas.FurtherTheory.SetCentres.KeepMember

/-!
# Two intervals side by side in one

## Main definitions and results

* `FurtherTheory.SetCentres.sideBySide`: the embedding of two intervals in the halves of one.
* `FurtherTheory.SetCentres.keepInterval`: the projection of two intervals to one of them.
* `FurtherTheory.SetCentres.fibre_sideBySide`, `FurtherTheory.SetCentres.fibre_keepInterval`: the
  operations of associative algebras that they are.
-/

universe w

open CategoryTheory FactorizationHomology ChainFactorization
open FieldTheoryResults.DefectTriple.HalfIntervals (lo hi slot disjoint_of_apart hi_slot_le_lo_slot lo_lt_hi)

noncomputable section

namespace FurtherTheory.SetCentres

open LittleIntervals

/-- The family of `m` intervals, one in each member. -/
abbrev intervals (m : ℕ) : RectFam.{w} 1 :=
  RectFam.cubes fun _ : Fin m => 1

/-- A rectilinear map of one interval is injective. -/
theorem injective_rectMap_one (ρ : RectMap 1) :
    Function.Injective (rectMap (fun _ : Fin 1 => (0 : Fin 1)) fun _ => ρ) := fun _ _ h =>
  Prod.ext (Subsingleton.elim (α := Fin 1) _ _) (ρ.apply_injective (Prod.mk.inj h).2)

/-- An interval embedded in one by a rectilinear map. -/
def placeInterval (ρ : RectMap 1) : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1) :=
  ofRectData _ _ (injective_rectMap_one ρ)

/-- Two intervals side by side in one: the first one fills its left half and the second one its
right half. -/
def sideBySide : intervals.{w} 2 ⟶ intervals 1 :=
  ⟨⟨fun k : Fin 2 => Sum.inr ⟨(0 : Fin 1), placeInterval (slot 2 k)⟩,
    fun (k k' : Fin 2) (j : Fin 1) e e' hne he he' => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      obtain rfl : placeInterval (slot 2 k) = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
      obtain rfl : placeInterval (slot 2 k') = e' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he')).2
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨⟨d, y⟩, rfl⟩ ⟨⟨d', y'⟩, h⟩
      refine Set.disjoint_left.1 (disjoint_of_apart (ρ := slot 2 k) (τ' := slot 2 k') ?_) ⟨y, rfl⟩
        ⟨y', (Prod.mk.inj h).2⟩
      exact (lt_or_gt_of_ne hne).imp (fun h => hi_slot_le_lo_slot h k'.isLt)
        fun h => hi_slot_le_lo_slot h k.isLt⟩,
    fun _ => isRect_ofRectData _ _ (injective_rectMap_one _)⟩

/-- The projection of two intervals to one of them: the other one is discarded. -/
def keepInterval (k : Fin 2) : intervals.{w} 2 ⟶ intervals 1 :=
  RectFam.unionHom (α := keepIndex k) fun j => (Equiv.sigmaUnique _ _).trans
    ((Equiv.subtypeEquivRight fun i => (by
      simp [keepIndex, Subsingleton.elim j 0] : keepIndex k i = some j ↔ i = k)).trans
        (Equiv.ofUnique _ _))

/-- An interval is in a fibre over the only interval of the target exactly when its member is
kept. -/
theorem mem_fibre_one (F : intervals.{w} 2 ⟶ intervals 1)
    (a : Fin (modulesOf (intervals.{w} 2)).points.1)
    (b : Fin (modulesOf (intervals.{w} 1)).points.1) :
    a ∈ fibre F b ↔ (F.1.1 (finSigmaFinEquiv.symm a).1).index ≠ none := by
  have hs : Subsingleton (Fin (modulesOf (intervals.{w} 1)).points.1) :=
    inferInstanceAs (Subsingleton (Fin 1))
  rw [mem_fibre, ← map_pointImage F.2 (finSigmaFinEquiv.symm a, middle)]
  change Option.map _ (pointImage F.1 (finSigmaFinEquiv.symm a, middle)) = some b ↔ _
  rcases pointImage F.1 (finSigmaFinEquiv.symm a, middle) with _ | u
  · exact iff_of_false (Option.some_ne_none b).symm fun h => h rfl
  · exact iff_of_true (congrArg some (hs.elim _ _)) (Option.some_ne_none _)

/-- The member of an interval of two. -/
theorem member_eq (k : Fin 2) :
    ((finSigmaFinEquiv (n := fun _ : Fin 2 => 1)).symm k).1 = k := by
  revert k
  decide

/-- Two intervals side by side are multiplied the left one first. -/
theorem fibre_sideBySide (b : Fin (modulesOf (intervals.{w} 1)).points.1) :
    fibre sideBySide.{w} b = [(0 : Fin 2), (1 : Fin 2)] := by
  have hp : ∀ k : Fin 2, position sideBySide.{w} k = (slot 2 k).shift 0 := fun k =>
    (apply_middle _).trans (congrArg (fun i : Fin 2 => (slot 2 i).shift 0) (member_eq k))
  have h : (slot 2 0).shift 0 < (slot 2 1).shift 0 := by
    have h := hi_slot_le_lo_slot (m := 2) Nat.zero_lt_one Nat.one_lt_two
    have h₀ := (slot 2 0).scale_pos 0
    have h₁ := (slot 2 1).scale_pos 0
    unfold lo hi at h
    linarith
  exact fibre_eq _ _ (List.pairwise_pair.2 ((hp 0).trans_lt (h.trans_eq (hp 1).symm)))
    fun a => iff_of_true ((by decide : ∀ a : Fin 2, a ∈ [(0 : Fin 2), 1]) a)
      ((mem_fibre _ _ _).1 ((mem_fibre_one _ _ _).2 (Option.some_ne_none _)))

/-- The members that the projection keeps. -/
theorem index_keepInterval (k : Fin 2) :
    FrFam.Hom.index (keepInterval.{w} k).1 = keepIndex k :=
  RectFam.index_unionHom (n := 1) (k := fun _ : Fin 2 => 1) (N := fun _ : Fin 1 => 1) _

/-- The projection to one of two intervals keeps this one. -/
theorem fibre_keepInterval (k : Fin 2) (b : Fin (modulesOf (intervals.{w} 1)).points.1) :
    fibre (keepInterval.{w} k) b = [k] := by
  refine fibre_eq _ _ (List.pairwise_singleton _ _) fun (a : Fin 2) =>
    Iff.trans ?_ ((mem_fibre_one _ _ _).symm.trans (mem_fibre _ _ _))
  refine List.mem_singleton.trans ((keepIndex_ne_none_iff k a).symm.trans (Iff.of_eq ?_))
  exact congrArg (· ≠ none) ((congrArg (keepIndex k) (member_eq a).symm).trans
    (congrFun (index_keepInterval k) _).symm)

end FurtherTheory.SetCentres

end
