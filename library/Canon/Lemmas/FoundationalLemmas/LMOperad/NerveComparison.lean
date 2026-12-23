import Canon.InfinityCat.InfinityOperad
import Canon.InfinityCat.LeftModuleOperad
import Canon.AlgebraicTopology.Quasicategory.Algebra.LeftModule
import Canon.Lemmas.InfinityCat.NFinOperad

/-!
# The two nerves of the category of left-module pairs

The category of pairs `(⟨n⟩, S)` and the category `CategoryTheory.LM`, which records the subset as
a colouring, are isomorphic over pointed finite sets. Hence their nerves are isomorphic over the
comparison of the two nerves of pointed finite sets, and one is an ∞-operad exactly when the
other is.

## Main results

* `FoundationalLemmas.LMOperad.pairNerveIso`: the isomorphism of simplicial sets.
* `FoundationalLemmas.LMOperad.pairNerveIso_hom_comp_lmProj`: it lies over pointed finite sets.
* `FoundationalLemmas.LMOperad.isInfinityOperad_leftModuleOperad_iff`: the two maps to pointed
  finite sets are ∞-operads together.
-/

open CategoryTheory SSet Simplicial Opposite

noncomputable section

namespace FoundationalLemmas.LMOperad

open InfinityCat InfinityCat.leftModuleOperad

/-- The module points of a colouring. -/
abbrev pairOf (x : LM) : Pair :=
  Pair.mk x.n {i | x.col i = .m}

/-- Within a coloured fibre the module colour occurs only above a module colour, and then at the
end, once. -/
theorem isColoring_iff {I : Type} (X : I → LM.Color) (Y : LM.Color) (l : List I) :
    LM.IsColoring X Y l ↔
      if Y = .m then ∃ l₁ s, l = l₁ ++ [s] ∧ X s = .m ∧ ∀ i ∈ l₁, X i ≠ .m
      else ∀ i ∈ l, X i ≠ .m := by
  have hrep (l : List I) :
      l.map X = List.replicate l.length .a ↔ ∀ i ∈ l, X i ≠ .m := by
    rw [List.eq_replicate_iff]
    simp only [List.length_map, true_and, List.forall_mem_map]
    exact forall₂_congr fun i _ => by cases X i <;> simp
  unfold LM.IsColoring
  by_cases hY : Y = .m
  · simp only [hY, if_true]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.map_eq_append_iff.1 hk
      obtain ⟨s, rfl, hs⟩ := List.map_eq_singleton_iff.1 h₂
      refine ⟨l₁, s, rfl, hs, (hrep l₁).1 ?_⟩
      have := congrArg List.length h₁
      simp only [List.length_map, List.length_replicate] at this
      rw [h₁, this]
    · rintro ⟨l₁, s, rfl, hs, h⟩
      exact ⟨l₁.length, by rw [List.map_append, (hrep l₁).2 h, List.map_singleton, hs]⟩
  · simp only [hY, if_false, List.append_nil]
    refine ⟨fun ⟨k, hk⟩ => (hrep l).1 ?_, fun h => ⟨l.length, (hrep l).2 h⟩⟩
    have := congrArg List.length hk
    simp only [List.length_map, List.length_replicate] at this
    rw [hk, this]

/-- A coloured morphism gives a morphism of pairs with the same map and the same ordered
fibres. -/
def pairFunctor : LM ⥤ Pair where
  obj := pairOf
  map {x y} f :=
    ⟨(fun i => (LM.Hom.toAss f).toFinPointed.hom.toFun (some i), (LM.Hom.toAss f).fibre),
      (LM.Hom.toAss f).nodup, (LM.Hom.toAss f).mem_fibre, fun i hi j h => by
        have hc := (isColoring_iff _ _ _).1 (LM.Hom.coloring f j)
        by_contra hj
        rw [if_neg (show ¬ y.col j = .m from hj)] at hc
        exact hc i (((LM.Hom.toAss f).mem_fibre i j).2 h) hi,
      fun j hj => by
        have hc := (isColoring_iff _ _ _).1 (LM.Hom.coloring f j)
        rw [if_pos (show y.col j = .m from hj)] at hc
        exact hc⟩
  map_id _ := Pair.Hom.ext rfl rfl
  map_comp f g := Pair.Hom.ext (funext fun i => by
    change (LM.Hom.toAss g).toFinPointed.hom.toFun
        ((LM.Hom.toAss f).toFinPointed.hom.toFun (some i)) =
      ((LM.Hom.toAss f).toFinPointed.hom.toFun (some i)).bind fun j =>
        (LM.Hom.toAss g).toFinPointed.hom.toFun (some j)
    cases (LM.Hom.toAss f).toFinPointed.hom.toFun (some i) with
    | none => exact (LM.Hom.toAss g).toFinPointed.hom.map_point
    | some j => rfl) rfl

/-- A morphism of pairs comes from exactly one coloured morphism. -/
theorem pairFunctor_map_bijective (x y : LM) :
    Function.Bijective (pairFunctor.map : (x ⟶ y) → (pairOf x ⟶ pairOf y)) := by
  refine ⟨fun f g h => ?_, fun φ => ?_⟩
  · refine LM.Hom.ext (Ass.Hom.ext ?_ (congrArg Pair.Hom.fibre h))
    refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
    cases o with
    | none =>
      exact (LM.Hom.toAss f).toFinPointed.hom.map_point.trans
        (LM.Hom.toAss g).toFinPointed.hom.map_point.symm
    | some i => exact congrFun (congrArg Pair.Hom.map h) i
  · refine ⟨⟨⟨FinPointed.ofPartial (Pair.Hom.map φ), Pair.Hom.fibre φ, Pair.Hom.nodup_fibre φ,
      Pair.Hom.mem_fibre φ⟩, fun j => (isColoring_iff _ _ _).2 ?_⟩, Pair.Hom.ext rfl rfl⟩
    split_ifs with hj
    · exact Pair.Hom.exists_fibre_eq φ (j := j) hj
    · exact fun i hi hm => hj (Pair.Hom.mem_of_map_eq φ hm ((Pair.Hom.mem_fibre φ i j).1 hi))

/-- A pair is the pair of exactly one colouring. -/
theorem pairFunctor_obj_bijective : Function.Bijective pairFunctor.obj := by
  classical
  refine ⟨fun x y h => ?_, fun p => ⟨⟨p.1, fun i => if i ∈ p.2 then .m else .a⟩, ?_⟩⟩
  · obtain ⟨n, c⟩ := x
    obtain ⟨n', c'⟩ := y
    obtain rfl : n = n' := congrArg Sigma.fst h
    have hS : {i | c i = LM.Color.m} = {i | c' i = LM.Color.m} := eq_of_heq (Sigma.mk.inj h).2
    obtain rfl : c = c' := funext fun i => by
      have hi : c i = .m ↔ c' i = .m := Set.ext_iff.1 hS i
      cases hc : c i <;> cases hc' : c' i <;> simp_all
    rfl
  · obtain ⟨n, S⟩ := p
    exact congrArg (Pair.mk n) (Set.ext fun i => by by_cases hi : i ∈ S <;> simp [hi])

/-- The pair functor is full. -/
instance : pairFunctor.Full :=
  ⟨fun {x y} φ => (pairFunctor_map_bijective x y).2 φ⟩

/-- The pair functor is faithful. -/
instance : pairFunctor.Faithful :=
  ⟨fun {x y} _ _ h => (pairFunctor_map_bijective x y).1 h⟩

/-- The colouring of a pair. -/
def colouringEquiv : LM ≃ Pair :=
  Equiv.ofBijective _ pairFunctor_obj_bijective

/-- The pair of the colouring of a pair is the pair. -/
theorem pairFunctor_obj_colouring (p : Pair) :
    pairFunctor.obj (colouringEquiv.symm p) = p :=
  colouringEquiv.apply_symm_apply p

/-- The inverse functor: a pair is sent to its colouring. -/
def colouringFunctor : Pair ⥤ LM where
  obj := colouringEquiv.symm
  map {p q} f := pairFunctor.preimage
    (eqToHom (pairFunctor_obj_colouring p) ≫ f ≫
      eqToHom (pairFunctor_obj_colouring q).symm)
  map_id p := pairFunctor.map_injective (by simp)
  map_comp f g := pairFunctor.map_injective (by simp)

/-- The category of pairs is isomorphic to that of colourings: one composite. -/
theorem colouringFunctor_comp_pairFunctor : colouringFunctor ⋙ pairFunctor = 𝟭 Pair :=
  CategoryTheory.Functor.ext pairFunctor_obj_colouring fun p q f => by
    simp [colouringFunctor]

/-- The category of pairs is isomorphic to that of colourings: the other composite. -/
theorem pairFunctor_comp_colouringFunctor : pairFunctor ⋙ colouringFunctor = 𝟭 LM :=
  CategoryTheory.Functor.ext (fun x => colouringEquiv.symm_apply_apply x) fun x y f =>
    pairFunctor.map_injective ((pairFunctor.map_preimage _).trans (by
      erw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]; rfl))

/-- The two categories lie over pointed finite sets in the same way. -/
theorem pairFunctor_comp_forget :
    pairFunctor ⋙ Pair.forget ⋙ FinPtd.toFinPointed = LM.toAss ⋙ Ass.toFinPointed := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))
  cases o with
  | none => exact (LM.Hom.toAss f).toFinPointed.hom.map_point.symm
  | some i => rfl

/-- The colouring of a pair lies over the same pointed finite set. -/
theorem colouringFunctor_comp_toFinPointed :
    colouringFunctor ⋙ LM.toAss ⋙ Ass.toFinPointed =
      Pair.forget ⋙ FinPtd.toFinPointed :=
  (congrArg (colouringFunctor ⋙ ·) pairFunctor_comp_forget.symm).trans
    (congrArg (· ⋙ Pair.forget ⋙ FinPtd.toFinPointed) colouringFunctor_comp_pairFunctor)

/-- The nerve of the category of pairs is isomorphic to `SSet.lmNerve`. -/
def pairNerveIso : nerve Pair ≅ lmNerve.{0} where
  hom :=
    { app := fun _ => ↾fun s => ULift.up (s ⋙ colouringFunctor)
      naturality := fun _ _ _ => rfl }
  inv :=
    { app := fun _ => ↾fun s => s.down ⋙ pairFunctor
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by
    ext n s
    exact congrArg (s ⋙ ·) colouringFunctor_comp_pairFunctor
  inv_hom_id := by
    ext n s
    exact congrArg ULift.up (congrArg (s.down ⋙ ·) pairFunctor_comp_colouringFunctor)

/-- The isomorphism of the nerves lies over that of the nerves of pointed finite sets. -/
theorem pairNerveIso_hom_comp_lmProj :
    pairNerveIso.hom ≫ lmProj.{0} = leftModuleOperad ≫ nfinIso.{0}.hom := by
  ext n s
  exact congrArg ULift.up (congrArg (s ⋙ ·) colouringFunctor_comp_toFinPointed)

/-- The two maps to pointed finite sets are ∞-operads together. -/
theorem isInfinityOperad_leftModuleOperad_iff :
    InfinityCat.IsInfinityOperad leftModuleOperad ↔ SSet.IsInfinityOperad lmProj.{0} :=
  and_congr (quasicategory_iff_innerFibrations pairNerveIso pairNerveIso_hom_comp_lmProj)
    (and_congr (inert_lift_iff pairNerveIso pairNerveIso_hom_comp_lmProj)
      (and_congr (relative_product_iff pairNerveIso pairNerveIso_hom_comp_lmProj)
        (segal_exists_iff pairNerveIso pairNerveIso_hom_comp_lmProj)))

end FoundationalLemmas.LMOperad
