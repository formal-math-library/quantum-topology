import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule
import Canon.Lemmas.InfinityCat.CodiscreteNerveProduct

/-!
# The slice of `Pr` at the module colour

At the module colour `m` of `RM^⊗` the functor `Pr` takes an object of `LM^⊗` to the object of
`BM^⊗` with the same letters. So `LM^⊗` lies over `BM^⊗`, its algebra letters over `a₋`, and its
map to pointed sets is the usual one (`SSet.lmModuleSlice_bmProj`, `SSet.assToLM_lmModuleSlice`).
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

noncomputable section

namespace CategoryTheory

/-- The module colour, as a word of `LM^⊗` read from `RM^⊗`. -/
abbrev LM.modWord : LM := ⟨1, fun _ => .m⟩

/-- Beside the module colour every letter has one place. -/
theorem BM.prSupport_modWord (x : LM) :
    BM.prSupport x LM.modWord = List.ofFn fun i : Fin x.n => (i, (0 : Fin 1)) := by
  rw [List.ofFn_eq_map, BM.prSupport, List.flatMap_congr (g := fun i => [(i, (0 : Fin 1))])
    fun i _ => ?_]
  · exact List.map_eq_flatMap.symm
  · refine (congrArg (List.map _) (List.filter_eq_self.2 fun j _ =>
      decide_eq_true (Or.inr rfl))).trans rfl

/-- There are as many places as letters. -/
theorem BM.length_prSupport_modWord (x : LM) : (BM.prSupport x LM.modWord).length = x.n :=
  (congrArg List.length (BM.prSupport_modWord x)).trans List.length_ofFn

/-- The pair at a place. -/
theorem BM.prPoint_modWord (x : LM) (k : Fin (BM.pr x LM.modWord).n) :
    BM.prPoint k = (Fin.cast (BM.length_prSupport_modWord x) k, (0 : Fin 1)) :=
  (List.getElem_of_eq (BM.prSupport_modWord x) k.2).trans (List.getElem_ofFn _)

/-- A map of words lists the same numbers in its fibres after `Pr` with the identity of `m`. -/
theorem BM.prFibre_modWord {x y : LM} (f : x ⟶ y) (k : Fin (BM.pr y LM.modWord).n) :
    (BM.prFibre f (𝟙 LM.modWord) k).map Fin.val =
      ((LM.Hom.toAss f).fibre (Fin.cast (BM.length_prSupport_modWord y) k)).map Fin.val := by
  rw [BM.prFibre, BM.prPoint_modWord]
  change List.map Fin.val (List.filterMap _
    (List.flatMap (fun i => [(i, (0 : Fin 1))]) _)) = _
  rw [← List.map_eq_flatMap, List.filterMap_map]
  refine (congrArg (List.map Fin.val) (List.filterMap_congr (g := fun i =>
    some (Fin.cast (BM.length_prSupport_modWord x).symm i)) fun i _ => ?_)).trans ?_
  rotate_left
  · rw [List.filterMap_eq_map', List.map_map]
    rfl
  · have h := BM.prPoint_modWord x (Fin.cast (BM.length_prSupport_modWord x).symm i)
    refine List.finIdxOf?_eq_some_iff.2 ⟨h, fun j hj hp => ?_⟩
    have := congrArg (fun p : Fin x.n × Fin 1 => Fin.val p.1)
      ((BM.prPoint_modWord x j).symm.trans hp)
    exact absurd this (Nat.ne_of_lt hj)

end CategoryTheory

namespace SSet

/-- The map `X ↦ Pr(X, m)` from `LM^⊗` to `BM^⊗`. -/
abbrev lmModuleSlice : lmNerve.{u} ⟶ bmNerve.{u} :=
  lift (𝟙 _) (const (rmVertex (⟨1, fun _ => .m⟩ : RM))) ≫ prNerveMap

/-- The functor whose nerve is `lmModuleSlice`. -/
abbrev lmModuleSliceFunctor : LM ⥤ BM :=
  Functor.prod' (𝟭 LM) ((Functor.const LM).obj LM.modWord) ⋙ BM.prFunctor

/-- `lmModuleSlice` is the nerve of `lmModuleSliceFunctor`. -/
theorem lmModuleSlice_eq :
    lmModuleSlice.{u} = uliftFunctor.map (nerveMap lmModuleSliceFunctor) := by
  refine SSet.hom_ext fun k => ?_
  ext s
  refine congrArg ULift.up (Eq.trans (congrArg (fun H : Fin _ ⥤ LM × LM => H ⋙ BM.prFunctor)
    (show _ = s.down ⋙ Functor.prod' (𝟭 LM) ((Functor.const LM).obj LM.modWord) from ?_))
    (CategoryTheory.Functor.assoc _ _ _))
  refine CategoryTheory.Functor.ext (fun i => rfl) fun i j g => ?_
  exact Eq.trans (b := (s.down ⋙ Functor.prod' (𝟭 LM) ((Functor.const LM).obj LM.modWord)).map g)
    (Prod.ext rfl (RM.reverse.map_id (RM.mk 1 fun _ => LM.Color.m)))
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Over pointed sets `Pr(-, m)` is the usual map. -/
theorem lmModuleSlice_bmProj : lmModuleSlice.{u} ≫ bmProj = lmProj := by
  have h : lmModuleSliceFunctor ⋙ BM.toAss = LM.toAss := by
    refine CategoryTheory.Functor.hext (fun x => BM.length_prSupport_modWord x) fun x y f => ?_
    change HEq (BM.prHom f (𝟙 LM.modWord)).toAss (LM.Hom.toAss f)
    generalize hg : LM.Hom.toAss f = g
    have hv := fun k => (BM.prFibre_modWord f k).trans (congrArg (fun t : Ass.Hom x.n y.n =>
      (t.fibre (Fin.cast (BM.length_prSupport_modWord y) k)).map Fin.val) hg)
    revert hv
    change (∀ k, ((BM.prHom f (𝟙 LM.modWord)).toAss.fibre k).map Fin.val = _) → _
    generalize (BM.prHom f (𝟙 LM.modWord)).toAss = g'
    intro hv
    have key : ∀ (m n : ℕ) (hm : m = x.n) (hn : n = y.n) (a : Ass.Hom m n),
        (∀ k, (a.fibre k).map Fin.val = (g.fibre (Fin.cast hn k)).map Fin.val) → HEq a g := by
      rintro m n rfl rfl a ha
      refine heq_of_eq ?_
      have he : a.fibre = g.fibre := funext fun k =>
        List.map_injective_iff.2 Fin.val_injective (ha k)
      refine Ass.Hom.ext (InducedCategory.hom_ext <| Pointed.Hom.ext <| funext ?_) he
      rintro (_ | i)
      · exact a.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
      · refine Option.ext fun j => ?_
        have h1 := a.mem_fibre i j
        rw [he, g.mem_fibre i j] at h1
        exact h1.symm
    exact key _ _ (BM.length_prSupport_modWord x) (BM.length_prSupport_modWord y) g' hv
  rw [lmModuleSlice_eq, bmProj, lmProj, lmToAss, ← Category.assoc]
  refine congrArg (· ≫ assProj) ?_
  rw [← Functor.map_comp]
  exact congrArg (fun F : LM ⥤ Assoc => uliftFunctor.{u}.map (nerveMap F)) h

end SSet
