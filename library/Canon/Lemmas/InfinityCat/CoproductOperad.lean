import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation

/-!
# Families of objects of a simplicial set

The simplices of `C^⨿` over a simplex `b` of the nerve of pointed finite sets are the families of
simplices of `C`, one for every marking of `b`.  This is functorial in `C` and keeps pullbacks.

See more: Lurie, *Higher algebra*, Construction 2.4.3.1.

## Main definitions and results

* `SSet.coproductOperad.value`, `SSet.coproductOperad.ofValues`: the members of a family.
* `SSet.coproductOperad.map`: the functor.
* `SSet.coproductOperad.isPullback_map`: it keeps pullbacks.
-/

universe u

open CategoryTheory Limits Simplicial Opposite

noncomputable section

namespace SSet.coproductOperad

variable {C D : SSet.{u}} {n k l : SimplexCategoryᵒᵖ}

/-- The markings of chains of pointed finite sets. -/
abbrev Marks : SSet.{u} :=
  uliftFunctor.{u, 0}.obj (nerve FinPointed.Marked)

/-- The chain of pointed finite sets of a family. -/
abbrev base (v : (coproductOperad C).obj n) : finPointedNerve.{u}.obj n :=
  RelativeSections.Simplex.base v

/-- The member of a family at a marking. -/
def value (v : (coproductOperad C).obj n) (θ : n ⟶ k) (x : Marks.{u}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v)) : C.obj k :=
  (RelativeSections.Simplex.sec v k.unop θ.unop x).get
    ((RelativeSections.Simplex.isSome_sec_iff v k.unop θ.unop x).2 h)

/-- The member at a marking is the value there. -/
theorem sec_eq_some (v : (coproductOperad C).obj n) (θ : n ⟶ k) (x : Marks.{u}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v)) :
    RelativeSections.Simplex.sec v k.unop θ.unop x = some (value v θ x h) :=
  (Option.some_get _).symm

/-- Equal families have equal members. -/
theorem value_congr {v w : (coproductOperad C).obj n} (hvw : v = w) (θ : n ⟶ k)
    (x : Marks.{u}.obj k) (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v))
    (h' : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base w)) :
    value v θ x h = value w θ x h' := by
  subst hvw; rfl

/-- Equal markings have equal members. -/
theorem value_congr_mark (v : (coproductOperad C).obj n) (θ : n ⟶ k) {x x' : Marks.{u}.obj k}
    (hx : x = x') (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v))
    (h' : markedNerveProj.app k x' = finPointedNerve.{u}.map θ (base v)) :
    value v θ x h = value v θ x' h' := by
  subst hx; rfl

/-- Members are natural. -/
theorem map_value (v : (coproductOperad C).obj n) (θ : n ⟶ k) (η : k ⟶ l) (x : Marks.{u}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v))
    (h' : markedNerveProj.app l (Marks.{u}.map η x) = finPointedNerve.{u}.map (θ ≫ η) (base v)) :
    C.map η (value v θ x h) = value v (θ ≫ η) (Marks.{u}.map η x) h' :=
  Option.some_injective _ ((RelativeSections.Simplex.sec_map v k.unop l.unop η.unop θ.unop x _
    (sec_eq_some v θ x h)).symm.trans (sec_eq_some v (θ ≫ η) _ h'))

/-- The members of a restriction. -/
theorem value_map (v : (coproductOperad C).obj n) (η : n ⟶ k) (θ : k ⟶ l) (x : Marks.{u}.obj l)
    (h : markedNerveProj.app l x = finPointedNerve.{u}.map θ (base ((coproductOperad C).map η v)))
    (h' : markedNerveProj.app l x = finPointedNerve.{u}.map (η ≫ θ) (base v)) :
    value ((coproductOperad C).map η v) θ x h = value v (η ≫ θ) x h' :=
  rfl

/-- A family is determined by its chain and its members. -/
theorem ext {v w : (coproductOperad C).obj n} (h : base v = base w)
    (h' : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (x : Marks.{u}.obj k)
      (e : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v))
      (e' : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base w)),
        value v θ x e = value w θ x e') : v = w := by
  refine RelativeSections.ext h (funext fun m => funext fun a => funext fun x => ?_)
  by_cases e : markedNerveProj.app (op m) x = finPointedNerve.{u}.map a.op (base v)
  · exact (sec_eq_some v a.op x e).trans ((congrArg some (h' a.op x e (h ▸ e))).trans
      (sec_eq_some w a.op x (h ▸ e)).symm)
  · have hv := mt (RelativeSections.Simplex.isSome_sec_iff v m a x).1 e
    have hw := mt (RelativeSections.Simplex.isSome_sec_iff w m a x).1
      fun e' => e (e'.trans (congrArg _ h.symm))
    rw [Option.not_isSome_iff_eq_none] at hv hw
    exact hv.trans hw.symm

open Classical in
/-- The family with given members. -/
def ofValues (b : finPointedNerve.{u}.obj n)
    (f : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (x : Marks.{u}.obj k),
      markedNerveProj.app k x = finPointedNerve.{u}.map θ b → C.obj k)
    (hf : ∀ ⦃k l : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (η : k ⟶ l) (x : Marks.{u}.obj k)
      (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ b)
      (h' : markedNerveProj.app l (Marks.{u}.map η x) = finPointedNerve.{u}.map (θ ≫ η) b),
        C.map η (f θ x h) = f (θ ≫ η) (Marks.{u}.map η x) h') : (coproductOperad C).obj n :=
  ({ base := b
     sec := fun m a x => if h : markedNerveProj.app (op m) x = finPointedNerve.{u}.map a.op b then
       some (f a.op x h) else none
     isSome_sec_iff := fun m a x => by split_ifs with h <;> simp [h]
     p_sec := fun _ _ _ _ _ => rfl
     sec_map := fun m m' c a x s h => by
       split_ifs at h with e
       cases h
       have e' : markedNerveProj.app (op m') (Marks.{u}.map c.op x) =
           finPointedNerve.{u}.map (c ≫ a).op b := by
         rw [NatTrans.naturality_apply, e, op_comp, Functor.map_comp_apply]
       exact (dif_pos e').trans (congrArg some (hf a.op c.op x e e').symm) } :
    RelativeSections.Simplex markedNerveProj.{u} _ _ n.unop)

/-- The members of the family with given members. -/
theorem value_ofValues (b : finPointedNerve.{u}.obj n) (f) (hf) (θ : n ⟶ k) (x : Marks.{u}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ b) :
    value (C := C) (ofValues b f hf) θ x h = f θ x h :=
  Option.some_injective _ ((sec_eq_some (ofValues b f hf) θ x h).symm.trans (dif_pos h))

/-- A map acts on the members of families. -/
def map (g : C ⟶ D) : coproductOperad C ⟶ coproductOperad D where
  app n := ↾fun v => ({
    base := base v
    sec := fun m a x => (RelativeSections.Simplex.sec v m a x).map (g.app (op m))
    isSome_sec_iff := fun m a x => by
      rw [Option.isSome_map]; exact RelativeSections.Simplex.isSome_sec_iff v m a x
    p_sec := fun _ _ _ _ _ => rfl
    sec_map := fun m m' c a x s h => by
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [RelativeSections.Simplex.sec_map v m m' c a x t ht, Option.map_some,
        NatTrans.naturality_apply] } : RelativeSections.Simplex markedNerveProj.{u} _ _ n.unop)
  naturality _ _ _ := rfl

/-- The members of the image of a family. -/
theorem value_map_app (g : C ⟶ D) (v : (coproductOperad C).obj n) (θ : n ⟶ k) (x : Marks.{u}.obj k)
    (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v)) :
    value ((map g).app n v) θ x h = g.app k (value v θ x h) :=
  Option.some_injective _ ((sec_eq_some ((map g).app n v) θ x h).symm.trans
    (congrArg (Option.map (g.app k)) (sec_eq_some v θ x h)))

/-- A map of families lies over pointed finite sets. -/
theorem map_proj (g : C ⟶ D) : map g ≫ proj D = proj C :=
  rfl

/-- A composite acts on the members of families. -/
theorem map_comp {E : SSet.{u}} (f : C ⟶ D) (g : D ⟶ E) : map (f ≫ g) = map f ≫ map g :=
  NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun v =>
    ext (v := (map (f ≫ g)).app n v) (w := (map g).app n ((map f).app n v)) rfl
      fun k θ x e e' => (value_map_app (f ≫ g) v θ x e).trans
        ((value_map_app g ((map f).app n v) θ x e').trans
          (congrArg (g.app k) (value_map_app f v θ x e'))).symm)

/-- Families of objects keep pullbacks. -/
theorem isPullback_map {A B : SSet.{u}} {t : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {b : C ⟶ D}
    (sq : IsPullback t l r b) : IsPullback (map t) (map l) (map r) (map b) := by
  refine IsPullback.of_forall_isPullback_app fun n => (Types.isPullback_iff _ _ _ _).2
    ⟨?_, fun v w hvw => ?_, fun v w hvw => ?_⟩
  · exact congr_app ((map_comp t r).symm.trans ((congrArg map sq.w).trans (map_comp l b))) n
  · refine ext (v := v) (w := w) (congrArg (fun a : (coproductOperad B).obj n => base a) hvw.1)
      fun k θ x e e' => Types.ext_of_isPullback (sq.app k) ?_ ?_
    · exact (value_map_app t v θ x e).symm.trans ((value_congr hvw.1 θ x _ _).trans
        (value_map_app t w θ x e'))
    · exact (value_map_app l v θ x e).symm.trans ((value_congr hvw.2 θ x _ _).trans
        (value_map_app l w θ x e'))
  · have hb : base v = base w := congrArg (fun a : (coproductOperad D).obj n => base a) hvw
    have key : ∀ ⦃k : SimplexCategoryᵒᵖ⦄ (θ : n ⟶ k) (x : Marks.{u}.obj k)
        (h : markedNerveProj.app k x = finPointedNerve.{u}.map θ (base v)),
        ∃ s : A.obj k, t.app k s = value v θ x h ∧
          l.app k s = value w θ x (h.trans (congrArg _ hb)) := fun k θ x h =>
      Types.exists_of_isPullback (sq.app k) _ _ ((value_map_app r v θ x h).symm.trans
        ((value_congr hvw θ x _ _).trans (value_map_app b w θ x _)))
    choose f hf hf' using key
    refine ⟨ofValues (base v) f fun k m θ η x h h' => Types.ext_of_isPullback (sq.app m) ?_ ?_,
      ext (w := v) rfl fun k θ x e e' => ?_, ext (w := w) hb fun k θ x e e' => ?_⟩
    · rw [NatTrans.naturality_apply t η, hf, hf]
      exact map_value v θ η x h h'
    · rw [NatTrans.naturality_apply l η, hf', hf']
      exact map_value w θ η x _ _
    · exact (value_map_app t _ θ x e).trans
        ((congrArg (t.app k) (value_ofValues (base v) f _ θ x e)).trans (hf θ x e))
    · exact (value_map_app l _ θ x e).trans
        ((congrArg (l.app k) (value_ofValues (base v) f _ θ x e)).trans (hf' θ x e))

end SSet.coproductOperad

end
