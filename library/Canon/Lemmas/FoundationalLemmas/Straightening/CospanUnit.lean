import Canon.AlgebraicTopology.Quasicategory.Straightening

/-!
# The identity cospan is a unit for composition up to homotopy equivalence

Composing with an identity cospan glues on a cylinder, which retracts onto the other cospan.

## Main results

* `exists_homotopyEquiv_id_comp`: `id ∘ T ≃ T`, compatibly with both legs.
* `exists_homotopyEquiv_comp_id`: `T ∘ id ≃ T`, compatibly with both legs.
-/

universe u

open CategoryTheory Topology
open scoped unitInterval

noncomputable section

namespace FoundationalLemmas.Straightening

open BordSpaces

variable {U V : TopCat.{u}} (T : Cospan U V)

/-- The retraction of `id ∘ T`, a mapping cylinder of `T.left`, onto `T`. -/
def leftUnitRetraction : C(((Cospan.id U).comp T).apex, T.apex) :=
  ⟨Quot.lift (Sum.elim (fun u : U => T.left u) (Sum.elim (fun p : U × I => T.left p.1) id))
      (by rintro a b ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl),
    continuous_quot_lift _ (T.left.continuous.sumElim
      ((T.left.continuous.comp continuous_fst).sumElim continuous_id))⟩

/-- The inclusion of `T` into `id ∘ T`. -/
def leftUnitInclusion : C(T.apex, ((Cospan.id U).comp T).apex) :=
  ⟨fun x => Quot.mk _ (.inr (.inr x)),
    continuous_quot_mk.comp (continuous_inr.comp continuous_inr)⟩

/-- Pushing the cylinder to its far end deforms `id ∘ T` onto `T`. -/
theorem leftUnit_homotopic :
    ((leftUnitInclusion T).comp (leftUnitRetraction T)).Homotopic
      (ContinuousMap.id ((Cospan.id U).comp T).apex) := by
  let F : ((Cospan.id U).comp T).apex × I → ((Cospan.id U).comp T).apex :=
    fun z => Quot.lift
      (fun a : U ⊕ (U × I) ⊕ T.apex => (Quot.mk _ (Sum.elim
        (fun u : U => .inr (.inl (u, z.2)))
        (Sum.elim (fun p : U × I => .inr (.inl (p.1, max p.2 z.2))) fun x => .inr (.inr x)) a) :
          ((Cospan.id U).comp T).apex))
      (by
        rintro a b ⟨u, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact congrArg (fun t => (Quot.mk _ (.inr (.inl (u, t))) :
            ((Cospan.id U).comp T).apex)) (max_eq_right unitInterval.nonneg')
        · exact (congrArg (fun t => (Quot.mk _ (.inr (.inl (u, t))) :
            ((Cospan.id U).comp T).apex)) (max_eq_left unitInterval.le_one')).trans
            (Quot.sound ⟨u, Or.inr ⟨rfl, rfl⟩⟩)) z.1
  have hF : Continuous F := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    refine continuous_quot_mk.comp ?_
    have h : Continuous fun w : (U ⊕ (U × I) ⊕ T.apex) × I => (Sum.elim
        (fun p : U × I => (Sum.inr (Sum.inl (p.1, p.2)) : U ⊕ (U × I) ⊕ T.apex))
        (Sum.elim (fun p : (U × I) × I => Sum.inr (Sum.inl (p.1.1, max p.1.2 p.2)))
          fun p : T.apex × I => Sum.inr (Sum.inr p.1)) ∘
        (Sum.map id (Homeomorph.sumProdDistrib (X := U × I) (Y := T.apex) (Z := I))))
        (Homeomorph.sumProdDistrib w) := by
      refine (Continuous.comp ?_ (continuous_id.sumMap Homeomorph.sumProdDistrib.continuous)).comp
        Homeomorph.sumProdDistrib.continuous
      exact (continuous_inr.comp (continuous_inl.comp continuous_id)).sumElim
        ((continuous_inr.comp (continuous_inl.comp ((continuous_fst.comp continuous_fst).prodMk
          (((continuous_snd.comp continuous_fst).max continuous_snd))))).sumElim
          (continuous_inr.comp (continuous_inr.comp continuous_fst)))
    exact h.congr fun w => by rcases w with ⟨u | p | x, s⟩ <;> rfl
  refine (ContinuousMap.Homotopic.symm ⟨{
    toFun := fun z => F (z.2, z.1)
    continuous_toFun := hF.comp continuous_swap
    map_zero_left := ?_
    map_one_left := ?_ }⟩)
  · refine Quot.ind ?_
    rintro (u | ⟨u, t⟩ | x)
    · exact Quot.sound ⟨u, Or.inl ⟨rfl, rfl⟩⟩
    · exact congrArg (fun t => (Quot.mk _ (.inr (.inl (u, t))) :
        ((Cospan.id U).comp T).apex)) (max_eq_left unitInterval.nonneg')
    · rfl
  · refine Quot.ind ?_
    rintro (u | ⟨u, t⟩ | x)
    · exact Quot.sound ⟨u, Or.inr ⟨rfl, rfl⟩⟩
    · exact (congrArg (fun t => (Quot.mk _ (.inr (.inl (u, t))) :
        ((Cospan.id U).comp T).apex)) (max_eq_right unitInterval.le_one')).trans
        (Quot.sound ⟨u, Or.inr ⟨rfl, rfl⟩⟩)
    · rfl

/-- `id ∘ T ≃ T`, compatibly with both legs. -/
theorem exists_homotopyEquiv_id_comp :
    ∃ e : ContinuousMap.HomotopyEquiv ((Cospan.id U).comp T).apex T.apex,
      e.toFun.comp ((Cospan.id U).comp T).left = T.left ∧
        e.toFun.comp ((Cospan.id U).comp T).right = T.right :=
  ⟨⟨leftUnitRetraction T, leftUnitInclusion T, leftUnit_homotopic T,
      ContinuousMap.Homotopic.refl _⟩, rfl, rfl⟩

/-- The retraction of `T ∘ id`, a mapping cylinder of `T.right`, onto `T`. -/
def rightUnitRetraction : C((T.comp (Cospan.id V)).apex, T.apex) :=
  ⟨Quot.lift (Sum.elim id (Sum.elim (fun p : V × I => T.right p.1) fun v : V => T.right v))
      (by rintro a b ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> rfl),
    continuous_quot_lift _ (continuous_id.sumElim
      ((T.right.continuous.comp continuous_fst).sumElim T.right.continuous))⟩

/-- The inclusion of `T` into `T ∘ id`. -/
def rightUnitInclusion : C(T.apex, (T.comp (Cospan.id V)).apex) :=
  ⟨fun x => Quot.mk _ (.inl x), continuous_quot_mk.comp continuous_inl⟩

/-- Pushing the cylinder to its near end deforms `T ∘ id` onto `T`. -/
theorem rightUnit_homotopic :
    ((rightUnitInclusion T).comp (rightUnitRetraction T)).Homotopic
      (ContinuousMap.id (T.comp (Cospan.id V)).apex) := by
  let F : (T.comp (Cospan.id V)).apex × I → (T.comp (Cospan.id V)).apex :=
    fun z => Quot.lift
      (fun a : T.apex ⊕ (V × I) ⊕ V => (Quot.mk _ (Sum.elim
        (fun x => .inl x)
        (Sum.elim (fun p : V × I => .inr (.inl (p.1, min p.2 z.2)))
          fun v : V => .inr (.inl (v, z.2))) a) : (T.comp (Cospan.id V)).apex))
      (by
        rintro a b ⟨v, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact (congrArg (fun t => (Quot.mk _ (.inr (.inl (v, t))) :
            (T.comp (Cospan.id V)).apex)) (min_eq_left unitInterval.nonneg')).trans
            (Quot.sound ⟨v, Or.inl ⟨rfl, rfl⟩⟩)
        · exact congrArg (fun t => (Quot.mk _ (.inr (.inl (v, t))) :
            (T.comp (Cospan.id V)).apex)) (min_eq_right unitInterval.le_one')) z.1
  have hF : Continuous F := by
    refine isQuotientMap_quot_mk.continuous_lift_prod_left ?_
    refine continuous_quot_mk.comp ?_
    have h : Continuous fun w : (T.apex ⊕ (V × I) ⊕ V) × I => (Sum.elim
        (fun p : T.apex × I => (Sum.inl p.1 : T.apex ⊕ (V × I) ⊕ V))
        (Sum.elim (fun p : (V × I) × I => Sum.inr (Sum.inl (p.1.1, min p.1.2 p.2)))
          fun p : V × I => Sum.inr (Sum.inl (p.1, p.2))) ∘
        (Sum.map id (Homeomorph.sumProdDistrib (X := V × I) (Y := V) (Z := I))))
        (Homeomorph.sumProdDistrib w) := by
      refine (Continuous.comp ?_ (continuous_id.sumMap Homeomorph.sumProdDistrib.continuous)).comp
        Homeomorph.sumProdDistrib.continuous
      exact (continuous_inl.comp continuous_fst).sumElim
        ((continuous_inr.comp (continuous_inl.comp ((continuous_fst.comp continuous_fst).prodMk
          (((continuous_snd.comp continuous_fst).min continuous_snd))))).sumElim
          (continuous_inr.comp (continuous_inl.comp continuous_id)))
    exact h.congr fun w => by rcases w with ⟨x | p | v, s⟩ <;> rfl
  exact ⟨{
    toFun := fun z => F (z.2, z.1)
    continuous_toFun := hF.comp continuous_swap
    map_zero_left := Quot.ind (by
      rintro (x | ⟨v, t⟩ | v)
      · rfl
      · exact (congrArg (fun t => (Quot.mk _ (.inr (.inl (v, t))) :
          (T.comp (Cospan.id V)).apex)) (min_eq_right unitInterval.nonneg')).trans
          (Quot.sound ⟨v, Or.inl ⟨rfl, rfl⟩⟩)
      · exact Quot.sound ⟨v, Or.inl ⟨rfl, rfl⟩⟩)
    map_one_left := Quot.ind (by
      rintro (x | ⟨v, t⟩ | v)
      · rfl
      · exact congrArg (fun t => (Quot.mk _ (.inr (.inl (v, t))) :
          (T.comp (Cospan.id V)).apex)) (min_eq_left unitInterval.le_one')
      · exact Quot.sound ⟨v, Or.inr ⟨rfl, rfl⟩⟩) }⟩

/-- `T ∘ id ≃ T`, compatibly with both legs. -/
theorem exists_homotopyEquiv_comp_id :
    ∃ e : ContinuousMap.HomotopyEquiv (T.comp (Cospan.id V)).apex T.apex,
      e.toFun.comp (T.comp (Cospan.id V)).left = T.left ∧
        e.toFun.comp (T.comp (Cospan.id V)).right = T.right :=
  ⟨⟨rightUnitRetraction T, rightUnitInclusion T, rightUnit_homotopic T,
      ContinuousMap.Homotopic.refl _⟩, rfl, rfl⟩

end FoundationalLemmas.Straightening
