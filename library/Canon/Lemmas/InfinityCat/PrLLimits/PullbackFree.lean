import Canon.Lemmas.InfinityCat.PrLLimits.ArrowsFromDetection
import Canon.Lemmas.InfinityCat.PrLLimits.InitialFamilies

/-!
# Pullbacks of presentable quasicategories along maps with left adjoints

In a pullback of cocomplete quasicategories along an isofibration and a map that both preserve
colimits of a shape, colimits of that shape are computed in the factors.  If moreover both maps
have vertices initial over them above every object, so do the projections, and the pullback of
presentable quasicategories is presentable.  The arrows out of the values of a cocontinuous
functor between presentable quasicategories are presentable, with cocontinuous projections to
the objects and to the targets that have such vertices (Lurie, *Higher topos theory*,
Proposition 5.5.3.13).

## Main results

* `InfinityCat.exists_isColimitCocone_of_preserves`
* `InfinityCat.isPresentable_of_isPullback`
* `InfinityCat.arrowsFrom.isPresentable`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A quasicategory with colimit cylinders of all small shapes is cocomplete. -/
theorem isCocomplete_of_hasColimitsOfShape {X : SSet.{u}} [Quasicategory X]
    (hX : ∀ (K : SSet.{u}), (∀ n, Small.{w} (K.obj n)) → HasColimitsOfShape K X) :
    SSet.IsCocomplete.{w} X := fun K hK p => by
  obtain ⟨h, x, hp, hh⟩ := hX K hK p
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := p) h x hp hh.1
  rw [← hc, ← hx] at hh
  exact ⟨c, hh.sset⟩

section Pullback

variable {P M C B K : SSet.{u}} [Quasicategory M] [Quasicategory C] [Quasicategory B]
  {a : P ⟶ M} {b : P ⟶ C} {f : M ⟶ B} {g : C ⟶ B}

omit [Quasicategory M] [Quasicategory C] in
/-- Colimits in a pullback along an isofibration of maps that preserve them are computed in the
factors. -/
theorem exists_isColimitCocone_of_preserves (hg : IsIsofibration g) (sq : IsPullback a b f g)
    (hM : HasColimitsOfShape K M) (hC : HasColimitsOfShape K C)
    (hf : PreservesColimitsOfShape K f) (hg' : PreservesColimitsOfShape K g) (p : K ⟶ P) :
    ∃ (h : K ⊗ Δ[1] ⟶ P) (x : P _⦋0⦌), ι₀ ≫ h = p ∧ IsColimitCocone h x ∧
      IsColimitCocone (h ≫ a) (a.app _ x) ∧ IsColimitCocone (h ≫ b) (b.app _ x) := by
  obtain ⟨h₁, x₁, hp₁, hh₁⟩ := hM (p ≫ a)
  obtain ⟨h₂, x₂, hp₂, hh₂⟩ := hC (p ≫ b)
  obtain ⟨h, x, hp, hh, ha, hxa, hb⟩ := exists_isColimitCocone_pullback hg sq p hp₁ hh₁
    (hf _ _ hh₁) hp₂ hh₂ (hg' _ _ hh₂)
  exact ⟨h, x, hp, hh, by rw [ha, hxa]; exact hh₁, hb⟩

/-- The projections of a pullback along an isofibration of cocontinuous maps preserve small
colimits, and the pullback has them. -/
theorem cocontinuous_of_isPullback [Quasicategory P] (hg : IsIsofibration g)
    (sq : IsPullback a b f g) (hM : SSet.IsCocomplete.{w} M) (hC : SSet.IsCocomplete.{w} C)
    (hf : SSet.PreservesSmallColimits.{w} f) (hg' : SSet.PreservesSmallColimits.{w} g) :
    SSet.IsCocomplete.{w} P ∧ SSet.PreservesSmallColimits.{w} a ∧
      SSet.PreservesSmallColimits.{w} b := by
  have key := fun (K : SSet.{u}) (hK : ∀ n, Small.{w} (K.obj n)) (p : K ⟶ P) =>
    exists_isColimitCocone_of_preserves hg sq (hasColimitsOfShape_of_isCocomplete hM hK)
      (hasColimitsOfShape_of_isCocomplete hC hK) ((preservesSmallColimits_iff f).1 hf K hK)
      ((preservesSmallColimits_iff g).1 hg' K hK) p
  refine ⟨isCocomplete_of_hasColimitsOfShape fun K hK p =>
    let ⟨h, x, hp, hh, _, _⟩ := key K hK p; ⟨h, x, hp, hh⟩, (preservesSmallColimits_iff a).2
    fun K hK => preservesColimitsOfShape_of_exists a fun p =>
      let ⟨h, x, hp, hh, ha, _⟩ := key K hK p; ⟨h, x, hp, hh, ha⟩,
    (preservesSmallColimits_iff b).2 fun K hK => preservesColimitsOfShape_of_exists b fun p =>
      let ⟨h, x, hp, hh, _, hb⟩ := key K hK p; ⟨h, x, hp, hh, hb⟩⟩

omit [Quasicategory M] [Quasicategory C] [Quasicategory B] in
/-- If every object of the target has a vertex initial over `g`, every object of the first factor
of a pullback along `g` has one over the projection. -/
theorem exists_isInitialOver_of_isPullback (sq : IsPullback a b f g)
    (hg : ∀ x, ∃ c, g.app _ c = x ∧ IsInitialOver g c) (m : M _⦋0⦌) :
    ∃ v, a.app _ v = m ∧ IsInitialOver a v := by
  obtain ⟨c, hc, hcg⟩ := hg (f.app _ m)
  let v : Δ[0] ⟶ P := sq.lift (SSet.yonedaEquiv.symm m) (SSet.yonedaEquiv.symm c)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, hc]))
  have hv : b.app _ (SSet.yonedaEquiv v) = c := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv v, ?_, IsInitialOver.of_isPullback sq (hv.symm ▸ hcg)⟩
  rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]

/-- **A pullback of presentable quasicategories along cocontinuous maps with left adjoints is
presentable.** -/
theorem isPresentable_of_isPullback [Quasicategory P] (hg : IsIsofibration g)
    (sq : IsPullback a b f g) (hM : IsPresentable.{w} M) (hC : IsPresentable.{w} C)
    (hB : HasSmallFillers.{w} B)
    (hf : SSet.PreservesSmallColimits.{w} f) (hg' : SSet.PreservesSmallColimits.{w} g)
    (hf₀ : ∀ x, ∃ m, f.app _ m = x ∧ IsInitialOver f m)
    (hg₀ : ∀ x, ∃ c, g.app _ c = x ∧ IsInitialOver g c) : IsPresentable.{w} P := by
  obtain ⟨hP, ha, hb⟩ := cocontinuous_of_isPullback hg sq hM.1 hC.1 hf hg'
  have := hg.2.2.1
  exact isPresentable_of_isInitialOver₂ hP
    (HasSmallFillers.of_isPullback sq (hasSmallFillers_of_locallySmall hM.2.1)
      (hasSmallFillers_of_locallySmall hC.2.1) hB)
    hM hC ha hb (exists_isInitialOver_of_isPullback sq hg₀)
    (exists_isInitialOver_of_isPullback sq.flip hf₀)
    fun _ _ e => IsInvertibleEdge.of_isPullback hg.2.2.1 sq e

end Pullback

namespace arrowsFrom

variable {C D : SSet.{u}} [Quasicategory C] [Quasicategory D] {F : C ⟶ D}

/-- The projections of the arrows out of the values of a cocontinuous functor preserve small
colimits, and the arrows have them. -/
theorem cocontinuous (hC : SSet.IsCocomplete.{w} C) (hD : SSet.IsCocomplete.{w} D)
    (hF : SSet.PreservesSmallColimits.{w} F) [Quasicategory (arrowsFrom F)] :
    SSet.IsCocomplete.{w} (arrowsFrom F) ∧ SSet.PreservesSmallColimits.{w} (base F) ∧
      SSet.PreservesSmallColimits.{w} (π F) := by
  have hF' := (preservesSmallColimits_iff F).1 hF
  refine ⟨isCocomplete_of_hasColimitsOfShape fun K hK p => ?_,
    (preservesSmallColimits_iff _).2 fun K hK => preservesColimitsOfShape_base (hF' K hK)
      (hasColimitsOfShape_of_isCocomplete hC hK) (hasColimitsOfShape_of_isCocomplete hD hK),
    (preservesSmallColimits_iff _).2 fun K hK => preservesColimitsOfShape_π (hF' K hK)
      (hasColimitsOfShape_of_isCocomplete hC hK) (hasColimitsOfShape_of_isCocomplete hD hK)⟩
  obtain ⟨h, x, hp, hh, -⟩ := exists_isColimitCocone (hF' K hK)
    (hasColimitsOfShape_of_isCocomplete hC hK) (hasColimitsOfShape_of_isCocomplete hD hK) p
  exact ⟨h, x, hp, hh⟩

omit [Quasicategory C] in
/-- Over every object of the source there is an arrow initial over it: the identity arrow. -/
theorem exists_isInitialOver_base (c : C _⦋0⦌) :
    ∃ v, (base F).app _ v = c ∧ IsInitialOver (base F) v :=
  ⟨(idArrow F).app _ c, congrArg (fun φ : C ⟶ C => φ.app _ c) idArrow_base,
    isInitialOver_base_idArrow c⟩

/-- Over every target there is an arrow initial over it, if the functor preserves small
colimits. -/
theorem exists_isInitialOver_π' (hC : SSet.IsCocomplete.{w} C)
    (hF : SSet.PreservesSmallColimits.{w} F) (x : D _⦋0⦌) :
    ∃ v, (π F).app _ v = x ∧ IsInitialOver (π F) v := by
  have : ∀ n, Small.{w} (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := fun n =>
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := ⟨fun z => z.2.elim⟩
    inferInstance
  obtain ⟨c, hc, hFc⟩ := exists_isStronglyInitial_map
    (hasColimitsOfShape_of_isCocomplete hC this) ((preservesSmallColimits_iff F).1 hF _ this)
  obtain ⟨v, -, hv, hvi⟩ := exists_isInitialOver_π hc hFc x
  exact ⟨v, hv, hvi⟩

/-- **The arrows out of the values of a cocontinuous functor of presentable quasicategories are
presentable.** -/
theorem isPresentable (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
    (hF : SSet.PreservesSmallColimits.{w} F) [Quasicategory (arrowsFrom F)] :
    IsPresentable.{w} (arrowsFrom F) := by
  obtain ⟨hP, hb, hp⟩ := cocontinuous hC.1 hD.1 hF
  exact isPresentable_of_isInitialOver₂ hP
    (hasSmallFillers (hasSmallFillers_of_locallySmall hC.2.1)
      (hasSmallFillers_of_locallySmall hD.2.1))
    hC hD hb hp exists_isInitialOver_base (exists_isInitialOver_π' hC.1 hF)
    fun _ _ e => isInvertibleEdge_of_base_π e

end arrowsFrom

end InfinityCat
