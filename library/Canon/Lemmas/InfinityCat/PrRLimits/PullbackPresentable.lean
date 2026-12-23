import Canon.Lemmas.InfinityCat.LocalObjects.MappingSpace
import Canon.Lemmas.InfinityCat.LocalObjects.Presentable
import Canon.Lemmas.InfinityCat.Presentable.Reflective
import Canon.Lemmas.InfinityCat.PrLDuality.CocontinuousTerminalArrows
import Canon.Lemmas.InfinityCat.PrLLimits.PullbackFree
import Canon.Lemmas.InfinityCat.PresentableLimits.Limits
import Canon.Lemmas.InfinityCat.PrRLimits.LocalIffTerminal
import Canon.Lemmas.InfinityCat.PrRLimits.RightMapPullback
import Canon.Lemmas.InfinityCat.PrRLimits.TerminalSection

/-!
# Pullbacks of right adjoints between presentable infinity-categories

Let `f : C ⟶ D` and `f' : C ⟶ D'` preserve small colimits, all three being presentable.  The
strict pullback over `C` of the isofibrant models of their right adjoints, the terminal arrows,
consists of the local objects of the pullback of the comma objects for a small set of edges, so it
is presentable; its projections are morphisms of `PrR`, and a map into it is one exactly when
its two composites are (Lurie, *Higher topos theory*, Theorem 5.5.3.18).

## Main results

* `InfinityCat.isPullback_fullSubcomplex`: pullbacks of full parts are full parts of pullbacks.
* `InfinityCat.exists_isPullback_terminalPart`: the pullback in `PrR`.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The pullback of two full parts is the full part of the pullback on the vertices that lie in
both, with the restricted projections. -/
theorem exists_isPullback_fullSubcomplex_ι {M A A' B : SSet.{u}} {a : M ⟶ A} {b : M ⟶ A'} {g : A ⟶ B}
    {g' : A' ⟶ B} (sq : IsPullback a b g g') (U : Set (A _⦋0⦌)) (U' : Set (A' _⦋0⦌)) :
    ∃ (a₀ : (fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'} : SSet.{u}) ⟶
        (fullSubcomplex A U : SSet.{u}))
      (b₀ : (fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'} : SSet.{u}) ⟶
        (fullSubcomplex A' U' : SSet.{u})),
      IsPullback a₀ b₀ ((fullSubcomplex A U).ι ≫ g) ((fullSubcomplex A' U').ι ≫ g') ∧
        a₀ ≫ (fullSubcomplex A U).ι =
          (fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}).ι ≫ a ∧
        b₀ ≫ (fullSubcomplex A' U').ι =
          (fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}).ι ≫ b := by
  let P := fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}
  have hz : ∀ z : (P : SSet.{u}) _⦋0⦌, a.app _ z.1 ∈ U ∧ b.app _ z.1 ∈ U' := fun z =>
    (vertex_mem_fullSubcomplex_iff (P := {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'}) _).1 z.2
  have ha : Subcomplex.range (P.ι ≫ a) ≤ fullSubcomplex A U :=
    range_le_fullSubcomplex _ fun z => (hz z).1
  have hb : Subcomplex.range (P.ι ≫ b) ≤ fullSubcomplex A' U' :=
    range_le_fullSubcomplex _ fun z => (hz z).2
  refine ⟨Subcomplex.lift _ ha, Subcomplex.lift _ hb, ?_, Subcomplex.lift_ι _ _,
    Subcomplex.lift_ι _ _⟩
  refine IsPullback.of_isLimit' ⟨by simp only [Subcomplex.lift_ι_assoc, Category.assoc, sq.w]⟩
      (PullbackCone.IsLimit.mk _ (fun s => Subcomplex.lift
        (sq.lift (s.fst ≫ (fullSubcomplex A U).ι) (s.snd ≫ (fullSubcomplex A' U').ι)
          (by simpa only [Category.assoc] using s.condition))
        (range_le_fullSubcomplex _ fun y => ?_)) (fun s => ?_) (fun s => ?_)
        fun s m hm₁ hm₂ => ?_)
  · constructor
    · rw [← NatTrans.comp_app_apply, sq.lift_fst]
      exact (vertex_mem_fullSubcomplex_iff _).1 (s.fst.app _ y).2
    · rw [← NatTrans.comp_app_apply, sq.lift_snd]
      exact (vertex_mem_fullSubcomplex_iff _).1 (s.snd.app _ y).2
  · rw [← cancel_mono (fullSubcomplex A U).ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, sq.lift_fst]
  · rw [← cancel_mono (fullSubcomplex A' U').ι, Category.assoc, Subcomplex.lift_ι,
      Subcomplex.lift_ι_assoc, sq.lift_snd]
  · rw [← cancel_mono P.ι, Subcomplex.lift_ι]
    refine sq.hom_ext ?_ ?_
    · rw [sq.lift_fst, ← hm₁]
      simp only [Category.assoc, Subcomplex.lift_ι]
    · rw [sq.lift_snd, ← hm₂]
      simp only [Category.assoc, Subcomplex.lift_ι]

/-- The pullback of two full parts is the full part of the pullback on the vertices that lie in
both. -/
theorem isPullback_fullSubcomplex {M A A' B : SSet.{u}} {a : M ⟶ A} {b : M ⟶ A'} {g : A ⟶ B}
    {g' : A' ⟶ B} (sq : IsPullback a b g g') (U : Set (A _⦋0⦌)) (U' : Set (A' _⦋0⦌)) :
    ∃ (a₀ : (fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'} : SSet.{u}) ⟶
        (fullSubcomplex A U : SSet.{u}))
      (b₀ : (fullSubcomplex M {z | a.app _ z ∈ U ∧ b.app _ z ∈ U'} : SSet.{u}) ⟶
        (fullSubcomplex A' U' : SSet.{u})),
      IsPullback a₀ b₀ ((fullSubcomplex A U).ι ≫ g) ((fullSubcomplex A' U').ι ≫ g') :=
  let ⟨a₀, b₀, h, _⟩ := exists_isPullback_fullSubcomplex_ι sq U U'
  ⟨a₀, b₀, h⟩

variable {C D D' : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory D'] {f : C ⟶ D}
  {f' : C ⟶ D'}

/-- **A pullback of two right adjoints in `PrR`.** -/
theorem exists_isPullback_terminalPart (hC : IsPresentable.{w} C) (hD : IsPresentable.{w} D)
    (hD' : IsPresentable.{w} D') (hf : SSet.PreservesSmallColimits.{w} f)
    (hf' : SSet.PreservesSmallColimits.{w} f') :
    ∃ (P : SSet.{u}) (_ : Quasicategory P) (a : P ⟶ (terminalPart f : SSet.{u}))
      (b : P ⟶ (terminalPart f' : SSet.{u})),
      IsPullback a b ((terminalPart f).ι ≫ arrowsFrom.base f)
          ((terminalPart f').ι ≫ arrowsFrom.base f') ∧
        IsPresentable.{w} P ∧ IsRightMap.{w} a ∧ IsRightMap.{w} b ∧
        ∀ (Z : SSet.{u}) [Quasicategory Z] (z : Z ⟶ P),
          IsRightMap.{w} z ↔ IsRightMap.{w} (z ≫ a) ∧ IsRightMap.{w} (z ≫ b) := by
  have hex := hasTerminalArrows_of_preservesSmallColimits hC hD hf
  have hex' := hasTerminalArrows_of_preservesSmallColimits hC hD' hf'
  have : Quasicategory (arrowsFrom f) := (isIsofibration_base f).1
  have : Quasicategory (arrowsFrom f') := (isIsofibration_base f').1
  have sqM := IsPullback.of_hasPullback (arrowsFrom.base f) (arrowsFrom.base f')
  have : Quasicategory (pullback (arrowsFrom.base f) (arrowsFrom.base f')) :=
    ((isIsofibration_base f').of_isPullback sqM.flip).1
  have hM := isPresentable_of_isPullback (isIsofibration_base f') sqM
    (arrowsFrom.isPresentable hC hD hf) (arrowsFrom.isPresentable hC hD' hf')
    (hasSmallFillers_of_locallySmall hC.2.1)
    (arrowsFrom.cocontinuous hC.1 hD.1 hf).2.1 (arrowsFrom.cocontinuous hC.1 hD'.1 hf').2.1
    arrowsFrom.exists_isInitialOver_base arrowsFrom.exists_isInitialOver_base
  have hbot : ∀ n, Small.{w} (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := fun n =>
    have : IsEmpty (((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}).obj n) := ⟨fun z => z.2.elim⟩
    inferInstance
  have hfK := (preservesSmallColimits_iff f).1 hf
  have hfK' := (preservesSmallColimits_iff f').1 hf'
  obtain ⟨x₀, h₀, hf₀⟩ :=
    exists_isStronglyInitial_map (hC.hasColimitsOfShape hbot) (hfK _ hbot)
  obtain ⟨x₀', h₀', hf₀'⟩ :=
    exists_isStronglyInitial_map (hC.hasColimitsOfShape hbot) (hfK' _ hbot)
  obtain ⟨κ, G, -, hG, -, hgen⟩ := hC.2.2
  have hgen' : ∀ x, ∃ (U : SSet.{u}) (h : U ⊗ Δ[1] ⟶ C), (∀ d, Small.{w} (U.obj d)) ∧
      IsColimitCocone h x ∧ ∀ k, (ι₀ ≫ h).app _ k ∈ G := fun x => by
    obtain ⟨K, hK, p, c, -, hp, hc, rfl⟩ := hgen x
    exact ⟨K, coconeCylinder c, hK, isColimitCocone_of_sset hc,
      fun k => by rw [ι₀_coconeCylinder]; exact hp k⟩
  obtain ⟨S, hS, hST⟩ :=
    exists_testEdges_isOrth_iff_isTerminalArrow.{w} sqM h₀ hf₀ hex hfK G hgen'
  obtain ⟨S', hS', hST'⟩ :=
    exists_testEdges_isOrth_iff_isTerminalArrow.{w} sqM.flip h₀' hf₀' hex' hfK' G hgen'
  obtain ⟨a, b, sq⟩ := isPullback_fullSubcomplex sqM (terminalVertices f) (terminalVertices f')
  have hloc : {z | IsLocalObject (S ∪ S') z} =
      {z | (pullback.fst (arrowsFrom.base f) (arrowsFrom.base f')).app _ z ∈ terminalVertices f ∧
        (pullback.snd (arrowsFrom.base f) (arrowsFrom.base f')).app _ z ∈ terminalVertices f'} := by
    ext z
    refine (isLocalObject_iff_isOrth _ z).trans ?_
    simp only [Set.mem_union, or_imp, forall_and]
    exact and_congr (hST z) (hST' z)
  have hP := hM.fullSubcomplex_of_isLeftAdjoint
    (P := {z | IsLocalObject (S ∪ S') z}) (hM.exists_isLeftAdjoint_localSubcategory (S ∪ S'))
    (hM.isAccessibleFunctor_localSubcategory (S ∪ S'))
  have hQ := isPresentable_terminalPart.{w} hex hD
  have hQ' := isPresentable_terminalPart.{w} hex' hD'
  have hg := isIsofibration_terminalPart_base hex'
  have hr := isRightMap_terminalPart_base.{w} hex hC hD
  have hr' := isRightMap_terminalPart_base.{w} hex' hC hD'
  obtain ⟨ha, hb⟩ := isRightMap_fst_and_snd_of_isPullback.{w} hg sq hQ.1 hQ.hasSmallLimits hQ'.1
    hQ'.hasSmallLimits hr hr'
  exact ⟨_, inferInstance, a, b, sq, by simpa only [hloc] using hP, ha, hb, fun Z _ z =>
    isRightMap_iff_of_isPullback hg sq hQ.1 hQ.hasSmallLimits hQ'.1 hQ'.hasSmallLimits hr hr' z⟩

end InfinityCat
