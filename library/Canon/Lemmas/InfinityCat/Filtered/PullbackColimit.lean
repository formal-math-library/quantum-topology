import Canon.Lemmas.InfinityCat.CompactObjects.EventuallyTrivial
import Canon.Lemmas.InfinityCat.Filtered.CompactCriterion
import Canon.Lemmas.InfinityCat.Filtered.ConePoints

/-!
# Filtered colimits commute with fibre products of left fibrations

Say that a left fibration takes a cocone on a filtered diagram to a colimit if its values over
the diagram are weakly equivalent to those over the whole cocone.  This holds if and only if the
paths over the cocone ending at each point over the apex are eventually trivial over the diagram.
In that form it passes to a pullback along a left fibration, as eventually trivial maps compose,
satisfy two out of three and are stable under base change.

See more: Lurie, *Higher topos theory*, Proposition 5.3.3.3.

## Main results

* `SSet.EventuallyTrivial.baseChange`: stability under base change.
* `SSet.Eventual.eventuallyTrivial_conePointsBase`,
  `SSet.Eventual.isWeakEquivalence_start_of_eventuallyTrivial`: the criterion.
* `SSet.Eventual.isPullback_conePointsMap`: pullbacks of families of paths.
* `SSet.Eventual.isWeakEquivalence_start_of_isPullback`: pullbacks of colimits are colimits.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen

namespace SSet

variable {E F E' F' K : SSet.{u}}

/-- The base change of an eventually trivial left fibration is eventually trivial. -/
theorem EventuallyTrivial.baseChange [Quasicategory K] {p : E ⟶ F} {π : F ⟶ K} {p' : E' ⟶ F'}
    {π' : F' ⟶ K} {g : E ⟶ E'} {f : F ⟶ F'} (sq : IsPullback g p p' f) (hfπ : f ≫ π' = π)
    (hp : leftFibrations p) (hπ : leftFibrations π) (hp' : leftFibrations p')
    (hπ' : leftFibrations π') (h : EventuallyTrivial p' π') : EventuallyTrivial p π := by
  intro n k u v hu hv
  obtain ⟨k', e, H₁, U₁, hH₁, hH₁₀, hU₁, hU₁₀, hs⟩ := h n k (u ≫ g) (v ≫ f)
    (by rw [Category.assoc, sq.w, reassoc_of% hu]) (by rw [Category.assoc, hfπ, hv])
  obtain ⟨H, U, hH, hH₀, hU, hU₀⟩ := exists_transports hp hπ hu hv e
  obtain ⟨w, hwi, hw⟩ := hs.transfer hp' hπ' (Edge.CompStruct.compId e) (H₂ := H ≫ f)
    (U₂ := U ≫ g) hH₁ (by rw [Category.assoc, hfπ, hH])
    (by rw [hH₁₀, reassoc_of% hH₀]) hU₁ (by rw [Category.assoc, sq.w, reassoc_of% hU])
    (by rw [hU₁₀, reassoc_of% hU₀])
  refine ⟨k', e, H, U, hH, hH₀, hU, hU₀, sq.lift w (ι₁ ≫ H) (by rw [hw, Category.assoc]),
    sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩
  · rw [Category.assoc, sq.lift_fst, hwi, Category.assoc]
  · rw [Category.assoc, sq.lift_snd, Category.assoc, hU, ι₁_comp_assoc]

namespace Eventual

/-- A left fibration is one over the product with the point. -/
theorem leftFibrations_lift_point {X : SSet.{u}} {π : X ⟶ K} (hπ : leftFibrations π) :
    leftFibrations (lift (stdSimplex.isTerminalObj₀.from X) π) := by
  have : IsIso (snd (Δ[0] : SSet.{u}) K) :=
    ⟨lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K), CartesianMonoidalCategory.hom_ext _ _
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp), lift_snd _ _⟩
  exact MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
    (IsPullback.of_horiz_isIso (fst := 𝟙 X) (g := snd (Δ[0] : SSet.{u}) K) ⟨by simp⟩) hπ

/-- The problems of an eventually trivial left fibration are solvable over the point. -/
theorem _root_.SSet.EventuallyTrivial.solvable {X : SSet.{u}} {π : X ⟶ K}
    (h : EventuallyTrivial π (𝟙 K)) {n : ℕ} (v : Δ[n] ⟶ (Δ[0] : SSet.{u})) (k : K _⦋0⦌)
    (u : (∂Δ[n] : SSet.{u}) ⟶ X) (hu : u ≫ π = const k) :
    Solvable (lift (stdSimplex.isTerminalObj₀.from X) π) ∂Δ[n].ι v k u := by
  obtain ⟨k', e, H, U, hH, -, hU, hU₀, w, hwi, hw⟩ :=
    h n k u (const k) (by rw [hu, comp_const]) (Category.comp_id _)
  rw [Category.comp_id] at hH
  rw [hH] at hU hw
  rw [whiskerRight_snd_assoc] at hU
  rw [Edge.ι₁_snd_toMap] at hw
  refine .step e U (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simpa using hU)) hU₀ ?_
  rw [← hwi]
  exact .base w (CartesianMonoidalCategory.hom_ext _ _
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simpa using hw))

/-- The solvable problems over the point are eventually solvable. -/
theorem Solvable.eventuallySolvable [Quasicategory K] {X : SSet.{u}} {π : X ⟶ K}
    (hπ : leftFibrations π) {M N : SSet.{u}} {i : M ⟶ N} [Mono i] {v : N ⟶ Δ[0]} {k : K _⦋0⦌}
    {u : M ⟶ X} (h : Solvable (lift (stdSimplex.isTerminalObj₀.from X) π) i v k u) :
    EventuallySolvable π (𝟙 K) i k u (const k) := by
  induction h with
  | @base k w hw =>
    refine EventuallySolvable.of_lift (Category.comp_id _) w ?_
    simpa using congrArg (· ≫ snd _ _) hw
  | @step k k' u e H hH h₀ hs ih =>
    have hu : u ≫ π = const k := by
      have h' : H ≫ π = snd _ _ ≫ e.toMap := by simpa using congrArg (· ≫ snd _ _) hH
      rw [← h₀, Category.assoc, h', Edge.ι₀_snd_toMap]
    exact EventuallySolvable.step hπ ((leftHornInclusions.{u}.rlp).id_mem K)
      (by rw [hu, comp_const]) (Category.comp_id _) e (H := snd _ _ ≫ e.toMap) (U := H)
      (Category.comp_id _) (Edge.ι₀_snd_toMap e _)
      (by rw [whiskerRight_snd_assoc]; simpa using congrArg (· ≫ snd _ _) hH) h₀
      (by rw [Edge.ι₁_snd_toMap]; exact ih)

variable {Y S : SSet.{u}} {p : Y ⟶ S} {h : K ⊗ Δ[1] ⟶ S}

/-- If a left fibration takes a cocone on a filtered diagram to a colimit, the paths over the
cocone ending at a point are eventually trivial over the diagram. -/
theorem eventuallyTrivial_conePointsBase [Quasicategory K] (hp : leftFibrations p)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (y : Y _⦋0⦌) (hend : ι₁ ≫ h = const (p.app _ y)) :
    EventuallyTrivial (conePointsBase p h y) (𝟙 K) := by
  intro n k u v hu hv
  rw [Category.comp_id] at hv
  subst hv
  let C := conePoints p h y
  have hC : HigherCat.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from C) := by
    refine CobordismProgram.isWeakEquivalence_of_sSet (isContractible_of_finite_eqvGen_homotopy
      fun A _ s => ?_)
    obtain ⟨k₁, H, hH₀, hH₁⟩ := hK A (s ≫ conePointsBase p h y)
    obtain ⟨k₂, m, -, hm⟩ := exists_eqvGen_homotopy_const_of_isWeakEquivalence (g := 𝟙 K) hp hK
      (by rwa [Category.comp_id]) hend s H hH₀ hH₁
    exact ⟨m, hm⟩
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  let q : C ⟶ Δ[0] ⊗ K := lift (stdSimplex.isTerminalObj₀.from C) (conePointsBase p h y)
  have hq : leftFibrations q := leftFibrations_lift_point (leftFibrations_conePointsBase hp hend)
  refine (solvable_of_isWeakEquivalence hq hK (by rwa [lift_fst]) (i := ∂Δ[n].ι)
    (v := stdSimplex.isTerminalObj₀.from _) ?_).eventuallySolvable
      (leftFibrations_conePointsBase hp hend)
  refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
  rw [Category.assoc, lift_snd, lift_snd, hu, comp_const]

/-- A left fibration whose paths over a cocone ending at each point over the apex are eventually
trivial over the filtered diagram takes the cocone to a colimit. -/
theorem isWeakEquivalence_start_of_eventuallyTrivial (hp : leftFibrations p) {x : S _⦋0⦌}
    (hx : ι₁ ≫ h = const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (ht : ∀ y : Y _⦋0⦌, p.app _ y = x → EventuallyTrivial (conePointsBase p h y) (𝟙 K)) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  let c : (Δ[0] : SSet.{u}) ⟶ S := const x
  let h₀ := snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h
  have hc : ι₁ ≫ h₀ = fst _ _ ≫ c := by rw [ι₁_comp_assoc, hx, comp_const, comp_const]
  have sq := isPullback_constEnd p hc
  have hF : IsPullback (pullback.fst p h₀) (pullback.snd p h₀) p h₀ := .of_hasPullback _ _
  have hz : leftFibrations (pullback.snd p h₀) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hF hp
  have : KanComplex (Δ[0] : SSet.{u}) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).2 inferInstance
  have := leftFibrations.fibration_of_kanComplex (q := pullback.snd p c)
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback p c) hp)
  have : KanComplex (pullback p c) :=
    (isFibrant_iff_of_isTerminal (pullback.snd p c) stdSimplex.isTerminalObj₀).2 inferInstance
  refine isWeakEquivalence_start_of_solvable hz sq hK fun d σ k u hu => ?_
  refine FibrewiseSolvable.solvable (leftFibrations_pathEnd sq hz) ?_ hu
  intro b M N _ i _ k u hu
  -- the problem among the paths ending at the point `y`
  let y := (pullback.fst p c).app _ b
  have hy : p.app _ y = x := by
    have := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := p) (g := c))
      _) b
    simpa [c] using this
  have hend : ι₁ ≫ h = const (p.app _ y) := by rw [hy, hx]
  let C := conePoints p h y
  let q : C ⟶ Δ[0] ⊗ K := lift (stdSimplex.isTerminalObj₀.from C) (conePointsBase p h y)
  have hq : leftFibrations q := leftFibrations_lift_point (leftFibrations_conePointsBase hp hend)
  have hfst : u ≫ pathEnd _ sq ≫ fst _ K = const b := pathEnd_fst_eq_const sq hu
  let s : M ⟶ C :=
    pushPoints (g := 𝟙 K) (h' := h) (by rwa [Category.comp_id]) sq (constEnd_fst p hc) u hfst
  have hsb : s ≫ conePointsBase p h y = u ≫ pathBase (pullback.snd p h₀) ≫ snd _ K :=
    (conePointsMk_base _ _ _ _).trans (by rw [Category.comp_id])
  have hs : s ≫ conePointsBase p h y = const k := by
    rw [hsb, ← pathEnd_base sq, Category.assoc, reassoc_of% hu]
    simp
  have hsolv : Solvable q i (stdSimplex.isTerminalObj₀.from N) k s :=
    solvable_of_cells hq (fun n σ k' s' hs' => by
      rw [show σ = stdSimplex.isTerminalObj₀.from _ from stdSimplex.isTerminalObj₀.hom_ext _ _]
      exact (ht y hy).solvable _ k' s' (by simpa [q] using congrArg (· ≫ snd _ _) hs'))
      (CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simpa [q] using hs))
  -- families of paths ending at `y` as families of paths in the pullback
  have hL : ∀ {A : SSet.{u}} (f : A ⟶ conePoints p h y),
      conePointsEval f ≫ p = lift (const (yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))))
        (f ≫ conePointsBase p h y) ▷ Δ[1] ≫ h₀ := fun f => by
    rw [conePointsEval_comp, ← comp_whiskerRight_assoc, lift_snd]
  let L {A : SSet.{u}} (f : A ⟶ conePoints p h y) : A ⟶ pathSpace (pullback.snd p h₀) :=
    pathMk (pullback.lift (conePointsEval f) _ (hL f)) _ (pullback.lift_snd _ _ _)
  have hLn : ∀ {A A' : SSet.{u}} (a : A' ⟶ A) (f : A ⟶ conePoints p h y),
      a ≫ L f = L (a ≫ f) := fun a f => by
    refine path_hom_ext ?_ ?_
    · rw [← pathEval_naturality, pathEval_pathMk, pathEval_pathMk]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, conePointsEval_naturality]
      · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, ← comp_whiskerRight,
          comp_lift, comp_const, Category.assoc]
    · rw [Category.assoc, pathMk_base, pathMk_base, comp_lift, comp_const, Category.assoc]
  have hLq : ∀ {A : SSet.{u}} (f : A ⟶ conePoints p h y),
      L f ≫ pathEnd _ sq = lift (const b) (f ≫ conePointsBase p h y) := fun f => by
    apply sq.hom_ext
    · rw [Category.assoc, pathEnd_comp, pathEval_pathMk]
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, ι₁_conePointsEval, Category.assoc, constEnd_fst,
          lift_fst_assoc, const_comp]
      · rw [Category.assoc, pullback.lift_snd, ι₁_comp, Category.assoc, sq.w,
          lift_whiskerRight_assoc, const_comp]
        congr 2
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [Category.assoc, pathEnd_base, pathMk_base, lift_whiskerRight]
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp)
  have hs₀ : L s = u := by
    refine path_hom_ext ?_ ?_
    · rw [pathEval_pathMk]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        exact conePointsEval_mk _ _ _ _
      · rw [pullback.lift_snd, pathEval_comp]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
        rw [lift_snd, hsb, Category.assoc]
    · rw [pathMk_base]
      refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
      rw [lift_snd, hsb, Category.assoc]
  rw [← hs₀]
  clear_value s
  clear hu hs hsb hs₀ hfst
  induction hsolv with
  | @base k w hw =>
    rw [← hLn]
    refine .base _ ?_
    rw [hLq, show w ≫ conePointsBase p h y = const k by simpa [q] using congrArg (· ≫ snd _ _) hw]
  | @step k k' s e H hH h₀ _ ih =>
    refine .step e (L H) ?_ (by rw [hLn, h₀]) (by rw [hLn]; exact ih)
    rw [hLq, comp_const, comp_const,
      show H ≫ conePointsBase p h y = snd _ _ ≫ e.toMap by
        simpa [q] using congrArg (· ≫ snd _ _) hH]

section Maps

variable {Y' : SSet.{u}} {p' : Y' ⟶ S} (a : Y ⟶ Y') (ha : a ≫ p' = p) {y : Y _⦋0⦌}
  {z : Y' _⦋0⦌} (hz : a.app _ y = z)

/-- A map over the base takes families of paths over a cocone ending at `y` to families of paths
ending at the image of `y`. -/
noncomputable def conePointsMap : conePoints p h y ⟶ conePoints p' h z :=
  conePointsMk (conePointsEval (𝟙 _) ≫ a) (conePointsBase p h y)
    (by rw [Category.assoc, ha, conePointsEval_comp, Category.id_comp])
    (by rw [← Category.assoc, ι₁_conePointsEval, const_comp, hz])


/-- The image of a family of paths evaluates to the image of its homotopy. -/
lemma conePointsEval_map {A : SSet.{u}} (f : A ⟶ conePoints p h y) :
    conePointsEval (f ≫ conePointsMap a ha hz) = conePointsEval f ≫ a := by
  rw [← conePointsEval_naturality, conePointsMap, conePointsEval_mk, ← Category.assoc,
    conePointsEval_naturality, Category.comp_id]

/-- The image of a family of paths lies over the same vertices. -/
@[reassoc]
lemma conePointsMap_base :
    conePointsMap a ha hz ≫ conePointsBase p' h z = conePointsBase p h y :=
  conePointsMk_base _ _ _ _

/-- A left fibration over the base gives a left fibration on the paths over a cocone. -/
theorem leftFibrations_conePointsMap (hl : leftFibrations a) :
    leftFibrations (conePointsMap (h := h) a ha hz) := by
  intro A A' j hj
  refine ⟨fun {r b} sq' ↦ ⟨⟨?_⟩⟩⟩
  refine Classical.choice ?_
  let v₁ : Δ[0] ⟶ (Δ[1] : SSet.{u}) := const (stdSimplex.obj₀Equiv.symm 1)
  have : Mono v₁ := mono_of_mono_fac (show v₁ ≫ stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from
    stdSimplex.isTerminalObj₀.hom_ext _ _)
  have ev : ∀ T : SSet.{u}, T ◁ v₁ = fst _ _ ≫ ι₁ := fun T ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · rw [whiskerLeft_fst, Category.assoc, ι₁_fst, Category.comp_id]
    · rw [whiskerLeft_snd, Category.assoc, ι₁_snd, comp_const, comp_const]
  have hr : conePointsEval r ≫ a = j ▷ Δ[1] ≫ conePointsEval b := by
    rw [← conePointsEval_map a ha hz, sq'.w, conePointsEval_naturality]
  obtain ⟨L, hL, hLu, hL₁⟩ := hl.exists_lift_pushoutProduct j v₁
    (leftAnodyne_pushoutObjObjι' _ (leftHornInclusions_le_leftAnodyne _ hj))
    (conePointsEval b) (conePointsEval r) (fst _ _ ≫ const y) hr
    (by rw [ev, Category.assoc, Category.assoc, const_comp, hz, ι₁_conePointsEval])
    (by rw [ev, whiskerRight_fst_assoc, Category.assoc, ι₁_conePointsEval, comp_const,
      comp_const])
  have hL₁' : ι₁ ≫ L = const y := by
    have h' := congrArg (lift (𝟙 A') (stdSimplex.isTerminalObj₀.from A') ≫ ·) hL₁
    rwa [ev, Category.assoc, lift_fst_assoc, Category.id_comp, lift_fst_assoc,
      Category.id_comp] at h'
  have hLp : L ≫ p = (b ≫ conePointsBase p' h z) ▷ Δ[1] ≫ h := by
    rw [← ha, reassoc_of% hL, conePointsEval_comp]
  refine ⟨⟨conePointsMk L (b ≫ conePointsBase p' h z) hLp hL₁', ?_, ?_⟩⟩
  · refine conePoints_hom_ext ?_ ?_
    · rw [← conePointsEval_naturality, conePointsEval_mk, hLu]
    · rw [Category.assoc, conePointsMk_base, ← reassoc_of% sq'.w, conePointsMap_base]
  · refine conePoints_hom_ext ?_ ?_
    · rw [conePointsEval_map, conePointsEval_mk, hL]
    · rw [Category.assoc, conePointsMap_base, conePointsMk_base]

end Maps

/-- A pullback of maps over the base gives a pullback of families of paths over a cocone. -/
theorem isPullback_conePointsMap {Y₁ Y₂ Y₃ : SSet.{u}} {p₁ : Y₁ ⟶ S} {p₂ : Y₂ ⟶ S} {p₃ : Y₃ ⟶ S}
    {α : Y ⟶ Y₁} {β : Y ⟶ Y₂} {a : Y₁ ⟶ Y₃} {b : Y₂ ⟶ Y₃} (sq : IsPullback α β a b)
    (ha : a ≫ p₃ = p₁) (hb : b ≫ p₃ = p₂) (hα : α ≫ p₁ = p) (hβ : β ≫ p₂ = p) {y : Y _⦋0⦌}
    {y₁ : Y₁ _⦋0⦌} {y₂ : Y₂ _⦋0⦌} {z : Y₃ _⦋0⦌} (hy₁ : α.app _ y = y₁) (hy₂ : β.app _ y = y₂)
    (hz₁ : a.app _ y₁ = z) (hz₂ : b.app _ y₂ = z) :
    IsPullback (conePointsMap (h := h) α hα hy₁) (conePointsMap (h := h) β hβ hy₂)
      (conePointsMap a ha hz₁) (conePointsMap b hb hz₂) := by
  have w : CommSq (conePointsMap (h := h) α hα hy₁) (conePointsMap (h := h) β hβ hy₂)
      (conePointsMap a ha hz₁) (conePointsMap b hb hz₂) := ⟨conePoints_hom_ext
    (by rw [conePointsEval_map, conePointsEval_map, ← Category.id_comp (conePointsMap α hα hy₁),
      conePointsEval_map, ← Category.id_comp (conePointsMap β hβ hy₂), conePointsEval_map,
      Category.assoc, Category.assoc, sq.w])
    (by rw [Category.assoc, conePointsMap_base, Category.assoc, conePointsMap_base,
      conePointsMap_base, conePointsMap_base])⟩
  refine ⟨w, ⟨PullbackCone.IsLimit.mk _ (fun s => conePointsMk
    (sq.lift (conePointsEval s.fst) (conePointsEval s.snd) ?_)
    (s.snd ≫ conePointsBase p₂ h _) ?_ ?_) (fun s => ?_) (fun s => ?_)
    fun s m h₁ h₂ => ?_⟩⟩
  · rw [← conePointsEval_map a ha hz₁, ← conePointsEval_map b hb hz₂, s.condition]
  · rw [← hβ, sq.lift_snd_assoc, conePointsEval_comp]
  · apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, ι₁_conePointsEval, const_comp, hy₁]
    · rw [Category.assoc, sq.lift_snd, ι₁_conePointsEval, const_comp, hy₂]
  · refine conePoints_hom_ext (by rw [conePointsEval_map, conePointsEval_mk, sq.lift_fst]) ?_
    rw [Category.assoc, conePointsMap_base, conePointsMk_base]
    have hc := congrArg (· ≫ conePointsBase p₃ h _) s.condition
    simp only [Category.assoc, conePointsMap_base] at hc
    exact hc.symm
  · refine conePoints_hom_ext (by rw [conePointsEval_map, conePointsEval_mk, sq.lift_snd]) ?_
    rw [Category.assoc, conePointsMap_base, conePointsMk_base]
  · refine conePoints_hom_ext (sq.hom_ext ?_ ?_) ?_
    · rw [conePointsEval_mk, sq.lift_fst, ← conePointsEval_map α hα hy₁, h₁]
    · rw [conePointsEval_mk, sq.lift_snd, ← conePointsEval_map β hβ hy₂, h₂]
    · rw [conePointsMk_base, ← h₂, Category.assoc, conePointsMap_base]

/-- **Filtered colimits commute with pullbacks.**  A pullback of left fibrations over a base,
along a left fibration, takes a cocone on a filtered diagram to a colimit if the three given
left fibrations do. -/
theorem isWeakEquivalence_start_of_isPullback [Quasicategory K] {Y₁ Y₂ Y₃ : SSet.{u}}
    {p₁ : Y₁ ⟶ S} {p₂ : Y₂ ⟶ S} {p₃ : Y₃ ⟶ S} {α : Y ⟶ Y₁} {β : Y ⟶ Y₂} {a : Y₁ ⟶ Y₃}
    {b : Y₂ ⟶ Y₃} (sq : IsPullback α β a b) (ha : a ≫ p₃ = p₁) (hb : b ≫ p₃ = p₂)
    (hβ : β ≫ p₂ = p) (hal : leftFibrations a) (hp₂ : leftFibrations p₂)
    (hp₃ : leftFibrations p₃) {x : S _⦋0⦌} (hx : ι₁ ≫ h = const x)
    (hK : ∀ (A : SSet.{u}) [A.Finite] (s : A ⟶ K), ∃ (v : K _⦋0⦌) (H : A ⊗ Δ[1] ⟶ K),
      ι₀ ≫ H = s ∧ ι₁ ≫ H = const v)
    (h₁ : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p₁ (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (h₂ : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p₂ (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀))
    (h₃ : HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p₃ (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (pullback.snd p (snd (Δ[0] : SSet.{u}) K ▷ Δ[1] ≫ h)) ι₀) := by
  have hp₁ : leftFibrations p₁ := ha ▸ hal.comp hp₃
  have hα : α ≫ p₁ = p := by rw [← ha, reassoc_of% sq.w, hb, hβ]
  have hβl : leftFibrations β := MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) sq hal
  have hp : leftFibrations p := hβ ▸ hβl.comp hp₂
  refine isWeakEquivalence_start_of_eventuallyTrivial hp hx hK fun y hy => ?_
  have hy₁ : p₁.app _ (α.app _ y) = x := by rw [← hy, ← hα]; rfl
  have hy₂ : p₂.app _ (β.app _ y) = x := by rw [← hy, ← hβ]; rfl
  have hy₃ : p₃.app _ (a.app _ (α.app _ y)) = x := by rw [← hy₁, ← ha]; rfl
  have hy' : b.app _ (β.app _ y) = a.app _ (α.app _ y) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w _) y).symm
  let A := conePointsMap (h := h) a ha (y := α.app _ y) rfl
  let β' := conePointsMap (h := h) β hβ (y := y) rfl
  have hsq := isPullback_conePointsMap (h := h) sq ha hb hα hβ (y := y) rfl rfl rfl hy'
  have hend : ∀ {T : SSet.{u}} {q : T ⟶ S} (t : T _⦋0⦌), q.app _ t = x →
      ι₁ ≫ h = const (q.app _ t) := fun t ht => by rw [ht, hx]
  have hπ₂ := leftFibrations_conePointsBase (h := h) hp₂ (hend _ hy₂)
  have hπ₃ := leftFibrations_conePointsBase (h := h) hp₃ (hend _ hy₃)
  have hAl : leftFibrations A := leftFibrations_conePointsMap a ha _ hal
  have tA : EventuallyTrivial A (conePointsBase p₃ h _) := by
    refine EventuallyTrivial.of_comp hAl hπ₃ ?_
      (eventuallyTrivial_conePointsBase hp₃ hK h₃ _ (hend _ hy₃))
    rw [conePointsMap_base]
    exact eventuallyTrivial_conePointsBase hp₁ hK h₁ _ (hend _ hy₁)
  have hβ'l : leftFibrations β' :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) hsq hAl
  have tβ : EventuallyTrivial β' (conePointsBase p₂ h _) :=
    tA.baseChange hsq (conePointsMap_base _ _ _) hβ'l hπ₂ hAl hπ₃
  rw [← conePointsMap_base β hβ (y := y) rfl]
  exact EventuallyTrivial.comp hβ'l hπ₂ ((leftHornInclusions.{u}.rlp).id_mem K)
    (by rwa [Category.comp_id]) (eventuallyTrivial_conePointsBase hp₂ hK h₂ _ (hend _ hy₂))

end Eventual

end SSet
