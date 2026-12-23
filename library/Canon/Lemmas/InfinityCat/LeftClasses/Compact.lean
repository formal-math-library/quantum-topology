import Canon.Lemmas.InfinityCat.CompactObjects.StableCriterion
import Canon.Lemmas.InfinityCat.CompactObjects.SuspensionCompact
import Canon.Lemmas.InfinityCat.Generation.DiscreteCoproducts
import Canon.Lemmas.InfinityCat.Limits.PushoutSquareFactor
import Canon.Lemmas.InfinityCat.LeftClasses.FiniteKill
import Canon.Lemmas.InfinityCat.LeftClasses.Suspension
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject

/-!
# Compact objects of stable ∞-categories by finite support

In a cocomplete stable ∞-category an object is compact as soon as, in the homotopy category, it
meets coproducts finitely and lifts along every map whose cofibres kill it: then morphisms out of
it into a filtered colimit factor through a value, and one that dies in the colimit dies at a
later value (Lurie, *Higher algebra*, Proposition 1.4.4.1).

## Main results

* `InfinityCat.isCardinalCompact_aleph0_of_meetsFinitely`: the criterion.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

open LeftClass (MeetsFinitely LiftsAlong HasWeakKernels)

variable {C : SSet.{u}} [Quasicategory C]

/-- A cocomplete quasicategory has strongly initial cocones on small diagrams. -/
theorem exists_isStronglyInitial_of_isCocomplete (hC : SSet.IsCocomplete.{w} C) (K : SSet.{u})
    [∀ n, Small.{w} (K.obj n)] (p : K ⟶ C) : ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c := by
  obtain ⟨c, hc⟩ := hC K (fun n => inferInstance) p
  exact ⟨_, (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ (ι₀_coconeCylinder c)
    (ι₁_coconeCylinder c)).1 (isColimitCocone_of_sset hc)⟩

/-- **Compactness by finite support.**  In a cocomplete stable ∞-category an object that meets
coproducts finitely and lifts along maps in the homotopy category is compact. -/
theorem isCardinalCompact_aleph0_of_meetsFinitely [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)]
    [HasZeroMorphisms ((truncation 2).obj C).HomotopyCategory] (hC : IsStableCategory C)
    (hcoc : SSet.IsCocomplete.{w} C) {x : C _⦋0⦌} (hX : MeetsFinitely.{w} (LeftClass.hoObj x))
    (hX' : LiftsAlong (LeftClass.hoObj x)) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x := by
  have hcolim := fun (K : SSet.{u}) [∀ n, Small.{w} (K.obj n)] (p : K ⟶ C) =>
    exists_isStronglyInitial_of_isCocomplete hcoc K p
  have := DiscreteDiagram.hasCoproducts hcoc
  have hcoprod : ∀ (J : Type u) [Small.{w} J],
      Limits.HasColimitsOfShape (Discrete J) ((truncation 2).obj C).HomotopyCategory := fun J _ =>
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{w} J).symm)
  have : HasBinaryCoproducts ((truncation 2).obj C).HomotopyCategory :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence
      ((equivShrink.{w} (WalkingPair)).symm))
  have hpush : ∀ σ : pushout intervalZero.{u} intervalZero.{u} ⟶ C,
      ∃ c : (altSlice σ) _⦋0⦌, IsStronglyInitial c := fun σ => by
    have : ∀ n, Small.{w} ((pushout intervalZero.{u} intervalZero.{u}).obj n) := fun n =>
      small_of_surjective
        (f := fun x : (Δ[1] : SSet.{u}).obj n ⊕ (Δ[1] : SSet.{u}).obj n => Sum.elim
          (fun a => (pushout.inl intervalZero.{u} intervalZero.{u}).app n a)
          (fun a => (pushout.inr intervalZero.{u} intervalZero.{u}).app n a) x) fun y => by
        rcases Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout intervalZero.{u}
          intervalZero.{u}).map ((evaluation _ _).obj n)) y with ⟨x, hx⟩ | ⟨x, hx⟩
        · exact ⟨.inl x, hx⟩
        · exact ⟨.inr x, hx⟩
    exact hcolim _ σ
  obtain ⟨o, ho⟩ := hC.exists_zero
  have ho' : IsZero (LeftClass.hoObj o) := isZero_hoObj ho
  have hso : IsStronglyInitial o := isStronglyInitial_of_isHomInitial ho.1
  have hwk : HasWeakKernels ((truncation 2).obj C).HomotopyCategory := fun u =>
    exists_weakKernel_of_stable hC (fun z hz => isZero_hoObj hz) u
  have hinit : ∀ z : C _⦋0⦌, IsHomInitial C z → IsZeroVertex C z := fun z hz =>
    isZeroVertex_of_isStronglyInitial hC.exists_zero (isStronglyInitial_of_isHomInitial hz)
  refine isCardinalCompact_aleph0_of_homMk
    (fun x => MeetsFinitely.{w} (LeftClass.hoObj x) ∧ LiftsAlong (LeftClass.hoObj x))
    ⟨o, ho.1⟩ ?_ ?_ ?_ ?_ ⟨hX, hX'⟩
  · intro z o₁ o₂ q q' hz ho₁ ho₂
    have : ∀ n, Small.{w} ((Λ[2, 0] : SSet.{u}).obj n) := fun n => inferInstance
    obtain ⟨c, hc⟩ := hcoc (Λ[2, 0] : SSet.{u}) this (edgeSpan q q')
    have hh := isColimitCocone_of_sset hc
    have hs := isSuspension_of_edgeSpan q q' (ι₀_coconeCylinder c) hh (hinit _ ho₁) (hinit _ ho₂)
    exact ⟨_, _, ι₀_coconeCylinder c, hh,
      (LeftClass.meetsFinitely_iff_of_isSuspension hC hs).2 hz.1,
      (LeftClass.liftsAlong_iff_of_isSuspension hC hs).2 hz.2⟩
  · intro y hy
    obtain ⟨-, z, hz, rfl⟩ := exists_suspensionSquare_corner hC y
    have ha : InfinityCat.IsSuspension C (z.app _ (unitSquareVertex 0 0))
        (z.app _ (unitSquareVertex 1 1)) := ⟨diagramVertex z, hz,
      by rw [squareCorner, homOfVertex_diagramVertex_eq],
      by rw [squareCorner, homOfVertex_diagramVertex_eq]⟩
    obtain ⟨o₁, o₂, q, q', h, ho₁, ho₂, h₀, hh⟩ := ha.exists_edgeSpan
    exact ⟨_, o₁, o₂, q, q', h, ⟨(LeftClass.meetsFinitely_iff_of_isSuspension hC ha).1 hy.1,
      (LeftClass.liftsAlong_iff_of_isSuspension hC ha).1 hy.2⟩, ho₁.1, ho₂.1, h₀, hh⟩
  · intro K hKs hK h y hh x hx f
    exact LeftClass.exists_factor_leg hso ho' hcoprod hpush hcolim hKs hK h hh hx.1 hx.2 f
  · intro K hKs hK h y hh x o₁ hx ho₁ k g ℓ q r hℓ e
    have hzero : IsZero (LeftClass.hoObj o₁) := isZero_hoObj (hinit _ ho₁)
    have hqr : edgeClass g ≫ edgeClass ℓ = 0 := e.trans ((congrArg (· ≫ _)
      (hzero.eq_of_tgt (edgeClass q) (0 : LeftClass.hoObj x ⟶ LeftClass.hoObj o₁))).trans zero_comp)
    obtain ⟨k', l, hl⟩ := LeftClass.exists_kill_leg hwk hcoprod hcolim hx.1 hx.2 hK h hh k
      (edgeClass g) ℓ (by rw [Edge.toMap, hℓ, Equiv.symm_apply_apply]) hqr
    obtain ⟨q', hq'⟩ := TwoCells.exists_homMk_eq (0 : LeftClass.hoObj x ⟶ LeftClass.hoObj o₁)
    obtain ⟨j, hj⟩ := TwoCells.exists_homMk_eq
      (0 : LeftClass.hoObj o₁ ⟶ LeftClass.hoObj ((ι₀ ≫ h).app _ k'))
    exact ⟨k', l, o₁, q', j, ho₁, hl.trans
      ((congrArg (· ≫ _) hq').trans zero_comp).symm⟩

end InfinityCat
