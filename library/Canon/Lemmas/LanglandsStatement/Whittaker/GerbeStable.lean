import Canon.Lemmas.InfinityCat.InvolutionDesuspension
import Canon.Lemmas.InfinityCat.Stable.ClosureStable
import Canon.Lemmas.InfinityCat.Stable.WeakReflectionPresentable
import Canon.Lemmas.LanglandsStatement.HalfTwistedColimits
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution

/-!
# Half-twisted crystals form a stable cocomplete infinity-category

Half-twisted crystals are closed under small colimits and desuspension among the crystals on the
gerbe of square roots, so they form a stable infinity-category with small colimits, which the
inclusion preserves.  It is presentable as soon as that of all crystals is: the half-twisted
summand is a weak reflection.

## Main results

* `LanglandsStatement.isStableCategory_halfTwisted`;
* `LanglandsStatement.isCocomplete_halfTwisted`;
* `LanglandsStatement.preservesSmallColimits_halfTwisted_ι`;
* `LanglandsStatement.mem_halfTwisted_of_isPullbackSquare`: closure under fibres;
* `LanglandsStatement.exists_isPresentable_halfTwisted`.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat InfinityFoundations

noncomputable section

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} (L : StackLine X)

/-- A desuspension of a half-twisted crystal is half-twisted. -/
theorem mem_halfTwisted_of_suspension
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})}
    (hs : diagramVertex s ∈ (suspensionDiagrams _).obj (op ⦋0⦌))
    (h : s.app _ (unitSquareVertex 1 1) ∈ (halfTwisted L).obj (op ⦋0⦌)) :
    s.app _ (unitSquareVertex 0 0) ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  have hS := StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham
  let _ := hoPreadditive hS
  rw [mem_halfTwisted_iff_involution] at h ⊢
  exact MonoidAction.edgeHoClass_actEdge_eq_neg_of_suspension _
    (squareRootGerbe L).lift_basePoint_centreAction hS (gerbeCentre L) hs h

/-- **Half-twisted crystals form a stable infinity-category.** -/
theorem isStableCategory_halfTwisted : IsStableCategory (halfTwisted L : SSet.{u + 1}) := by
  have hS := StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham
  refine isStableCategory_of_desuspension.{u} hS (isClosedUnderSmallColimits_halfTwisted L)
    fun G hG => ?_
  obtain ⟨-, s, hs, hs₁⟩ := exists_suspensionSquare_corner hS G
  exact ⟨s, hs, (vertex_mem_fullSubcomplex_iff _).1 (mem_halfTwisted_of_suspension L hs
    ((vertex_mem_fullSubcomplex_iff _).2 (hs₁.symm ▸ hG))), ⟨eqToIso (congrArg SSet.hoObj hs₁)⟩⟩

/-- **Half-twisted crystals are closed under fibres.** -/
theorem mem_halfTwisted_of_isPullbackSquare
    {a b z w : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌}
    {f'' : Edge a z} {g : Edge z w} {g'' : Edge a b} {f : Edge b w} {h : Edge a w}
    {τ₁ : Edge.CompStruct f'' g h} {τ₂ : Edge.CompStruct g'' f h}
    (hz : SSet.IsZeroVertex (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) z)
    (hpb : SSet.IsPullbackSquare τ₁ τ₂) (hb : b ∈ (halfTwisted L).obj (op ⦋0⦌))
    (hw : w ∈ (halfTwisted L).obj (op ⦋0⦌)) : a ∈ (halfTwisted L).obj (op ⦋0⦌) := by
  have hS := StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham
  have := hS.quasicategory
  let _ := hoPreadditive hS
  have hzero : ∀ v, SSet.IsZeroVertex (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) v →
      v ∈ (halfTwisted L).obj (op ⦋0⦌) := fun v hv =>
    have := subsingleton_hom_of_isHomInitial hv.1 v
    (mem_halfTwisted_iff_involution L v).2
      (Subsingleton.elim (α := (SSet.hoObj v : hoFunctor.obj _) ⟶ SSet.hoObj v) _ _)
  have hP : ∀ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
      (h : K ⊗ Δ[1] ⟶ (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) (x : _),
      InfinityCat.IsColimitCocone h x →
      (∀ j, (ι₀ ≫ h).app _ j ∈ (halfTwisted L).obj (op ⦋0⦌)) → x ∈ (halfTwisted L).obj (op ⦋0⦌) :=
    fun _ _ _ _ hh hk => mem_halfTwisted_of_isColimitCocone L hh hk
  obtain ⟨q, h₁, h₂⟩ := exists_square_map τ₁ τ₂
  obtain ⟨-, hq₀, -⟩ := NerveSquare.isPushoutSquare_congr
    (τ₁ := (unitSquareTriangle 0 1).map q) (τ₂ := (unitSquareTriangle 1 0).map q) h₁ h₂
  have hq₀' := hq₀.symm ▸ hz
  have hqp := (NerveSquare.isPullbackSquare_congr (τ₁ := (unitSquareTriangle 0 1).map q)
    (τ₂ := (unitSquareTriangle 1 0).map q) h₁ h₂).2 hpb
  obtain ⟨r, s, hr₀, hr, hr₁, hr₂, hs, hs₀, hs₁⟩ := exists_suspensionSquare_of_nullPushout hS q
    hq₀' ((hS.pullback_iff_pushout _ _ hq₀').1 hqp)
  let Z : SSet.{u + 1} := (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})
  have e₁ : ((unitSquareEdge 1 0 1 1).map q).edge = f.edge :=
    ((unitSquareTriangle 1 0).map q).d₀.symm.trans ((congrArg (Z.δ 0) h₂).trans τ₂.d₀)
  have e₀ : ((unitSquareEdge 0 0 1 0).map q).edge = g''.edge :=
    ((unitSquareTriangle 1 0).map q).d₂.symm.trans ((congrArg (Z.δ 2) h₂).trans τ₂.d₂)
  have q₁₀ : q.app _ (unitSquareVertex 1 0) = b :=
    ((unitSquareEdge 1 0 1 1).map q).src_eq.symm.trans ((congrArg (Z.δ 1) e₁).trans f.src_eq)
  have q₁₁ : q.app _ (unitSquareVertex 1 1) = w :=
    ((unitSquareEdge 1 0 1 1).map q).tgt_eq.symm.trans ((congrArg (Z.δ 0) e₁).trans f.tgt_eq)
  have q₀₀ : q.app _ (unitSquareVertex 0 0) = a :=
    ((unitSquareEdge 0 0 1 0).map q).src_eq.symm.trans ((congrArg (Z.δ 1) e₀).trans g''.src_eq)
  rw [← q₀₀, ← hs₀]
  exact mem_halfTwisted_of_suspension L hs (hs₁ ▸ StableGeneration.prop_of_isPushoutSquare hP hr
    ((hr₁.trans q₁₀) ▸ hb) ((hr₂.trans q₁₁) ▸ hw) (hzero _ hr₀))

/-- **Half-twisted crystals have small colimits.** -/
theorem isCocomplete_halfTwisted : SSet.IsCocomplete.{u} (halfTwisted L : SSet.{u + 1}) :=
  fun K hK p =>
    let ⟨c, hc, _⟩ := (isClosedUnderSmallColimits_halfTwisted L).exists_isColimitCocone
      (StableSheaves.exists_colimits_qcoh (squareRootGerbe L).deRham).1 K hK p
    ⟨c, hc⟩

/-- The inclusion of the half-twisted crystals preserves small colimits. -/
theorem preservesSmallColimits_halfTwisted_ι :
    SSet.PreservesSmallColimits.{u} (halfTwisted L).ι :=
  have := (StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham).quasicategory
  (isClosedUnderSmallColimits_halfTwisted L).preservesSmallColimits_ι
    (StableSheaves.exists_colimits_qcoh (squareRootGerbe L).deRham).1

/-- **Half-twisted crystals form a presentable infinity-category** if all crystals on the gerbe
do. -/
theorem exists_isPresentable_halfTwisted
    (hQ : ∃ h : Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u}
        (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) h) :
    ∃ h : Quasicategory (halfTwisted L : SSet.{u + 1}),
      @InfinityCat.IsPresentable.{u} (halfTwisted L : SSet.{u + 1}) h := by
  obtain ⟨_, hQ⟩ := hQ
  refine ⟨quasicategory_fullSubcomplex _, isPresentable_fullSubcomplex_of_weakReflection
    (StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham) hQ
    (isClosedUnderSmallColimits_halfTwisted L) (isStableCategory_halfTwisted L) fun F => ?_⟩
  obtain ⟨G, r, hG, hr⟩ := exists_halfTwisted_summand L F
  exact ⟨G, (vertex_mem_fullSubcomplex_iff _).1 hG, r.r, fun H hH g =>
    ⟨r.i ≫ g, (hr H ((vertex_mem_fullSubcomplex_iff _).2 hH)).2 g⟩⟩

end LanglandsStatement

end
