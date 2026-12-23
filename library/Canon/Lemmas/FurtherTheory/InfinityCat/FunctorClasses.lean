import Canon.Lemmas.CobordismGeneral.Localisation.NatEquiv
import Canon.Lemmas.FurtherTheory.InfinityCat.GeneratorEquivalence
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FunctorSmallColimits
import Canon.Lemmas.InfinityCat.MultilinearCurrying
import Canon.Lemmas.InfinityCat.RelativeTensor.Uniqueness
import Canon.Lemmas.InfinityCat.Stable.CofiberFunctor
import Canon.Lemmas.InfinityCat.Stable.FibreSuspension
import Canon.Lemmas.InfinityCat.Stable.FullSubcategoryClosure
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.StableColimitClosure

/-!
# Classes of functors to a stable infinity-category

A class of functors to a stable infinity-category `E` that is closed under small colimits and under
composition with the endofunctors of `E` that preserve small colimits is a stable
infinity-category.  Small colimits are computed pointwise, so restriction functors between such
classes preserve them.

See more: Lurie, *Higher algebra*, Proposition 1.1.3.1 and Lemma 1.1.3.3.

## Main results

* `FurtherTheory.isStableCategory_fullSubcomplex_functors`
* `FurtherTheory.isZeroVertex_functors_iff`
* `FurtherTheory.hasColimitsOfShape_fullSubcomplex_functors`
* `FurtherTheory.preservesSmallColimits_of_comp_ι_eq`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open CobordismGeneral.Localisation

namespace FurtherTheory

variable {X Y E : SSet.{u}} {Q : Set (((ihom X).obj E) _⦋0⦌)} {Q' : Set (((ihom Y).obj E) _⦋0⦌)}

/-- A class closed under small colimits contains all zero objects. -/
theorem mem_of_isZeroVertex [Quasicategory X] {Q : Set (X _⦋0⦌)}
    (hQ : IsClosedUnderSmallColimits.{w} X Q) {v : X _⦋0⦌} (hv : IsZeroVertex X v) : v ∈ Q := by
  let K : SSet.{u} := ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
  have : IsEmpty (K _⦋0⦌) := ⟨fun k => k.2⟩
  have hK : ∀ n, Small.{w} (K.obj n) := fun n =>
    have : IsEmpty (K.obj n) := ⟨fun k => k.2⟩
    small_subsingleton _
  exact prop_of_isColimitCocone (P := (· ∈ Q)) hQ hK (h := SSet.const v)
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty _ v).2
      (isStronglyInitial_of_isHomInitial hv.1)) fun k => (IsEmpty.false k).elim

/-- **Stability.**  Zero functors and cofibres are colimits, and a fibre is the desuspension of a
cofibre, where desuspension is composition with that of `E`. -/
theorem isStableCategory_fullSubcomplex_functors [Quasicategory X] (hE : IsStableCategory E)
    (hQ : IsClosedUnderSmallColimits.{w} ((ihom X).obj E) Q)
    (hΦ : ∀ Φ : E ⟶ E, SSet.PreservesSmallColimits.{w} Φ → ∀ x ∈ Q,
      diagramVertex (homOfVertex x ≫ Φ) ∈ Q) :
    IsStableCategory (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) := by
  have hXE := isStableCategory_ihom X hE
  have := hXE.quasicategory
  have := hE.quasicategory
  have hiso : ∀ {x y : ((ihom X).obj E) _⦋0⦌}, (hoObj x ≅ hoObj y) → x ∈ Q → y ∈ Q :=
    fun i => prop_of_iso_of_colimits (P := (· ∈ Q)) hQ i
  have hzero : ∀ z, IsZeroVertex ((ihom X).obj E) z → z ∈ Q := fun z => mem_of_isZeroVertex hQ
  have hcof : ∀ z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom X).obj E,
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) →
      z.app _ (unitSquareVertex 0 0) ∈ Q → z.app _ (unitSquareVertex 1 0) ∈ Q →
      z.app _ (unitSquareVertex 0 1) ∈ Q → z.app _ (unitSquareVertex 1 1) ∈ Q := by
    intro z hz h₁ h₂ h₃
    obtain ⟨p, c, hc, hy, hp⟩ := exists_colimitCocone_of_isPushoutSquare hz
    refine hy ▸ hQ _ (fun n => inferInstance) p c (fun k => ?_) hc
    rcases hp k with h | h | h <;> rw [h]
    exacts [h₁, h₂, h₃]
  refine isStableCategory_fullSubcomplex hXE (hXE.exists_zero.imp fun v hv => ⟨hzero v hv, hv⟩) hiso
    (fun z hz hzp h₁ h₂ => hcof z hzp h₁ h₂ (hzero _ hz)) fun z hz hzp h₁ h₂ => ?_
  obtain ⟨r, s, hr₀, hr, hr₁, hr₂, hs, hs₀, hs₁⟩ := exists_suspensionSquare_of_nullPushout hXE z hz
    ((isPullbackSquare_iff_isPushoutSquare hXE z hz).1 hzp)
  have hW : r.app _ (unitSquareVertex 1 1) ∈ Q :=
    hcof r hr (hr₁ ▸ h₁) (hr₂ ▸ h₂) (hzero _ hr₀)
  set x := r.app _ (unitSquareVertex 1 1)
  -- the square of the desuspensions of the values of `x`
  have hS₀ := isEquivalence_suspensionFirstCorner_of_stable hE
  obtain ⟨hX, -, L, h₁, h₂⟩ := id (isEquivalence_suspensionLastCorner hE)
  have hL : InfinityCat.IsEquivalence L := ⟨inferInstance, hX, _, h₂.symm, h₁.symm⟩
  let h : X ⟶ (ihom ((Δ[1] : SSet.{u}) ⊗ Δ[1])).obj E :=
    homOfVertex x ≫ L ≫ (suspensionDiagrams E).ι
  let y := flipHom h
  have hcorner : ∀ v, y.app _ v = diagramVertex
      (homOfVertex x ≫ L ≫ (suspensionDiagrams E).ι ≫ SSet.evalAt E v) := fun v => by
    have e := (flipHom_comp_evalAt y v).symm
    rw [flipHom_flipHom] at e
    rw [← diagramVertex_homOfVertex_eq (y.app _ v), e]
    simp only [h, Category.assoc]
  have hval : ∀ b v, (SSet.evalAt E b).app _ (y.app _ v) = (homOfVertex (h.app _ b)).app _ v :=
    fun b v => congrArg (fun φ => φ.app (op ⦋0⦌) v) (flipHom_comp_evalAt h b)
  have hyz : ∀ v, (∀ b, IsZeroVertex E ((homOfVertex (h.app _ b)).app _ v)) →
      IsZeroVertex ((ihom X).obj E) (y.app _ v) := fun v hv =>
    isZeroVertex_of_evalAt fun b => by rw [hval]; exact hv b
  have hb : ∀ b, _ := fun b =>
    (mem_suspensionDiagrams_iff (h.app _ b)).1 ((homOfVertex x ≫ L).app _ b).2
  have hy : diagramVertex y ∈ (suspensionDiagrams ((ihom X).obj E)).obj (op ⦋0⦌) := by
    refine (mem_suspensionDiagrams_iff _).2 ?_
    rw [homOfVertex_diagramVertex_eq]
    refine ⟨⟨hyz _ fun b => (hb b).1.1, (isPushoutSquare_iff_evalAt hE y fun b => ?_).2
      fun b => ?_⟩, hyz _ fun b => (hb b).2⟩
    · rw [hval]
      exact (hb b).1.1
    · rw [flipHom_comp_evalAt h b]
      exact (hb b).1.2
  have e := h₂.comp_left (homOfVertex x)
  rw [Category.comp_id] at e
  have hv := (natEquiv_iff_vertexIso _ _).1 (natEquiv_of_areNaturallyEquivalent e)
  rw [SSet.diagramVertex_homOfVertex_eq] at hv
  obtain ⟨e'⟩ : Nonempty (hoObj (y.app _ (unitSquareVertex 1 1)) ≅ hoObj x) := by
    rw [hcorner]
    exact hv
  obtain ⟨i⟩ := nonempty_iso_of_suspension hXE hy hs (e' ≪≫ eqToIso (congrArg hoObj hs₁.symm))
  refine hs₀ ▸ hiso i ?_
  rw [hcorner]
  exact hΦ _ (hL.comp hS₀).preservesSmallColimits _ hW

/-- **Zero functors** are the functors with zero values. -/
theorem isZeroVertex_functors_iff (hE : IsStableCategory E)
    (hQ : IsClosedUnderSmallColimits.{w} ((ihom X).obj E) Q)
    {x : (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) _⦋0⦌} :
    IsZeroVertex (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) x ↔
      ∀ v, IsZeroVertex E ((homOfVertex x.1).app _ v) := by
  have hXE := isStableCategory_ihom X hE
  have := hXE.quasicategory
  have := hE.quasicategory
  have hx : ∀ v, (homOfVertex x.1).app _ v = (SSet.evalAt E v).app _ x.1 := fun v => by
    rw [← evalAt_app_diagramVertex, diagramVertex_homOfVertex_eq]
  simp only [hx]
  rw [← (isFullInclusion_infinityCat_fullSubcomplex Q).isZeroVertex_app_iff hXE.exists_zero
    fun v hv => ⟨⟨v, (vertex_mem_fullSubcomplex_iff _).2 (mem_of_isZeroVertex hQ hv)⟩, rfl⟩]
  refine ⟨fun h v => ?_, fun h => isZeroVertex_of_evalAt h⟩
  obtain ⟨o, ho⟩ := hE.exists_zero
  have hc : ∀ k : X _⦋0⦌, (SSet.evalAt E k).app _ (diagramVertex (SSet.const o)) = o := fun k => by
    rw [evalAt_app_diagramVertex, SSet.const_app_vertex]
  obtain ⟨i⟩ := nonempty_iso_of_isZeroVertex
    (isZeroVertex_of_evalAt fun k => by rwa [hc]) h
  exact isZeroVertex_of_iso (eqToIso (congrArg hoObj (hc v).symm) ≪≫
    (hoFunctor.map (SSet.evalAt E v)).toFunctor.mapIso i) ho

/-- Small colimits. -/
theorem hasColimitsOfShape_fullSubcomplex_functors [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (hQ : IsClosedUnderSmallColimits.{w} ((ihom X).obj E) Q) (K : SSet.{u})
    (hK : ∀ n, Small.{w} (K.obj n)) :
    HasColimitsOfShape K (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) :=
  hasColimitsOfShape_fullSubcomplex (hasColimitsOfShape_functors (hE K hK)) fun _ _ hh hv =>
    prop_of_isColimitCocone (P := (· ∈ Q)) hQ hK hh hv

/-- **Restriction preserves small colimits.** -/
theorem preservesSmallColimits_of_comp_ι_eq [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E)
    (hQ : IsClosedUnderSmallColimits.{w} ((ihom X).obj E) Q)
    (hQ' : IsClosedUnderSmallColimits.{w} ((ihom Y).obj E) Q') (a : Y ⟶ X)
    {G : (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) ⟶
      InfinityCat.fullSubcomplex ((ihom Y).obj E) Q'}
    (hG : G ≫ (InfinityCat.fullSubcomplex _ Q').ι =
      (InfinityCat.fullSubcomplex _ Q).ι ≫ (MonoidalClosed.pre a).app E) :
    SSet.PreservesSmallColimits.{w} G := by
  have h {Z : SSet.{u}} {R : Set (((ihom Z).obj E) _⦋0⦌)}
      (hR : IsClosedUnderSmallColimits.{w} _ R) {A : SSet.{u}} [Quasicategory A]
      (f : A ⟶ InfinityCat.fullSubcomplex ((ihom Z).obj E) R) :=
    preservesSmallColimits_fullSubcomplex_lift_iff.{w}
      (fun K hK => hasColimitsOfShape_functors (hE K hK)) R
      (fun K hK _ _ hh hv => prop_of_isColimitCocone (P := (· ∈ R)) hR hK hh hv) f
  have : Quasicategory (InfinityCat.fullSubcomplex ((ihom X).obj E) Q : SSet.{u}) :=
    quasicategory_fullSubcomplex _
  rw [h hQ', hG, preservesSmallColimits_into_functors_iff hE]
  intro y
  have := (h hQ (𝟙 _)).1 (isEquivalence_of_isIso (𝟙 _)).preservesSmallColimits
  rw [Category.id_comp, preservesSmallColimits_into_functors_iff hE] at this
  rw [Category.assoc, SSet.pre_app_comp_evalAt]
  exact this _

/-- The functors that preserve small colimits are closed under small colimits. -/
theorem isClosedUnderSmallColimits_cocontinuousMaps [Quasicategory X] [Quasicategory E]
    (hE : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K E) :
    IsClosedUnderSmallColimits.{w} ((ihom X).obj E) (cocontinuousMaps.{w} X E) :=
  fun K hK p c hp hc => cocontinuousMaps_closed hE K hK _ _ (isColimitCocone_of_sset hc) fun k => by
    rw [ι₀_coconeCylinder]
    exact hp k

/-- The functors that preserve small colimits are closed under composition with such functors. -/
theorem diagramVertex_comp_mem_cocontinuousMaps {Φ : E ⟶ E} (hΦ : SSet.PreservesSmallColimits.{w} Φ)
    {x : ((ihom X).obj E) _⦋0⦌} (hx : x ∈ cocontinuousMaps.{w} X E) :
    diagramVertex (homOfVertex x ≫ Φ) ∈ cocontinuousMaps.{w} X E := by
  change SSet.PreservesSmallColimits.{w} (homOfVertex _)
  rw [homOfVertex_diagramVertex_eq]
  exact PresentableObj.preservesSmallColimits_comp hx hΦ

end FurtherTheory
