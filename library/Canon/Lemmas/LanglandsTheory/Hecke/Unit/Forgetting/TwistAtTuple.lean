import Canon.Lemmas.LanglandsTheory.Family.FullPositionFibres
import Canon.Lemmas.LanglandsTheory.Family.KeptSections
import Canon.Lemmas.LanglandsTheory.Hecke.Unit.NoPositions
import Canon.Lemmas.LanglandsSpectral.HK.Family.KeepColoursFibration

/-!
# The half twist over a tuple

Being half-twisted, on the local spaces, on the curve, or at the kept colours, passes along
equivalences of sections over a tuple, since negation along a loop does.  A tuple without colours
has no part, so over it every sheaf on the local spaces is half-twisted.

## Main results

* `LanglandsTheory.isClosedUnderEquivalences_isHalfTwisted`: on the local spaces.
* `LanglandsTheory.isClosedUnderEquivalences_globalAutomorphic`: the conditions of the automorphic
  family.
* `LanglandsTheory.isHalfTwisted_keepColours_of_card_eq_zero`: tuples without colours.
-/

universe u w

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet
open LanglandsSpectral (constantChain vertexBase vertexSections vertexFamily toFamily)

noncomputable section

namespace LanglandsTheory

section Generic

variable {O O₁ : Type w} [Category.{0} O] [Category.{0} O₁] {π : O ⥤ FinPtd.{w}}
  {π₁ : O₁ ⥤ FinPtd.{w}} {Φ₁ : O ⥤ O₁} {ι₁ : PositionEmbedding Φ₁ π π₁} {B E W W₁ : SSet.{w}}
  {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B} {ω₁ : W₁ ⟶ nerve (Operation π₁)} {β₁ : W₁ ⟶ B}
  {α₁ : pullback (nerveMap (KeptOperation.toKept ι₁)) ω₁ ⟶ W}
  {hω₁ : α₁ ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι₁)}
  {hβ₁ : α₁ ≫ β = pullback.snd _ _ ≫ β₁} {p : E ⟶ B ⊗ NFin.{w}}

/-- A set of objects closed under equivalences pulls back to one along restriction to kept
colours. -/
theorem IsClosedUnderEquivalences.preimage_keep {P₁ : Set ((correspondenceFamily ω₁ β₁ p) _⦋0⦌)}
    (hP₁ : IsClosedUnderEquivalences P₁) :
    IsClosedUnderEquivalences
      ((correspondenceFamily.keep ι₁ p α₁ hω₁ hβ₁).app (op ⦋0⦌) ⁻¹' P₁) := by
  intro σ₀ v v' γ hγ h
  obtain ⟨J⟩ := hγ
  have hu : partPoints.keep ι₁ α₁ hω₁ (constantChain σ₀ 0) ≫ vertexBase ω β σ₀ =
      vertexBase ω₁ β₁ (σ₀ ⋙ Φ₁) :=
    partPoints.keep_base ι₁ α₁ hω₁ hβ₁ _
  let G := MarkedPair.restriction p (partPoints.keep ι₁ α₁ hω₁ (constantChain σ₀ 0)) hu
  have hkeep := toFamily_keep ι₁ p α₁ hω₁ hβ₁ σ₀
    (MarkedPair.restriction_family (q := p) _ hu)
  rw [Set.mem_preimage, vertex_eq_of_comp_eq hkeep] at h ⊢
  exact hP₁ _ _ _ (γ.map G) ⟨J.map G⟩ h

end Generic

section Negation

variable {k : Type u} [CommRing k] [Algebra ℚ k] {O : Type (u + 1)} [Category.{0} O]
  {π : O ⥤ FinPtd.{u + 1}} {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ DGAlgebra k} {σ₀ : ComposableArrows O 0}

/-- A loop over the parts of a tuple that negates the values of a section negates those of an
equivalent one. -/
theorem isNegationEdge_toFamily_of_invStruct
    {v v' : (vertexSections ω β (moduleFamilyProj k) σ₀) _⦋0⦌} (γ : Edge v v')
    (hγ : Nonempty γ.InvStruct) (e : (partPoints ω (constantChain σ₀ 0)) _⦋1⦌)
    (he : (partPoints ω (constantChain σ₀ 0)).δ 0 e = (partPoints ω (constantChain σ₀ 0)).δ 1 e)
    (h : Prestack.IsNegationEdge
      ((pullback.snd _ _ ≫ β).app _ ((partPoints ω (constantChain σ₀ 0)).δ 1 e))
      (((toFamily ω β (moduleFamilyProj k) σ₀).app _ v).2.1.app _
        ((partPoints ω (constantChain σ₀ 0)).δ 1 e))
      (((toFamily ω β (moduleFamilyProj k) σ₀).app _ v).2.1.app _ e)) :
    Prestack.IsNegationEdge
      ((pullback.snd _ _ ≫ β).app _ ((partPoints ω (constantChain σ₀ 0)).δ 1 e))
      (((toFamily ω β (moduleFamilyProj k) σ₀).app _ v').2.1.app _
        ((partPoints ω (constantChain σ₀ 0)).δ 1 e))
      (((toFamily ω β (moduleFamilyProj k) σ₀).app _ v').2.1.app _ e) := by
  have hΦ := LanglandsSpectral.whiskerLeft_vertexFamily_comp ω β (moduleFamilyProj k) σ₀ (𝟙 _)
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp] at hΦ
  obtain ⟨I⟩ := hγ
  let Φ := vertexFamily ω β (moduleFamilyProj k) σ₀
  let Q := fun f : partPoints ω (constantChain σ₀ 0) ⟶ moduleFamily k =>
    Prestack.IsNegationEdge
      ((pullback.snd _ _ ≫ β).app _ ((partPoints ω (constantChain σ₀ 0)).δ 1 e))
      (f.app _ ((partPoints ω (constantChain σ₀ 0)).δ 1 e)) (f.app _ e)
  have key : ∀ a : (vertexSections ω β (moduleFamilyProj k) σ₀) _⦋0⦌,
      Q ((toFamily ω β (moduleFamilyProj k) σ₀).app _ a).2.1 ↔
        Q (lift (𝟙 _) (SSet.const a) ≫ Φ) :=
    fun a => Iff.of_eq (congrArg Q (LanglandsSpectral.toFibre_app_vertex a))
  refine (key v').2 (LanglandsSpectral.isNegationEdge_lift_const Φ _ ?_ he γ ⟨I.ofEq rfl⟩ ?_
    ((key v).1 h))
  · have := congrArg (· ≫ fst _ _) hΦ
    simp only [moduleFamilyProj, Category.assoc, lift_fst, partPoints.base] at this
    exact this
  · exact LanglandsSpectral.vertexFamily_app_pointed (lift_snd _ _) _ _

end Negation

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

omit [CharZero k] in
/-- A loop changing the signs of roots on the local spaces has equal ends. -/
theorem ends_eq_of_isNegationLoop
    {e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌} (he : IsNegationLoop e) :
    (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 e =
      (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e := by
  obtain ⟨hz, hR, A, f, -, hc⟩ := he
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · rw [δ_naturality_apply, δ_naturality_apply]
    refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
    · refine (δ_naturality_apply (automorphicPoints k H X).hom 0 _).trans (Eq.trans ?_
        (δ_naturality_apply (automorphicPoints k H X).hom 1 _).symm)
      exact (congrArg _ hz).trans ((δ_comp_σ_self_apply (i := (0 : Fin 1)) _).trans rfl)
    · refine (δ_naturality_apply (automorphicPoints.toChains k H X) 0 _).trans (Eq.trans ?_
        (δ_naturality_apply (automorphicPoints.toChains k H X) 1 _).symm)
      rw [hc]
      exact ComposableArrows.ext₀ rfl
  · rw [δ_naturality_apply, δ_naturality_apply]
    exact (congrArg _ hR).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)

/-- **The half twist on the local spaces passes along equivalences of sections over a tuple.** -/
theorem isClosedUnderEquivalences_isHalfTwisted :
    IsClosedUnderEquivalences
      (ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (β := pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
      (p := moduleFamilyProj k) {x | IsHalfTwisted x} := by
  intro σ₀ v v' γ hγ h
  change ∀ e : (partPoints _ (constantChain σ₀ 0)) _⦋1⦌, _
  intro e hq hr
  refine isNegationEdge_toFamily_of_invStruct γ hγ e ?_ (h e hq hr)
  refine app_ext_of_isPullback (IsPullback.of_hasPullback _ _) ?_ ?_
  · rw [δ_naturality_apply, δ_naturality_apply]
    exact (congrArg _ hq).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
  · rw [δ_naturality_apply, δ_naturality_apply]
    exact ends_eq_of_isNegationLoop hr

/-- Over a tuple without colours every sheaf on the local spaces is half-twisted. -/
theorem isHalfTwisted_of_card_eq_zero (x : (localHeckeSheaves k H X) _⦋0⦌)
    (h : ∀ i, (FactorisationOperad.toFinPtd.obj (x.1.obj i)).card = 0) : IsHalfTwisted x :=
  fun e _ _ => ((isEmpty_partPoints _ h _).false e).elim

variable {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- **The conditions of the automorphic family pass along equivalences of sections over a
tuple.** -/
theorem isClosedUnderEquivalences_globalAutomorphic :
    IsClosedUnderEquivalences (ω := globalOperations χ hχ)
      (β := pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
      (p := moduleFamilyProj k) {x | IsHalfTwistedOnCurve χ hχ x ∧
        IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x)} :=
  fun σ₀ v v' γ hγ h => ⟨LanglandsSpectral.isHalfTwistedOnCurve_toFibre χ hχ γ hγ h.1,
    isClosedUnderEquivalences_isHalfTwisted.preimage_keep
      (ι₁ := HeckeActionOperad.algebraEmbedding) (α₁ := keptColourDgPoints χ hχ)
      (hω₁ := keptColourDgPoints_operations χ hχ) (hβ₁ := pullback.lift_snd _ _ _)
      σ₀ v v' γ hγ h.2⟩

/-- Over a tuple without colours the kept colours are half-twisted. -/
theorem isHalfTwisted_keepColours_of_card_eq_zero (x : (globalHeckeSheaves χ hχ) _⦋0⦌)
    (h : ∀ i, (FactorisationOperad.toFinPtd.obj
      (HeckeActionOperad.algebraPart.obj (x.1.obj i))).card = 0) :
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) :=
  isHalfTwisted_of_card_eq_zero _ h

/-- Over the module with any number of labels the kept colours are half-twisted. -/
theorem isHalfTwisted_keepColours_moduleObject {t : ℕ} {x : (globalHeckeSheaves χ hχ) _⦋0⦌}
    (hx : x.1 = ComposableArrows.mk₀ (HeckeActionOperad.moduleObject.{u + 1} t)) :
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) :=
  isHalfTwisted_keepColours_of_card_eq_zero χ hχ x fun i => by rw [hx]; rfl

end LanglandsTheory

end
