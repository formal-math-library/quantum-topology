import Canon.FurtherTheory.RelativeTensor
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Relative tensor products are unique

If `P` exhibits `T` as the relative tensor product, every balanced functor into an
infinity-category with small colimits factors through `P` by a functor that preserves small
colimits and is unique up to natural equivalence.  So relative tensor products are equivalent by
an equivalence that commutes with their universal functors, and they are invariant under natural
equivalences of `P` and equivalences of `T`.

## Main results

* `FurtherTheory.IsRelativeTensor.exists_factor`: factorisation through the universal functor.
* `FurtherTheory.IsRelativeTensor.areNaturallyEquivalent`: uniqueness of the factor.
* `FurtherTheory.IsRelativeTensor.exists_isEquivalence`
* `FurtherTheory.IsRelativeTensor.of_areNaturallyEquivalent`
* `FurtherTheory.IsRelativeTensor.comp_isEquivalence`
-/

universe v u w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite
open InfinityCat

namespace FurtherTheory

/-! ### Small colimits and equivalences -/

/-- A quasicategory with colimits of all small shapes, on cylinders, has small colimits. -/
theorem hasSmallColimits_of_hasColimitsOfShape {X : SSet.{u}} [Quasicategory X]
    (h : ∀ K : SSet.{u}, (∀ n, Small.{v} (K.obj n)) → InfinityCat.HasColimitsOfShape K X) :
    HasSmallColimits.{v} X := fun K hK p => by
  obtain ⟨h, x, rfl, hc⟩ := h K hK p
  obtain ⟨c, hc', ha⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hc.1
  rw [← hc', ← ha] at hc
  exact ⟨c, hc.sset⟩

/-- An infinity-category equivalent to one with small colimits has them too. -/
theorem hasSmallColimits_of_isEquivalence {X Y : SSet.{u}} {F : X ⟶ Y}
    (hF : InfinityCat.IsEquivalence F) (hX : HasSmallColimits.{v} X) : HasSmallColimits.{v} Y := by
  obtain ⟨_, _, G, -, hG⟩ := id hF
  refine hasSmallColimits_of_hasColimitsOfShape fun K hK p => ?_
  obtain ⟨h, x, hp, hh⟩ := hasColimitsOfShape_of_isCocomplete hX hK (p ≫ G)
  have hpp : AreNaturallyEquivalent (ι₀ ≫ h ≫ F) p := by
    have := hG.comp_left p
    rwa [← Category.assoc, ← hp, Category.assoc, Category.comp_id] at this
  obtain ⟨h', x', hp', hh', -⟩ :=
    ((hF.isColimitCocone_comp_iff hh.1).2 hh).exists_of_areNaturallyEquivalent hpp
  exact ⟨h', x', hp', hh'⟩

namespace IsRelativeTensor

variable {A M N T : SSet.{w + 1}} {p : A ⟶ NDelta.{w + 1} 1} {r : M ⟶ A} {l : N ⟶ A}
  {P P' : pullback r l ⟶ T} {E : SSet.{w + 1}} [Quasicategory E]

/-- Restriction along the universal balanced functor is an equivalence. -/
theorem isEquivalence_balancedRestriction (hP : IsRelativeTensor.{w} p r l P)
    (hE : HasSmallColimits.{w} E) :
    InfinityCat.IsEquivalence (balancedRestriction hP.isBalancedCocontinuous E) := by
  obtain ⟨R, hR, hRe⟩ := hP.universal E inferInstance hE
  rwa [show balancedRestriction hP.isBalancedCocontinuous E = R from
    (cancel_mono (balancedFunctors.{w} p r l E).ι).1
      ((balancedRestriction_ι hP.isBalancedCocontinuous E).trans hR.symm)]

/-- A balanced functor into an infinity-category with small colimits factors, up to natural
equivalence, through the universal one by a functor that preserves small colimits. -/
theorem exists_factor (hP : IsRelativeTensor.{w} p r l P) (hE : HasSmallColimits.{w} E)
    {G : pullback r l ⟶ E} (hG : IsBalancedCocontinuous.{w} p r l G) :
    ∃ φ : T ⟶ E, SSet.PreservesSmallColimits.{w} φ ∧ AreNaturallyEquivalent (P ≫ φ) G := by
  obtain ⟨-, -, S, -, hS⟩ := hP.isEquivalence_balancedRestriction hE
  let v : (balancedFunctors.{w} p r l E : SSet.{w + 1}) _⦋0⦌ :=
    ⟨homVertexEquiv (pullback r l) E G, (vertex_mem_fullSubcomplex_iff _).2
      (show IsBalancedCocontinuous.{w} p r l _ by rwa [Equiv.symm_apply_apply])⟩
  refine ⟨(homVertexEquiv T E).symm (S.app _ v).1,
    (mem_cocontinuousFunctors_iff _).1 (S.app _ v).2, ?_⟩
  rw [areNaturallyEquivalent_iff_vertexIso,
    ← balancedRestriction_app_vertex hP.isBalancedCocontinuous]
  exact nonempty_hoIso_map (balancedFunctors.{w} p r l E).ι
    (vertexIso_app_of_areNaturallyEquivalent hS v)

/-- The factor through the universal balanced functor is unique up to natural equivalence. -/
theorem areNaturallyEquivalent (hP : IsRelativeTensor.{w} p r l P) (hE : HasSmallColimits.{w} E)
    {φ ψ : T ⟶ E} (hφ : SSet.PreservesSmallColimits.{w} φ) (hψ : SSet.PreservesSmallColimits.{w} ψ)
    (h : AreNaturallyEquivalent (P ≫ φ) (P ≫ ψ)) : AreNaturallyEquivalent φ ψ := by
  obtain ⟨-, -, S, hS, -⟩ := hP.isEquivalence_balancedRestriction hE
  let v : ∀ χ : T ⟶ E, SSet.PreservesSmallColimits.{w} χ →
      (cocontinuousFunctors.{w} T E : SSet.{w + 1}) _⦋0⦌ := fun χ hχ =>
    ⟨homVertexEquiv T E χ, (mem_cocontinuousFunctors_iff _).2
      (by rwa [Equiv.symm_apply_apply])⟩
  have h' : ((ihom (pullback r l)).obj E).VertexIso
      ((balancedRestriction hP.isBalancedCocontinuous E).app _ (v φ hφ)).1
      ((balancedRestriction hP.isBalancedCocontinuous E).app _ (v ψ hψ)).1 := by
    rw [balancedRestriction_app_vertex, balancedRestriction_app_vertex]
    simpa [v] using areNaturallyEquivalent_iff_vertexIso.1 h
  obtain ⟨m⟩ := nonempty_hoIso_map S (vertexIso_fullSubcomplex h')
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v φ hφ)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hS (v ψ hψ)
  exact areNaturallyEquivalent_iff_vertexIso.2
    (nonempty_hoIso_map (cocontinuousFunctors.{w} T E).ι ⟨a ≪≫ m ≪≫ b.symm⟩)

/-- **Uniqueness of the relative tensor product**: two of them are equivalent by a functor that
preserves small colimits and carries one universal balanced functor to the other. -/
theorem exists_isEquivalence (hP : IsRelativeTensor.{w} p r l P) {T' : SSet.{w + 1}}
    {Q : pullback r l ⟶ T'} (hQ : IsRelativeTensor.{w} p r l Q) :
    ∃ φ : T ⟶ T', SSet.PreservesSmallColimits.{w} φ ∧ InfinityCat.IsEquivalence φ ∧
      AreNaturallyEquivalent (P ≫ φ) Q := by
  have := hP.quasicategory
  have := hQ.quasicategory
  obtain ⟨φ, hφ, e⟩ := hP.exists_factor hQ.hasSmallColimits hQ.isBalancedCocontinuous
  obtain ⟨ψ, hψ, e'⟩ := hQ.exists_factor hP.hasSmallColimits hP.isBalancedCocontinuous
  refine ⟨φ, hφ, ⟨inferInstance, inferInstance, ψ, ?_, ?_⟩, e⟩
  · refine hP.areNaturallyEquivalent hP.hasSmallColimits
      (PresentableObj.preservesSmallColimits_id T)
      (PresentableObj.preservesSmallColimits_comp hφ hψ) ?_
    have := (e.comp_right ψ).trans e'
    rw [Category.assoc] at this
    rw [Category.comp_id]
    exact this.symm
  · refine hQ.areNaturallyEquivalent hQ.hasSmallColimits
      (PresentableObj.preservesSmallColimits_comp hψ hφ)
      (PresentableObj.preservesSmallColimits_id T') ?_
    have := (e'.comp_right φ).trans e
    rw [Category.assoc] at this
    rwa [Category.comp_id]

/-- A functor naturally equivalent to a universal balanced one is universal. -/
theorem of_areNaturallyEquivalent (hP : IsRelativeTensor.{w} p r l P)
    (h : AreNaturallyEquivalent P P') : IsRelativeTensor.{w} p r l P' := by
  have := hP.quasicategory
  have hb := hP.isBalancedCocontinuous.of_areNaturallyEquivalent h
  refine ⟨hP.right, hP.left, inferInstance, hP.hasSmallColimits, hb, fun E _ hE =>
    ⟨_, balancedRestriction_ι hb E,
      (hP.isEquivalence_balancedRestriction hE).of_areNaturallyEquivalent
        (areNaturallyEquivalent_of_comp_ι ?_)⟩⟩
  change AreNaturallyEquivalent
    (balancedRestriction hP.isBalancedCocontinuous E ≫ (balancedFunctors.{w} p r l E).ι)
    (balancedRestriction hb E ≫ (balancedFunctors.{w} p r l E).ι)
  rw [balancedRestriction_ι, balancedRestriction_ι, areNaturallyEquivalent_iff_natEquiv]
  exact CobordismGeneral.Localisation.natEquiv_comp_left _
    (natEquiv_pre_app (areNaturallyEquivalent_iff_natEquiv.1 h))

/-- Precomposition with a functor that preserves small colimits, on functors that preserve
them. -/
theorem exists_precomposition {X Y : SSet.{w + 1}} (E : SSet.{w + 1}) {k : X ⟶ Y}
    (hk : SSet.PreservesSmallColimits.{w} k) :
    ∃ R : (cocontinuousFunctors.{w} Y E : SSet.{w + 1}) ⟶ cocontinuousFunctors.{w} X E,
      R ≫ (cocontinuousFunctors.{w} X E).ι =
        (cocontinuousFunctors.{w} Y E).ι ≫ (MonoidalClosed.pre k).app E := by
  refine ⟨Subcomplex.lift ((cocontinuousFunctors.{w} Y E).ι ≫ (MonoidalClosed.pre k).app E)
    (range_le_fullSubcomplex _ fun x => ?_), rfl⟩
  refine (vertex_mem_fullSubcomplex_iff _).1 ((mem_cocontinuousFunctors_iff _).2 ?_)
  convert PresentableObj.preservesSmallColimits_comp hk ((mem_cocontinuousFunctors_iff x.1).1 x.2)
  rw [Equiv.symm_apply_eq]
  exact congrArg (((MonoidalClosed.pre k).app E).app _)
    ((homVertexEquiv Y E).apply_symm_apply x.1).symm

/-- **A universal balanced functor followed by an equivalence of its target is universal.** -/
theorem comp_isEquivalence (hP : IsRelativeTensor.{w} p r l P) {T' : SSet.{w + 1}} {e : T ⟶ T'}
    (he : InfinityCat.IsEquivalence e) : IsRelativeTensor.{w} p r l (P ≫ e) := by
  obtain ⟨_, _, e', h₁, h₂⟩ := id he
  have hc : SSet.PreservesSmallColimits.{w} e := he.preservesSmallColimits
  have hc' : SSet.PreservesSmallColimits.{w} e' := InfinityCat.IsEquivalence.preservesSmallColimits
    ⟨inferInstance, inferInstance, e, h₂.symm, h₁.symm⟩
  have hb := hP.isBalancedCocontinuous.comp hc
  refine ⟨hP.right, hP.left, inferInstance,
    hasSmallColimits_of_isEquivalence he hP.hasSmallColimits, hb, fun E _ hE =>
      ⟨_, balancedRestriction_ι hb E, ?_⟩⟩
  obtain ⟨S, hS⟩ := exists_precomposition E hc
  obtain ⟨S', hS'⟩ := exists_precomposition E hc'
  have hSS : ∀ {X Y : SSet.{w + 1}} {a : X ⟶ Y} {b : Y ⟶ X} [Quasicategory X],
      AreNaturallyEquivalent (a ≫ b) (𝟙 X) →
      AreNaturallyEquivalent ((MonoidalClosed.pre b).app E ≫ (MonoidalClosed.pre a).app E)
        (𝟙 ((ihom X).obj E)) := fun {X _ a b _} h => by
    have := natEquiv_pre_app (E := E) (areNaturallyEquivalent_iff_natEquiv.1 h)
    rw [MonoidalClosed.pre_map, NatTrans.comp_app, MonoidalClosed.pre_id] at this
    exact areNaturallyEquivalent_iff_natEquiv.2 this
  have hSe : InfinityCat.IsEquivalence S := by
    refine ⟨inferInstance, inferInstance, S', areNaturallyEquivalent_of_comp_ι ?_,
      areNaturallyEquivalent_of_comp_ι ?_⟩
    · change AreNaturallyEquivalent (𝟙 _ ≫ (cocontinuousFunctors.{w} T' E).ι)
        ((S ≫ S') ≫ (cocontinuousFunctors.{w} T' E).ι)
      rw [Category.assoc, hS', reassoc_of% hS, Category.id_comp]
      simpa using ((hSS h₂).comp_left (cocontinuousFunctors.{w} T' E).ι).symm
    · change AreNaturallyEquivalent ((S' ≫ S) ≫ (cocontinuousFunctors.{w} T E).ι)
        (𝟙 _ ≫ (cocontinuousFunctors.{w} T E).ι)
      rw [Category.assoc, hS, reassoc_of% hS', Category.id_comp]
      simpa using (hSS h₁.symm).comp_left (cocontinuousFunctors.{w} T E).ι
  rw [show balancedRestriction hb E = S ≫ balancedRestriction hP.isBalancedCocontinuous E from
    (cancel_mono (balancedFunctors.{w} p r l E).ι).1 (by
      rw [balancedRestriction_ι, Category.assoc, balancedRestriction_ι, reassoc_of% hS,
        MonoidalClosed.pre_map, NatTrans.comp_app])]
  exact hSe.comp_isEquivalence (hP.isEquivalence_balancedRestriction hE)

end IsRelativeTensor

end FurtherTheory
