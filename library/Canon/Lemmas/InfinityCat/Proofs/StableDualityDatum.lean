import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraPresentable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.SpectraStable
import Canon.Bridge.Proofs.InfinityCat.SpectraUniversal.UniversalProperty
import Canon.InfinityCat.StableDuality
import Canon.Lemmas.InfinityCat.Proofs.CompactPoint
import Canon.Lemmas.InfinityCat.Proofs.CompositionTensor
import Canon.Lemmas.InfinityCat.Proofs.IdempotentObject
import Canon.Lemmas.InfinityCat.Proofs.TensorAssociativity
import Canon.Lemmas.InfinityCat.UnitConstraintExistence

/-!
# Dualities are duality data for the tensor product

Presentable stable infinity-categories have a tensor product with the infinity-category `Sp` of
spectra as unit.  A duality datum between `C` and `D` is a pair of functors `ε : C ⊗ D ⟶ Sp` and
`μ : Sp ⟶ D ⊗ C` that preserve colimits, for which the composites `C ⟶ C ⊗ D ⊗ C ⟶ C` and
`D ⟶ D ⊗ C ⊗ D ⟶ D` are equivalent to the identities.  A functor `e : C × D ⟶ Sp` is a duality in
the sense of `InfinityCat.IsStableDuality` exactly when its extension to `C ⊗ D` belongs to such a
datum.

See more: Gaitsgory–Rozenblyum, Chapter 1, Section 6.3.

## Main definitions

* `InfinityCat.IsTripleTensorProduct`: the tensor product of three infinity-categories.
* `InfinityCat.IsDualityDatum`: duality data.

## Main results

* `InfinityCat.isStableDuality_iff_exists_isDualityDatum`: the comparison.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityFoundations (spectra omegaInfinity)

namespace InfinityCat

section Definitions

variable {A B C AB BC X : SSet.{u}}

/-- Let `P : B × C ⟶ BC` and `Q : A × B ⟶ AB` exhibit `BC` as `B ⊗ C` and `AB` as `A ⊗ B`. The
functors `L : A × BC ⟶ X` and `R : AB × C ⟶ X` exhibit `X` as the *tensor product* `A ⊗ B ⊗ C` of
presentable stable infinity-categories: by `L` it is `A ⊗ (B ⊗ C)`, by `R` it is `(A ⊗ B) ⊗ C`, and
the exterior products `a ⊠ (b ⊠ c)` and `(a ⊠ b) ⊠ c` agree, naturally in the three variables. -/
structure IsTripleTensorProduct (P : B ⊗ C ⟶ BC) (Q : A ⊗ B ⟶ AB) (L : A ⊗ BC ⟶ X)
    (R : AB ⊗ C ⟶ X) : Prop where
  /-- By `L` the tensor product is `A ⊗ (B ⊗ C)`. -/
  left : IsStableTensorProduct.{w} L
  /-- By `R` it is `(A ⊗ B) ⊗ C`. -/
  right : IsStableTensorProduct.{w} R
  /-- The exterior products agree. -/
  associator : AreNaturallyEquivalent ((α_ A B C).hom ≫ (A ◁ P) ≫ L) ((Q ▷ C) ≫ R)

end Definitions

variable {C D CD DC : SSet.{w + 1}}

/-- Let `P : C × D ⟶ CD` and `Q : D × C ⟶ DC` exhibit `CD` as `C ⊗ D` and `DC` as `D ⊗ C`. Functors
`ε : C ⊗ D ⟶ Sp` and `μ : Sp ⟶ D ⊗ C` that preserve small colimits are a *duality datum* between
`C` and `D` when the composites `C ⟶ C ⊗ D ⊗ C ⟶ C` of `id ⊗ μ` and `ε ⊗ id` and
`D ⟶ D ⊗ C ⊗ D ⟶ D` of `μ ⊗ id` and `id ⊗ ε` are naturally equivalent to the identities, for all
choices of the tensor products of three infinity-categories, of the unitors `a`, by which
`C = Sp ⊗ C = C ⊗ Sp`, and of the tensor products of functors.

See more: gaitsgory-rozenblyum-vol1 p.97 -/
structure IsDualityDatum (S : spectra.{w} _⦋0⦌) (P : C ⊗ D ⟶ CD) (Q : D ⊗ C ⟶ DC)
    (ε : CD ⟶ spectra.{w}) (μ : spectra.{w} ⟶ DC) : Prop where
  /-- The functor `C ⊗ D ⟶ Sp` preserves small colimits. -/
  counit : SSet.PreservesSmallColimits.{w} ε
  /-- The functor `Sp ⟶ D ⊗ C` preserves small colimits. -/
  unit : SSet.PreservesSmallColimits.{w} μ
  /-- The composite `C ⟶ C ⊗ D ⊗ C ⟶ C` is the identity. -/
  left : ∀ (X : SSet.{w + 1}) (L : C ⊗ DC ⟶ X) (R : CD ⊗ C ⟶ X) (a : spectra.{w} ⊗ C ⟶ C)
    (η : C ⊗ Δ[1] ⟶ C) (m : C ⟶ X) (n : X ⟶ C), IsTripleTensorProduct.{w} Q P L R →
    IsUnitor.{w} S a η → IsFunctorTensor.{w} ((β_ C spectra.{w}).hom ≫ a) L (𝟙 C) μ m →
    IsFunctorTensor.{w} R a ε (𝟙 C) n → AreNaturallyEquivalent (m ≫ n) (𝟙 C)
  /-- The composite `D ⟶ D ⊗ C ⊗ D ⟶ D` is the identity. -/
  right : ∀ (X : SSet.{w + 1}) (L : D ⊗ CD ⟶ X) (R : DC ⊗ D ⟶ X) (a : spectra.{w} ⊗ D ⟶ D)
    (η : D ⊗ Δ[1] ⟶ D) (m : D ⟶ X) (n : X ⟶ D), IsTripleTensorProduct.{w} P Q L R →
    IsUnitor.{w} S a η → IsFunctorTensor.{w} a R μ (𝟙 D) m →
    IsFunctorTensor.{w} L ((β_ D spectra.{w}).hom ≫ a) (𝟙 D) ε n →
    AreNaturallyEquivalent (m ≫ n) (𝟙 D)

/-! ### One composite -/

section Composite

variable {A B T Z U : SSet.{u}} [Quasicategory Z]

/-- A functor on `T × Z`, for a tensor product `T = A ⊗ B`, is determined by its values on exterior
products: if one has a given restriction and is `z` at the object `t`, then some such functor is the
identity at `t` exactly when `z` is. -/
theorem exists_contraction_iff {P : A ⊗ B ⟶ T} (hP : IsStableTensorProduct.{w} P)
    (hZ : IsPresentable.{w} Z) (hZs : IsStableCategory Z) {k : (A ⊗ B) ⊗ Z ⟶ Z} {t : T _⦋0⦌}
    {G : T ⊗ Z ⟶ Z} (hG : PreservesColimitsInEachVariable.{w} G)
    (h₁ : AreNaturallyEquivalent ((P ▷ Z) ≫ G) k) {z : Z ⟶ Z}
    (h₂ : AreNaturallyEquivalent (lift (SSet.const t) (𝟙 Z) ≫ G) z) :
    (∃ G' : T ⊗ Z ⟶ Z, PreservesColimitsInEachVariable.{w} G' ∧
      AreNaturallyEquivalent ((P ▷ Z) ≫ G') k ∧
      AreNaturallyEquivalent (lift (SSet.const t) (𝟙 Z) ≫ G') (𝟙 Z)) ↔
      AreNaturallyEquivalent z (𝟙 Z) := by
  refine ⟨fun ⟨G', hG', h₁', h₂'⟩ => ?_, fun h => ⟨G, hG, h₁, h₂.trans h⟩⟩
  have e := hP.areNaturallyEquivalent_of_whiskerRight hZ hZs hG.1 hG'.1 (h₁.trans h₁'.symm)
  exact h₂.symm.trans ((e.comp_left _).trans h₂')

/-- Contractions pass to another tensor product. -/
theorem exists_contraction_of_tensor {T' : SSet.{u}} [Quasicategory T] {P : A ⊗ B ⟶ T}
    {P' : A ⊗ B ⟶ T'} {g : T' ⟶ T} (hg : SSet.PreservesSmallColimits.{w} g)
    (hP : AreNaturallyEquivalent (P' ≫ g) P) {t : T _⦋0⦌} {t' : T' _⦋0⦌}
    (ht : T.VertexIso (g.app _ t') t) {k k' : (A ⊗ B) ⊗ Z ⟶ Z} (hk : AreNaturallyEquivalent k k')
    (h : ∃ G : T ⊗ Z ⟶ Z, PreservesColimitsInEachVariable.{w} G ∧
      AreNaturallyEquivalent ((P ▷ Z) ≫ G) k ∧
      AreNaturallyEquivalent (lift (SSet.const t) (𝟙 Z) ≫ G) (𝟙 Z)) :
    ∃ G : T' ⊗ Z ⟶ Z, PreservesColimitsInEachVariable.{w} G ∧
      AreNaturallyEquivalent ((P' ▷ Z) ≫ G) k' ∧
      AreNaturallyEquivalent (lift (SSet.const t') (𝟙 Z) ≫ G) (𝟙 Z) := by
  obtain ⟨G, hG, h₁, h₂⟩ := h
  refine ⟨(g ▷ Z) ≫ G, hG.whiskerRight_comp hg, ?_, ?_⟩
  · rw [← Category.assoc, ← comp_whiskerRight]
    exact ((hP.whiskerRight Z).comp_right G).trans (h₁.trans hk)
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact (areNaturallyEquivalent_row G ht).trans h₂

end Composite

/-- Functors that preserve small colimits have a tensor product. -/
theorem IsStableTensorProduct.exists_isFunctorTensor {A A' B B' T T' : SSet.{u}} {P : A ⊗ B ⟶ T}
    (hP : IsStableTensorProduct.{w} P) {P' : A' ⊗ B' ⟶ T'} (hP' : IsStableTensorProduct.{w} P')
    {f : A ⟶ A'} {g : B ⟶ B'} (hf : SSet.PreservesSmallColimits.{w} f)
    (hg : SSet.PreservesSmallColimits.{w} g) : ∃ h : T ⟶ T', IsFunctorTensor.{w} P P' f g h := by
  obtain ⟨⟨hT, -⟩, -⟩ := id hP
  obtain ⟨⟨hT', hTp'⟩, hTs', hG, -⟩ := hP'
  obtain ⟨h, hh, e⟩ := exists_extension (T := ⟨T, hT⟩) (E := ⟨T', hT'⟩) hP hTp' hTs'
    (preservesColimitsInEachVariable_tensorHom_comp hf hg hG)
  exact ⟨h.hom, hh, e⟩

section Left

variable {C D CD DC X U : SSet.{u}} [Quasicategory C] {P : C ⊗ D ⟶ CD}
  {Q : D ⊗ C ⟶ DC} {S : U _⦋0⦌} {ε : CD ⟶ U} {μ : U ⟶ DC} {e : C ⊗ D ⟶ U}

/-- **The first composite.** -/
theorem exists_contractRight_iff (hQ : IsStableTensorProduct.{w} Q) (hC : IsPresentable.{w} C)
    (hCs : IsStableCategory C) (he : AreNaturallyEquivalent (P ≫ ε) e) {L : C ⊗ DC ⟶ X}
    {R : CD ⊗ C ⟶ X} (hX : IsTripleTensorProduct.{w} Q P L R) {a : U ⊗ C ⟶ C}
    (ha : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 C) ≫ a) (𝟙 C)) {m : C ⟶ X} {n : X ⟶ C}
    (hm : IsFunctorTensor.{w} ((β_ C U).hom ≫ a) L (𝟙 C) μ m)
    (hn : IsFunctorTensor.{w} R a ε (𝟙 C) n) :
    (∃ G : DC ⊗ C ⟶ C, PreservesColimitsInEachVariable.{w} G ∧
      AreNaturallyEquivalent ((Q ▷ C) ≫ G) (contractRight a e) ∧
      AreNaturallyEquivalent (lift (SSet.const (μ.app _ S)) (𝟙 C) ≫ G) (𝟙 C)) ↔
      AreNaturallyEquivalent (m ≫ n) (𝟙 C) := by
  obtain ⟨⟨_, -⟩, -⟩ := id hX.left
  let ρ : (D ⊗ C) ⊗ C ⟶ (C ⊗ D) ⊗ C :=
    lift (lift (snd _ _) (fst _ _ ≫ fst _ _)) (fst _ _ ≫ snd _ _)
  refine exists_contraction_iff hQ hC hCs (G := (β_ DC C).hom ≫ L ≫ n)
    ((preservesColimitsInEachVariable_braiding_comp_iff _).2 (hX.left.2.2.1.comp hn.1)) ?_ ?_
  · have h₁ := (hX.associator.comp_right n).comp_left ρ
    have h₂ := hn.2.comp_left (ρ ≫ (P ▷ C))
    have h₃ := ((he.whiskerRight C).comp_right a).comp_left ρ
    exact h₁.trans (h₂.trans h₃)
  · have h₁ := hm.2.comp_left (lift (𝟙 C) (SSet.const S))
    have h₂ : lift (𝟙 C) (SSet.const S) ≫ (𝟙 C ⊗ₘ μ) ≫ L =
        lift (SSet.const (μ.app _ S)) (𝟙 C) ≫ (β_ DC C).hom ≫ L := by
      rw [← Category.assoc, lift_map, SSet.const_comp, Category.comp_id, ← Category.assoc,
        lift_braiding_hom]
    rw [h₂] at h₁
    exact (h₁.symm.trans (ha.comp_right m)).comp_right n

end Left

section Right

variable {C D CD DC X U : SSet.{u}} [Quasicategory D] {P : C ⊗ D ⟶ CD}
  {Q : D ⊗ C ⟶ DC} {S : U _⦋0⦌} {ε : CD ⟶ U} {μ : U ⟶ DC} {e : C ⊗ D ⟶ U}

/-- **The second composite.** -/
theorem exists_contractLeft_iff (hQ : IsStableTensorProduct.{w} Q) (hD : IsPresentable.{w} D)
    (hDs : IsStableCategory D) (he : AreNaturallyEquivalent (P ≫ ε) e) {L : D ⊗ CD ⟶ X}
    {R : DC ⊗ D ⟶ X} (hX : IsTripleTensorProduct.{w} P Q L R) {a : U ⊗ D ⟶ D}
    (ha : AreNaturallyEquivalent (lift (SSet.const S) (𝟙 D) ≫ a) (𝟙 D)) {m : D ⟶ X} {n : X ⟶ D}
    (hm : IsFunctorTensor.{w} a R μ (𝟙 D) m)
    (hn : IsFunctorTensor.{w} L ((β_ D U).hom ≫ a) (𝟙 D) ε n) :
    (∃ G : DC ⊗ D ⟶ D, PreservesColimitsInEachVariable.{w} G ∧
      AreNaturallyEquivalent ((Q ▷ D) ≫ G) (contractLeft a e) ∧
      AreNaturallyEquivalent (lift (SSet.const (μ.app _ S)) (𝟙 D) ≫ G) (𝟙 D)) ↔
      AreNaturallyEquivalent (m ≫ n) (𝟙 D) := by
  obtain ⟨⟨_, -⟩, -⟩ := id hX.left
  let ρ : (D ⊗ C) ⊗ D ⟶ (C ⊗ D) ⊗ D :=
    lift (lift (fst _ _ ≫ snd _ _) (snd _ _)) (fst _ _ ≫ fst _ _)
  refine exists_contraction_iff hQ hD hDs (G := R ≫ n) (hX.right.2.2.1.comp hn.1) ?_ ?_
  · have h₁ := hX.associator.comp_right n
    have h₂ := hn.2.comp_left ((α_ D C D).hom ≫ (D ◁ P))
    have h₃ := ((he.whiskerRight D).comp_right a).comp_left ρ
    exact h₁.symm.trans (h₂.trans h₃)
  · have h₁ := hm.2.comp_left (lift (SSet.const S) (𝟙 D))
    rw [← Category.assoc _ (μ ⊗ₘ 𝟙 D) R, lift_map, SSet.const_comp, Category.comp_id] at h₁
    exact (h₁.symm.trans (ha.comp_right m)).comp_right n

end Right

/-! ### The comparison -/

/-- **Dualities are duality data.**  Let `S` be the sphere and let `P` and `Q` exhibit `CD` as
`C ⊗ D` and `DC` as `D ⊗ C`. A functor `e : C × D ⟶ Sp` is a duality between the presentable stable
infinity-categories `C` and `D` exactly when it is the restriction of a functor `ε : C ⊗ D ⟶ Sp`
that belongs to a duality datum. -/
theorem isStableDuality_iff_exists_isDualityDatum [Quasicategory C] [Quasicategory D]
    (hC : IsPresentable.{w} C) (hCs : IsStableCategory C) (hD : IsPresentable.{w} D)
    (hDs : IsStableCategory D) {L : infinityCategoryOfSpaces.{w} ⟶ spectra.{w}}
    (hL : IsLeftAdjoint L omegaInfinity.{w}) {P : C ⊗ D ⟶ CD} (hP : IsStableTensorProduct.{w} P)
    {Q : D ⊗ C ⟶ DC} (hQ : IsStableTensorProduct.{w} Q) {e : C ⊗ D ⟶ spectra.{w}} :
    IsStableDuality.{w} (L.app _ kanComplexNerve.point.{w}) e ↔
      ∃ (ε : CD ⟶ spectra.{w}) (μ : spectra.{w} ⟶ DC), AreNaturallyEquivalent (P ≫ ε) e ∧
        IsDualityDatum (L.app _ kanComplexNerve.point.{w}) P Q ε μ := by
  obtain ⟨_, hSp⟩ := InfinityFoundations.exists_isPresentable_spectra.{w}
  have hSs := InfinityFoundations.isStableCategory_spectra.{w}
  obtain ⟨⟨_, hCD⟩, hCDs, hPc, -⟩ := id hP
  obtain ⟨⟨_, hDC⟩, hDCs, -⟩ := id hQ
  have hid : ∀ {Y : SSet.{w + 1}} [Quasicategory Y], SSet.PreservesSmallColimits.{w} (𝟙 Y) :=
    fun {Y} _ => PresentableObj.preservesSmallColimits_id Y
  let S := L.app (op ⦋0⦌) kanComplexNerve.point.{w}
  have hev : ∀ (E : SSet.{w + 1}) [E.Quasicategory], IsPresentable.{w} E → IsStableCategory E →
      IsEquivalence ((cocontinuousFunctors.{w} spectra.{w} E).ι ≫ SSet.evalAt E S) :=
    fun E _ hE hEs => InfinityFoundations.isEquivalence_evalAt_spectra hL E hE hEs
  constructor
  · rintro ⟨he, T, P₀, bD, θD, bC, θC, t, hP₀, hbD, hbC, h, h'⟩
    obtain ⟨⟨_, hT⟩, hTs, -⟩ := id hP₀
    obtain ⟨ε, hε, heε⟩ := IsStableTensorProduct.exists_extension (T := ⟨CD, inferInstance⟩)
      (E := ⟨spectra.{w}, inferInstance⟩) hP hSp hSs he
    obtain ⟨g, hg, hgQ⟩ := hQ.exists_isFunctorTensor hP₀ (hid (Y := D)) (hid (Y := C))
    obtain ⟨g', hg', hgP⟩ := hP₀.exists_isFunctorTensor hQ (hid (Y := D)) (hid (Y := C))
    rw [id_tensorHom_id, Category.id_comp] at hgQ hgP
    have hgg : AreNaturallyEquivalent (g' ≫ g) (𝟙 T) := by
      obtain ⟨R, hR, hRe⟩ := hP₀.2.2.2 T inferInstance hT hTs
      exact CocontinuousRestriction.areNaturallyEquivalent hR hRe
        (PresentableObj.preservesSmallColimits_comp hg' hg) hid ((hgP.comp_right g).trans hgQ)
    obtain ⟨μ, hμ, i, hi⟩ :=
      exists_cocontinuous_of_isEquivalence_evalAt S (hev DC hDC hDCs) (g'.app _ t)
    have ht : T.VertexIso (g.app _ (μ.app _ S)) t := by
      obtain ⟨a⟩ := nonempty_hoIso_map g (nonempty_hoIso_of_edge i hi)
      obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent hgg t
      exact ⟨a ≪≫ b⟩
    have hact : ∀ {Z : SSet.{w + 1}} {a b : spectra.{w} ⊗ Z ⟶ Z} {η θ : Z ⊗ Δ[1] ⟶ Z},
        IsUnitor.{w} S a η → IsUnitor.{w} S b θ → AreNaturallyEquivalent b a :=
      fun {Z a b η θ} ha hb => by
        obtain ⟨_, hp⟩ := ha.2.2.2.1
        exact areNaturallyEquivalent_of_evaluation (hev Z hp ha.2.2.2.2) hb.1.1 ha.1.1
          (AreNaturallyEquivalent.trans ⟨θ, hb.2.1⟩ (AreNaturallyEquivalent.symm ⟨η, ha.2.1⟩))
    exact ⟨ε.hom, μ, heε, hε, hμ,
      fun X L R a η m n hX ha hm hn => (exists_contractRight_iff hQ hC hCs heε hX ⟨η, ha.2.1⟩ hm
        hn).1 (exists_contraction_of_tensor hg hgQ ht ((hact ha hbC).comp_left _) h'),
      fun X L R a η m n hX ha hm hn => (exists_contractLeft_iff hQ hD hDs heε hX ⟨η, ha.2.1⟩ hm
        hn).1 (exists_contraction_of_tensor hg hgQ ht ((hact ha hbD).comp_left _) h)⟩
  · rintro ⟨ε, μ, he, h⟩
    have hSu : ∃ e : SSet.Edge kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ S),
        IsUniversalArrow omegaInfinity.{w} e := by
      obtain ⟨v, -, -, hv⟩ := hL
      obtain ⟨e, -, he⟩ := hv kanComplexNerve.point.{w}
      exact ⟨e, he⟩
    obtain ⟨aC, ηC, haC, hηC⟩ := exists_isUnitConstraint hC (hev C hC hCs)
    obtain ⟨aD, ηD, haD, hηD⟩ := exists_isUnitConstraint hD (hev D hD hDs)
    have hTC := isStableTensorProduct_of_unit haC ⟨ηC, hηC⟩ hC hCs fun E _ => hev E
    have hTD := isStableTensorProduct_of_unit haD ⟨ηD, hηD⟩ hD hDs fun E _ => hev E
    have hUC : IsUnitor.{w} S aC ηC := ⟨haC, hηC, hSu, ⟨inferInstance, hC⟩, hCs⟩
    have hUD : IsUnitor.{w} S aD ηD := ⟨haD, hηD, hSu, ⟨inferInstance, hD⟩, hDs⟩
    obtain ⟨X, M, hM⟩ := exists_isStableTensorProduct hC hDC hDCs
    obtain ⟨R, hR, eR⟩ := hQ.exists_associator hP hC hC hCs hM
    obtain ⟨m, hm⟩ := hTC.braiding_comp.exists_isFunctorTensor hM hid h.unit
    obtain ⟨n, hn⟩ := hR.exists_isFunctorTensor hTC h.counit hid
    obtain ⟨X', M', hM'⟩ := exists_isStableTensorProduct hD hCD hCDs
    obtain ⟨R', hR', eR'⟩ := hP.exists_associator hQ hD hD hDs hM'
    obtain ⟨m', hm'⟩ := hTD.exists_isFunctorTensor hR' h.unit hid
    obtain ⟨n', hn'⟩ := hM'.exists_isFunctorTensor hTD.braiding_comp hid h.counit
    exact ⟨(hPc.comp h.counit).of_areNaturallyEquivalent (fun K hK => hSp.hasColimitsOfShape hK) he,
      DC, Q, aD, ηD, aC, ηC, μ.app _ S, hQ, hUD, hUC,
      (exists_contractLeft_iff hQ hD hDs he ⟨hM', hR', eR'⟩ ⟨ηD, hηD⟩ hm' hn').2
        (h.right X' M' R' aD ηD m' n' ⟨hM', hR', eR'⟩ hUD hm' hn'),
      (exists_contractRight_iff hQ hC hCs he ⟨hM, hR, eR⟩ ⟨ηC, hηC⟩ hm hn).2
        (h.left X M R aC ηC m n ⟨hM, hR, eR⟩ hUC hm hn)⟩

end InfinityCat
