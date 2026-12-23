import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.LeftFibrationInvertible
import Canon.Lemmas.InfinityCat.PullbackCoproductClasses
import Canon.Lemmas.InfinityCat.StronglyInitialInvariant
import Canon.Lemmas.InfinityCat.UnitObjects

/-!
# Initial vertices of fibre products from coproducts

In a fibre product of two left fibrations with strongly initial vertices that has a strongly
initial vertex, a vertex is strongly initial as soon as its two legs exhibit its image as a
coproduct in the homotopy category of the base.

## Main results

* `InfinityCat.existsUnique_of_isPullback`: the coproduct, from a fibre product with given legs.
* `InfinityCat.isStronglyInitial_of_isPullback_of_bijective`.
* `InfinityCat.isStronglyInitial_pullback_of_existsUnique`: the same for the standard pullback.
-/

universe u

open CategoryTheory Limits SSet Simplicial Opposite

noncomputable section

namespace InfinityCat

/-- The class of an edge with its end moved along an equality. -/
theorem edgeClass_ofEq_tgt {X : SSet.{u}} {a b b' : X _⦋0⦌} (e : Edge a b) (h : b = b') :
    edgeClass (e.ofEq rfl h) = edgeClass e ≫ eqToHom (congrArg hoObj h) := by
  subst h
  exact (Category.comp_id _).symm

/-- A pair of maps with which precomposition is bijective differs from another such pair by an
isomorphism. -/
theorem isIso_of_bijective_comp {D : Type*} [Category D] {a b v w : D} {i₁ : a ⟶ v} {i₂ : b ⟶ v}
    {j₁ : a ⟶ w} {j₂ : b ⟶ w} (hv : ∀ z, Function.Bijective fun t : v ⟶ z => (i₁ ≫ t, i₂ ≫ t))
    (hw : ∀ z, Function.Bijective fun t : w ⟶ z => (j₁ ≫ t, j₂ ≫ t)) {c : v ⟶ w}
    (h₁ : i₁ ≫ c = j₁) (h₂ : i₂ ≫ c = j₂) : IsIso c := by
  obtain ⟨d, hd⟩ := (hw v).2 (i₁, i₂)
  simp only [Prod.mk.injEq] at hd
  refine ⟨d, (hv v).1 ?_, (hw w).1 ?_⟩
  · simp only [reassoc_of% h₁, reassoc_of% h₂, hd.1, hd.2, Category.comp_id]
  · simp only [reassoc_of% hd.1, reassoc_of% hd.2, h₁, h₂, Category.comp_id]

/-- **The coproduct of two corepresenting vertices**, from a fibre product with given legs. -/
theorem existsUnique_of_isPullback {B X₁ X₂ P : SSet.{u}} [Quasicategory B] [Quasicategory X₁]
    [Quasicategory X₂] {r₁ : X₁ ⟶ B} {r₂ : X₂ ⟶ B} {l₁ : P ⟶ X₁} {l₂ : P ⟶ X₂}
    (h : IsPullback l₁ l₂ r₁ r₂) (hr₁ : leftFibrations r₁) (hr₂ : leftFibrations r₂)
    {ι₁ : X₁ _⦋0⦌} {ι₂ : X₂ _⦋0⦌} (h₁ : IsStronglyInitial ι₁) (h₂ : IsStronglyInitial ι₂)
    {w : P _⦋0⦌} (hw : IsStronglyInitial w) (k₁ : hoObj ι₁ ⟶ hoObj (l₁.app _ w))
    (k₂ : hoObj ι₂ ⟶ hoObj (l₂.app _ w)) (H : r₂.app _ (l₂.app _ w) = r₁.app _ (l₁.app _ w))
    (z : B _⦋0⦌) (p₁ : hoObj (r₁.app _ ι₁) ⟶ hoObj z) (p₂ : hoObj (r₂.app _ ι₂) ⟶ hoObj z) :
    ∃! t : hoObj (r₁.app _ (l₁.app _ w)) ⟶ hoObj z,
      imageClass r₁ k₁ ≫ t = p₁ ∧ (imageClass r₂ k₂ ≫ eqToHom (congrArg hoObj H)) ≫ t = p₂ := by
  have e₁ : (pullback.fst r₁ r₂).app _ (h.isoPullback.hom.app _ w) = l₁.app _ w :=
    congrArg (fun φ : P ⟶ X₁ => φ.app _ w) h.isoPullback_hom_fst
  have e₂ : (pullback.snd r₁ r₂).app _ (h.isoPullback.hom.app _ w) = l₂.app _ w :=
    congrArg (fun φ : P ⟶ X₂ => φ.app _ w) h.isoPullback_hom_snd
  have key : ∀ (a₁ : X₁ _⦋0⦌) (a₂ : X₂ _⦋0⦌),
      (pullback.fst r₁ r₂).app _ (h.isoPullback.hom.app _ w) = a₁ →
      (pullback.snd r₁ r₂).app _ (h.isoPullback.hom.app _ w) = a₂ →
      ∀ (k₁ : hoObj ι₁ ⟶ hoObj a₁) (k₂ : hoObj ι₂ ⟶ hoObj a₂)
        (H : r₂.app _ a₂ = r₁.app _ a₁),
      ∃! t : hoObj (r₁.app _ a₁) ⟶ hoObj z,
        imageClass r₁ k₁ ≫ t = p₁ ∧
          (imageClass r₂ k₂ ≫ eqToHom (congrArg hoObj H)) ≫ t = p₂ := by
    rintro _ _ rfl rfl k₁ k₂ H
    exact existsUnique_of_isStronglyInitial_pullback hr₁ hr₂ h₁ h₂
      ((isStronglyInitial_app_iff_of_isIso h.isoPullback.hom w).2 hw) k₁ k₂ z p₁ p₂
  exact key _ _ e₁ e₂ k₁ k₂ H

variable {B X₁ X₂ P : SSet.{u}} [Quasicategory B] [Quasicategory X₁] [Quasicategory X₂]

/-- **A vertex of a fibre product over a coproduct is strongly initial.** -/
theorem isStronglyInitial_of_isPullback_of_bijective {r₁ : X₁ ⟶ B} {r₂ : X₂ ⟶ B} {l₁ : P ⟶ X₁}
    {l₂ : P ⟶ X₂} (h : IsPullback l₁ l₂ r₁ r₂) (hr₁ : leftFibrations r₁)
    (hr₂ : leftFibrations r₂) {ι₁ : X₁ _⦋0⦌} {ι₂ : X₂ _⦋0⦌} (h₁ : IsStronglyInitial ι₁)
    (h₂ : IsStronglyInitial ι₂) (hP : ∃ w₀ : P _⦋0⦌, IsStronglyInitial w₀) {w : P _⦋0⦌}
    (k₁ : hoObj ι₁ ⟶ hoObj (l₁.app _ w)) (k₂ : hoObj ι₂ ⟶ hoObj (l₂.app _ w))
    (H : r₂.app _ (l₂.app _ w) = r₁.app _ (l₁.app _ w))
    (huniv : ∀ z, Function.Bijective fun t : hoObj (r₁.app _ (l₁.app _ w)) ⟶ z =>
      (imageClass r₁ k₁ ≫ t, (imageClass r₂ k₂ ≫ eqToHom (congrArg hoObj H)) ≫ t)) :
    IsStronglyInitial w := by
  obtain ⟨w₀, hw₀⟩ := hP
  have hl₁ : leftFibrations l₁ :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp) h.flip hr₂
  have := hl₁.innerFibration
  have : Quasicategory P := quasicategory_of_innerFibration l₁
  obtain ⟨e⟩ := hw₀.nonempty_edge w
  obtain ⟨e₁⟩ := h₁.nonempty_edge (l₁.app _ w₀)
  obtain ⟨e₂⟩ := h₂.nonempty_edge (l₂.app _ w₀)
  have H₀ : r₂.app _ (l₂.app _ w₀) = r₁.app _ (l₁.app _ w₀) :=
    congrArg (fun φ : P ⟶ B => φ.app _ w₀) h.w.symm
  have hk₁ : k₁ = edgeClass e₁ ≫ imageClass l₁ (edgeClass e) := h₁.hom_eq _ _
  have hk₂ : k₂ = edgeClass e₂ ≫ imageClass l₂ (edgeClass e) := h₂.hom_eq _ _
  let c : hoObj (r₁.app _ (l₁.app _ w₀)) ⟶ hoObj (r₁.app _ (l₁.app _ w)) :=
    imageClass r₁ (imageClass l₁ (edgeClass e))
  have hnat : imageClass r₂ (imageClass l₂ (edgeClass e)) ≫ eqToHom (congrArg hoObj H) =
      eqToHom (congrArg hoObj H₀) ≫ c :=
    ((congrArg (· ≫ eqToHom (congrArg hoObj H)) (imageClass_imageClass l₂ r₂ (edgeClass e))).trans
      (imageClass_congr h.w.symm (edgeClass e))).trans
        (congrArg (eqToHom (congrArg hoObj H₀) ≫ ·) (imageClass_imageClass l₁ r₁ (edgeClass e)).symm)
  have hu₀ : ∀ z, Function.Bijective fun t : hoObj (r₁.app _ (l₁.app _ w₀)) ⟶ z =>
      (imageClass r₁ (edgeClass e₁) ≫ t,
        (imageClass r₂ (edgeClass e₂) ≫ eqToHom (congrArg hoObj H₀)) ≫ t) := fun z => by
    obtain ⟨z, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective z
    refine ⟨fun t t' htt => ?_, fun y => ?_⟩
    · simp only [Prod.mk.injEq] at htt
      exact (existsUnique_of_isPullback h hr₁ hr₂ h₁ h₂ hw₀ _ _ H₀ z _ _).unique
        ⟨htt.1, htt.2⟩ ⟨rfl, rfl⟩
    · obtain ⟨t, ht, -⟩ := existsUnique_of_isPullback h hr₁ hr₂ h₁ h₂ hw₀ _ _ H₀ z y.1 y.2
      exact ⟨t, Prod.ext ht.1 ht.2⟩
  have : IsIso c := by
    refine isIso_of_bijective_comp hu₀ huniv ?_ ?_
    · exact (imageClass_comp r₁ _ _).symm.trans (congrArg (imageClass r₁) hk₁.symm)
    · rw [hk₂]
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hnat.symm).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (imageClass_comp r₂ _ _).symm)
  have hρ : leftFibrations (l₁ ≫ r₁) :=
    MorphismProperty.comp_mem leftHornInclusions.{u}.rlp _ _ hl₁ hr₁
  have he : IsInvertibleEdge (e.map (l₁ ≫ r₁)) :=
    (isInvertibleEdge_iff_isIso_class _).2 (by
      exact (congrArg (fun t : hoObj (r₁.app _ (l₁.app _ w₀)) ⟶ hoObj (r₁.app _ (l₁.app _ w)) =>
        IsIso t) (imageClass_imageClass l₁ r₁ (edgeClass e))).mp ‹IsIso c›)
  obtain ⟨I⟩ := ((isInvertibleEdge_iff_edge e).2
    (hρ.isInvertibleEdge_of_map ((isInvertibleEdge_iff_edge _).1 he))).nonempty_invStruct
  exact hw₀.of_invStruct I

/-- **A vertex of the standard fibre product over a coproduct is strongly initial.** -/
theorem isStronglyInitial_pullback_of_existsUnique {r₁ : X₁ ⟶ B} {r₂ : X₂ ⟶ B}
    (hr₁ : leftFibrations r₁) (hr₂ : leftFibrations r₂) {ι₁ : X₁ _⦋0⦌} {ι₂ : X₂ _⦋0⦌}
    (h₁ : IsStronglyInitial ι₁) (h₂ : IsStronglyInitial ι₂)
    (hex : ∃ w₀ : (pullback r₁ r₂ : SSet.{u}) _⦋0⦌, IsStronglyInitial w₀)
    {w : (pullback r₁ r₂ : SSet.{u}) _⦋0⦌}
    (k₁ : hoObj ι₁ ⟶ hoObj ((pullback.fst r₁ r₂).app _ w))
    (k₂ : hoObj ι₂ ⟶ hoObj ((pullback.snd r₁ r₂).app _ w))
    (hw : ∀ (z : B _⦋0⦌) (p₁ : hoObj (r₁.app _ ι₁) ⟶ hoObj z)
      (p₂ : hoObj (r₂.app _ ι₂) ⟶ hoObj z),
      ∃! t : hoObj (r₁.app _ ((pullback.fst r₁ r₂).app _ w)) ⟶ hoObj z,
        imageClass r₁ k₁ ≫ t = p₁ ∧
          (imageClass r₂ k₂ ≫ eqToHom (congrArg hoObj (snd_app_pullback w))) ≫ t = p₂) :
    IsStronglyInitial w := by
  refine isStronglyInitial_of_isPullback_of_bijective (IsPullback.of_hasPullback r₁ r₂) hr₁ hr₂
    h₁ h₂ hex k₁ k₂ (snd_app_pullback w) fun z => ?_
  obtain ⟨z, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective z
  refine ⟨fun t t' htt => ?_, fun y => ?_⟩
  · simp only [Prod.mk.injEq] at htt
    exact (hw z _ _).unique ⟨rfl, rfl⟩ ⟨htt.1.symm, htt.2.symm⟩
  · obtain ⟨t, ht, -⟩ := hw z y.1 y.2
    exact ⟨t, Prod.ext ht.1 ht.2⟩

end InfinityCat

end
