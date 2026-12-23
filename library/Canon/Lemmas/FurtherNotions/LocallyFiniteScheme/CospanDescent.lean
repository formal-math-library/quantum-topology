import Canon.Lemmas.DerivedGeometry.MappingPrestack.UnionComparison
import Canon.Lemmas.InfinityCat.LocalCospanComponents

/-!
# Descent along a cone over a cospan

When a left fibration descends to the union of two sieves of `L`, it descends along every cone over
a cospan in `L` whose vertex is initial in `L` and whose other three objects are initial in the two
sieves and in their intersection.

## Main results

* `FurtherNotions.LocallyFiniteScheme.isWeakEquivalence_precomp_union`: maps of unions.
* `FurtherNotions.LocallyFiniteScheme.restricts_cospan_of_union`: descent along the cone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

variable {B L : SSet.{u}} {W : Over B}

/-- A map carrying two parts to two parts is a weak equivalence on maps out of their unions when it
is one on the parts and on their intersection. -/
theorem isWeakEquivalence_precomp_union {C : SSet.{u}} (hW : SSet.leftFibrations W.hom) (p : L ⟶ B)
    (τ : C ⟶ L) {A₁ A₂ A₃ A₄ : L.Subcomplex} (sq : SSet.Subcomplex.BicartSq A₁ A₂ A₃ A₄)
    {A₁' A₂' A₃' A₄' : C.Subcomplex} (sq' : SSet.Subcomplex.BicartSq A₁' A₂' A₃' A₄')
    {t₁ : (A₁' : SSet.{u}) ⟶ (A₁ : SSet.{u})} {t₂ : (A₂' : SSet.{u}) ⟶ (A₂ : SSet.{u})}
    {t₃ : (A₃' : SSet.{u}) ⟶ (A₃ : SSet.{u})} {t₄ : (A₄' : SSet.{u}) ⟶ (A₄ : SSet.{u})}
    (h₁ : t₁ ≫ A₁.ι = A₁'.ι ≫ τ) (h₂ : t₂ ≫ A₂.ι = A₂'.ι ≫ τ) (h₃ : t₃ ≫ A₃.ι = A₃'.ι ≫ τ)
    (h₄ : t₄ ≫ A₄.ι = A₄'.ι ≫ τ)
    (w₁ : HigherCat.IsWeakEquivalence (mapOver.precomp t₁
      (show t₁ ≫ A₁.ι ≫ p = A₁'.ι ≫ τ ≫ p by rw [reassoc_of% h₁]) W.hom))
    (w₂ : HigherCat.IsWeakEquivalence (mapOver.precomp t₂
      (show t₂ ≫ A₂.ι ≫ p = A₂'.ι ≫ τ ≫ p by rw [reassoc_of% h₂]) W.hom))
    (w₃ : HigherCat.IsWeakEquivalence (mapOver.precomp t₃
      (show t₃ ≫ A₃.ι ≫ p = A₃'.ι ≫ τ ≫ p by rw [reassoc_of% h₃]) W.hom)) :
    HigherCat.IsWeakEquivalence (mapOver.precomp t₄
      (show t₄ ≫ A₄.ι ≫ p = A₄'.ι ≫ τ ≫ p by rw [reassoc_of% h₄]) W.hom) := by
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have : Fibration (sieveRes p W.hom sq.le₁₂) := hW.fibration_precomp _ rfl
  have : Fibration (sieveRes (τ ≫ p) W.hom sq'.le₁₂) := hW.fibration_precomp _ rfl
  refine Export.isWeakEquivalence_of_isPullback_cospan w₂ w₃ w₁ ?_ ?_
    (isPullback_precomp_union p (q := W.hom) sq)
    (isPullback_precomp_union (τ ≫ p) (q := W.hom) sq') ?_ ?_
  all_goals
    simp only [sieveRes, SSet.ArrowRetraction.precomp_comp]
    apply precomp_congr
  · rw [← cancel_mono A₂.ι]
    simp [h₁, h₂]
  · rw [← cancel_mono A₃.ι]
    simp [h₁, h₃]
  · rw [← cancel_mono A₄.ι]
    simp [h₂, h₄]
  · rw [← cancel_mono A₄.ι]
    simp [h₃, h₄]

variable {L' : SSet.{u}}

/-- **Cospans of initial points.** Descent to the union of two sieves gives descent along a cone
over a cospan whose objects are initial: its vertex among all objects, the two ends in the two
sieves, and the last object in their intersection. -/
theorem restricts_cospan_of_union (hW : SSet.leftFibrations W.hom) (p : L ⟶ B)
    {P₁ P₂ : Set (L _⦋0⦌)} (h₁ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₁ → b ∈ P₁)
    (h₂ : ∀ {a b : L _⦋0⦌}, SSet.Edge a b → a ∈ P₂ → b ∈ P₂)
    (hP : Restricts (subι p (fullSubcomplex L (P₁ ∪ P₂))) W) (σ : L' ⟶ L) {t : L' _⦋0⦌}
    (ht : SSet.leftAnodyne (SSet.const t : (Δ[0] : SSet.{u}) ⟶ L'))
    (hσ : IsStronglyInitial (σ.app _ t))
    (D : nerve (AsSmall.{u, 0, 0} WalkingCospan) ⟶ L') [Mono D]
    (hl : ∃ h, IsStronglyInitial (X := (fullSubcomplex L P₁ : SSet.{u}))
      ⟨(D ≫ σ).app _ (SSet.cospanVertex WalkingCospan.left), h⟩)
    (hr : ∃ h, IsStronglyInitial (X := (fullSubcomplex L P₂ : SSet.{u}))
      ⟨(D ≫ σ).app _ (SSet.cospanVertex WalkingCospan.right), h⟩)
    (ho : ∃ h, IsStronglyInitial (X := (fullSubcomplex L (P₁ ∩ P₂) : SSet.{u}))
      ⟨(D ≫ σ).app _ (SSet.cospanVertex WalkingCospan.one), h⟩)
    {f : L' ⟶ B} (hf : σ ≫ p = f) :
    Restricts (Over.homMk D rfl : Over.mk (D ≫ f) ⟶ Over.mk f) W := by
  subst hf
  let τ := D ≫ σ
  let sq := bicartSq_fullSubcomplex h₁ h₂
  let sq' : SSet.Subcomplex.BicartSq (SSet.leftLeg.{u} ⊓ SSet.rightLeg) SSet.leftLeg
      SSet.rightLeg ⊤ :=
    ⟨SSet.leftLeg_sup_rightLeg, rfl⟩
  obtain ⟨⟨vl, hvl, al⟩, ⟨vr, hvr, ar⟩, vo, hvo, ao⟩ := SSet.exists_leg_vertices.{u}
  obtain ⟨hl, il⟩ := hl
  obtain ⟨hr, ir⟩ := hr
  obtain ⟨ho, io⟩ := ho
  rw [vertex_mem_fullSubcomplex_iff] at hl hr ho
  -- the parts go to the parts
  have hv : ∀ z : (nerve (AsSmall.{u, 0, 0} WalkingCospan)) _⦋0⦌,
      ∃ o, z = SSet.cospanVertex o := fun z =>
    ⟨AsSmall.down.obj ((z : ComposableArrows _ 0).obj 0), ComposableArrows.ext₀ rfl⟩
  have kl : ∀ z : (SSet.leftLeg.{u} : SSet.{u}) _⦋0⦌, (SSet.leftLeg.ι ≫ τ).app _ z ∈ P₁ := by
    rintro ⟨z, hz⟩
    obtain ⟨_ | _ | _, rfl⟩ := hv z
    exacts [ho.1, hl, ((mem_objectSubcomplex_iff _).1 hz 0 rfl).elim]
  have kr : ∀ z : (SSet.rightLeg.{u} : SSet.{u}) _⦋0⦌, (SSet.rightLeg.ι ≫ τ).app _ z ∈ P₂ := by
    rintro ⟨z, hz⟩
    obtain ⟨_ | _ | _, rfl⟩ := hv z
    exacts [ho.2, ((mem_objectSubcomplex_iff _).1 hz 0 rfl).elim, hr]
  let t₂ : (SSet.leftLeg.{u} : SSet.{u}) ⟶ (fullSubcomplex L P₁ : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.leftLeg.ι ≫ τ) (range_le_fullSubcomplex _ kl)
  let t₃ : (SSet.rightLeg.{u} : SSet.{u}) ⟶ (fullSubcomplex L P₂ : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.rightLeg.ι ≫ τ) (range_le_fullSubcomplex _ kr)
  let t₁ : ((SSet.leftLeg.{u} ⊓ SSet.rightLeg : _) : SSet.{u}) ⟶
      (fullSubcomplex L (P₁ ∩ P₂) : SSet.{u}) :=
    SSet.Subcomplex.lift ((SSet.leftLeg ⊓ SSet.rightLeg).ι ≫ τ) (range_le_fullSubcomplex _ fun z =>
      ⟨kl ⟨z.1, z.2.1⟩, kr ⟨z.1, z.2.2⟩⟩)
  let t₄ : ((⊤ : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex) : SSet.{u}) ⟶
      (fullSubcomplex L (P₁ ∪ P₂) : SSet.{u}) :=
    SSet.Subcomplex.lift ((⊤ : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex).ι ≫ τ)
      (range_le_fullSubcomplex _ fun z => by
        obtain ⟨_ | _ | _, hz⟩ := hv z.1
        · exact Or.inl (congrArg (τ.app _) hz ▸ ho.1)
        · exact Or.inl (congrArg (τ.app _) hz ▸ hl)
        · exact Or.inr (congrArg (τ.app _) hz ▸ hr))
  have key : ∀ {X : SSet.{u}} {A : L.Subcomplex} (t : X ⟶ (A : SSet.{u})) (v : X _⦋0⦌)
      (_ : SSet.leftAnodyne (SSet.const v : (Δ[0] : SSet.{u}) ⟶ X)) {y : (A : SSet.{u}) _⦋0⦌}
      (_ : IsStronglyInitial y) (_ : t.app _ v = y) {f : X ⟶ B} (e : t ≫ A.ι ≫ p = f),
      HigherCat.IsWeakEquivalence (mapOver.precomp t e W.hom) := by
    rintro X A t v hv _ hy rfl f e
    refine isWeakEquivalence_precomp_of_comp_leftAnodyne hW _ _ hv ?_ _ e
    rw [SSet.const_comp, ← SSet.yonedaEquiv_symm_zero]
    exact hy.leftAnodyne
  have w₄ := isWeakEquivalence_precomp_union hW p τ sq sq' (t₁ := t₁) (t₂ := t₂) (t₃ := t₃)
    (t₄ := t₄) (SSet.Subcomplex.lift_ι _ _) (SSet.Subcomplex.lift_ι _ _)
    (SSet.Subcomplex.lift_ι _ _) (SSet.Subcomplex.lift_ι _ _)
    (key t₁ vo ao io (Subtype.ext (congrArg (τ.app _) hvo)) _)
    (key t₂ vl al il (Subtype.ext (congrArg (τ.app _) hvl)) _)
    (key t₃ vr ar ir (Subtype.ext (congrArg (τ.app _) hvr)) _)
  -- the square against the union
  have hσw : HigherCat.IsWeakEquivalence (mapOver.precomp σ (show σ ≫ p = _ from rfl) W.hom) := by
    refine isWeakEquivalence_precomp_of_comp_leftAnodyne hW _ _ ht ?_ _ _
    rw [SSet.const_comp, ← SSet.yonedaEquiv_symm_zero]
    exact hσ.leftAnodyne
  have hι : HigherCat.IsWeakEquivalence (mapOver.precomp
      (⊤ : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex).ι
      (show _ ≫ D ≫ σ ≫ p = _ from rfl) W.hom) := by
    have : IsIso (⊤ : (nerve (AsSmall.{u, 0, 0} WalkingCospan)).Subcomplex).ι := inferInstance
    refine isWeakEquivalence_precomp_leftAnodyne hW _ ?_ _
    exact MorphismProperty.of_isIso _ _
  have hu : HigherCat.IsWeakEquivalence (mapOver.precomp (fullSubcomplex L (P₁ ∪ P₂)).ι
      (show _ ≫ p = _ from rfl) W.hom) :=
    CobordismLow.isWeakEquivalence_of_rlp fun a _ ↦
      hP a (MorphismProperty.monomorphisms.infer_property a)
  have hD : HigherCat.IsWeakEquivalence (mapOver.precomp D
      (show D ≫ σ ≫ p = D ≫ σ ≫ p from rfl) W.hom) := by
    refine .of_comp_left hσw (.of_comp_right hι ?_)
    have e := hu.comp w₄
    rw [SSet.ArrowRetraction.precomp_comp] at e
    rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    exact e
  have := fun {A : SSet.{u}} (g : A ⟶ B) ↦ hW.kanComplex_mapOver g
  have : Fibration (restr (Over.homMk D rfl : Over.mk (D ≫ σ ≫ p) ⟶ Over.mk (σ ≫ p)) W) :=
    hW.fibration_precomp D rfl
  exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence hD

end FurtherNotions.LocallyFiniteScheme
