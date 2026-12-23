import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.CatLimits.FullPartLimits
import Canon.Lemmas.InfinityCat.CommutativeModules.MembersUnique
import Canon.Lemmas.InfinityCat.RelativeAdjoint.PrismExtension
import Canon.Lemmas.InfinityCat.Stable.StableEquivalence
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Final objects in products, along equivalences and over a base

A tuple is final if its members are, and a section of a map of infinity-categories with values that
are final over the base is right adjoint to it.

## Main results

* `InfinityCat.isLeftAdjoint_of_isFinalOver`
* `InfinityCat.isEquivalence_of_forall_isStronglyFinal`
* `InfinityCat.IsSymmetricMonoidal.isStronglyFinal_of_members`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

section

variable {X B : SSet.{u}} [Quasicategory X] [Quasicategory B] {p : X ⟶ B}

/-- **A section with final values is right adjoint to the map.** -/
theorem isLeftAdjoint_of_isFinalOver {D : B ⟶ X} (hD : D ≫ p = 𝟙 B)
    (h : ∀ b, IsFinalOver p (D.app _ b)) : IsLeftAdjoint p D := by
  obtain ⟨η, h₀, h₁, hη⟩ := exists_homotopy_of_isFinalOver (π := p) (𝟙 X) (p ≫ D) (fst _ _ ≫ p)
    (by rw [ι₀_fst_assoc, Category.id_comp])
    (by rw [ι₁_fst_assoc, Category.assoc, hD, Category.comp_id]) fun x => h _
  have hDη : (D ▷ Δ[1]) ≫ η ≫ p = fst _ _ := by
    rw [hη, whiskerRight_fst_assoc, hD, Category.comp_id]
  obtain ⟨τ, t₂, t₀, t₁, -⟩ := exists_prism_of_isFinalOver (π := p) (fst _ _ ≫ D) (fst _ _ ≫ D)
    ((D ▷ Δ[1]) ≫ η) (fst _ _) rfl
    (by rw [ι₁_comp_assoc, h₁, ι₀_fst_assoc, reassoc_of% hD])
    (by rw [ι₀_comp_assoc, h₀, ι₀_fst_assoc, Category.comp_id])
    (by rw [whiskerLeft_fst, Category.assoc, hD, Category.comp_id])
    (by rw [whiskerLeft_fst, Category.assoc, hD, Category.comp_id])
    (by rw [whiskerLeft_fst, Category.assoc, hDη]) fun b => by rw [ι₁_fst_assoc]; exact h b
  exact (Adjunction.isLeftAdjoint (C := ⟨X, inferInstance⟩) (D := ⟨B, inferInstance⟩)
    (F := ObjectProperty.homMk p) (G := ObjectProperty.homMk D)
    { unit := η
      counit := fst _ _
      ι₀_unit := h₀
      ι₁_unit := h₁
      ι₀_counit := (ι₀_fst _).trans hD.symm
      ι₁_counit := ι₁_fst _
      left_triangle := ⟨fst _ _ ≫ p, (whiskerLeft_fst_assoc _ _ _).trans hη.symm,
        (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm,
        whiskerLeft_fst_assoc _ _ _⟩
      right_triangle := ⟨τ, t₂, t₀, t₁⟩ } :)

end

/-- A family of strongly final vertices is strongly final in the product. -/
theorem isStronglyFinal_pi {I : Type} {Z : I → SSet.{u}} {x : (∏ᶜ Z : SSet.{u}) _⦋0⦌}
    (hx : ∀ i, IsStronglyFinal ((Pi.π Z i).app _ x)) : IsStronglyFinal x := by
  intro n σ hσ
  choose τ hτ using fun i => hx i n (σ ≫ Pi.π Z i) (congrArg ((Pi.π Z i).app _) hσ)
  exact ⟨Pi.lift τ, Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, hτ]⟩

/-- An equivalence keeps strongly final vertices. -/
theorem IsEquivalence.isStronglyFinal_app {A B : SSet.{u}} {F : A ⟶ B} (hF : IsEquivalence F)
    {x : A _⦋0⦌} (hx : IsStronglyFinal x) : IsStronglyFinal (F.app _ x) := by
  have := hF.1
  have := hF.2.1
  have : Quasicategory A.op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory B.op := SSet.JoyalHorn.quasicategory_op
  rw [isStronglyFinal_iff_isHomTerminal, isHomTerminal_iff_isHomInitial_op] at hx ⊢
  exact isHomInitial_app_of_preservesSmallColimits hF.op.preservesSmallColimits.{u} hx

/-- An equivalence detects strongly final vertices. -/
theorem IsEquivalence.isStronglyFinal_of_app {A B : SSet.{u}} {F : A ⟶ B} (hF : IsEquivalence F)
    {x : A _⦋0⦌} (hx : IsStronglyFinal (F.app _ x)) : IsStronglyFinal x := by
  obtain ⟨_, _, G, h₁, h₂⟩ := hF
  have hG : IsEquivalence G := ⟨inferInstance, inferInstance, F, h₂.symm, h₁.symm⟩
  obtain ⟨e, he⟩ := h₁.symm.exists_edge x
  exact isStronglyFinal_of_isInvertibleEdge (hG.isStronglyFinal_app hx) he

/-- **A tuple with strongly final members is strongly final** over its set. -/
theorem IsSymmetricMonoidal.isStronglyFinal_of_members {X : SSet.{u}} {q : X ⟶ NFin.{u}}
    (hq : IsSymmetricMonoidal q) {n : ℕ} {x : (fibre q (NFin.pt n) : SSet.{u}) _⦋0⦌}
    {z : (underlying q : SSet.{u}) _⦋0⦌} (hz : IsStronglyFinal z) (e : Fin n → Edge x.1 z.1)
    (he : ∀ i, q.app _ (e i).edge = (NFin.rho n i).edge ∧ IsCoCartesianEdge q (e i).edge) :
    IsStronglyFinal x := by
  have hp : InnerFibration (Y := nerve FinPtd.{u}) q := hq.isCoCartesianFibration.1
  have : Quasicategory X := quasicategory_of_innerFibration (Y := nerve FinPtd.{u}) q
  have := quasicategory_fibre q (NFin.pt 1)
  obtain ⟨F, hF, hE⟩ := hq.segal n
  refine hE.isStronglyFinal_of_app (isStronglyFinal_pi fun i => ?_)
  obtain ⟨a, h₁, h₀, ha, hc⟩ := (hF i).exists_isCoCartesianEdge x
  obtain ⟨j⟩ := IsCoCartesianEdge.nonempty_fibre_iso (D := FinPtd.{u}) hp (he i).2
    (e' := Edge.mk a h₁ h₀) hc ((he i).1.trans ha.symm)
  obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq j.hom
  refine Eq.mpr (congrArg IsStronglyFinal ?_) (isStronglyFinal_of_isInvertibleEdge hz
    ((isInvertibleEdge_iff_edge f).2 ((SSet.isInvertibleEdge_iff_isIso_homMk f).2
      (hf ▸ Iso.isIso_hom j))))
  exact congrArg (fun φ : _ ⟶ (underlying q : SSet.{u}) => φ.app _ x) (Pi.lift_π F i)

/-- A simplicial set with a vertex, all of whose vertices are strongly final, is contractible. -/
theorem trivialFibrations_const_of_forall_isStronglyFinal {X : SSet.{u}} (x : X _⦋0⦌)
    (h : ∀ x : X _⦋0⦌, IsStronglyFinal x) :
    trivialFibrations (SSet.const (stdSimplex.obj₀Equiv.symm 0) : X ⟶ Δ[0]) := by
  rw [trivialFibrations, SSet.rlp_monomorphisms]
  rintro A B _ ⟨n⟩
  refine ⟨fun {f g} sq => ?_⟩
  obtain _ | n := n
  · exact ⟨⟨⟨SSet.const x, by ext, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  · obtain ⟨l, hl⟩ := h _ n f rfl
    exact ⟨⟨⟨l, hl, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- **Maps between infinity-categories with objects, all of which are final, are equivalences.** -/
theorem isEquivalence_of_forall_isStronglyFinal {X Y : SSet.{u}} (F : X ⟶ Y) (x : X _⦋0⦌)
    (hX : ∀ x : X _⦋0⦌, IsStronglyFinal x) (hY : ∀ y : Y _⦋0⦌, IsStronglyFinal y) :
    IsEquivalence F := by
  have : Quasicategory (Δ[0] : SSet.{u}) := HomInitial.quasicategory_point
  have key {Z : SSet.{u}} (z : Z _⦋0⦌) (h : ∀ z : Z _⦋0⦌, IsStronglyFinal z) :
      IsEquivalence (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Z ⟶ Δ[0]) :=
    have hZ := trivialFibrations_const_of_forall_isStronglyFinal z h
    have := SSet.quasicategory_of_trivialFibrations hZ
    isEquivalence_of_trivialFibration _ fun n =>
      hZ _ (MorphismProperty.monomorphisms.infer_property _)
  exact IsEquivalence.of_comp_right (key (F.app _ x) hY) ((SSet.comp_const _ _).symm ▸ key x hX)

end InfinityCat
