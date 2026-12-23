import Canon.Lemmas.DerivedGeometry.MappingPrestack.Currying
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.UniversalMapRestriction

/-!
# Left fibrations are local along equivalences

Restriction of maps over the base into a left fibration along either end of a cylinder with
invertible components is a trivial fibration.  Hence restriction along a map over the base that
is an equivalence of infinity-categories is an equivalence.

## Main results

* `InfinityCat.isEquivalence_precomp_cylinder_zero`, `isEquivalence_precomp_cylinder_one`.
* `InfinityCat.IsEquivalence.of_two_out_of_six`.
* `InfinityCat.IsEquivalence.precomp`, `SSet.isLocalAlong_of_isEquivalence`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {T V X Y Z W E G : SSet.{u}} {q : V ⟶ T}

/-- Exchange of the last two factors. -/
abbrev swapLast (X Y Z : SSet.{u}) : (X ⊗ Y) ⊗ Z ⟶ (X ⊗ Z) ⊗ Y :=
  lift (fst X Y ▷ Z) (fst _ _ ≫ snd _ _)

/-- Tensoring a monomorphism on the left keeps it a monomorphism. -/
theorem mono_whiskerLeft (i : Y ⟶ Z) [Mono i] : Mono (X ◁ i) :=
  (NatTrans.mono_iff_mono_app _).2 fun n => (mono_iff_injective _).2 fun a b h =>
    Prod.ext (congrArg Prod.fst h :)
      ((mono_iff_injective _).1 (inferInstance : Mono (i.app n)) (congrArg Prod.snd h :))

section cylinder

variable (hq : leftFibrations q) (K : Y ⊗ Δ[1] ⟶ T)

include hq in
/-- Restriction to the start of a cylinder is an equivalence on maps into a left fibration. -/
theorem isEquivalence_precomp_cylinder_zero {f : Y ⟶ T} (h₀ : ι₀ ≫ K = f) :
    IsEquivalence (mapOver.precomp ι₀ h₀ q) := by
  have := hq.kanComplex_mapOver K
  have := hq.kanComplex_mapOver f
  refine isEquivalence_of_trivialFibration _ fun n => ?_
  refine LeftLocalization.hasLiftingProperty_restr (S := T) (X := Over.mk f) (Y := Over.mk K)
    (Over.homMk ι₀ h₀) (Over.mk q) _ fun u₀ v₀ hu₀ hv₀ huv₀ => ?_
  let u : (Y ⊗ Δ[1]) ⊗ (∂Δ[n] : SSet.{u}) ⟶ V := u₀
  let v : Y ⊗ Δ[n] ⟶ V := v₀
  have := mono_whiskerLeft (X := Y) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  have hu : u ≫ q = fst _ _ ≫ K := hu₀
  have hv : v ≫ q = fst _ _ ≫ f := hv₀
  have huv : (ι₀ ▷ _) ≫ u = (Y ◁ ∂Δ[n].ι) ≫ v := huv₀
  obtain ⟨L, hL, hLu, hLv⟩ := hq.exists_homotopy_lift (Y ◁ ∂Δ[n].ι) ((fst Y Δ[n] ▷ Δ[1]) ≫ K)
    (swapLast _ _ _ ≫ u) v (by rw [Category.assoc, hu]; rfl) (by rw [hv, ← h₀]; rfl)
    (by rw [← huv]; rfl)
  refine ⟨swapLast Y Δ[1] Δ[n] ≫ L, ?_, ?_, ?_⟩
  · change (_ ≫ L) ≫ q = _
    rw [Category.assoc, hL]
    rfl
  · change ((Y ⊗ Δ[1]) ◁ ∂Δ[n].ι) ≫ _ ≫ L = u
    exact congrArg (swapLast Y Δ[1] _ ≫ ·) hLu
  · change (ι₀ ▷ Δ[n]) ≫ _ ≫ L = v
    exact hLv

include hq in
/-- Restriction to the end of a cylinder with invertible components is an equivalence on maps
into a left fibration. -/
theorem isEquivalence_precomp_cylinder_one [Quasicategory T] (hK : IsInvertibleTransformation K)
    {f : Y ⟶ T} (h₁ : ι₁ ≫ K = f) : IsEquivalence (mapOver.precomp ι₁ h₁ q) := by
  have := hq.kanComplex_mapOver K
  have := hq.kanComplex_mapOver f
  refine isEquivalence_of_trivialFibration _ fun n => ?_
  refine LeftLocalization.hasLiftingProperty_restr (S := T) (X := Over.mk f) (Y := Over.mk K)
    (Over.homMk ι₁ h₁) (Over.mk q) _ fun u₀ v₀ hu₀ hv₀ huv₀ => ?_
  let u : (Y ⊗ Δ[1]) ⊗ (∂Δ[n] : SSet.{u}) ⟶ V := u₀
  let v : Y ⊗ Δ[n] ⟶ V := v₀
  have := mono_whiskerLeft (X := Y) (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι
  have hu : u ≫ q = fst _ _ ≫ K := hu₀
  have hv : v ≫ q = fst _ _ ≫ f := hv₀
  have huv : (ι₁ ▷ _) ≫ u = (Y ◁ ∂Δ[n].ι) ≫ v := huv₀
  let i : Y ⊗ (∂Δ[n] : SSet.{u}) ⟶ Y ⊗ Δ[n] := Y ◁ ∂Δ[n].ι
  let A := Subcomplex.range i
  let H : Δ[1] ⊗ (Y ⊗ Δ[n]) ⟶ T := (β_ _ _).hom ≫ (fst Y Δ[n] ▷ Δ[1]) ≫ K
  let g' : Δ[1] ⊗ (Y ⊗ (∂Δ[n] : SSet.{u})) ⟶ V := (β_ _ _).hom ≫ swapLast _ _ _ ≫ u
  have hg' : g' ≫ q = Δ[1] ◁ i ≫ H := by
    change (_ ≫ _ ≫ u) ≫ q = _
    rw [Category.assoc, Category.assoc, hu]
    rfl
  obtain ⟨l, hlA, hl₁, hlq⟩ := hq.exists_homotopy_lift_one A H
    ((Δ[1] ◁ inv (Subcomplex.toRange i)) ≫ g') v
    (by rw [Category.assoc, hg', ← MonoidalCategory.whiskerLeft_comp_assoc]
        congr 2
        rw [IsIso.inv_comp_eq]; rfl)
    (by
      rw [← cancel_epi (Subcomplex.toRange i)]
      have e : Subcomplex.toRange i ≫ lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
          (Δ[1] ◁ inv (Subcomplex.toRange i)) =
          lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) := by
        rw [lift_whiskerLeft, comp_lift, Category.id_comp, IsIso.hom_inv_id, comp_const]
      rw [reassoc_of% e]
      exact huv)
    (by rw [hv, ← h₁]; rfl) fun b => by
      obtain ⟨I⟩ := (hK b.1).nonempty_invStruct
      exact ⟨I.ofEq rfl⟩
  refine ⟨swapLast Y Δ[1] Δ[n] ≫ (β_ _ _).hom ≫ l, ?_, ?_, ?_⟩
  · change (_ ≫ _ ≫ l) ≫ q = _
    rw [Category.assoc, Category.assoc, hlq]
    rfl
  · change ((Y ⊗ Δ[1]) ◁ ∂Δ[n].ι) ≫ _ ≫ _ ≫ l = u
    have e := congrArg (fun t => Δ[1] ◁ Subcomplex.toRange i ≫ t) hlA
    simp only [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp] at e
    exact congrArg (fun t => swapLast Y Δ[1] _ ≫ (β_ _ _).hom ≫ t) e
  · change (ι₁ ▷ Δ[n]) ≫ _ ≫ _ ≫ l = v
    exact hl₁

end cylinder

/-- The middle map of three is an equivalence when both composites of neighbours are. -/
theorem IsEquivalence.of_two_out_of_six {A : X ⟶ Y} {B : Y ⟶ Z} {C : Z ⟶ W}
    (h : IsEquivalence (A ≫ B)) (h' : IsEquivalence (B ≫ C)) : IsEquivalence B := by
  obtain ⟨_, hZ, P, -, hP⟩ := h
  obtain ⟨hY, _, R, hR, -⟩ := h'
  refine ⟨hY, hZ, C ≫ R, by simpa only [Category.assoc] using hR, ?_⟩
  have h₁ : AreNaturallyEquivalent (P ≫ A) (C ≫ R) := by
    have e₁ := hR.comp_left (P ≫ A)
    have e₂ := hP.comp_right (C ≫ R)
    simp only [Category.assoc, Category.comp_id, Category.id_comp] at e₁ e₂
    exact e₁.trans e₂
  exact (h₁.symm.comp_right B).trans (by simpa only [Category.assoc] using hP)

/-- Along the two ends of an invertible transformation, restrictions of maps over the base are
equivalences together. -/
theorem isEquivalence_precomp_iff_of_transformation [Quasicategory T] {f₀ f₁ : X ⟶ Y}
    (h : AreNaturallyEquivalent f₀ f₁) {g : Y ⟶ T} (hq : leftFibrations q) {g₀ g₁ : X ⟶ T}
    (e₀ : f₀ ≫ g = g₀) (e₁ : f₁ ≫ g = g₁) :
    IsEquivalence (mapOver.precomp f₀ e₀ q) ↔ IsEquivalence (mapOver.precomp f₁ e₁ q) := by
  obtain ⟨K, k₀, k₁, hK⟩ := h
  have hKg : IsInvertibleTransformation (K ≫ g) := fun x =>
    isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map g) (SSet.yonedaEquiv_comp _ _).symm
      ((hK x).map g)
  have r₀ : ι₀ ≫ K ≫ g = g₀ := by rw [← Category.assoc, k₀, e₀]
  have r₁ : ι₁ ≫ K ≫ g = g₁ := by rw [← Category.assoc, k₁, e₁]
  have d₀ : mapOver.precomp f₀ e₀ q =
      mapOver.precomp K rfl q ≫ mapOver.precomp ι₀ r₀ q := by
    rw [SSet.ArrowRetraction.precomp_comp]
    subst k₀
    rfl
  have d₁ : mapOver.precomp f₁ e₁ q =
      mapOver.precomp K rfl q ≫ mapOver.precomp ι₁ r₁ q := by
    rw [SSet.ArrowRetraction.precomp_comp]
    subst k₁
    rfl
  have c₀ := isEquivalence_precomp_cylinder_zero hq (K ≫ g) r₀
  have c₁ := isEquivalence_precomp_cylinder_one hq (K ≫ g) hKg r₁
  rw [d₀, d₁]
  exact ⟨fun h => (IsEquivalence.of_comp_right c₀ h).comp c₁,
    fun h => (IsEquivalence.of_comp_right c₁ h).comp c₀⟩

/-- Restriction along an equivalence is an equivalence on maps over the base into a left
fibration. -/
theorem IsEquivalence.precomp [Quasicategory T] {η : E ⟶ G} (hη : IsEquivalence η) {g : G ⟶ T}
    {p : E ⟶ T} (hp : η ≫ g = p) (hq : leftFibrations q) :
    IsEquivalence (mapOver.precomp η hp q) := by
  obtain ⟨-, -, s, ha, hb⟩ := hη
  subst hp
  have key : ∀ {Y : SSet.{u}} {f : Y ⟶ Y}, AreNaturallyEquivalent f (𝟙 Y) → ∀ (h : Y ⟶ T),
      IsEquivalence (mapOver.precomp f (rfl : f ≫ h = _) q) := by
    intro Y f hf h
    refine (isEquivalence_precomp_iff_of_transformation hf hq rfl (Category.id_comp h)).2 ?_
    have := hq.kanComplex_mapOver h
    rw [SSet.ArrowRetraction.precomp_id q _ _ rfl]
    exact isEquivalence_of_isIso _
  have hE : IsEquivalence (mapOver.precomp (η ≫ s) (rfl : _ ≫ η ≫ g = _) q) := by
    refine (isEquivalence_precomp_iff_of_transformation ha hq (Category.id_comp _) rfl).1 ?_
    have := hq.kanComplex_mapOver (η ≫ g)
    rw [SSet.ArrowRetraction.precomp_id q _ _ rfl]
    exact isEquivalence_of_isIso _
  have h₁ : IsEquivalence (mapOver.precomp η (rfl : η ≫ g = _) q ≫
      mapOver.precomp s (rfl : s ≫ η ≫ g = _) q) := by
    rw [SSet.ArrowRetraction.precomp_comp]
    exact key hb g
  have h₂ : IsEquivalence (mapOver.precomp s (rfl : s ≫ η ≫ g = _) q ≫
      mapOver.precomp η (rfl : η ≫ s ≫ η ≫ g = _) q) := by
    rw [SSet.ArrowRetraction.precomp_comp]
    exact hE
  exact (IsEquivalence.of_two_out_of_six h₁ h₂).of_comp_right h₁

end InfinityCat

namespace SSet

/-- Left fibrations over a quasicategory are local along equivalences over it. -/
theorem isLocalAlong_of_isEquivalence {B : SSet.{u}} [Quasicategory B] {P Q : Over B} (η : P ⟶ Q)
    (hη : InfinityCat.IsEquivalence η.left) {W : Over B} (hW : leftFibrations W.hom) :
    IsLocalAlong η W :=
  (isLocalAlong_iff_isEquivalence_precomp η W).2 (hη.precomp (Over.w η) hW)

end SSet
