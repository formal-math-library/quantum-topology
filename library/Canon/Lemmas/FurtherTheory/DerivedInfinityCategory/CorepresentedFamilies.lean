import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Shapes
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Mathlib.CategoryTheory.Limits.Shapes.WidePullbacks

/-!
# Families of corepresented left fibrations

In a quasicategory let there be two families of left fibrations, each corepresented by a vertex,
with the same images of these vertices.  If the fibre product of one family over the quasicategory
has an initial vertex, so has that of the other.  In particular a discrete diagram has an initial
cocone as soon as the fibre product of some fibrations corepresented by its vertices has an initial
vertex.

## Main results

* `FurtherTheory.DerivedInfinityCategory.exists_isStronglyInitial_widePullback`.
* `FurtherTheory.DerivedInfinityCategory.exists_isStronglyInitial_coproduct`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory.DerivedInfinityCategory

variable {S : SSet.{u}} {J : Type u} {A X : J → SSet.{u}} {p : ∀ j, A j ⟶ S} {q : ∀ j, X j ⟶ S}

/-- A fibre product of a family of left fibrations is one. -/
theorem leftFibrations_widePullback (hp : ∀ j, leftFibrations (p j)) :
    leftFibrations (WidePullback.base p) := by
  intro K L i hi
  refine ⟨fun {s t} sq => ?_⟩
  have := fun j => hp j i hi
  have sqj : ∀ j, CommSq (s ≫ WidePullback.π p j) i (p j) t := fun j =>
    ⟨by rw [Category.assoc, WidePullback.π_arrow, sq.w]⟩
  refine ⟨⟨WidePullback.lift t (fun j => (sqj j).lift) fun j => (sqj j).fac_right, ?_, ?_⟩⟩
  · refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Category.assoc, WidePullback.lift_π, (sqj j).fac_left]
    · rw [Category.assoc, WidePullback.lift_base, sq.w]
  · exact WidePullback.lift_base _ _ _ _

/-- Homotopies over the base of the maps of two families give one on their fibre products. -/
theorem areNaturallyEquivalent_widePullback [Quasicategory S] (hq : ∀ j, leftFibrations (q j))
    {B : SSet.{u}} {t : B ⟶ S} (f g : B ⟶ widePullback S X q) (H : ∀ j, B ⊗ Δ[1] ⟶ X j)
    (hf : f ≫ WidePullback.base q = t) (hg : g ≫ WidePullback.base q = t)
    (h₀ : ∀ j, ι₀ ≫ H j = f ≫ WidePullback.π q j)
    (h₁ : ∀ j, ι₁ ≫ H j = g ≫ WidePullback.π q j) (hH : ∀ j, H j ≫ q j = fst B _ ≫ t) :
    AreNaturallyEquivalent f g := by
  refine SSet.leftFibrations.areNaturallyEquivalent_of_homotopy (leftFibrations_widePullback hq)
    (WidePullback.lift (fst B _ ≫ t) H hH) (p := t) (WidePullback.lift_base _ _ _ _) ?_ ?_
  · refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Category.assoc, WidePullback.lift_π, h₀]
    · rw [Category.assoc, WidePullback.lift_base, ← Category.assoc, hf]
      exact congrArg (· ≫ t) (lift_fst _ _)
  · refine WidePullback.hom_ext _ _ _ (fun j => ?_) ?_
    · rw [Category.assoc, WidePullback.lift_π, h₁]
    · rw [Category.assoc, WidePullback.lift_base, ← Category.assoc, hg]
      exact congrArg (· ≫ t) (lift_fst _ _)

/-- **Families of corepresented left fibrations.**  If the fibre product of one family is
corepresented, so is that of another family corepresented by the same vertices. -/
theorem exists_isStronglyInitial_widePullback [Quasicategory S] (hp : ∀ j, leftFibrations (p j))
    (hq : ∀ j, leftFibrations (q j)) {a : ∀ j, (A j) _⦋0⦌} {x : ∀ j, (X j) _⦋0⦌}
    (ha : ∀ j, IsStronglyInitial (a j)) (hx : ∀ j, IsStronglyInitial (x j))
    (e : ∀ j, (q j).app _ (x j) = (p j).app _ (a j)) {w : (widePullback S A p) _⦋0⦌}
    (hw : IsStronglyInitial w) : ∃ z : (widePullback S X q) _⦋0⦌, IsStronglyInitial z := by
  choose f hf hfa using fun j => (hq j).exists_map_of_isStronglyInitial (p j) (ha j) (x j) (e j)
  choose g hg hgx using fun j =>
    (hp j).exists_map_of_isStronglyInitial (q j) (hx j) (a j) (e j).symm
  choose H b c d using fun j => (hp j).exists_homotopy_of_isStronglyInitial (ha j) (𝟙 _)
    (f j ≫ g j) (by rw [Category.id_comp, Category.assoc, hg, hf])
    ((congrArg ((g j).app _) (hfa j)).trans (hgx j)).symm
  choose K b' c' d' using fun j => (hq j).exists_homotopy_of_isStronglyInitial (hx j)
    (g j ≫ f j) (𝟙 _) (by rw [Category.id_comp, Category.assoc, hf, hg])
    ((congrArg ((f j).app _) (hgx j)).trans (hfa j))
  let F : widePullback S A p ⟶ widePullback S X q :=
    WidePullback.lift (WidePullback.base p) (fun j => WidePullback.π p j ≫ f j) fun j => by
      rw [Category.assoc, hf, WidePullback.π_arrow]
  let G : widePullback S X q ⟶ widePullback S A p :=
    WidePullback.lift (WidePullback.base q) (fun j => WidePullback.π q j ≫ g j) fun j => by
      rw [Category.assoc, hg, WidePullback.π_arrow]
  have hFb : F ≫ WidePullback.base q = WidePullback.base p := WidePullback.lift_base _ _ _ _
  have hGb : G ≫ WidePullback.base p = WidePullback.base q := WidePullback.lift_base _ _ _ _
  have hFπ : ∀ j, F ≫ WidePullback.π q j = WidePullback.π p j ≫ f j :=
    fun j => WidePullback.lift_π _ _ _ _ _
  have hGπ : ∀ j, G ≫ WidePullback.π p j = WidePullback.π q j ≫ g j :=
    fun j => WidePullback.lift_π _ _ _ _ _
  have := (leftFibrations_widePullback hp).innerFibration
  have := (leftFibrations_widePullback hq).innerFibration
  have hF : InfinityCat.IsEquivalence F := by
    refine ⟨quasicategory_of_innerFibration (WidePullback.base p),
      quasicategory_of_innerFibration (WidePullback.base q), G,
      areNaturallyEquivalent_widePullback hp _ _ (fun j => WidePullback.π p j ▷ Δ[1] ≫ H j)
        (Category.id_comp _) (by rw [Category.assoc, hGb, hFb]) (fun j => ?_) (fun j => ?_)
        fun j => ?_,
      areNaturallyEquivalent_widePullback hq _ _ (fun j => WidePullback.π q j ▷ Δ[1] ≫ K j)
        (by rw [Category.assoc, hFb, hGb]) (Category.id_comp _) (fun j => ?_) (fun j => ?_)
        fun j => ?_⟩
    · rw [ι₀_comp_assoc, b, Category.comp_id, Category.id_comp]
    · rw [ι₁_comp_assoc, c, Category.assoc, hGπ, ← Category.assoc, ← Category.assoc, hFπ]
    · rw [Category.assoc, d, whiskerRight_fst_assoc, Category.id_comp, WidePullback.π_arrow]
    · rw [ι₀_comp_assoc, b', Category.assoc, hFπ, ← Category.assoc, ← Category.assoc, hGπ]
    · rw [ι₁_comp_assoc, c', Category.comp_id, Category.id_comp]
    · rw [Category.assoc, d', whiskerRight_fst_assoc, Category.assoc, hf, hg, WidePullback.π_arrow]
  exact ⟨_, hF.isStronglyInitial_app hw⟩

/-- **Cocones under a discrete diagram** are corepresented when the fibre product of a family of
fibrations corepresented by its vertices is. -/
theorem exists_isStronglyInitial_coproduct {C : SSet.{u}} [Quasicategory C]
    (d : (∐ fun _ : J => (Δ[0] : SSet.{u})) ⟶ C) {p : ∀ j, A j ⟶ C}
    (hp : ∀ j, leftFibrations (p j)) {a : ∀ j, (A j) _⦋0⦌} (ha : ∀ j, IsStronglyInitial (a j))
    (e : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{u})) j ≫ d = SSet.const ((p j).app _ (a j)))
    {w : (widePullback C A p) _⦋0⦌} (hw : IsStronglyInitial w) :
    ∃ c : (altSlice d) _⦋0⦌, IsStronglyInitial c := by
  let Y : J → SSet.{u} := fun j => altSlice (Sigma.ι (fun _ : J => (Δ[0] : SSet.{u})) j ≫ d)
  let q : ∀ j, Y j ⟶ C := fun j => altSlice.forget _
  have hx : ∀ j, ∃ x : (Y j) _⦋0⦌, IsStronglyInitial x ∧ (q j).app _ x = (p j).app _ (a j) := by
    have key : ∀ (t : (Δ[0] : SSet.{u}) ⟶ C) (v : C _⦋0⦌), t = SSet.const v →
        ∃ x : (altSlice t) _⦋0⦌, IsStronglyInitial x ∧ (altSlice.forget t).app _ x = v := by
      rintro _ v rfl
      exact ⟨_, HomInitial.isStronglyInitial_identity _, SSet.yonedaEquiv_const _⟩
    exact fun j => key _ _ (e j)
  choose x hx hqx using hx
  obtain ⟨z, hz⟩ := exists_isStronglyInitial_widePullback hp
    (fun j => altSlice.leftFibrations_forget _) ha hx hqx hw
  have hJ := coproductIsCoproduct fun _ : J => (Δ[0] : SSet.{u})
  obtain ⟨g, hg, hgj⟩ := altSlice.exists_glue hJ d (WidePullback.base q)
    (fun j => WidePullback.π q j.as) (fun j => WidePullback.π_arrow q j.as) fun i j f => by
      obtain ⟨i⟩ := i
      obtain ⟨j⟩ := j
      obtain rfl : i = j := Discrete.eq_of_hom f
      obtain rfl : f = 𝟙 _ := Subsingleton.elim _ _
      rw [altSlice.restrictTo_eq_id (CategoryTheory.Functor.map_id _ _), Category.comp_id]
  have hiso : IsIso g := ⟨WidePullback.lift (altSlice.forget d) (fun j => altSlice.restrictTo
    (Sigma.ι (fun _ : J => (Δ[0] : SSet.{u})) j) rfl) fun j => altSlice.restrictTo_forget _ _,
    WidePullback.hom_ext _ _ _ (fun j => ?_) ?_, altSlice.glue_ext hJ d _ _ ?_ fun j => ?_⟩
  · exact ⟨_, (isStronglyInitial_app_iff_of_isIso g z).2 hz⟩
  · rw [Category.assoc, WidePullback.lift_π, Category.id_comp]
    exact hgj ⟨j⟩
  · rw [Category.assoc, WidePullback.lift_base, Category.id_comp]
    exact hg
  · rw [Category.assoc, hg, Category.id_comp, WidePullback.lift_base]
  · obtain ⟨j⟩ := j
    rw [Category.assoc, hgj, Category.id_comp]
    exact WidePullback.lift_π q _ _ _ j

end FurtherTheory.DerivedInfinityCategory
