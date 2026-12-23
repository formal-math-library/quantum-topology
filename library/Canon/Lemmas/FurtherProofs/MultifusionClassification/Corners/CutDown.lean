/-
Objects of a linear Gray category are sums of objects on which idempotents of the units act as
identities.
-/
import Canon.HigherFusion.FusionTwo.Classification.WeakEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Scalars
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Summand

/-!
# Objects cut down by idempotents of the units

Idempotent endomorphisms `e` and `e'` of the identities of two units cut a summand out of every
object: on it `e` from the left and `e'` from the right act as identities.  If `e` and `e'` run
through families with sum `1` then these summands generate.

* `FurtherProofs.MultifusionClassification.exists_cutDown`: the summand.
* `FurtherProofs.MultifusionClassification.generates_cutDown`: the summands generate.
-/

universe w w' v u

open CategoryTheory Bicategory HigherFusion LinearTwoCat

namespace FurtherProofs.MultifusionClassification

section

variable {B : Type u} [Bicategory.{w, v} B]

/-- If an endomorphism of the identity of an object is trivial on the idempotent that cuts out a
summand then endomorphisms of the identity of the summand that act alike are trivial. -/
theorem eq_id_of_summand {a b : B} {α : 𝟙 a ⟶ 𝟙 a} {β : 𝟙 b ⟶ 𝟙 b} {l : a ⟶ b} {r : b ⟶ a}
    (hα : (λ_ l).inv ≫ α ▷ l ≫ (λ_ l).hom = (ρ_ l).inv ≫ l ◁ β ≫ (ρ_ l).hom)
    {s : 𝟙 a ⟶ l ≫ r} {p : l ≫ r ⟶ 𝟙 a} (hps : p ≫ s = 𝟙 _) (e : r ≫ l ≅ 𝟙 b) (h : p ≫ α = p) :
    β = 𝟙 (𝟙 b) := by
  have h1 : α ▷ (l ≫ r) = 𝟙 _ := by
    rw [← Category.comp_id (α ▷ _), ← whiskerLeft_id, ← hps, whiskerLeft_comp,
      ← whisker_exchange_assoc, whiskerRight_id, id_whiskerLeft p, ← unitors_equal]
    simp [reassoc_of% h, reassoc_of% hps]
  have h2 : (α ▷ l) ▷ r = 𝟙 _ := by
    simpa using congrArg ((α_ _ _ _).hom ≫ · ≫ (α_ _ _ _).inv) h1
  have h3 : (α ▷ l) ▷ 𝟙 b = 𝟙 _ := by
    rw [← cancel_epi (_ ◁ e.hom), whisker_exchange, whiskerRight_comp, h2]
    simp
  have h4 : α ▷ l = 𝟙 _ := by
    simpa [whiskerRight_id] using congrArg ((ρ_ _).inv ≫ · ≫ (ρ_ _).hom) h3
  have h5 : l ◁ β = 𝟙 _ := by
    simpa [h4] using congrArg ((ρ_ _).hom ≫ · ≫ (ρ_ _).inv) hα.symm
  have h6 : 𝟙 b ◁ β = 𝟙 _ := by
    rw [← cancel_epi (e.hom ▷ _), ← whisker_exchange, comp_whiskerLeft, h5]
    simp
  simpa [id_whiskerLeft] using congrArg ((λ_ _).inv ≫ · ≫ (λ_ _).hom) h6

end

variable {k : Type w} [Field k] {ι : Type} {D : LinearGrayCat.{w, u} k ι} {i j : ι}

/-- Idempotent endomorphisms of the identities of two units cut a summand out of every object, on
which they act as identities. -/
theorem exists_cutDown (hD : IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k)
    {e : 𝟙 (D.unit i) ⟶ 𝟙 (D.unit i)} (he : e ≫ e = e) {e' : 𝟙 (D.unit j) ⟶ 𝟙 (D.unit j)}
    (he' : e' ≫ e' = e') (x : D.hom i j) :
    ∃ (y : D.hom i j) (l : x ⟶ y) (r : y ⟶ x) (s : 𝟙 x ⟶ l ≫ r) (p : l ≫ r ⟶ 𝟙 x),
      s ≫ p = scalar D e x ≫ coscalar D e' x ∧ scalar D e y = 𝟙 _ ∧ coscalar D e' y = 𝟙 _ := by
  have hα : scalar D e x ≫ scalar D e x = scalar D e x := by rw [← scalar_comp, he]
  have hβ : coscalar D e' x ≫ coscalar D e' x = coscalar D e' x := by rw [← coscalar_comp, he']
  have hc : scalar D e x ≫ coscalar D e' x = coscalar D e' x ≫ scalar D e x := by
    simpa [scaled, unitors_equal, unitors_inv_equal] using scaled_comp D e (coscalar D e' x)
  obtain ⟨y, l, r, s, p, hsp, hps, ⟨i⟩⟩ := FurtherProofs.Corners.exists_summand hD
    (scalar D e x ≫ coscalar D e' x) (by rw [Category.assoc, ← reassoc_of% hc, hβ, reassoc_of% hα])
  have hp : p ≫ scalar D e x ≫ coscalar D e' x = p := by rw [← hsp, reassoc_of% hps]
  refine ⟨y, l, r, s, p, hsp, eq_id_of_summand (scaled_eq _ _) hps i ?_,
    eq_id_of_summand (coscalar_whiskerRight D _ _) hps i ?_⟩
  · rw [← hp, Category.assoc, Category.assoc, ← hc, reassoc_of% hα]
  · rw [← hp, Category.assoc, Category.assoc, hβ]

variable {α : Type*} [Fintype α] {e : α → (𝟙 (D.unit i) ⟶ 𝟙 (D.unit i))}
  {e' : α → (𝟙 (D.unit j) ⟶ 𝟙 (D.unit j))}

/-- The actions add up to the identity if the endomorphisms do. -/
theorem sum_scalar (h : ∑ a, e a = 𝟙 _) (x : D.hom i j) : ∑ a, scalar D (e a) x = 𝟙 _ := by
  simp only [scalar, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, h]
  simp

/-- So do the actions from the other side. -/
theorem sum_coscalar (h : ∑ a, e' a = 𝟙 _) (x : D.hom i j) :
    ∑ a, coscalar D (e' a) x = 𝟙 _ := by
  simp only [coscalar, ← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, h]
  simp

/-- The objects on which idempotents of the two units act as identities generate, if the
idempotents of each unit add up to the identity. -/
theorem generates_cutDown (hD : IsFiniteSemisimpleTwoCategory (D.hom i j).Obj k)
    (he : ∀ a, e a ≫ e a = e a) (h : ∑ a, e a = 𝟙 _) (he' : ∀ a, e' a ≫ e' a = e' a)
    (h' : ∑ a, e' a = 𝟙 _) :
    (D.hom i j).Generates fun y : {y : D.hom i j // ∃ a b, scalar D (e a) y = 𝟙 _ ∧
      coscalar D (e' b) y = 𝟙 _} => y.1 := by
  intro x
  let t := (Fintype.equivFin (α × α)).symm
  choose y l r s p hsp h₁ h₂ using fun a : α × α => exists_cutDown hD (he a.1) (he' a.2) x
  refine ⟨_, fun n => ⟨y (t n), _, _, h₁ (t n), h₂ (t n)⟩, fun n => l (t n), fun n => r (t n),
    fun n => s (t n), fun n => p (t n), (t.sum_comp fun a => s a ≫ p a).trans ?_⟩
  simp only [hsp, Fintype.sum_prod_type, ← Preadditive.comp_sum, sum_coscalar h', sum_scalar h,
    Category.comp_id]

end FurtherProofs.MultifusionClassification
