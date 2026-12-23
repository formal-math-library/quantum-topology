import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Canon.Lemmas.FurtherNotions.WittBimodule.WittEquivalence
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Gray.Endomorphisms

/-!
# Witt equivalences and centralizers

Let `x` be a 1-morphism from `i` to `j` in a context of invertible bimodules that is not zero.  In
the Drinfeld centre of the endomorphisms of `x` the braided categories of endomorphisms of the two
units are the centralizers of each other.  Conversely, a 1-morphism with this property between
objects that are nondegenerate over `E` is an `E`-Witt equivalence.

## Main results

* `ShortProofs.HigherFusion.InvertibleContext.essImage_centralLeft`,
  `ShortProofs.HigherFusion.InvertibleContext.essImage_centralRight`: the two centralizers.
* `FurtherNotions.WittBimodule.isWittEquivalence_of_centralizer`: the converse.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory Limits HigherFusion LinearTwoCat TensorCat
open FurtherProofs.GrayCategories ShortProofs.HigherFusion

namespace FurtherNotions.WittBimodule

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {ι : Type} {i j : ι}

/-- If `x ⊗ y` is a condensate of the unit of `i` and the unit of `j` one of `y ⊗ x`, then the left
action on `x` is an equivalence with the centralizer of the right one. -/
theorem centralLeft_of_condensates {D : LinearGrayCat.{w, u} k ι} {x : D.hom i j} {y : D.hom j i}
    (hj : IsMultifusion k (D.EndUnit j))
    (hq : ∃ (p : D.tensor x y ⟶ D.unit i) (q : D.unit i ⟶ D.tensor x y)
      (η : 𝟙 (D.tensor x y) ⟶ p ≫ q) (θ : p ≫ q ⟶ 𝟙 (D.tensor x y)), η ≫ θ = 𝟙 _)
    (hS : ∃ (f : D.unit j ⟶ D.tensor y x) (g : D.tensor y x ⟶ D.unit j)
      (S : 𝟙 (D.unit j) ⟶ f ≫ g) (R : f ≫ g ⟶ 𝟙 (D.unit j)), S ≫ R = 𝟙 _) :
    (D.centralLeft x).Full ∧ (D.centralLeft x).Faithful ∧
      (D.centralLeft x).essImage = centralizer (D.centralRight x).essImage := by
  obtain ⟨p, q, η, θ, hq⟩ := hq
  obtain ⟨f, g, S, R, hS⟩ := hS
  have : IsIdempotentComplete (D.EndUnit j) := by
    obtain ⟨_, -⟩ := hj.abelian
    infer_instance
  exact ⟨centralLeft_full D hq hS, centralLeft_faithful D hS, essImage_centralLeft D hq hS⟩

/-- The left action on a nonzero bimodule is an equivalence with the centralizer of the right
one. -/
theorem _root_.ShortProofs.HigherFusion.InvertibleContext.essImage_centralLeft
    {X : CentralCat.{w, u} k ι E} (h : InvertibleContext k X) {x : X.toGrayCat.hom i j}
    (hx : ¬ IsZero (𝟙 x)) :
    (X.toGrayCat.centralLeft x).Full ∧ (X.toGrayCat.centralLeft x).Faithful ∧
      (X.toGrayCat.centralLeft x).essImage =
        centralizer (X.toGrayCat.centralRight x).essImage := by
  obtain ⟨-, y, hyx⟩ := h.hasDuals x
  have hss (a b : ι) (u v : X.toGrayCat.hom a b) := (h.isFiniteSemisimple a b u v).1
  have := hss i i (X.toGrayCat.tensor x y) (X.toGrayCat.unit i)
  have := hss i i (X.toGrayCat.unit i) (X.toGrayCat.tensor x y)
  have := hss j j (X.toGrayCat.tensor y x) (X.toGrayCat.unit j)
  have := hss j j (X.toGrayCat.unit j) (X.toGrayCat.tensor y x)
  exact centralLeft_of_condensates (h.isFusion j).toIsMultifusion
    (ShortProofs.WeakEquivalence.isCondensate_const_iff.1
      (WittInvertible.generates_unit h i (X.toGrayCat.tensor x y)))
    (ShortProofs.WeakEquivalence.isCondensate_const_iff.1
      (WittInvertible.isCondensate_unit h hyx (not_isZero_id_leftDual hyx hx)))

/-- The right action on a nonzero bimodule is an equivalence with the centralizer of the left
one. -/
theorem _root_.ShortProofs.HigherFusion.InvertibleContext.essImage_centralRight
    {X : CentralCat.{w, u} k ι E} (h : InvertibleContext k X) {x : X.toGrayCat.hom i j}
    (hx : ¬ IsZero (𝟙 x)) :
    (X.toGrayCat.centralRight x).Full ∧ (X.toGrayCat.centralRight x).Faithful ∧
      (X.toGrayCat.centralRight x).essImage =
        centralizer (X.toGrayCat.centralLeft x).essImage := by
  obtain ⟨⟨y, hxy⟩, -⟩ := h.hasDuals x
  have hss (a b : ι) (u v : X.toGrayCat.hom a b) := (h.isFiniteSemisimple a b u v).1
  have := hss j j (X.toGrayCat.tensor y x) (X.toGrayCat.unit j)
  have := hss j j (X.toGrayCat.unit j) (X.toGrayCat.tensor y x)
  have := hss i i (X.toGrayCat.tensor x y) (X.toGrayCat.unit i)
  have := hss i i (X.toGrayCat.unit i) (X.toGrayCat.tensor x y)
  have hq := ShortProofs.WeakEquivalence.isCondensate_const_iff.1
    (WittInvertible.generates_unit h j (X.toGrayCat.tensor y x))
  have hS := ShortProofs.WeakEquivalence.isCondensate_const_iff.1
    (WittInvertible.isCondensate_unit h hxy hx)
  exact centralLeft_of_condensates (D := reverse X.toGrayCat) (i := j) (j := i) (x := x) (y := y)
    (h.isFusion i).toIsMultifusion hq hS

/-- Let the ends of `x` be nondegenerate over `E` and its endomorphisms multifusion.  If the left
action on `x` is an equivalence with the centralizer of the right one, then `x` is an `E`-Witt
equivalence. -/
theorem isWittEquivalence_of_centralizer {X : CentralCat.{w, u} k ι E} {x : X.toGrayCat.hom i j}
    (hi : IsNondegenerateOver k (X.central.fn i)) (hj : IsNondegenerateOver k (X.central.fn j))
    (hx : IsMultifusion k (x ⟶ x))
    (hL : (X.toGrayCat.centralLeft x).Full ∧ (X.toGrayCat.centralLeft x).Faithful ∧
      (X.toGrayCat.centralLeft x).essImage =
        centralizer (X.toGrayCat.centralRight x).essImage) : X.IsWittEquivalence x := by
  let D := X.toGrayCat
  obtain ⟨_, _, hL⟩ := hL
  obtain ⟨_, _⟩ := hj.fullyFaithful
  obtain ⟨_, _⟩ := (D.left x).linear (D.unit j) (D.unit j)
  obtain ⟨_, _⟩ := (D.right x).linear (D.unit i) (D.unit i)
  refine ⟨hi, hj,
    { isMultifusion := hx
      linear_left := ⟨inferInstanceAs (_ ⋙ castEnd (D.tensor_unit x)).Additive,
        inferInstanceAs ((_ ⋙ castEnd (D.tensor_unit x)).Linear k)⟩
      linear_right := ⟨inferInstanceAs (_ ⋙ castEnd (D.unit_tensor x)).Additive,
        inferInstanceAs ((_ ⋙ castEnd (D.unit_tensor x)).Linear k)⟩
      braided_right := D.centralRight_braided x
      centralize := D.centralize_centralLeft_centralRight x
      isMonoidal := X.central.isMonoidal_centreIso x
      fullyFaithful := ⟨inferInstance, inferInstance⟩
      essImage_eq := ?_ }⟩
  ext Z
  refine ⟨?_, fun hZ => ?_⟩
  · rintro ⟨e, ⟨φ⟩⟩ Y (⟨b, ⟨ψ⟩⟩ | ⟨a, ⟨ψ⟩⟩) <;> refine Centralize.of_iso_left φ ?_
    · have he : mugerCenter (D.EndUnit j) ((X.central.fn j).obj e) :=
        hj.essImage_eq ▸ (X.central.fn j).obj_mem_essImage e
      exact ((he b trivial).map (D.centralLeft x)).of_iso_right ψ
    · exact (D.centralize_centralLeft_centralRight x _ a).of_iso_right ψ
  · obtain ⟨b, ⟨φ⟩⟩ : (D.centralLeft x).essImage Z := by
      rw [hL]
      exact fun Y hY => hZ Y (Or.inr hY)
    obtain ⟨e, ⟨ψ⟩⟩ : (X.central.fn j).essImage b := by
      rw [hj.essImage_eq]
      exact fun a _ => Centralize.of_map (D.centralLeft x)
        ((hZ _ (Or.inl ⟨a, ⟨Iso.refl _⟩⟩)).of_iso_left φ.symm)
    exact ⟨e, ⟨(D.centralLeft x).mapIso ψ ≪≫ φ⟩⟩

end FurtherNotions.WittBimodule
