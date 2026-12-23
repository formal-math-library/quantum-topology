import Canon.InfinityCat.EquivalenceOver
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Products of left fibrations

The product, over a simplicial set, of any family of left fibrations is a left fibration, and a map
of such products is an equivalence over a quasicategory when its parts are.

## Main results

* `SSet.leftFibrations_of_isLimit`: products of left fibrations.
* `InfinityCat.isEquivalenceOver_of_isLimit`: products of equivalences.
-/

universe v u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}} {I : Type v} {V : I → Over B} {P : Over B} {p : ∀ i, P ⟶ V i}
  (hP : IsLimit (Fan.mk P p))

include hP in
/-- **A product of left fibrations is one.** -/
theorem leftFibrations_of_isLimit (h : ∀ i, leftFibrations (V i).hom) : leftFibrations P.hom := by
  intro A A' j hj
  refine ⟨fun {f g} sq => ?_⟩
  have w : ∀ i, (f ≫ (p i).left) ≫ (V i).hom = j ≫ g := fun i =>
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (Over.w (p i))).trans sq.w)
  have hl : ∀ i, ∃ l : A' ⟶ (V i).left, j ≫ l = f ≫ (p i).left ∧ l ≫ (V i).hom = g := fun i => by
    have := h i j hj
    exact ⟨(CommSq.mk (w i)).lift, (CommSq.mk (w i)).fac_left, (CommSq.mk (w i)).fac_right⟩
  choose l hl₀ hl₁ using hl
  let e (i : I) : Over.mk g ⟶ V i := Over.homMk (l i) (hl₁ i)
  let L : Over.mk g ⟶ P := Fan.IsLimit.lift hP e
  have key : (Over.homMk j : Over.mk (j ≫ g) ⟶ Over.mk g) ≫ L = Over.homMk f sq.w :=
    Fan.IsLimit.hom_ext hP _ _ fun i => by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Fan.IsLimit.fac hP e i)).trans ?_)
      exact Over.OverMorphism.ext (hl₀ i)
  exact ⟨⟨L.left, congrArg Over.Hom.left key, Over.w L⟩⟩

end SSet

namespace InfinityCat

open SSet

variable {B : SSet.{u}} [Quasicategory B] {I : Type v} {V W : I → Over B} {P Q : Over B}
  {p : ∀ i, P ⟶ V i} {q : ∀ i, Q ⟶ W i} (hP : IsLimit (Fan.mk P p)) (hQ : IsLimit (Fan.mk Q q))

include hP in
/-- Maps to a product of left fibrations are naturally equivalent over the base if their parts
are. -/
theorem areNaturallyEquivalentOver_of_isLimit (hV : ∀ i, leftFibrations (V i).hom) {T : Over B}
    {U : I → Over B} (d : ∀ i, T ⟶ U i) {a b : ∀ i, U i ⟶ V i}
    (h : ∀ i, AreNaturallyEquivalentOver (V i).hom (a i).left (b i).left) {f g : T ⟶ P}
    (hf : ∀ i, f ≫ p i = d i ≫ a i) (hg : ∀ i, g ≫ p i = d i ≫ b i) :
    AreNaturallyEquivalentOver P.hom f.left g.left := by
  choose H h₀ h₁ hH _ using fun i => (h i).2
  let e (i : I) : Over.mk (fst T.left Δ[1] ≫ T.hom) ⟶ V i :=
    Over.homMk ((d i).left ▷ Δ[1] ≫ H i) (by
      rw [Category.assoc, hH, Over.w, whiskerRight_fst_assoc, Over.w]
      rfl)
  let L := Fan.IsLimit.lift hP e
  have key : ∀ (ι : T.left ⟶ T.left ⊗ Δ[1]) (hι : ι ≫ fst _ _ = 𝟙 _) (r : T ⟶ P)
      (_ : ∀ i, ι ≫ (d i).left ▷ Δ[1] ≫ H i = (r ≫ p i).left), ι ≫ L.left = r.left := by
    intro ι hι r hr
    have hL : (Over.homMk ι ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom) hι).trans
        (Category.id_comp _))) : T ⟶ Over.mk (fst T.left Δ[1] ≫ T.hom)) ≫ L = r := by
      refine Fan.IsLimit.hom_ext hP _ _ fun i => ?_
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Fan.IsLimit.fac hP e i)).trans ?_)
      exact Over.OverMorphism.ext (hr i)
    exact congrArg Over.Hom.left hL
  refine areNaturallyEquivalentOver_of_overHomotopy (leftFibrations_of_isLimit hP hV) L.left
    (key ι₀ (by simp) f fun i => ?_) (key ι₁ (by simp) g fun i => ?_) (Over.w L)
  · rw [hf, Over.comp_left, ← h₀ i, ι₀_comp_assoc]
  · rw [hg, Over.comp_left, ← h₁ i, ι₁_comp_assoc]

include hP hQ in
/-- **A map of products of left fibrations is an equivalence if its parts are.** -/
theorem isEquivalenceOver_of_isLimit (hV : ∀ i, leftFibrations (V i).hom)
    (hW : ∀ i, leftFibrations (W i).hom) {f : P ⟶ Q} {g : ∀ i, V i ⟶ W i}
    (w : ∀ i, f ≫ q i = p i ≫ g i)
    (h : ∀ i, IsEquivalenceOver (V i).hom (W i).hom (g i).left) :
    IsEquivalenceOver P.hom Q.hom f.left := by
  choose r hr h₀ h₁ using fun i => (h i).2
  let s (i : I) : W i ⟶ V i := Over.homMk (r i) (hr i)
  let t : Q ⟶ P := Fan.IsLimit.lift hP fun i => q i ≫ s i
  have ht : ∀ i, t ≫ p i = q i ≫ s i := Fan.IsLimit.fac hP _
  refine ⟨Over.w f, t.left, Over.w t, ?_, ?_⟩
  · exact areNaturallyEquivalentOver_of_isLimit hP hV p (f := 𝟙 P) (g := f ≫ t) (a := fun i => 𝟙 _)
      (b := fun i => g i ≫ s i) h₀ (fun i => by simp) fun i => by
        rw [Category.assoc, ht, reassoc_of% w]
  · exact areNaturallyEquivalentOver_of_isLimit hQ hW q (f := t ≫ f) (g := 𝟙 Q)
      (a := fun i => s i ≫ g i) (b := fun i => 𝟙 _) h₁ (fun i => by
        rw [Category.assoc, w, reassoc_of% ht]) fun i => by simp

end InfinityCat

end
