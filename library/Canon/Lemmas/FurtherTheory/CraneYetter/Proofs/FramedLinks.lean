/-
The Crane–Yetter invariant of a manifold with handles of index zero, two and four.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.Transfer
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.QuantumInvariant.Dichromatic.Proofs.CraneYetter

/-!
# The Crane–Yetter invariant of a framed link

A framed link without dots presents the closed 4-manifold with one handle of index zero, one of
index two for each component and handles of index three and four.  For every premodular category
the Crane–Yetter invariant of the manifold is the evaluation of the link, each component in the
Kirby colour of the category, divided by the power of the dimension whose exponent is the number
of components: the inclusion in the Drinfeld centre keeps the evaluation.

## Main results

* `FurtherTheory.CraneYetter.kirbyEvaluation_empty`: a ribbon functor keeps the evaluation.
* `FurtherTheory.CraneYetter.isCraneYetterInvariant_iff_of_isDottedPresentation`
-/

open CategoryTheory TensorCat Dichromatic HandleCalculus Limits ReshetikhinTuraev
open ReshetikhinTuraev.braidClosureValue
open scoped Manifold ContDiff

universe w v v' u u'

namespace FurtherTheory.CraneYetter

section Evaluation

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D]
  [MonoidalCategory D] [BraidedCategory D] [RightRigidCategory D] {θD : 𝟭 D ≅ 𝟭 D}
  (F : C ⥤ D) [F.Braided] [F.Additive] [F.Linear k] [F.Faithful]
  [Fintype (SimpleClass C)] [Fintype (SimpleClass D)] [HasBiproduct (colour F)]
  [HasBiproduct fun a : SimpleClass C => a.out]

/-- A faithful ribbon functor evaluates a framed link without dots to the Kirby sum of its
source. -/
theorem kirbyEvaluation_empty (hC : IsPremodular k θ) (hF : IsRibbonFunctor F θ θD) {n : ℕ}
    (w : List (Fin (n - 1) × Bool)) :
    letI : PivotalCategoryB C := twistPivotal θ hC.2.1
    kirbyEvaluation k θD F w ∅ = kirbySum k θ (fun a : SimpleClass C => a.out) w := by
  classical
  let _ : PivotalCategoryB C := twistPivotal θ hC.2.1
  have := preservesBiproduct_of_additive F fun a : SimpleClass C => a.out
  have : HasBiproduct fun a : SimpleClass C => F.obj a.out :=
    inferInstanceAs (HasBiproduct (F.obj ∘ fun a : SimpleClass C => a.out))
  rw [kirbyEvaluation, colourEvaluation, kirbySum]
  refine (Fintype.sum_of_injective (fun (g : Component w → SimpleClass C) c => Sum.inr (g c))
    (fun g g' h => funext fun c => Sum.inr_injective (congrFun h c)) _ _ (fun col hcol => ?_)
    fun g => ?_).symm
  · refine if_neg fun hP => hcol ?_
    have h : ∀ c, ∃ a, Sum.inr a = col c := fun c => by
      rcases hc : col c with a | a
      · exact absurd ((hP c).1 (by rw [hc]; rfl)) (Set.notMem_empty c)
      · exact ⟨a, rfl⟩
    choose g hg using h
    exact ⟨g, funext hg⟩
  · rw [if_pos fun c => by simp,
      colouredTrace_congr θD (colour F) (fun a : SimpleClass C => F.obj a.out) w _ g
        (fun c => rfl), endScalar_colouredTrace_map k F hF.2.2]
    congr 1
    exact Finset.prod_congr rfl fun c _ => (hC.2.scalarDim_twistPivotal k _).symm

end Evaluation

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]

/-- The Crane–Yetter invariant of the manifold that a framed link of `m` components without dots
presents, for a premodular category of dimension `N`, is the evaluation of the link in the Kirby
colour divided by `N ^ m`, and nothing else. -/
theorem isCraneYetterInvariant_iff_of_isDottedPresentation (hC : IsPremodular k θ)
    (W : Type) [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] [IsManifold (𝓡 4) ∞ W] [CompactSpace W]
    [ConnectedSpace W] {o : Manifold.Orientation (𝓡 4) W} {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    {e : Fin m → Component w} (he : Braid.IsFramedClosure w L e)
    (hL : Kirby.IsDottedPresentation L ∅ W o) (z : k) :
    IsCraneYetterInvariant k θ W o z ↔
      z = kirbySum k θ (fun a : SimpleClass C => a.out) w / premodularDim k θ ^ m := by
  let _ : PivotalCategoryB C := twistPivotal θ hC.2.1
  obtain ⟨z₀, hz₀, -, -, _, _, _, θZ, -, -, hadd, hlin, -, hfaith, hrib, hI⟩ :=
    isInvariant_id_iff_stateSum_proved.{w, v, v, u, u} θ hC W o
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, -, -, -, -, -, -, -, -, -, hfD, hb, -⟩ :=
    (hI z₀).2 rfl
  have hcard : (Set.univ : Set (Component w)).ncard = m := by
    rw [Set.ncard_univ, ← Nat.card_eq_of_bijective e he.bijective, Nat.card_fin]
  have hval : linkInvariant k θZ (DrinfeldCenter.ofBraided C) w (e '' ∅) =
      kirbySum k θ (fun a : SimpleClass C => a.out) w / premodularDim k θ ^ m := by
    rw [Set.image_empty, linkInvariant, kirbyEvaluation_empty _ hC hrib, Set.compl_empty, hcard,
      Set.ncard_empty, pow_zero, mul_one, Nat.cast_zero, sub_zero, zpow_natCast,
      HandleCalculus.Inclusion.kirbyDim_eq_premodularDim hC]
  rw [hz₀, ← (hI _).1 ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, n, w, m, L, e, ∅, he, hL,
    inferInstance, hfD, hb, rfl⟩, hval]

end FurtherTheory.CraneYetter
