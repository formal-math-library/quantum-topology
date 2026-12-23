/-
Over a field the classes of webs span the split Grothendieck groups of foams.
-/
import Canon.Lemmas.FurtherTheory.Foamation.Graded
import Canon.Lemmas.FoamCategories.Foamation.AdditiveClasses
import Canon.Lemmas.FoamCategories.Foamation.EssentialImage
import Canon.Lemmas.FoamCategories.Foamation.WebGeneration
import Canon.Lemmas.FoamCategories.SymModel.NonDegenerate

/-!
# The classes of webs span

Over a field, the split Grothendieck group of the category of sums of shifted webs between two
objects of `nFoam` is that of its idempotent completion: the class of a summand of such a sum is a
difference of classes of sums. For between weights with enough room a foamation reaches every
summand of a sum of webs, and the classes of summands of words are combinations of products of
divided powers, which go to sums of webs.

* `Supplements.mem_closure_sumClass`: the classes of sums of webs span.
* `Supplements.exists_linearEquiv`: the two groups over `ℤ[T, T⁻¹]`.
* `Supplements.exists_linearEquiv_rat`: the two groups over `ℚ(q)`.
-/

universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory KTheory
  KacMoody Idempotents FoamCat FurtherTheory.Foamation
open scoped TensorProduct

namespace Supplements

variable {k : Type u} [Field k] {n m : ℕ}

/-- Between the images of weights with enough room all classes are combinations of classes of sums
of webs. -/
theorem mem_closure_sumClass_obj {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
    (hΦ : IsFoamation n Φ) {s t : List ℕ} (hs : FitLabels n m s) (ht : FitLabels n m t)
    (y : SumClasses (Φ.obj (glWeight k (spreadWeight m s)))
      (Φ.obj (glWeight k (spreadWeight m t)))) :
    y ∈ AddSubgroup.closure (Set.range sumClass) := by
  have h (P : Karoubi (Φ.obj (glWeight k (spreadWeight m s)) ⟶
      Φ.obj (glWeight k (spreadWeight m t)))) :
      (SplitK0.of P : SumClasses (Φ.obj (glWeight k (spreadWeight m s)))
        (Φ.obj (glWeight k (spreadWeight m t)))) ∈ AddSubgroup.closure (Set.range sumClass) := by
    obtain ⟨Z, ⟨e⟩⟩ := exists_iso_completedFunctor_obj hΦ hs ht P
    have := functorExtension_additive Φ hΦ.additive (glWeight k (spreadWeight m s))
      (glWeight k (spreadWeight m t))
    have h1 := classMap_mem_closure hΦ (spreadWeight m s) (spreadWeight m t) (SplitK0.of Z)
    have h2 : classMap Φ hΦ.additive (glWeight k (spreadWeight m s)) (glWeight k (spreadWeight m t))
      (SplitK0.of Z) = SplitK0.of P := (SplitK0.map_of _ Z).trans (SplitK0.of_iso e)
    exact h2 ▸ h1
  obtain ⟨P, P', rfl⟩ := SplitK0.exists_of_sub_of y
  exact sub_mem (h P) (h P')

/-- The classes of the empty webs between two objects with the same labels are inverse. -/
theorem exists_sumClass_comp_eq_id {a b : FormalSums (Shifted (NFoamDiagrams k n))}
    (h : eraseObject (underObj a) = eraseObject (underObj b)) :
    ∃ (F : a ⟶ b) (G : b ⟶ a), sumClass F ≫ sumClass G = 𝟙 _ := by
  refine ⟨Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web [] h) 0),
    Shifted.oneSum (Shifted.Hom.mk (FoamTwoCategory.web [] h.symm) 0), ?_⟩
  rw [sumClass_oneSum, sumClass_oneSum, SplitGrothendieck.classOf_comp,
    ← SplitGrothendieck.classOf_id]
  rfl

/-- The labels of an object of `nFoam` fit a weight with enough room. -/
theorem fitLabels_of_eraseObject {o : FoamObject n} {s : List ℕ} (h : eraseObject o = some s) :
    FitLabels n (2 * s.sum) s := by
  refine ⟨fun d hd => ⟨?_, NFoamDiagrams.le_of_mem_eraseObject h hd⟩, rfl⟩
  obtain ⟨l, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Nat.pos_of_ne_zero (by simpa using (List.mem_filter.1 hd).2)

/-- **The classes of sums of webs span** the classes of the idempotent completion. -/
theorem mem_closure_sumClass {a b : FormalSums (Shifted (NFoamDiagrams k n))} (x : SumClasses a b) :
    x ∈ AddSubgroup.closure (Set.range sumClass) := by
  by_cases h : ∃ w, LeadsTo a b w
  · obtain ⟨w, hw, hw'⟩ := h
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 hw'
    rcases hs : eraseObject (underObj a) with _ | s
    · rw [hs, wordAct_webAct_none] at hw
      exact absurd hw.symm hw'
    have fs := fitLabels_of_eraseObject hs
    have ft : FitLabels n (2 * s.sum) t :=
      (isWordLift_webLift (k := k) fs (by rw [← hs, hw, ht])).1
    have hΦ := RespectsRelations.isFoamation (respectsRelations (k := k) (n := n) (m := 2 * s.sum))
    obtain ⟨ι, hι⟩ := hΦ.exists_isCoherent
    obtain ⟨F, F', e⟩ := exists_sumClass_comp_eq_id
      (hs.trans (hι.eraseObject_obj.trans fs.weightLabels_eq).symm)
    obtain ⟨G, G', e'⟩ := exists_sumClass_comp_eq_id
      (ht.trans (hι.eraseObject_obj.trans ft.weightLabels_eq).symm)
    have key := mem_closure_sumClass_obj hΦ fs ft (sumClass F' ≫ x ≫ sumClass G)
    have h1 : x = sumClass F ≫ (sumClass F' ≫ x ≫ sumClass G) ≫ sumClass G' := by
      simp only [Category.assoc]
      rw [e', Category.comp_id, reassoc_of% e]
    rw [h1]
    exact comp_mem_closure_sumClass (AddSubgroup.subset_closure ⟨F, rfl⟩)
      (comp_mem_closure_sumClass key (AddSubgroup.subset_closure ⟨G', rfl⟩))
  · have h0 (P : Karoubi (a ⟶ b)) : (SplitK0.of P : SumClasses a b) = 0 := by
      obtain ⟨τ, _, σ, u, v, h'⟩ := isSumRetract_webSum P
      have : IsEmpty τ := ⟨fun i => h ⟨_, (σ i).1.2⟩⟩
      refine SplitK0.of_isZero ((IsZero.iff_id_eq_zero _).2 ?_)
      rw [← h', Finset.univ_eq_empty, Finset.sum_empty]
    obtain ⟨P, P', rfl⟩ := SplitK0.exists_of_sub_of x
    rw [h0, h0, sub_zero]
    exact zero_mem _

attribute [local instance] shiftAlgebra Shifted.formalSumsHomShift additive_sumShift

/-- **The split Grothendieck group of the category of sums of webs is that of its idempotent
completion**, linearly over `ℤ[T, T⁻¹]`: a sum of webs goes to its class. -/
theorem exists_linearEquiv (a b : FormalSums (Shifted (NFoamDiagrams k n))) :
    ∃ e : SplitK0 (a ⟶ b) ≃ₗ[LaurentPolynomial ℤ] FoamK0 k a b,
      ∀ F, e (SplitK0.of F) = foamIntegralClass F := by
  obtain ⟨ι, hι, h⟩ := exists_linear_embedding a b
  refine ⟨LinearEquiv.ofBijective ι ⟨hι, fun x => ?_⟩, h⟩
  have h1 : AddSubgroup.closure (Set.range sumClass) ≤ ι.toAddMonoidHom.range :=
    (AddSubgroup.closure_le _).2 (by rintro _ ⟨F, rfl⟩; exact ⟨_, h F⟩)
  exact h1 (mem_closure_sumClass x)

/-- The split Grothendieck group of the category of sums of webs, with scalars extended to `ℚ(q)`,
is that of its idempotent completion: a sum of webs goes to its class. -/
theorem exists_linearEquiv_rat (a b : FormalSums (Shifted (NFoamDiagrams k n))) :
    ∃ e : RatFunc ℚ ⊗[LaurentPolynomial ℤ] SplitK0 (a ⟶ b) ≃ₗ[RatFunc ℚ] FoamK0Rat k a b,
      ∀ F, e (1 ⊗ₜ SplitK0.of F) = foamClass F := by
  obtain ⟨e, h⟩ := exists_linearEquiv a b
  exact ⟨e.baseChange (LaurentPolynomial ℤ) (RatFunc ℚ) _ _,
    fun F => congrArg (1 ⊗ₜ[LaurentPolynomial ℤ] ·) (h F)⟩

end Supplements
