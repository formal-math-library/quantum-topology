/-
The classes of images of a foamation are combinations of classes of webs.
-/
import Canon.Lemmas.FurtherTheory.Foamation.ClassMap
import Canon.Lemmas.FoamCategories.Bending.BentRelations
import Canon.Lemmas.FoamCategories.GlHeight
import Canon.Lemmas.FoamCategories.Invariance.WebTerms
import Canon.Lemmas.KacMoody.Peeling.Generation

/-!
# Classes of images of a foamation

A divided power goes to a web, and the classes of the summands of words that do not go to zero are
combinations of products of divided powers. So the classes of their images are combinations of
classes of sums of webs.

* `Supplements.classMap_mem_closure`: the statement.
-/

universe w v u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits PresentedBicategory KTheory
  KacMoody Idempotents FoamCat FurtherTheory.Foamation

namespace Supplements

section Sums

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  {a b c : FormalSums (Shifted B)}

/-- Combinations of classes of sums of shifted 1-morphisms compose to such combinations. -/
theorem comp_mem_closure_sumClass {x : SumClasses a b} {y : SumClasses b c}
    (hx : x ∈ AddSubgroup.closure (Set.range sumClass))
    (hy : y ∈ AddSubgroup.closure (Set.range sumClass)) :
    x ≫ y ∈ AddSubgroup.closure (Set.range sumClass) := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨F, rfl⟩ := hx
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨G, rfl⟩ := hy
      exact AddSubgroup.subset_closure ⟨F ≫ G, sumClass_comp F G⟩
    | zero => rw [comp_zero]; exact zero_mem _
    | add y z _ _ h h' => rw [Preadditive.comp_add]; exact add_mem h h'
    | neg y _ h => rw [Preadditive.comp_neg]; exact neg_mem h
  | zero => rw [zero_comp]; exact zero_mem _
  | add x z _ _ h h' => rw [Preadditive.add_comp]; exact add_mem h h'
  | neg x _ h => rw [Preadditive.neg_comp]; exact neg_mem h

section Map

universe w' v' u'

variable {C : Type u'} [Bicategory.{w', v'} C] [∀ a b : C, Preadditive (a ⟶ b)] [Grading C]
  {Φ : Pseudofunctor (FormalSums (Shifted B)) (FormalSums (Shifted C))}
  (hadd : ∀ a b, (Φ.mapFunctor a b).Additive)

/-- If the images of two classes are combinations of classes of sums, so is that of their composite.
-/
theorem classMap_comp_mem {x : SumClasses a b} {y : SumClasses b c}
    (hx : classMap Φ hadd a b x ∈ AddSubgroup.closure (Set.range sumClass))
    (hy : classMap Φ hadd b c y ∈ AddSubgroup.closure (Set.range sumClass)) :
    classMap Φ hadd a c (x ≫ y) ∈ AddSubgroup.closure (Set.range sumClass) := by
  rw [classMap_comp]
  exact comp_mem_closure_sumClass hx hy

/-- If a family of objects goes to zero, so do the classes of the summands of its sums. -/
theorem of_mem_comap_classMap {ι : Type*} {W : ι → Karoubi (a ⟶ b)}
    (hW : ∀ i, IsZero (((functorExtension₂ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).obj (Φ.mapFunctor a b)).obj
      (W i))) {P : Karoubi (a ⟶ b)} (hP : IsSumRetract W P)
    (G : AddSubgroup (SumClasses (Φ.obj a) (Φ.obj b))) :
    SplitK0.of P ∈ G.comap (classMap Φ hadd a b) := by
  have := functorExtension_additive Φ hadd a b
  let F := (functorExtension₂ (a ⟶ b) (Φ.obj a ⟶ Φ.obj b)).obj (Φ.mapFunctor a b)
  have h0 : IsZero (F.obj P) := by
    obtain ⟨τ, _, σ, u, v, h⟩ := hP
    rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← h, Functor.map_sum]
    exact Finset.sum_eq_zero fun t _ => by
      rw [Functor.map_comp, (hW (σ t)).eq_of_tgt (F.map (u t)) 0, zero_comp]
  have h1 : classMap Φ hadd a b (SplitK0.of P) = 0 :=
    (SplitK0.map_of _ P).trans (SplitK0.of_isZero h0)
  rw [AddSubgroup.mem_comap, h1]
  exact zero_mem G

end Map

end Sums

variable {k : Type u} [Field k] {n m : ℕ} {Φ : Pseudofunctor (CategorifiedGl k m) (NFoam k n)}
  (hΦ : IsFoamation n Φ)

/-- The class of the image of a shifted product of divided powers is that of a sum of webs. -/
theorem classMap_shiftedDivClass_mem (s : List (ℤˣ × Fin (m - 1) × ℕ)) (lam mu : Fin m → ℤ)
    (hw : lam + QuantumGroup.Udot.wtDiv (glRoot m) s = mu) (t : ℤ) :
    classMap Φ hΦ.additive (glWeight k lam) (glWeight k mu)
        (shiftedDivClass (glBubble k m) (QuantumGroup.glCartan m)
          (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (glQ_self k)
          (glQ_isWeightedHomogeneous k) s lam mu hw t) ∈
      AddSubgroup.closure (Set.range sumClass) := by
  obtain ⟨s', rfl⟩ : ∃ s', t = divShift (QuantumGroup.glCartan m) s + s' :=
    ⟨t - divShift (QuantumGroup.glCartan m) s, by ring⟩
  obtain ⟨W, ⟨e⟩⟩ := hΦ.mem_essImage_divPowObj respectsRelations s lam mu hw s'
  refine AddSubgroup.subset_closure ⟨W, ?_⟩
  have h1 := SplitK0.of_iso e
  have := functorExtension_additive Φ hΦ.additive (glWeight k lam) (glWeight k mu)
  have h2 := SplitK0.map_of ((functorExtension₂ (glWeight k lam ⟶ glWeight k mu)
    (Φ.obj (glWeight k lam) ⟶ Φ.obj (glWeight k mu))).obj (Φ.mapFunctor _ _))
      (glDivPowObj (k := k) s lam mu hw s')
  exact h1.trans h2.symm

include hΦ in
/-- The image of a word that passes a weight that is not bounded is zero. -/
theorem isZero_completedFunctor_word (lam mu : Fin m → ℤ)
    (z : (Shifted.mk (U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
      (glBubble k m) lam) : Shifted (CategorifiedGl.Diagrams k m)) ⟶
        Shifted.mk (U.obj k (glRoot m) (QuantumGroup.ReductiveDatum.gl m).coroot (glQ k m)
          (glBubble k m) mu))
    (hz : ∃ w, w <:+ z.1.1 ∧ ¬ IsBounded n (wordAct (act (glRoot m)) w lam)) :
    IsZero (((functorExtension₂ (glWeight k lam ⟶ glWeight k mu) (Φ.obj (glWeight k lam) ⟶
      Φ.obj (glWeight k mu))).obj (Φ.mapFunctor _ _)).obj ((completion _ _).obj z)) := by
  obtain ⟨⟨z, hx⟩, t⟩ := z
  refine hΦ.isZero_completedFunctor_of_not_bounded (T := t) hx (fun hb => ?_) (Category.comp_id _)
  obtain ⟨w, ⟨v, rfl⟩, hw⟩ := hz
  exact hw ((Translation.good_append _ _).1 hb).1.target

/-- **Classes of images of a foamation.** They are combinations of the classes of sums of webs. -/
theorem classMap_mem_closure (lam mu : Fin m → ℤ)
    (x : SumClasses (glWeight k lam) (glWeight k mu)) :
    classMap Φ hΦ.additive _ _ x ∈ AddSubgroup.closure (Set.range sumClass) := by
  have key := eq_top_of_steps (glBubble k m) (QuantumGroup.glCartan m)
    (fun i j => (QuantumGroup.ReductiveDatum.gl m).coroot_root i j) (glQ_self k)
    (glQ_isWeightedHomogeneous k) (glQ_eq_rename_swap k) (isUnit_coeff_glQ k) (glHeight m)
    (fun i => by rw [glHeight_root]; exact one_pos) {mu | IsBounded n mu}
    (fun mu hmu => ?_)
    (fun lam mu => (AddSubgroup.closure (Set.range sumClass)).comap
      (classMap Φ hΦ.additive (glWeight k lam) (glWeight k mu))) (fun lam t => ?_)
    (fun lam nu mu i r hw t x hx => ?_) (fun lam nu mu i r hw t x hx => ?_) (fun lam mu P hP => ?_)
    lam mu
  · exact (AddSubgroup.eq_top_iff' _).1 key x
  · have h (a : Fin m) : 0 ≤ ((m : ℤ) - a) * mu a := mul_nonneg (by omega) (hmu a).1
    simpa [glHeight] using Finset.sum_nonneg fun a _ => h a
  · refine AddSubgroup.subset_closure ⟨_, (classMap_sumClass hΦ.additive
      (Shifted.oneSum (Shifted.idShift _ t) : glWeight k lam ⟶ glWeight k lam)).symm.trans ?_⟩
    exact congrArg _ (sumClass_oneSum _)
  · exact classMap_comp_mem hΦ.additive (a := glWeight k lam) (b := glWeight k nu)
      (c := glWeight k mu) hx (classMap_shiftedDivClass_mem hΦ [(1, i, r)] nu mu hw t)
  · exact classMap_comp_mem hΦ.additive (a := glWeight k lam) (b := glWeight k nu)
      (c := glWeight k mu) (classMap_shiftedDivClass_mem hΦ [(-1, i, r)] lam nu hw t) hx
  · exact of_mem_comap_classMap hΦ.additive (a := glWeight k lam) (b := glWeight k mu)
      (fun z => isZero_completedFunctor_word hΦ lam mu _ z.2) hP _

end Supplements
