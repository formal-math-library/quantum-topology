import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.CommutativeModules.SegalPartition
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The Segal condition of a symmetric monoidal infinity-category over itself

The fibre of a symmetric monoidal infinity-category over `{*, 1, …, n + 1}` is the product of the
one over `{*, 1, …, n}` and of the underlying infinity-category, by forgetting the last point and
by keeping it alone.  As the sources of the coCartesian edges form a trivial fibration, the fibre
of `q` over itself at `{1, …, n}` is the product of the fibre of `q` there and of its underlying
infinity-category.

## Main results

* `FurtherNotions.isEquivalence_splitLast`
* `FurtherNotions.selfModule_segal`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

section Transport

variable {D : Type u} [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}

/-- The ends of a coCartesian transformation starting at a map into a fibre are the values of
the associated functor. -/
theorem areNaturallyEquivalent_of_transformation (hp : IsCoCartesianFibration p)
    {s t : (nerve D) _⦋0⦌} {f : Edge s t} {G : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hG : IsAssociatedFunctor p f G) {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ X}
    (hh : IsCoCartesianTransformation p f.edge h) {a : K ⟶ fibre p s} {b : K ⟶ fibre p t}
    (h₀ : ι₀ ≫ h = a ≫ (fibre p s).ι) (h₁ : ι₁ ≫ h = b ≫ (fibre p t).ι) :
    AreNaturallyEquivalent b (a ≫ G) := by
  obtain ⟨l, ⟨hl, hlc⟩, l₀, l₁⟩ := hG
  refine hp.areNaturallyEquivalent_transport f hh (h' := a ▷ Δ[1] ≫ l)
    ⟨by rw [Category.assoc, hl, whiskerRight_snd_assoc], fun k => ?_⟩ ?_ h₁ ?_
  · rw [lift_whiskerRight_assoc, const_comp]
    exact hlc _
  · rw [ι₀_comp_assoc, l₀, h₀]
  · rw [ι₁_comp_assoc, l₁, Category.assoc]

end Transport

/-- Keeping only one point does not see the last one. -/
theorem forgetKept_comp_rho (n : ℕ) (i : Fin n) :
    (fun j => (MarkedPos.forgetKept n j).bind (FinPtd.rho.{u} n i) :
      FinPtd.of.{u} (n + 1) ⟶ FinPtd.of 1) = FinPtd.rho (n + 1) i.castSucc := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [MarkedPos.forgetKept, FinPtd.rho, (Fin.castSucc_lt_last i).ne']
  | cast j => simp [MarkedPos.forgetKept, FinPtd.rho]

/-- The functors associated to forgetting the last point and to keeping it alone form an
equivalence. -/
theorem isEquivalence_splitLast {V : SSet.{u}} {q : V ⟶ NFin.{u}} (hq : IsSymmetricMonoidal q)
    (n : ℕ) {F : (fibre q (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre q (NFin.pt n)}
    {G : (fibre q (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre q (NFin.pt 1)}
    (hF : IsAssociatedFunctor q
      (nerve.edgeMk (MarkedPos.forgetKept n : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n)) F)
    (hG : IsAssociatedFunctor q (NFin.rho (n + 1) (Fin.last n)) G) : IsEquivalence (lift F G) := by
  let k (c : ULift.{u} Bool) : ℕ := bif c.down then 1 else n
  let α (c : ULift.{u} Bool) : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of (k c) :=
    c.down.rec (motive := fun b => FinPtd.of.{u} (n + 1) ⟶ FinPtd.of (bif b then 1 else n))
      (MarkedPos.forgetKept n) (FinPtd.rho (n + 1) (Fin.last n))
  let H (c : ULift.{u} Bool) : (fibre q (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre q (NFin.pt (k c)) :=
    c.down.rec (motive := fun b => (fibre q (NFin.pt (n + 1)) : SSet.{u}) ⟶
      fibre q (NFin.pt (bif b then 1 else n))) F G
  have hlast : ∀ b, α ⟨b⟩ (Fin.last n) ≠ none ↔ b = true := by
    rintro (_ | _)
    · simp [α, MarkedPos.forgetKept]
    · simp [α, FinPtd.rho]
  have hcast : ∀ b (j : Fin n), α ⟨b⟩ j.castSucc ≠ none ↔ b = false := by
    rintro (_ | _) j
    · simp [α, MarkedPos.forgetKept]
    · simp [α, FinPtd.rho, (Fin.castSucc_lt_last j).ne]
  have hα : ∀ c, FinPtd.IsInert (α c) := by
    rintro ⟨_ | _⟩ z
    · refine ⟨z.castSucc, by simp [α, MarkedPos.forgetKept], fun j hj => ?_⟩
      induction j using Fin.lastCases with
      | last => exact absurd hj (by simp [α, MarkedPos.forgetKept])
      | cast j => exact congrArg Fin.castSucc (by simpa [α, MarkedPos.forgetKept] using hj)
    · refine ⟨Fin.last n, by simp [α, FinPtd.rho, Subsingleton.elim (α := Fin 1) z 0],
        fun j hj => ?_⟩
      by_contra hne
      exact absurd hj (by simp [α, FinPtd.rho, hne])
  have hpart : ∀ j : Fin (n + 1), ∃! c, α c j ≠ none := by
    intro j
    induction j using Fin.lastCases with
    | last => exact ⟨⟨true⟩, (hlast _).2 rfl, fun c hc => ULift.ext _ _ ((hlast _).1 hc)⟩
    | cast j => exact ⟨⟨false⟩, (hcast _ j).2 rfl, fun c hc => ULift.ext _ _ ((hcast _ j).1 hc)⟩
  have hH : ∀ c, IsAssociatedFunctor q (nerve.edgeMk (α c)) (H c) := by
    rintro ⟨_ | _⟩
    · exact hF
    · exact hG
  have hE := isEquivalence_pi_lift_of_partition hα hpart hH
  let P : ULift.{u} Bool → SSet.{u} := fun c => fibre q (NFin.pt (k c))
  let split : ∏ᶜ P ⟶ (fibre q (NFin.pt n) : SSet.{u}) ⊗ (fibre q (NFin.pt 1) : SSet.{u}) :=
    lift (Pi.π P ⟨false⟩) (Pi.π P ⟨true⟩)
  let merge : (fibre q (NFin.pt n) : SSet.{u}) ⊗ (fibre q (NFin.pt 1) : SSet.{u}) ⟶ ∏ᶜ P :=
    Pi.lift fun c => c.down.rec (motive := fun b => _ ⟶ (fibre q (NFin.pt (bif b then 1 else n)) :
      SSet.{u})) (fst _ _) (snd _ _)
  have : IsIso split := by
    refine ⟨merge, Pi.hom_ext _ _ ?_, CartesianMonoidalCategory.hom_ext _ _ ?_ ?_⟩
    · rintro ⟨_ | _⟩
      · exact (Category.assoc _ _ _).trans ((congrArg (split ≫ ·) (Pi.lift_π _ _)).trans
          ((lift_fst _ _).trans (Category.id_comp _).symm))
      · exact (Category.assoc _ _ _).trans ((congrArg (split ≫ ·) (Pi.lift_π _ _)).trans
          ((lift_snd _ _).trans (Category.id_comp _).symm))
    · simp [split, merge]
    · simp [split, merge]
  have := hE.2.1
  have hs : Pi.lift H ≫ split = lift F G :=
    CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (Pi.lift H ≫ ·) (lift_fst _ _)).trans
        ((Pi.lift_π H ⟨false⟩).trans (lift_fst F G).symm)))
      ((Category.assoc _ _ _).trans ((congrArg (Pi.lift H ≫ ·) (lift_snd _ _)).trans
        ((Pi.lift_π H ⟨true⟩).trans (lift_snd F G).symm)))
  exact hs ▸ hE.comp (isEquivalence_of_isIso split)

section Arrows

variable {C D : Type u} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D} {X : SSet.{u}}
  {p : X ⟶ nerve D} {α : F ⟶ G}

/-- Over one object the coCartesian edges over a natural transformation form a coCartesian
transformation over the component. -/
theorem isCoCartesianTransformation_fibreHomotopy (c : C) :
    IsCoCartesianTransformation p (nerve.edgeMk (α.app c)).edge
      ((fibre (TransformationArrows.toBase p α) (nerveEquiv.symm c)).ι ▷ Δ[1] ≫
        TransformationArrows.homotopy p α) := by
  refine ⟨?_, fun k => ?_⟩
  · rw [Category.assoc, TransformationArrows.homotopy_comp, ← comp_whiskerRight_assoc]
    refine (congrArg (fun z => z ▷ Δ[1] ≫ nerveHomotopy α) (fibre_ι_comp _ _)).trans ?_
    have e : lift (SSet.const (nerveEquiv.symm c)) (𝟙 (Δ[1] : SSet.{u})) ≫ nerveHomotopy α =
        SSet.yonedaEquiv.symm (nerve.edgeMk (α.app c)).edge :=
      SSet.yonedaEquiv.injective
        ((component_nerveHomotopy α c).trans (Equiv.apply_symm_apply _ _).symm)
    rw [← e, ← Category.assoc]
    exact congrArg (· ≫ nerveHomotopy α)
      (CartesianMonoidalCategory.hom_ext _ _
        (by rw [whiskerRight_fst, Category.assoc, lift_fst]; rfl) (by simp))
  · rw [lift_whiskerRight_assoc, SSet.const_comp]
    exact TransformationArrows.isCoCartesianEdge_homotopy p α _

/-- The sources of a coCartesian transformation form one over the image of the edge. -/
theorem isCoCartesianTransformation_sources (hp : IsCoCartesianFibration p) {f : (nerve C) _⦋1⦌}
    {K : SSet.{u}} {h : K ⊗ Δ[1] ⟶ TransformationArrows p α}
    (hh : IsCoCartesianTransformation (TransformationArrows.toBase p α) f h) :
    IsCoCartesianTransformation p ((nerveMap F).app _ f)
      (h ≫ TransformationArrows.arrow p α ≫ arrowEnd X 0) := by
  obtain ⟨hf, hc⟩ := hh
  refine ⟨?_, fun k => ?_⟩
  · have e : (TransformationArrows.arrow p α ≫ arrowEnd X 0) ≫ p =
        TransformationArrows.toBase p α ≫ nerveMap F := by
      rw [Category.assoc, ← map_arrowEnd, ← Category.assoc, TransformationArrows.arrow_comp,
        Category.assoc, transformationArrow_arrowEnd_zero]
    rw [Category.assoc, e, reassoc_of% hf, SSet.yonedaEquiv_symm_comp]
  · rw [← Category.assoc _ h, SSet.yonedaEquiv_comp]
    exact (TransformationArrows.isCoCartesianEdge_toBase_iff hp _).1 (hc k)

end Arrows

/-- The edge that forgets all points keeps only the marked one. -/
theorem withMarked_map_forget (n : ℕ) :
    MarkedFin.withMarked.map
        (fun _ => MarkedPos.base : MarkedFin.of.{u} (ι := Unit) n ⟶ MarkedFin.of 0) =
      FinPtd.rho (n + 1) (Fin.last n) := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_last, FinPtd.rho, if_pos]
    rfl
  | cast j =>
    simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_castSucc, FinPtd.rho,
      (Fin.castSucc_lt_last j).ne, if_false]
    rfl

/-- Letting the one point act multiplies it with the marked point. -/
theorem withMarked_map_act :
    MarkedFin.withMarked.map
        (fun _ => MarkedPos.marked () : MarkedFin.of.{u} (ι := Unit) 1 ⟶ MarkedFin.of 0) =
      FinPtd.fold 2 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_last]; rfl
  | cast j => simp only [MarkedFin.withMarked, MarkedPos.keepMap, Fin.lastCases_castSucc]; rfl

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}

variable (q) in
/-- The family of `n + 1` objects that an object of `q`, as a module over itself, is over
`{1, …, n}`: the objects that act and, as the last one, that of the module. -/
noncomputable abbrev selfModuleFamily (n : ℕ) :
    (fibre (selfModule.toBase q) (NMarked.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt (n + 1)) :=
  TransformationArrows.fibreStart (p := q) (α := MarkedFin.forgetMarked) _ _
    (ComposableArrows.ext₀ rfl)

/-- Over `{1, …, n}` the objects of `q`, as a module over itself, are the families of `n + 1`
objects of `q`. -/
theorem isEquivalence_selfModuleFamily (hq : IsSymmetricMonoidal q) (n : ℕ) :
    IsEquivalence (selfModuleFamily q n) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have hT : IsCoCartesianFibration (selfModule.toBase q) :=
    TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hc
  have := hT.1
  have := quasicategory_fibre (selfModule.toBase q) (NMarked.pt.{u} (ι := Unit) n)
  exact isEquivalence_of_trivialFibration _ fun k => TransformationArrows.rlp_fibreStart hc _ _ _ _
    (MorphismProperty.monomorphisms.infer_property (∂Δ[k] : (Δ[k] : SSet.{u}).Subcomplex).ι)

/-- **The action of `q` on itself is the multiplication**: a map of marked sets acts on the
families as the map of pointed sets that keeps the marked points. -/
theorem areNaturallyEquivalent_selfModuleFamily (hq : IsSymmetricMonoidal q) {m n : ℕ}
    (φ : MarkedFin.of.{u} (ι := Unit) m ⟶ MarkedFin.of n)
    {F : (fibre (selfModule.toBase q) (NMarked.pt m) : SSet.{u}) ⟶
      fibre (selfModule.toBase q) (NMarked.pt n)}
    (hF : IsAssociatedFunctor (selfModule.toBase q) (nerve.edgeMk φ) F)
    {G : (fibre q (NFin.pt (m + 1)) : SSet.{u}) ⟶ fibre q (NFin.pt (n + 1))}
    (hG : IsAssociatedFunctor q (nerve.edgeMk (MarkedFin.withMarked.map φ)) G) :
    AreNaturallyEquivalent (F ≫ selfModuleFamily q n) (selfModuleFamily q m ≫ G) := by
  obtain ⟨h, hh, hh₀, hh₁⟩ := hF
  refine areNaturallyEquivalent_of_transformation hq.isCoCartesianFibration hG
    (h := h ≫ selfModule.arrow q ≫ arrowEnd V 0) ?_ ?_ ?_
  · have e : (nerveMap MarkedFin.withMarked.{u}).app _ (nerve.edgeMk φ).edge =
        (nerve.edgeMk (MarkedFin.withMarked.map φ)).edge := nerveMap_app_mk₁ _ _
    exact e ▸ isCoCartesianTransformation_sources hq.isCoCartesianFibration hh
  · rw [reassoc_of% hh₀]
    exact (TransformationArrows.fibreStart_ι _ _ _).symm
  · rw [reassoc_of% hh₁]
    exact congrArg (F ≫ ·)
      (TransformationArrows.fibreStart_ι _ _ (ComposableArrows.ext₀ rfl)).symm

/-- The objects that act are the first `n` of the family. -/
theorem areNaturallyEquivalent_toAlgebra (hq : IsSymmetricMonoidal q) (n : ℕ)
    {G : (fibre q (NFin.pt (n + 1)) : SSet.{u}) ⟶ fibre q (NFin.pt n)}
    (hG : IsAssociatedFunctor q
      (nerve.edgeMk (MarkedPos.forgetKept n : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n)) G) :
    AreNaturallyEquivalent (fibreMapOver NMarked.collapse (selfModule.toAlgebra q)
      (selfModule.toAlgebra_comp q) (NMarked.pt n)) (selfModuleFamily q n ≫ G) := by
  refine areNaturallyEquivalent_of_transformation hq.isCoCartesianFibration hG
    (isCoCartesianTransformation_fibreHomotopy (p := q) (α := MarkedFin.forgetMarked)
      (MarkedFin.of.{u} n)) ?_ ?_
  · rw [ι₀_comp_assoc]
    exact (congrArg ((fibre (selfModule.toBase q) (NMarked.pt n)).ι ≫ ·)
      (TransformationArrows.ι₀_homotopy q _)).trans
        (TransformationArrows.fibreStart_ι _ _ _).symm
  · rw [ι₁_comp_assoc]
    exact (congrArg ((fibre (selfModule.toBase q) (NMarked.pt n)).ι ≫ ·)
      (selfModule.ι₁_homotopy q)).trans (Subcomplex.lift_ι _ _).symm

/-- **The Segal condition of `q` over itself.** -/
theorem selfModule_segal (hq : IsSymmetricMonoidal q) (n : ℕ) :
    ∃ F : (fibre (selfModule.toBase q) (NMarked.pt n) : SSet.{u}) ⟶
        fibre (selfModule.toBase q) (NMarked.pt 0),
      IsAssociatedFunctor (selfModule.toBase q) (NMarked.forgetEdge Unit n) F ∧
        IsEquivalence (lift (fibreMapOver NMarked.collapse (selfModule.toAlgebra q)
          (selfModule.toAlgebra_comp q) (NMarked.pt n)) F) := by
  have hc := hq.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have hT : IsCoCartesianFibration (selfModule.toBase q) :=
    TransformationArrows.isCoCartesianFibration_toBase (α := MarkedFin.forgetMarked) hc
  have := hT.1
  have : Quasicategory (nerve (MarkedFin.{u} Unit)) := inferInstance
  obtain ⟨F, hF⟩ := hT.exists_isAssociatedFunctor (NMarked.forgetEdge Unit n)
  refine ⟨F, hF, ?_⟩
  obtain ⟨G₁, hG₁⟩ := hc.exists_isAssociatedFunctor
    (nerve.edgeMk (MarkedPos.forgetKept n : FinPtd.of.{u} (n + 1) ⟶ FinPtd.of n) :
      Edge (NFin.pt (n + 1)) (NFin.pt n))
  obtain ⟨G₂, hG₂⟩ := hc.exists_isAssociatedFunctor (NFin.rho.{u} (n + 1) (Fin.last n))
  have := fun m => quasicategory_fibre (selfModule.toBase q) (NMarked.pt.{u} (ι := Unit) m)
  have := fun m => quasicategory_fibre q (NFin.pt m)
  let P : (fibre (selfModule.toBase q) (NMarked.pt n) : SSet.{u}) ⟶ fibre q (NFin.pt n) :=
    fibreMapOver NMarked.collapse (selfModule.toAlgebra q) (selfModule.toAlgebra_comp q)
      (NMarked.pt n)
  -- the edge of an object carries its source to its image in the algebra
  have h₁ : AreNaturallyEquivalent P (selfModuleFamily q n ≫ G₁) :=
    areNaturallyEquivalent_toAlgebra hq n hG₁
  -- forgetting all points keeps the marked entry of the source
  have h₂ : AreNaturallyEquivalent (F ≫ selfModuleFamily q 0) (selfModuleFamily q n ≫ G₂) :=
    areNaturallyEquivalent_selfModuleFamily hq _ hF (withMarked_map_forget.{u} n ▸ hG₂)
  have hsplit := (isEquivalence_selfModuleFamily hq n).comp (isEquivalence_splitLast hq n hG₁ hG₂)
  have := quasicategory_tensorObj (fibre q (NFin.pt n) : SSet.{u})
    (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u})
  have := hsplit.2.1
  have hR : IsEquivalence ((β_ (fibre q (NFin.pt n) : SSet.{u}) _).hom ≫
      selfModuleFamily q 0 ▷ (fibre q (NFin.pt n) : SSet.{u}) ≫ (β_ _ _).hom) :=
    (isEquivalence_of_isIso _).comp (((isEquivalence_selfModuleFamily hq 0).whiskerRight _).comp
      (@isEquivalence_of_isIso _ _ _ _ (quasicategory_tensorObj _ _)))
  refine hR.of_comp_right (hsplit.of_areNaturallyEquivalent ?_)
  have e₁ : selfModuleFamily q n ≫ lift G₁ G₂ =
    lift (selfModuleFamily q n ≫ G₁) (selfModuleFamily q n ≫ G₂) := comp_lift _ _ _
  have e₂ : lift P F ≫ (β_ (fibre q (NFin.pt n) : SSet.{u}) _).hom ≫
      selfModuleFamily q 0 ▷ (fibre q (NFin.pt n) : SSet.{u}) ≫ (β_ _ _).hom =
        lift P (F ≫ selfModuleFamily q 0) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  exact (congrArg₂ AreNaturallyEquivalent e₁ e₂).mpr (h₁.symm.prod_lift h₂.symm)

end FurtherNotions
