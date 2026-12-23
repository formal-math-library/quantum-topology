import Canon.DerivedGeometry.QCohFunctor
import Canon.Lemmas.DerivedGeometry.DGCatCont.Equivalences
import Canon.Lemmas.HigherCat.ContractibleDiagonal
import Canon.Lemmas.InfinityCat.FreeLinear.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.LeftStraighten.PushforwardRetract

/-!
# Linear functors to sheaves with prescribed complexes

The complexes act on the sheaves on a prestack through the sheaves on the point, to which they are
equivalent by evaluation.  A linear functor from a DG category to the sheaves on a prestack gives a
lift of the complexes that act to sheaves on the point.  It is no restriction to prescribe this
lift: the space of functors with a prescribed lift is equivalent to that of all linear functors.

## Main definitions and results

* `FurtherNotions.SheafLimits.exists_section`: sheaves on the point for all complexes.
* `FurtherNotions.SheafLimits.isWeakEquivalence_of_section`: complexes that act through a section.
* `FurtherNotions.SheafLimits.strictMaps s C Y`: the linear functors with the lift given by `s`.
* `FurtherNotions.SheafLimits.isWeakEquivalence_strictMaps`: the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat DerivedGeometry DerivedGeometry.Prestack
open SimplicialCategory (sHom sHomComp homEquiv')

noncomputable section

namespace FurtherNotions.SheafLimits

/-- If a homotopy preserves a simplicial subset and ends in it, then the inclusion is a weak
equivalence. -/
theorem isWeakEquivalence_homOfLE {X : SSet.{u}} {A B : X.Subcomplex} (hAB : A ≤ B)
    (H : (B : SSet.{u}) ⊗ Δ[1] ⟶ B) (h₀ : ι₀ ≫ H = 𝟙 _)
    (hA : ∀ n (x : (B : SSet.{u}).obj n) (t : (Δ[1] : SSet.{u}).obj n), x.1 ∈ A.obj n →
      (H.app n (x, t)).1 ∈ A.obj n)
    (h₁ : ∀ n (x : (B : SSet.{u}).obj n), ((ι₁ ≫ H).app n x).1 ∈ A.obj n) :
    HigherCat.IsWeakEquivalence (Subcomplex.homOfLE hAB) := by
  let g : (B : SSet.{u}) ⟶ A := Subcomplex.lift (ι₁ ≫ H ≫ B.ι) (by
    rintro n _ ⟨x, rfl⟩
    exact h₁ n x)
  let K : (A : SSet.{u}) ⊗ Δ[1] ⟶ A :=
    Subcomplex.lift (Subcomplex.homOfLE hAB ▷ Δ[1] ≫ H ≫ B.ι) (by
      rintro n _ ⟨⟨x, t⟩, rfl⟩
      exact hA n _ t x.2)
  refine HigherCat.isWeakEquivalence_of_homotopyInverse _ g ?_ ?_
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (HigherCat.homotopyOfEnds K (f := 𝟙 _) ?_ ?_)).symm
    · ext n x
      exact Subtype.ext (congrArg (fun φ : (B : SSet.{u}) ⟶ B => (φ.app n ⟨x.1, hAB n x.2⟩).1) h₀)
    · rfl
  · refine (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (HigherCat.homotopyOfEnds H (f := 𝟙 _) h₀ ?_)).symm
    rfl

section Module

variable {V W M : SSet.{u}} {q : W ⟶ NFin.{u}} {t : W ⟶ V} {b : M ⟶ NMarked.{u} Unit}
  {a : M ⟶ W}

/-- A trivial fibration has a section. -/
theorem exists_section_of_rlp (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t) :
    ∃ s : V ⟶ W, s ≫ t = 𝟙 V := by
  have := ht (⊥ : V.Subcomplex).ι (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to W) (⊥ : V.Subcomplex).ι t (𝟙 V) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- Let `t : W ⟶ V` be a trivial fibration with a section `s`.  Then a module over `W` is moved,
over `V`, to the objects on which `W` acts through the section, and those that are there stay over
their families of `W`. -/
theorem exists_homotopy_to_section [Quasicategory V] {qV : V ⟶ NFin.{u}} (hq : t ≫ qV = q)
    (hM : IsCommutativeModule q b a)
    (ht : (MorphismProperty.monomorphisms SSet.{u}).rlp t) {s : V ⟶ W} (hs : s ≫ t = 𝟙 V) :
    ∃ H : M ⊗ Δ[1] ⟶ M, ι₀ ≫ H = 𝟙 M ∧ ι₁ ≫ H ≫ a = a ≫ t ≫ s ∧
      H ≫ lift b (a ≫ t) = fst _ _ ≫ lift b (a ≫ t) ∧ IsInvertibleTransformation H ∧
      ∀ n (x : M.obj n) (i : (Δ[1] : SSet.{u}).obj n), a.app n x = s.app n (t.app n (a.app n x)) →
        a.app n (H.app n (x, i)) = a.app n x := by
  subst hq
  obtain ⟨h, ht', h₀, h₁, h₂⟩ := LeftStraighten.exists_contraction_of_section ht hs
  have := hM.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have := hM.isCoCartesianFibration.1
  obtain ⟨H, hb, ha, hH₀, hc⟩ := hM.exists_homotopy_lift (𝟙 M) (fst _ _ ≫ b) (a ▷ Δ[1] ≫ h)
    (by rw [Category.assoc, reassoc_of% ht', whiskerRight_fst_assoc, Category.assoc, hM.comp_eq])
    (by simp) (by rw [ι₀_comp_assoc, h₀, Category.comp_id, Category.id_comp]) fun k => by
      have hk : (a ▷ Δ[1] ≫ h) ≫ t = fst _ _ ≫ a ≫ t := by
        rw [Category.assoc, ht', whiskerRight_fst_assoc]
      exact isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _)
        (isInvertibleEdge_of_rlp ht (app_component_eq hk k))
  refine ⟨H, hH₀, by rw [ha, ι₁_comp_assoc, h₁], ?_, fun k => ?_, fun n x i hx => ?_⟩
  · rw [comp_lift, comp_lift, hb, reassoc_of% ha, ht', whiskerRight_fst_assoc]
  · obtain ⟨I⟩ := (hc k).invStruct_of_degenerate (app_component_eq (F := 𝟙 M) hb k)
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩
  · refine (congrArg (fun φ : M ⊗ Δ[1] ⟶ W => φ.app n (x, i)) ha).trans ?_
    refine (congrArg (fun w => h.app n (w, i)) hx).trans (Eq.trans ?_ hx.symm)
    exact congrArg (fun φ : V ⊗ Δ[1] ⟶ W => φ.app n (t.app n (a.app n x), i)) h₂

end Module

section Section

variable {k : Type u} [CommRing k] {C D : CocompleteDGCategory k} {W : SSet.{u + 1}}
  {q : W ⟶ NFin.{u + 1}} {t : W ⟶ (Vect k : SSet.{u + 1})}
  {s : (Vect k : SSet.{u + 1}) ⟶ W} {a : D.total ⟶ W}

/-- Let the complexes act on `D` through a trivial fibration `t` with a section `s`.  The linear
functors to `D` for which the objects that act are the values of the section are equivalent to all
linear functors. -/
theorem isWeakEquivalence_of_section (hq : t ≫ vectProj k = q)
    (ht : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp t) (hs : s ≫ t = 𝟙 _)
    (hM : IsCommutativeModule q D.toBase a) (ha : a ≫ t = D.toVect)
    {A : (sHom C.toOver D.toOver).Subcomplex} (hAB : A ≤ CocompleteDGCategory.mappingSpace C D)
    (hA : ∀ n σ, σ ∈ A.obj n ↔ σ ∈ (CocompleteDGCategory.mappingSpace C D).obj n ∧
      ∀ (m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (c : C.total.obj m),
        a.app m (σ.1.app m f c) = s.app m (C.toVect.app m c)) :
    HigherCat.IsWeakEquivalence (Subcomplex.homOfLE hAB) := by
  have := D.isCommutativeModule.isSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (Vect k : SSet.{u + 1}) := quasicategory_of_innerFibration (vectProj k)
  obtain ⟨H, h₀, h₁, hH, hi, hst⟩ := exists_homotopy_to_section hq hM ht hs
  rw [ha] at hH
  have hF : IsCocontinuousModuleFunctor.{u} D.toBase D.toVect D.toBase D.toVect (ι₀ ≫ H) := by
    rw [h₀]
    exact (CocompleteDGCategory.homEquiv'_mem_mappingSpace_iff _).1
      ((CocompleteDGCategory.subcategory k).id_mem D)
  have hG : IsCocontinuousModuleFunctor.{u} D.toBase D.toVect D.toBase D.toVect (ι₁ ≫ H) := by
    have hD := D.isCommutativeModule.isCoCartesianFibration
    have := hD.1
    have hb : H ≫ D.toBase = fst _ _ ≫ D.toBase := by simpa using congrArg (· ≫ fst _ _) hH
    have hv : H ≫ D.toVect = fst _ _ ≫ D.toVect := by simpa using congrArg (· ≫ snd _ _) hH
    have hR : (ι₁ ≫ H) ≫ D.toBase = D.toBase := by rw [Category.assoc, hb, ι₁_fst_assoc]
    have hN : AreNaturallyEquivalentOver D.toBase (𝟙 _) (ι₁ ≫ H) :=
      areNaturallyEquivalentOver_of_transformation H h₀ rfl (by rw [hb, Category.id_comp]) hi
    have hE : IsEquivalenceOver D.toBase D.toBase (ι₁ ≫ H) :=
      ⟨hR, 𝟙 _, Category.id_comp _, (Category.comp_id (ι₁ ≫ H)).symm ▸ hN,
        (Category.id_comp (ι₁ ≫ H)).symm ▸ CatTransfer.areNaturallyEquivalentOver_symm hD hN⟩
    exact ⟨by rw [Category.assoc, hv, ι₁_fst_assoc], hR,
      fun x hx => (CatTransfer.isCoCartesianEdge_app_iff hD hN x).1 hx,
      (hE.isEquivalence_fibreMap (NMarked.pt 0)).preservesSmallColimits⟩
  let e : (CocompleteDGCategory.mappingSpace D D : SSet.{u + 1}) _⦋1⦌ :=
    ⟨_, CocompleteDGCategory.overSHomOfMap_mem_mappingSpace H hH hF hG hi⟩
  let P : (CocompleteDGCategory.mappingSpace C D : SSet.{u + 1}) ⊗ Δ[1] ⟶
      CocompleteDGCategory.mappingSpace C D :=
    Subcomplex.lift (((CocompleteDGCategory.mappingSpace C D).ι ⊗ₘ
      (yonedaEquiv.symm e ≫ (CocompleteDGCategory.mappingSpace _ _).ι)) ≫
        sHomComp C.toOver D.toOver D.toOver) (by
      rintro n _ ⟨⟨σ, i⟩, rfl⟩
      exact CocompleteDGCategory.comp_mem_mappingSpace σ.2 ((yonedaEquiv.symm e).app n i).2)
  refine isWeakEquivalence_homOfLE _ P ?_ (fun n σ i hσ => ?_) (fun n σ => ?_)
  · ext n σ
    refine Subtype.ext (Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f => ?_)))
    ext c
    exact congrArg (fun φ : D.total ⟶ D.total => φ.app m (σ.1.1.app m f c)) h₀
  · refine (hA n _).2 ⟨(P.app n (σ, i)).2, fun m f c => ?_⟩
    have hc := ((hA n _).1 hσ).2 m f c
    exact (hst m _ _ (hc.trans (congrArg (s.app m) ((congrArg (t.app m) hc).trans
      (congrArg (fun φ => φ.app m (C.toVect.app m c)) hs)).symm))).trans hc
  · refine (hA n _).2 ⟨((ι₁ ≫ P).app n σ).2, fun m f c => ?_⟩
    exact (congrArg (fun φ : D.total ⟶ W => φ.app m (σ.1.1.app m f c)) h₁).trans
      (congrArg (s.app m) ((congrArg (fun φ => φ.app m (σ.1.1.app m f c)) ha).trans
        (congrArg Prod.snd (ConcreteCategory.congr_hom (σ.1.2 m f) c))))

end Section

variable {k : Type u} [CommRing k] [Algebra ℚ k]

attribute [local instance] quasicategory_dgAlgebra

variable (k) in
/-- Every complex is the value at the ground ring of a sheaf on the point, functorially. -/
theorem exists_section : ∃ s : (Vect k : SSet.{u + 1}) ⟶ (QCohTensor (point k) : SSet.{u + 1}),
    s ≫ evaluation (point k) (groundPoint k) = 𝟙 _ :=
  exists_section_of_rlp LinearSheaves.rlp_evaluation_point

/-- The simplices of linear functors that preserve small colimits, from a DG category `C` to the
sheaves on `Y`, for which the sheaves on the point that act are the values of `s`. -/
def strictMaps (s : (Vect k : SSet.{u + 1}) ⟶ (QCohTensor (point k) : SSet.{u + 1}))
    (C : CocompleteDGCategory k) (Y : Prestack k) :
    (sHom C.toOver (sheafCategory Y).toOver).Subcomplex where
  obj n := {σ | σ ∈ (CocompleteDGCategory.mappingSpace C (sheafCategory Y)).obj n ∧
    ∀ (m : SimplexCategoryᵒᵖ) (f : n ⟶ m) (c : C.total.obj m),
      (functorModule.toAlgebra (qcohProj Y) (pullback (toPoint Y))).app m (σ.1.app m f c) =
        s.app m (C.toVect.app m c)}
  map θ _ hσ := ⟨(CocompleteDGCategory.mappingSpace C (sheafCategory Y)).map θ hσ.1,
    fun m f c => hσ.2 m (θ ≫ f) c⟩

/-- These are simplices of the space of maps of DG categories. -/
theorem strictMaps_le (s : (Vect k : SSet.{u + 1}) ⟶ (QCohTensor (point k) : SSet.{u + 1}))
    (C : CocompleteDGCategory k) (Y : Prestack k) :
    strictMaps s C Y ≤ CocompleteDGCategory.mappingSpace C (sheafCategory Y) :=
  fun _ _ h => h.1

/-- **It is no restriction to prescribe the sheaves on the point that act.** -/
theorem isWeakEquivalence_strictMaps
    {s : (Vect k : SSet.{u + 1}) ⟶ (QCohTensor (point k) : SSet.{u + 1})}
    (hs : s ≫ evaluation (point k) (groundPoint k) = 𝟙 _) (C : CocompleteDGCategory k)
    (Y : Prestack k) : HigherCat.IsWeakEquivalence (Subcomplex.homOfLE (strictMaps_le s C Y)) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  exact isWeakEquivalence_of_section (D := sheafCategory Y)
    (evaluation_proj (point k) (groundPoint k)) LinearSheaves.rlp_evaluation_point hs
    (isCommutativeModule_functorModule (isSymmetricMonoidal_qcohProj hq _)
      (isSymmetricMonoidal_qcohProj hq Y) (isSymMonFunctor_pullback hq (toPoint Y))) rfl
    (strictMaps_le s C Y) fun _ _ => Iff.rfl

end FurtherNotions.SheafLimits

end
