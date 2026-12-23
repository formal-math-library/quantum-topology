import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.RightComplete.ReindexTowers

/-!
# The functor to the right completion

The functor that sends each object of a stable infinity-category with a t-structure to the tower of
its covers is a section of the last term, followed by forgetting the last term.

See more: Lurie, *Higher algebra*, Section 1.2.1.

## Main results

* `InfinityCat.isCoverFunctor_iff`: the functor in terms of transformations of towers.
* `InfinityCat.isCoverFunctor_of_section`, `InfinityCat.exists_isCoverFunctor`: existence.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- Reindexing a diagram along a constant map gives the constant diagram on its value. -/
theorem pre_nerveMap_const {I J : Type u} [Preorder I] [Preorder J] (j : J) :
    (MonoidalClosed.pre (nerveMap ((Functor.const I).obj j))).app C =
      SSet.evalAt C (nerveEquiv.symm j) ≫ constFunctor _ _ := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd]
  have e : nerveMap ((Functor.const I).obj j) ▷ (ihom (nerve J)).obj C =
      snd _ _ ≫ lift (SSet.const (nerveEquiv.symm j)) (𝟙 _) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (NatTrans.ext (funext fun d =>
      ConcreteCategory.hom_ext _ _ fun x => ?_)) (by simp)
    exact CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _
  exact (congrArg (· ≫ (ihom.ev _).app C) e).trans (Category.assoc _ _ _)

/-- The values of constant diagrams. -/
theorem constFunctor_comp_evalAt {K : SSet.{u}} (k : K _⦋0⦌) :
    constFunctor K C ≫ SSet.evalAt C k = 𝟙 C := by
  rw [constFunctor, SSet.curry_comp_evalAt, lift_snd]

variable {P Q : Set (C _⦋0⦌)}

/-- A functor sends each object to the tower of its covers when a transformation from it to the
constant towers has truncation edges as its values. -/
theorem isCoverFunctor_iff {F : C ⟶ (rightCompletion C P Q : SSet.{u})} : IsCoverFunctor P Q F ↔
    ∃ θ : C ⊗ Δ[1] ⟶ (ihom (nerve (ULift.{u} ℤ))).obj C,
      ι₀ ≫ θ = F ≫ (rightCompletion C P Q).ι ∧ ι₁ ≫ θ = constFunctor _ _ ∧
        ∀ x k, IsTruncationEdge C P Q (nerveEquiv k).down
          ((lift (SSet.const x) (𝟙 Δ[1]) ≫ θ) ≫ SSet.evalAt C k) := by
  let K := nerve (ULift.{u} ℤ)
  let e : ((K ⊗ C) ⊗ Δ[1] ⟶ C) ≃ (C ⊗ Δ[1] ⟶ (ihom K).obj C) :=
    ((α_ K C Δ[1]).homFromEquiv (Z := C)).trans ((ihom.adjunction K).homEquiv _ _)
  have he (v : C ⟶ C ⊗ Δ[1]) (w : K ⊗ C ⟶ (K ⊗ C) ⊗ Δ[1]) (hv : K ◁ v ≫ (α_ K C Δ[1]).inv = w)
      (θ : (K ⊗ C) ⊗ Δ[1] ⟶ C) : v ≫ e θ = MonoidalClosed.curry (w ≫ θ) := by
    rw [← hv, Category.assoc]
    exact (MonoidalClosed.curry_natural_left _ _).symm
  have hk (x : C _⦋0⦌) (k : K _⦋0⦌) (θ : (K ⊗ C) ⊗ Δ[1] ⟶ C) :
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ e θ) ≫ SSet.evalAt C k =
        lift (SSet.const (Y := K ⊗ C) (k, x)) (𝟙 _) ≫ θ := by
    refine (congrArg (· ≫ SSet.evalAt C k) (MonoidalClosed.curry_natural_left _ _).symm).trans
      ((SSet.curry_comp_evalAt _ _).trans ?_)
    rw [lift_whiskerLeft_assoc, Category.id_comp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ θ) (lift_lift_associator_inv _ _ _))
  refine e.exists_congr fun θ => ?_
  rw [he ι₀ ι₀ (by ext <;> simp [ι₀]), he ι₁ ι₁ (by ext <;> simp [ι₁]), MonoidalClosed.curry_eq_iff,
    MonoidalClosed.curry_injective.eq_iff]
  refine and_congr_right' (and_congr_right' (forall_comm.trans (forall_congr' fun x =>
    ⟨fun H k => ?_, fun H k => (congrArg (IsTruncationEdge C P Q k) (hk x _ θ)).mp (H _)⟩)))
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
  exact (congrArg (IsTruncationEdge C P Q k.down) (hk x _ θ)).mpr (H k.down)

/-- A section of the last term, followed by forgetting the last term, sends each object to the tower
of its covers. -/
theorem isCoverFunctor_of_section {s : C ⟶ (coverTowers C P Q : SSet.{u})}
    (hs : s ≫ (coverTowers C P Q).ι ≫
      SSet.evalAt C (nerveEquiv.symm (ULift.up (⊤ : WithTop ℤ))) = 𝟙 C) :
    IsCoverFunctor P Q (s ≫ forgetLastTerm C P Q) := by
  let f : ULift.{u} ℤ ⥤ ULift.{u} (WithTop ℤ) :=
    (show Monotone fun k : ULift.{u} ℤ => ULift.up.{u} (k.down : WithTop ℤ) from
      fun _ _ h => ULift.up_le.2 (WithTop.coe_le_coe.2 h)).functor
  let α : f ⟶ (Functor.const _).obj (ULift.up ⊤) :=
    { app k := homOfLE (show ULift.up.{u} (k.down : WithTop ℤ) ≤ ULift.up ⊤ from le_top) }
  refine isCoverFunctor_iff.2 ⟨(s ≫ (coverTowers C P Q).ι) ▷ Δ[1] ≫ reindexTransformation C α,
    ?_, ?_, fun x k => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_reindexTransformation, Category.assoc, Category.assoc,
      forgetLastTerm_comp_ι]
    rfl
  · rw [ι₁_comp_assoc, ι₁_reindexTransformation, pre_nerveMap_const]
    exact (congrArg (· ≫ constFunctor _ _) hs).trans (Category.id_comp _)
  · obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
    rw [lift_whiskerRight_assoc, const_comp, reindexTransformation_component]
    exact ((vertex_mem_fullSubcomplex_iff _).1 (s.app _ x).2).2 k.down

/-- **The functor to the right completion exists** for every t-structure. -/
theorem exists_isCoverFunctor (h : IsTStructure C P Q) :
    ∃ F : C ⟶ (rightCompletion C P Q : SSet.{u}), IsCoverFunctor P Q F :=
  let ⟨_, _, hs⟩ := exists_section_lastTerm h
  ⟨_, isCoverFunctor_of_section hs⟩

/-- The terms of the tower of an object are its covers. -/
theorem IsCoverFunctor.exists_edge {F : C ⟶ (rightCompletion C P Q : SSet.{u})}
    (hF : IsCoverFunctor P Q F) (x : C _⦋0⦌) (k : (nerve (ULift.{u} ℤ)) _⦋0⦌) :
    ∃ e : Edge ((SSet.evalAt C k).app _ (F.app _ x).1) x,
      IsTruncationEdge C P Q (nerveEquiv k).down (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨θ, hθ₀, hθ₁, hθ⟩ := isCoverFunctor_iff.1 hF
  refine ⟨((MapEdge.component θ hθ₀ hθ₁ x).map (SSet.evalAt C k)).ofEq rfl
    (congrArg (fun φ : C ⟶ C => φ.app (op ⦋0⦌) x) (constFunctor_comp_evalAt k)), ?_⟩
  exact (congrArg (IsTruncationEdge C P Q _) (SSet.yonedaEquiv.injective
    ((Equiv.apply_symm_apply _ _).trans (SSet.yonedaEquiv_comp
      (lift (SSet.const x) (𝟙 Δ[1]) ≫ θ) (SSet.evalAt C k)).symm))).mpr (hθ x k)

end InfinityCat
