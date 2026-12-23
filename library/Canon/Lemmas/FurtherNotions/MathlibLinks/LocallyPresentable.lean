import Canon.InfinityCat.PresentableCategory
import Canon.Lemmas.SSet.HomSpaceNerveCatSmall
import Canon.Lemmas.SatakeTheory.IndCompletion.CardinalGeneration
import Canon.Lemmas.SatakeTheory.IndCompletion.CompactNerve
import Mathlib.CategoryTheory.Presentable.LocallyPresentable

/-!
# Presentable nerves and locally presentable categories

The nerve of a category is a presentable infinity-category exactly when the category is locally
presentable in the sense of Mathlib.

## Main results

* `FurtherNotions.hasColimitsOfSize_iff_nerve`: the nerve has the colimits of all small diagrams exactly
  when the category has them.
* `FurtherNotions.isPresentable_nerve_iff`: the comparison of the two notions.
-/

universe v u

open CategoryTheory SSet Simplicial Opposite Limits SatakeTheory.IndCompletion

namespace FurtherNotions

variable {D : Type (max u v)} [Category.{v} D]

/-- In a cocomplete category a small family of objects and arrows has a universal cocone. -/
theorem exists_universal_legs [HasColimitsOfSize.{v, v} D] {K : SSet.{max u v}}
    (hK : ∀ n, Small.{v} (K.obj n)) (p : K ⟶ nerve D) :
    ∃ (a : D) (α : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ a),
      (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ α k' = α k) ∧
        ∀ (b : D) (β : ∀ k : K _⦋0⦌, nerveEquiv (p.app _ k) ⟶ b),
          (∀ {k k' : K _⦋0⦌} (e : Edge k k'), nerve.homEquiv (e.map p) ≫ β k' = β k) →
            ∃! f : a ⟶ b, ∀ k, α k ≫ f = β k := by
  have h (n) : HasColimitsOfShape (Discrete (K.obj n)) D :=
    hasColimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{v} (K.obj n))).symm
  have := h (op ⦋0⦌)
  have := h (op ⦋1⦌)
  let X (k : K _⦋0⦌) : D := nerveEquiv (p.app _ k)
  let f : (∐ fun e : K _⦋1⦌ => X (K.δ 1 e)) ⟶ ∐ X :=
    Sigma.desc fun e => nerve.homEquiv ((Edge.mk' e).map p) ≫ Sigma.ι X (K.δ 0 e)
  let g : (∐ fun e : K _⦋1⦌ => X (K.δ 1 e)) ⟶ ∐ X := Sigma.desc fun e => Sigma.ι X (K.δ 1 e)
  have : HasColimitsOfShape WalkingParallelPair D := hasColimitsOfShape_of_essentiallySmall.{v} _ D
  refine ⟨coequalizer f g, fun k => Sigma.ι X k ≫ coequalizer.π f g, ?_, fun b β hβ => ?_⟩
  · rintro _ _ ⟨e, rfl, rfl⟩
    have h : nerve.homEquiv ((Edge.mk' e).map p) ≫ Sigma.ι X (K.δ 0 e) ≫ coequalizer.π f g =
        Sigma.ι X (K.δ 1 e) ≫ coequalizer.π f g := by
      simpa [f, g] using
        Sigma.ι (fun e : K _⦋1⦌ => X (K.δ 1 e)) e ≫= coequalizer.condition f g
    exact h
  · refine ⟨coequalizer.desc (Sigma.desc β) ?_, fun k => ?_, fun φ hφ => ?_⟩
    · refine Sigma.hom_ext _ _ fun e => ?_
      simpa [f, g] using hβ (Edge.mk' e)
    · simp
    · refine coequalizer.hom_ext (Sigma.hom_ext _ _ fun k => ?_)
      simpa using hφ k

attribute [local instance] uliftCategory in
/-- The nerve of a category has the colimits of all small diagrams exactly when the category has
them. -/
theorem hasColimitsOfSize_iff_nerve :
    (∀ (K : SSet.{max u v}) (_ : ∀ n, Small.{v} (K.obj n)) (p : K ⟶ nerve D),
      ∃ c : (coconeSpace p) _⦋0⦌, SSet.IsColimitCocone c) ↔ HasColimitsOfSize.{v, v} D := by
  refine ⟨fun h => ⟨fun J _ => ?_⟩, fun _ K hK p => ?_⟩
  · have : Limits.HasColimitsOfShape (ULift.{u} J) D := by
      rw [← InfinityCat.hasColimitsOfShape_nerve_nerve_iff]
      intro p
      exact (exists_isColimitCocone_nerve_iff_exists_infinityCat p).1
        (h _ (fun n => small_nerve_obj_of_locallySmall _ n) p)
    exact hasColimitsOfShape_of_equivalence ULift.equivalence.symm
  · rw [exists_isColimitCocone_nerve_iff_exists_infinityCat]
    exact InfinityCat.hasColimitsOfShape_nerve_of_exists_legs (exists_universal_legs hK) p

/-- **Presentable nerves.** The nerve of a category is a presentable infinity-category exactly when
the category is locally presentable. -/
theorem isPresentable_nerve_iff :
    InfinityCat.IsPresentable.{v} (nerve D) ↔ IsLocallyPresentable.{v} D := by
  constructor
  · rintro ⟨hcol, -, κ, S, hκ, hS, hcpt, hgen⟩
    have hκ : Fact κ.IsRegular := ⟨hκ⟩
    let P : ObjectProperty D := fun X => nerveEquiv.symm X ∈ S
    have : ObjectProperty.Small.{v} P :=
      small_of_injective (f := fun X : Subtype P => (⟨nerveEquiv.symm X.1, X.2⟩ : S)) fun X Y h =>
        Subtype.ext (nerveEquiv.symm.injective (congrArg Subtype.val h))
    have := hasColimitsOfSize_iff_nerve.1 hcol
    suffices h : P.IsCardinalFilteredGenerator κ by
      have := h.hasCardinalFilteredGenerator
      exact ⟨κ, hκ, {}⟩
    refine ⟨fun X hX => ?_, fun X => ?_⟩
    · rw [isCardinalPresentable_iff]
      exact (isCardinalCompact_nerve_iff_isCardinalPresentable X).1 (hcpt _ hX)
    · obtain ⟨K, hK, p, c, hf, hp, hc, hx⟩ := hgen (nerveEquiv.symm X)
      have := hf.1
      have : EssentiallySmall.{v} ((truncation 2).obj K).HomotopyCategory :=
        essentiallySmall_homotopyCategory
      have := isCardinalFiltered_homotopyCategory hf
      let e := equivSmallModel.{v} ((truncation 2).obj K).HomotopyCategory
      have := CategoryTheory.IsCardinalFiltered.of_equivalence κ e
      obtain ⟨a, α, ha, hl, hα⟩ := InfinityCat.exists_legs_of_cocone (coconeCylinder c)
        (ι₀_coconeCylinder c) (coconeApex c) (ι₁_coconeCylinder c)
      have hu := (InfinityCat.isColimitCocone_nerve_iff_of_legs (coconeCylinder c)
        (ι₀_coconeCylinder c) (by rw [← ha]; exact ι₁_coconeCylinder c) hl).1
          (by rw [← ha]; exact (isColimitCocone_nerve_iff_infinityCat c).1 hc)
      obtain ⟨hcol⟩ := (nonempty_isColimit_familyCocone_iff p α hα).2 hu
      obtain rfl : a = X := nerveEquiv.symm.injective (ha.symm.trans hx)
      let π : P.ColimitOfShape ((truncation 2).obj K).HomotopyCategory a :=
        { diag := homotopyFunctor p
          ι := (familyCocone p α hα).ι
          isColimit := hcol
          prop_diag_obj := fun Y => by
            obtain ⟨k, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
            exact (congrArg (· ∈ S) (nerveEquiv.symm_apply_apply (p.app (op ⦋0⦌) k))).mpr (hp k) }
      exact ⟨_, inferInstance, inferInstance, ⟨π.reindex e.inverse⟩⟩
  · intro h
    obtain ⟨κ, _, hD⟩ := IsLocallyPresentable.exists_cardinal.{v} D
    obtain ⟨P, hP, hgen⟩ := HasCardinalFilteredGenerator.exists_small_generator D κ
    refine ⟨hasColimitsOfSize_iff_nerve.2 inferInstance, fun a b => ?_, κ,
      {x | P (nerveEquiv x)}, Fact.out, ?_, fun s hs => ?_, fun x => ?_⟩
    · obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective a
      obtain ⟨b, rfl⟩ := nerveEquiv.symm.surjective b
      exact ⟨_, fun n => small_homSpace_nerve_obj a b n, 𝟙 _, isWeakEquivalence_of_isIso _⟩
    · exact small_of_injective (β := Subtype P) (f := fun x => ⟨nerveEquiv x.1, x.2⟩) fun x y h =>
        Subtype.ext (nerveEquiv.injective (congrArg Subtype.val h))
    · have := hgen.le_isCardinalPresentable _ hs
      rw [isCardinalPresentable_iff] at this
      exact (nerveEquiv.symm_apply_apply s) ▸ isCardinalCompact_nerve (nerveEquiv s)
    · obtain ⟨J, _, _, ⟨π⟩⟩ := hgen.exists_colimitsOfShape (nerveEquiv x)
      obtain ⟨K, p, c, hK, hf, hc, hx, hp⟩ :=
        exists_isColimitCocone (κ := κ) π.toColimitPresentation
      refine ⟨K, hK, p, c, hf, fun k => ?_, hc, hx.trans (nerveEquiv.symm_apply_apply x)⟩
      obtain ⟨j, hj⟩ := hp k
      rw [hj]
      exact π.prop_diag_obj j

end FurtherNotions
