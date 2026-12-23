import Canon.Lemmas.InfinityCat.FullyFaithfulOntoFull
import Canon.Lemmas.InfinityCat.LocalizationRestriction
import Canon.Lemmas.InfinityCat.UnitalLifts.AlgebrasWithUnit
import Canon.Lemmas.InfinityCat.UnitalLifts.Modules

/-!
# Modules over an algebra with an idempotent unit

Let `P` have unital lifts and let `η` be an operation without inputs between objects of `P` that
is coCartesian relative to `P`.  For an algebra `A` with unit equivalent to `η`, forgetting the
action is fully faithful and, when modules over `A` have underlying objects in `P`, its essential
image is the set of objects of the underlying infinity-category that lie in `P` (Lurie, *Higher
algebra*, Proposition 4.8.2.10).

## Main results

* `InfinityCat.HasUnitalLifts.exists_section_of_vertexIso`: such an algebra factors through `P`
  with coCartesian unit.
* `InfinityCat.HasUnitalLifts.isFullyFaithful_moduleForget`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open MonoidalClosed (curry uncurry)

namespace InfinityCat

namespace HasUnitalLifts

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}} {P : Set (C _⦋0⦌)} [Quasicategory C]
  (h : HasUnitalLifts q P) (η : (nullaryOperations q : SSet.{u}) _⦋0⦌)
  (ηP : (fullSubcomplex C P : SSet.{u}) _⦋1⦌)
  (hηP : η.1 = homVertexEquiv (Δ[1] : SSet.{u}) C (SSet.yonedaEquiv.symm ηP.1))
  (hη : IsCoCartesianEdge (restrictTo q P) ηP)
  (A : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌)
  (hA : SSet.VertexIso _ η ((algebraUnit q).app (op ⦋0⦌) A))

include h hηP hη hA in
/-- An algebra with unit equivalent to `η` factors through the objects in `P` and has a unit
coCartesian relative to `P`. -/
theorem exists_section_of_vertexIso [Quasicategory (nullaryOperations q : SSet.{u})] :
    ∃ F : NFin.{u} ⟶ (fullSubcomplex C P : SSet.{u}),
      F ≫ (fullSubcomplex C P).ι = algebraSection q A ∧
        IsCoCartesianEdge (restrictTo q P) (F.app _ (NFin.fold.{u} 0).edge) := by
  obtain ⟨m⟩ := hA
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq m.hom
  have hinv : IsInvertibleEdge ε := by
    have : (nullaryOperations q : SSet.{u}).IsInvertibleEdge ε.edge := by
      rw [isInvertibleEdge_iff_isIso_homMk, hε]
      exact ⟨m.inv, m.hom_inv_id, m.inv_hom_id⟩
    exact (isInvertibleEdge_iff_edge ε).2 this
  let g : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
    SSet.yonedaEquiv.symm ε.edge.1
  let H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := uncurry g
  have hg₀ : g.app _ (stdSimplex.obj₀Equiv.symm 0) = η.1 :=
    (yonedaEquiv_symm_app_zero ε.edge.1).trans (congrArg Subtype.val ε.src_eq)
  have hg₁ : g.app _ (stdSimplex.obj₀Equiv.symm 1) = ((algebraUnit q).app (op ⦋0⦌) A).1 :=
    (yonedaEquiv_symm_app_one ε.edge.1).trans (congrArg Subtype.val ε.tgt_eq)
  have h₀ : ι₀ ≫ H = SSet.yonedaEquiv.symm ηP.1 := by
    refine Eq.trans ?_ ((homVertexEquiv (Δ[1] : SSet.{u}) C).symm_apply_eq.2 hηP)
    rw [← hg₀, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    rfl
  have h₁ : ι₁ ≫ H = unitArrow ≫ algebraSection q A := by
    refine Eq.trans (b := (homVertexEquiv (Δ[1] : SSet.{u}) C).symm
      ((algebraUnit q).app (op ⦋0⦌) A).1) ?_ ?_
    · rw [← hg₁, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
      rfl
    · refine (homVertexEquiv (Δ[1] : SSet.{u}) C).symm_apply_eq.2 ?_
      rw [← pre_app_vertex, algebraSection, Equiv.apply_symm_apply]
      rfl
  have hHinv : ∀ x : (Δ[1] : SSet.{u}) _⦋0⦌, C.IsInvertibleEdge (SSet.yonedaEquiv
      (CartesianMonoidalCategory.lift (SSet.const x) (𝟙 Δ[1]) ≫ H)) := fun x => by
    rw [← curry_comp_evalAt, MonoidalClosed.curry_uncurry, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    exact (isInvertibleEdge_iff_edge _).1 (hinv.map ((nullaryOperations q).ι ≫ evalAt C x))
  obtain ⟨hval, hfold⟩ := h.values_of_unit_equiv ηP hη _ (isOperadMap_algebraSection q A) H h₀ h₁
    hHinv
  exact ⟨Subcomplex.lift (algebraSection q A) (range_le_fullSubcomplex _ hval),
    Subcomplex.lift_ι _ _, hfold _⟩

include h hηP hη hA in
/-- Forgetting the action is fully faithful. -/
theorem isFullyFaithful_moduleForget [Quasicategory (nullaryOperations q : SSet.{u})]
    [Quasicategory (underlying q : SSet.{u})]
    (hmem : ∀ M, ((moduleForget q A).app (op ⦋0⦌) M).1 ∈ P) :
    IsFullyFaithful (moduleForget q A) ∧
      ∀ x, x ∈ (essentialImage (moduleForget q A)).obj (op ⦋0⦌) ↔ x.1 ∈ P := by
  obtain ⟨F, hFA, hunit⟩ := h.exists_section_of_vertexIso η ηP hηP hη A hA
  let Q : Set ((underlying q : SSet.{u}) _⦋0⦌) := {x | x.1 ∈ P}
  let g : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) ⟶
      (fullSubcomplex _ Q : SSet.{u}) :=
    Subcomplex.lift (moduleForget q A) (range_le_fullSubcomplex _ hmem)
  have hlift : ∀ {K L : SSet.{u}} (i : K ⟶ L) [Mono i], HasLiftingProperty i g := by
    intro K L i _
    refine ⟨fun {a b} sq => ?_⟩
    obtain ⟨l, hl, hl'⟩ := h.exists_lift_moduleForget A F hFA hunit i a
      (b ≫ (fullSubcomplex _ Q).ι)
      (fun v => (vertex_mem_fullSubcomplex_iff _).1 (b.app _ v).2)
      (by rw [← Category.assoc, ← sq.w, Category.assoc, Subcomplex.lift_ι])
    exact ⟨⟨⟨l, hl, (cancel_mono (fullSubcomplex _ Q).ι).1
      (by rw [Category.assoc, Subcomplex.lift_ι, hl'])⟩⟩⟩
  refine ⟨isFullyFaithful_of_lifting g (Subcomplex.lift_ι _ _) hlift, fun x =>
    mem_essentialImage_iff_of_lifting g (Subcomplex.lift_ι _ _) hlift (fun {a b} e he ha => ?_) x⟩
  change b.1 ∈ P
  have := h.mem_of_isInvertibleEdge e.edge.1
    ((isInvertibleEdge_iff_edge _).1 (he.map (underlying q).ι))
  rw [show C.δ 1 e.edge.1 = a.1 from congrArg Subtype.val e.src_eq,
    show C.δ 0 e.edge.1 = b.1 from congrArg Subtype.val e.tgt_eq] at this
  exact this ha

end HasUnitalLifts

end InfinityCat
