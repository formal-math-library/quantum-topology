/-
The skein lasagna module is the direct sum of its parts of given class and bidegree.
-/
import Canon.Lasagna.HomologyClass
import Canon.Lemmas.Lasagna.Decomposition.Homogeneous
import Mathlib.Order.SupIndep

/-!
# Splitting by homology class and bidegree

The skein lasagna module is the direct sum of its parts of given bidegree.  With empty boundary
link it is also the direct sum of its parts of given class, and so of the meets of the two.

## Main results

* `iSupIndep.prod_inf`: the meets of two independent families are independent.
* `Lasagna.SkeinModule.isInternal_gradedPiece`: the module is bigraded.
* `Lasagna.SkeinModule.iSupIndep_classPiece`: the parts of given class are independent.
* `Lasagna.SkeinModule.iSupIndep_classPiece_inf_gradedPiece`,
  `Lasagna.SkeinModule.iSup_classPiece_inf_gradedPiece`.
-/

open scoped Manifold ContDiff
open AlgebraicTopology

noncomputable section

/-- In a modular lattice, the meets of the members of two independent families are independent. -/
theorem iSupIndep.prod_inf {L α β : Type*} [CompleteLattice L] [IsModularLattice L] {C : α → L}
    {G : β → L} (hC : iSupIndep C) (hG : iSupIndep G) :
    iSupIndep fun x : α × β => C x.1 ⊓ G x.2 := by
  rintro ⟨a, b⟩
  have hle : (⨆ (x : α × β) (_ : x ≠ (a, b)), C x.1 ⊓ G x.2) ≤
      (C a ⊓ ⨆ (q : β) (_ : q ≠ b), G q) ⊔ ⨆ (p : α) (_ : p ≠ a), C p := by
    refine iSup₂_le fun x hx => ?_
    by_cases h : x.1 = a
    · refine le_sup_of_le_left (inf_le_inf (h ▸ le_rfl) (le_iSup₂_of_le x.2 ?_ le_rfl))
      exact fun h' => hx (Prod.ext h h')
    · exact le_sup_of_le_right (inf_le_left.trans (le_iSup₂_of_le x.1 h le_rfl))
  refine Disjoint.mono_right hle ?_
  have h : C a ⊓ ((C a ⊓ ⨆ (q : β) (_ : q ≠ b), G q) ⊔ ⨆ (p : α) (_ : p ≠ a), C p) =
      C a ⊓ ⨆ (q : β) (_ : q ≠ b), G q := by
    rw [inf_comm, sup_inf_assoc_of_le _ inf_le_left, inf_comm _ (C a), (hC a).eq_bot, sup_bot_eq]
  rw [disjoint_iff, show (fun x : α × β => C x.1 ⊓ G x.2) (a, b) = G b ⊓ C a from inf_comm _ _,
    inf_assoc, h, inf_left_comm, (hG b).eq_bot, inf_bot_eq]

namespace Lasagna.SkeinModule

universe w v

variable {R : Type w} [CommRing R] {N : ℕ} {A : Theory.{v} R N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W]
  [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}
  {bd : OrientedFramedLink I W}

/-- The classes of the fillings span the module. -/
theorem span_range_mk : Submodule.span R (Set.range (mk (A := A) (o := o) (bd := bd))) = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add f g hf hg => rw [map_add]; exact add_mem (hf trivial) (hg trivial)
  | single F r =>
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨F, rfl⟩)

/-- The parts of given bidegree are independent. -/
theorem iSupIndep_gradedPiece : iSupIndep (gradedPiece A o bd) := by
  classical
  exact Finsupp.iSupIndep_span_mkQ_fiber (skeinRelations A o bd) LabelledFilling.degree
    filter_mem_relators_of_degree

/-- **The skein lasagna module is bigraded**: it is the direct sum of its parts of given
bidegree. -/
theorem isInternal_gradedPiece : DirectSum.IsInternal (gradedPiece A o bd) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top iSupIndep_gradedPiece ?_
  rw [eq_top_iff, ← span_range_mk, Submodule.span_le]
  rintro _ ⟨F, rfl⟩
  exact Submodule.mem_iSup_of_mem F.degree (Submodule.subset_span ⟨F, rfl, rfl⟩)

/-- The parts of given class are independent. -/
theorem iSupIndep_classPiece [FiniteDimensional ℝ E] :
    iSupIndep (classPiece o A) := by
  classical
  choose cls hcls using fun F : LabelledFilling A o (OrientedFramedLink.empty I W) =>
    F.filling.exists_hasClass
  have h : classPiece o A = fun α => Submodule.span R ((fun F => mk F) '' {F | cls F = α}) :=
    funext fun α => by
      refine congrArg (fun S => Submodule.span R (mk '' S)) (Set.ext fun F => ?_)
      exact ⟨fun hF => (hcls F).unique hF, fun hF => hF ▸ hcls F⟩
  rw [h]
  exact Finsupp.iSupIndep_span_mkQ_fiber (relatorSpan A o) cls
    (filter_mem_relators_of_class cls hcls)

/-- The parts of given class and bidegree are independent. -/
theorem iSupIndep_classPiece_inf_gradedPiece [FiniteDimensional ℝ E] :
    iSupIndep fun x : (singularHomologyB ℤ 2).obj (TopCat.of W) × (ℤ × ℤ) =>
      classPiece o A x.1 ⊓ gradedPiece A o (OrientedFramedLink.empty I W) x.2 :=
  iSupIndep_classPiece.prod_inf iSupIndep_gradedPiece

/-- The parts of given class and bidegree span the module. -/
theorem iSup_classPiece_inf_gradedPiece [FiniteDimensional ℝ E] :
    ⨆ x : (singularHomologyB ℤ 2).obj (TopCat.of W) × (ℤ × ℤ),
      classPiece o A x.1 ⊓ gradedPiece A o (OrientedFramedLink.empty I W) x.2 = ⊤ := by
  rw [eq_top_iff, ← span_range_mk, Submodule.span_le]
  rintro _ ⟨F, rfl⟩
  obtain ⟨α, hα⟩ := F.filling.exists_hasClass
  exact Submodule.mem_iSup_of_mem (α, F.degree)
    ⟨Submodule.subset_span ⟨F, hα, rfl⟩, Submodule.subset_span ⟨F, rfl, rfl⟩⟩

end Lasagna.SkeinModule

end
