import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.ConeExtension
import Canon.Lemmas.InfinityCat.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial

/-!
# An equivalence as a span of trivial fibrations

Over the point every inner fibration is a coCartesian fibration and the fibre is the whole
quasicategory, so an equivalence of quasicategories is a section of a trivial fibration followed
by a trivial fibration.

## Main results

* `InfinityCat.IsEquivalence.exists_trivialFibrations`: the span.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

variable {M N : SSet.{u}}

/-- The simplices of a point in each dimension are equal. -/
lemma point_obj_eq {d : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u}).obj d) : a = b :=
  (SSet.yonedaEquiv (n := d.unop)).symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A quasicategory is coCartesian fibred over the point. -/
theorem isCoCartesianFibration_point [Quasicategory M] (p : M ⟶ Δ[0]) :
    IsCoCartesianFibration p := by
  have : InnerFibration p :=
    (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  have := HomInitial.quasicategory_point.{u}
  exact ⟨inferInstance, fun x f _ ↦ ⟨(Edge.id x).edge, (Edge.id x).src_eq,
    point_obj_eq _ _,
    isCoCartesianEdge_of_invStruct p
      (isInvertibleEdge_of_edge_eq (f := Edge.id x) (f' := Edge.mk' (Edge.id x).edge) rfl
        (isInvertibleEdge_id x)).nonempty_invStruct⟩⟩

/-- The inclusion of the fibre over the point is an isomorphism. -/
theorem isIso_fibre_ι_point (p : M ⟶ Δ[0]) (s : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsIso (fibre p s).ι := by
  have h : fibre p s = ⊤ := top_le_iff.1 fun d x _ ↦
    (Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨SimplexCategory.const d.unop ⦋0⦌ 0, point_obj_eq _ _⟩
  rw [h]
  infer_instance

/-- An equivalence of quasicategories factors as a section of a trivial fibration followed by a
trivial fibration. -/
theorem IsEquivalence.exists_trivialFibrations {F : M ⟶ N} (h : IsEquivalence F) :
    ∃ (Z : SSet.{u}) (a : Z ⟶ M) (b : Z ⟶ N) (i : M ⟶ Z),
      trivialFibrations a ∧ trivialFibrations b ∧ i ≫ a = 𝟙 M ∧ i ≫ b = F := by
  obtain ⟨hM, hN, -⟩ := id h
  have := HomInitial.quasicategory_point.{u}
  let q : N ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from N
  have := (isCoCartesianFibration_point (F ≫ q)).1
  have := (isCoCartesianFibration_point q).1
  have hF : ∀ e, IsCoCartesianEdge (F ≫ q) e → IsCoCartesianEdge q (F.app _ e) := fun e he ↦ by
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_of_degenerate (s := stdSimplex.obj₀Equiv.symm 0)
      he (point_obj_eq _ _)
    exact isCoCartesianEdge_of_invStruct q ⟨(I.map F).ofEq rfl⟩
  have hfib : ∀ s, IsEquivalence (fibreMap F (rfl : F ≫ q = F ≫ q) s) := fun s ↦ by
    have := isIso_fibre_ι_point (F ≫ q) s
    have := isIso_fibre_ι_point q s
    have hq : IsEquivalence (fibre q s).ι := isEquivalence_of_isIso _
    have hp : IsEquivalence (fibre (F ≫ q) s).ι := isEquivalence_of_isIso _
    refine IsEquivalence.of_comp_right hq ?_
    rw [fibreMap, Subcomplex.lift_ι]
    exact hp.comp h
  obtain ⟨Z, a, b, i, ha, hb, -, hia, hib⟩ :=
    exists_trivialFibrations_of_fibrewise_equivalence (F := F) (isCoCartesianFibration_point q)
      (isCoCartesianFibration_point (F ≫ q)) hF hfib
  exact ⟨Z, a, b, i, ha, hb, hia, hib⟩

end InfinityCat
