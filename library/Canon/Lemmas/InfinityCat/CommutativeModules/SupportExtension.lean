import Canon.Lemmas.InfinityCat.CommutativeModules.SegalDetection
import Canon.Lemmas.InfinityCat.CommutativeModules.SupportCone
import Canon.Lemmas.InfinityCat.KanExtension.OutsideExtension

/-!
# Families of modules from their values on sparse semi-inert maps

Values on the sparse semi-inert maps out of `{*, 1, …, n}` that are coCartesian on inert arrows
extend to an inert-preserving family: at the other maps by the limit cones over the points of the
target, and coCartesian edges are detected on these points (compare Lurie, *Higher algebra*,
proof of Proposition 3.3.3.18).

## Main results

* `InfinityCat.SemiInertFrom.exists_isInertPreserving`
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open InfinityCat.KanExtension

namespace InfinityCat.SemiInertFrom

variable {n : ℕ} {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- A sparse arrow is a chain of sparse maps. -/
abbrev sparseEdge {a a' : SemiInertFrom.{u} n} (h : a ⟶ a') (ha : IsSparse a) :
    (chainsIn (Sparse n) : SSet.{u}) _⦋1⦌ :=
  ⟨ComposableArrows.mk₁ h, fun i ↦ by
    fin_cases i
    · exact ha
    · exact ha.of_hom h⟩

/-- A map on the chains of sparse maps that sends inert arrows to coCartesian edges. -/
def IsSparseInert (q : C ⟶ NFin.{u}) (g : (chainsIn (Sparse n) : SSet.{u}) ⟶ C) : Prop :=
  ∀ (a a' : SemiInertFrom.{u} n) (h : a ⟶ a') (ha : IsSparse a), FinPtd.IsInert h.hom.right →
    IsCoCartesianEdge q (g.app _ (sparseEdge h ha))

/-- **Sparse values extend to inert-preserving families.** -/
theorem exists_isInertPreserving [IsSymmetricMonoidal q]
    (g : (chainsIn (Sparse n) : SSet.{u}) ⟶ C)
    (hg : g ≫ q = (chainsIn (Sparse n)).ι ≫ targets n) (hgi : IsSparseInert q g) :
    ∃ G, (chainsIn (Sparse n)).ι ≫ G = g ∧ SemiInertOver.IsInertPreserving _ q G := by
  have hi : InnerFibration q := IsSymmetricMonoidal.isCoCartesianFibration.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory C := quasicategory_of_innerFibration q
  choose F hFD hFq hF hleg using fun b : (SemiInertFrom.{u} n)ᵒᵖ ↦
    exists_cone (q := q) (belowGiven b g) (belowGiven_comp b hg) fun {e e'} m hm ↦ by
      refine Eq.mp (congrArg (IsCoCartesianEdge q) ?_) (hgi _ _ m.left.hom.unop e'.left.property hm)
      refine congrArg (g.app (op ⦋1⦌)) (Subtype.ext ?_)
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨G, hGg, hGq, hGF⟩ := exists_chainsIn_extension g (targets n) hg (fun b _ ↦ F b)
    (fun b _ ↦ hFq b) (fun b _ ↦ hF b) (fun b _ ↦ hFD b)
  refine ⟨G, hGg, hGq, fun a a' h _ hh ↦ ?_⟩
  have hgiven : ∀ {y z : SemiInertFrom.{u} n} (k : y ⟶ z), IsSparse y →
      FinPtd.IsInert k.hom.right →
        IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) := fun k hy hk ↦
    Eq.mp (congrArg (IsCoCartesianEdge q)
      (congrArg (fun φ ↦ φ.app (op ⦋1⦌) (sparseEdge k hy)) hGg).symm) (hgi _ _ k hy hk)
  have hout : ∀ {y : SemiInertFrom.{u} n} (t : Fin y.obj.right.card), ¬ IsSparse y →
      IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁
        (pushArrow y (FinPtd.rho y.obj.right.card t)
          (NFin.isInertEdge_rho y.obj.right.card t)))) := fun {y} t hy ↦ by
    have := hleg (op y) t
    rw [← hGF (op y) hy, MarkedPointed.app_nerveMap_edge, LabelledSemiInert.dual_edge] at this
    refine Eq.mp (congrArg (IsCoCartesianEdge q) (congrArg (G.app (op ⦋1⦌)) ?_)) this
    refine ComposableArrows.ext₁ rfl rfl ?_
    exact (Category.id_comp _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm
  by_cases ha : IsSparse a
  · exact hgiven h ha hh
  refine IsSymmetricMonoidal.isCoCartesianEdge_of_points (q := q) (n := a'.obj.right.card)
    ((nerve.edgeMk h).map G)
    ((congrArg (fun φ ↦ φ.app (op ⦋0⦌) (nerveEquiv.symm a')) hGq).trans
      (ComposableArrows.ext₀ rfl)) fun i ↦ ?_
  let hρ := NFin.isInertEdge_rho.{u} a'.obj.right.card i
  let k : a' ⟶ pushed a' (FinPtd.rho a'.obj.right.card i) hρ := pushArrow a' _ hρ
  obtain ⟨j, hj, -⟩ := hh i
  have hk : h.hom.right ≫ FinPtd.rho a'.obj.right.card i = FinPtd.rho a.obj.right.card j :=
    FinPtd.IsInert.comp_rho.{u, u} (α := fun _ : PUnit.{u + 1} ↦ h.hom.right) (c := ⟨⟩) hh hj
  have hobj : pushed a (FinPtd.rho a.obj.right.card j) (NFin.isInertEdge_rho _ j) =
      pushed a' (FinPtd.rho a'.obj.right.card i) hρ := by
    refine ObjectProperty.FullSubcategory.ext (congrArg (Comma.mk (0 : Fin 1) _) ?_)
    exact (congrArg (arr a ≫ ·) hk.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (arr_comp h)))
  have hcomp : ∀ (z : SemiInertFrom.{u} n) (r : a ⟶ z),
      pushed a (FinPtd.rho a.obj.right.card j) (NFin.isInertEdge_rho _ j) = z →
        HEq r.hom.right (FinPtd.rho a.obj.right.card j) →
          IsCoCartesianEdge q (G.app (op ⦋1⦌) (ComposableArrows.mk₁ r)) := by
    rintro z r rfl hr
    obtain rfl : r = pushArrow a _ (NFin.isInertEdge_rho _ j) := hom_ext (eq_of_heq hr)
    exact hout j ha
  refine ⟨_, (nerve.edgeMk k).map G, (nerve.edgeMk (h ≫ k)).map G, ?_, ?_, ?_,
    ⟨(Classical.choice ((nerve.nonempty_compStruct_iff h k (h ≫ k)).2 rfl)).map G⟩⟩
  · by_cases ha' : IsSparse a'
    · exact hgiven k ha' hρ
    · exact hout i ha'
  · exact hcomp _ (h ≫ k) hobj (heq_of_eq hk)
  · refine (congrArg (fun φ ↦ φ.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) hGq).trans ?_
    exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end InfinityCat.SemiInertFrom
