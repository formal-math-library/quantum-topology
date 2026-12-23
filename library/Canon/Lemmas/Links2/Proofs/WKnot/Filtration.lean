import Canon.Lemmas.Links2.Proofs.WKnot.Moves
import Canon.Lemmas.WKnot.FiniteType
import Canon.Published2.WKnot.Graded
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# The Vassiliev filtration of long w-knots: the two versions agree

The formal rational combinations of the long w-knots of the proofs are those of the official long
w-knots.  This identification carries the resolution of a diagram with semi-virtual crossings to
the official resolution, hence the Vassiliev filtration to the official one, and induces
isomorphisms of the graded pieces.

## Main definitions and results

* `Published2.Links.WKnot.combinationEquiv`: the formal combinations of long w-knots.
* `Published2.Links.WKnot.map_vassilievFiltration`: the filtrations agree.
* `Published2.Links.WKnot.gradedPieceEquiv`: the graded pieces agree.
-/

noncomputable section

namespace Published2.Links.WKnot

open List
open Canon.FiniteType.WKnot (GaussDiagram SingularDiagram)
open _root_.WKnot (LongGaussDiagram eraseArrows resW)

/-- The formal rational combinations of the long w-knots of the proofs are those of the official
long w-knots. -/
def combinationEquiv :
    (Canon.FiniteType.WKnot.LongWKnot →₀ ℚ) ≃ₗ[ℚ] (_root_.WKnot.LongWKnot →₀ ℚ) :=
  Finsupp.domLCongr longWKnotEquiv

@[simp]
theorem combinationEquiv_single (D : GaussDiagram) (r : ℚ) :
    combinationEquiv (Finsupp.single D.knot r) =
      Finsupp.single (_root_.WKnot.LongWKnot.mk (toLong D)) r :=
  Finsupp.domLCongr_single _ _ _

/-- The signed arrow with a given name. -/
def signedArrow (D : GaussDiagram) (a : ℕ) : ℕ × ℤˣ :=
  (a, D.sign a)

theorem signedArrow_injective (D : GaussDiagram) : Function.Injective (signedArrow D) :=
  fun _ _ h => congrArg Prod.fst h

/-- Making crossings virtual removes their arrows from the official diagram. -/
theorem toLong_deleteArrows (D : GaussDiagram) (T : Finset ℕ) :
    toLong (D.deleteArrows T) =
      LongGaussDiagram.ofWord (eraseArrows (T.image (signedArrow D)) (signedWord D)) := by
  rw [toLong]
  congr 1
  simp only [signedWord, eraseArrows, GaussDiagram.deleteArrows, filter_map]
  congr 1
  refine filter_congr fun e _ => ?_
  have he : _root_.WKnot.arrowOf (letter D.sign e) = signedArrow D e.1 := by
    rcases e with ⟨a, _ | _⟩ <;> rfl
  simp only [Function.comp_apply, he, (signedArrow_injective D).mem_finset_image]

/-- **The resolution of a diagram with semi-virtual crossings is the official one.** -/
theorem combinationEquiv_resolution (S : SingularDiagram) :
    combinationEquiv (S.resolution ℚ) =
      resW (signedWord S.diagram) (S.semiVirtual.image (signedArrow S.diagram)) := by
  obtain ⟨D, V, hV⟩ := S
  have hinj := signedArrow_injective D
  unfold SingularDiagram.resolution resW
  rw [map_sum, Finset.powerset_image,
    Finset.sum_image fun _ _ _ _ h => Finset.image_injective hinj h]
  refine Finset.sum_nbij' (V \ ·) (V \ ·) (by simp) (by simp) (fun T hT => ?_) (fun T hT => ?_)
    fun T hT => ?_
  · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT)
  · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hT)
  · have hT := Finset.mem_powerset.1 hT
    rw [combinationEquiv_single, ← Finset.image_sdiff _ _ hinj, Finset.sdiff_sdiff_eq_self hT,
      toLong_deleteArrows, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finset.prod_image fun _ _ _ _ h => hinj h, Finset.prod_image fun _ _ _ _ h => hinj h]
    congr 1
    change (-1) ^ T.card * ∏ a ∈ V, ((D.sign a : ℤ) : ℚ) =
      (∏ a ∈ V \ T, ((D.sign a : ℤ) : ℚ)) * ∏ a ∈ T, -((D.sign a : ℤ) : ℚ)
    rw [Finset.prod_neg, ← Finset.prod_sdiff hT]
    ring

/-- **The Vassiliev filtrations of long w-knots agree.** -/
theorem map_vassilievFiltration (m : ℕ) :
    (Canon.FiniteType.WKnot.vassilievFiltration ℚ m).map (combinationEquiv : _ →ₗ[ℚ] _) =
      _root_.WKnot.vassilievFiltration m := by
  rw [Canon.FiniteType.WKnot.vassilievFiltration, Submodule.map_span]
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨_, ⟨S, hS, rfl⟩, rfl⟩
    have h : resW (signedWord S.diagram) (S.semiVirtual.image (signedArrow S.diagram)) ∈
        _root_.WKnot.vassilievFiltration (S.semiVirtual.image (signedArrow S.diagram)).card := by
      refine _root_.WKnot.resW_mem_vassilievFiltration (valid_signedWord _) fun b hb => ?_
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
      rw [tails_signedWord]
      exact mem_map_of_mem (mem_arrows.1 (S.subset_arrows ha))
    rw [Finset.card_image_of_injective _ (signedArrow_injective _)] at h
    have hle : _root_.WKnot.vassilievFiltration S.semiVirtual.card ≤
        _root_.WKnot.vassilievFiltration m :=
      Submodule.span_mono fun _ ⟨K, hK, e⟩ => ⟨K, hS.trans hK, e⟩
    exact (combinationEquiv_resolution S).symm ▸ hle h
  · rintro _ ⟨K, hK, rfl⟩
    refine Submodule.subset_span
      ⟨_, ⟨⟨ofLong K.diagram, K.semivirtual, fun i hi => ?_⟩, hK, rfl⟩, ?_⟩
    · have h := K.diagram.arrowAt_mem (Finset.mem_range.1 (K.subset hi))
      exact mem_arrows.2 (Canon.FiniteType.WKnot.mem_tails.2
        (mem_map_of_mem (f := endPoint) (_root_.WKnot.mem_tails.1 h)))
    · refine (combinationEquiv_resolution _).trans ?_
      rw [K.resolution_eq_resW, K.diagram.arrowSet_eq_image K.subset, signedWord_ofLong]
      rfl

/-- **The graded pieces of the Vassiliev filtrations of long w-knots agree.** -/
def gradedPieceEquiv (m : ℕ) :
    Canon.FiniteType.WKnot.GradedPiece m ≃ₗ[ℚ] Published2.WKnot.GradedPiece m :=
  Submodule.Quotient.equiv _ _
    ((combinationEquiv.submoduleMap (Canon.FiniteType.WKnot.vassilievFiltration ℚ m)).trans
      (LinearEquiv.ofEq _ _ (map_vassilievFiltration m))) <| by
    ext ⟨y, hy⟩
    refine Iff.trans ?_ (iff_of_eq (congrArg (y ∈ ·) (map_vassilievFiltration (m + 1))))
    constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x, hx, congrArg Subtype.val h⟩
    · rintro ⟨x, hx, rfl⟩
      have hle : Canon.FiniteType.WKnot.vassilievFiltration ℚ (m + 1) ≤
          Canon.FiniteType.WKnot.vassilievFiltration ℚ m :=
        Submodule.span_mono fun _ ⟨S, hS, e⟩ => ⟨S, (Nat.le_succ m).trans hS, e⟩
      exact ⟨⟨x, hle hx⟩, hx, rfl⟩

/-- The isomorphism of the graded pieces sends the class of a combination of long w-knots to the
class of the official combination. -/
theorem gradedPieceEquiv_mk {m : ℕ} (x : Canon.FiniteType.WKnot.vassilievFiltration ℚ m) :
    gradedPieceEquiv m (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨combinationEquiv x,
        map_vassilievFiltration m ▸ Submodule.mem_map_of_mem x.2⟩ :=
  rfl

end Published2.Links.WKnot
