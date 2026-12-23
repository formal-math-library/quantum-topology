import Canon.Lemmas.FiniteTypeFoundations.QTangle.GroupLike
import Canon.Lemmas.Kontsevich.Bracketed.GapDegree
import Canon.Lemmas.Kontsevich.Bracketed.GroupLikeChords
import Canon.Lemmas.Kontsevich.Bracketed.MarkSeries
import Canon.Lemmas.Kontsevich.Bracketed.NuCycles
import Canon.Lemmas.Kontsevich.Bracketed.Places
import Canon.Lemmas.Kontsevich.Bracketed.RegionLoops
import Canon.Lemmas.Kontsevich.Bracketed.TreeLevel

/-!
# The chords above and below the integral of a string link

A chord from a string to one more strand that lies below the integral of a diagram is a series of
such chords above it, modulo diagrams with a cycle. The series is the value, at the meridian of the
string in the bottom face, of a homomorphism from the group of the string link.

## Main results

* `FurtherNotions.BracketedIntegral.exists_isMarked`: the homomorphism.
-/

open FiniteTypeFoundations Jacobi Jacobi.TangleSpace Jacobi.Forest Kontsevich Kontsevich.Bracketed
  StrandChord
open GradedCompletion
open FreeAlgebra (gradedPart)

noncomputable section

namespace FurtherNotions.BracketedIntegral

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} {p : Fin m → ℝ} {T : TangleB m 0}
  {φ : GradedCompletion (gradedPart K (Fin 2))} {D : QTangleDecomposition (Fin m)}

omit [CharZero K] in
/-- Diagrams with a cycle do not matter for the series of chords. -/
theorem IsMarked.congr {Z Z' : ℕ → TangleSpace K (fun _ : Fin m => SiteKind.interval)}
    {u v : PowerSeries (FreeAlgebra K (Fin m))} (h : IsMarked Z u v)
    (hZ : ∀ d, Z' d - Z d ∈ cyclePart K _) : IsMarked Z' u v := fun d => by
  have h1 : ∀ d, emb K m (Z' d - Z d) ∈ cyclePart K (starKinds m) :=
    fun d => emb_mem_cyclePart (hZ d)
  have h2 := add_mem (h d) (cyclePart_le_starPart (sub_mem
    (Submodule.sum_mem (t := Finset.HasAntidiagonal.antidiagonal d) _ fun p _ =>
      stack_mem_cyclePart_left (starKinds_free m) (h1 p.2) (top K m (PowerSeries.coeff p.1 v)))
    (Submodule.sum_mem (t := Finset.HasAntidiagonal.antidiagonal d) _ fun p _ =>
      stack_mem_cyclePart_right (starKinds_free m) (top K m (PowerSeries.coeff p.1 u)) (h1 p.2))))
  convert h2 using 1
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  abel

/-- The lassos of the strings of a string link over the points `p` with the brackets `b`. -/
def stringLasso (φ : GradedCompletion (gradedPart K (Fin 2))) (b : NonAssocWord Unit)
    (p : Fin m → ℝ) (j : Fin m) : PowerSeries (FreeAlgebra K (Fin m)) :=
  lasso φ (QTangleDecomposition.placed (Tuple.sort p).symm (FreeAlgebra.ι K)) b
    ((Tuple.sort p).symm j)

omit [CharZero K] in
/-- The letters of the strings have degree one. -/
theorem placed_mem (r : Equiv.Perm (Fin m)) (q : ℕ) :
    QTangleDecomposition.placed r (FreeAlgebra.ι K) q ∈ gradedPart K (Fin m) 1 := by
  rw [QTangleDecomposition.placed]
  split_ifs
  · rw [gradedPart, pow_one]
    exact Submodule.subset_span ⟨_, rfl⟩
  · exact zero_mem _

/-- The lasso of a string begins with `1`. -/
theorem coeff_zero_stringLasso (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    (b : NonAssocWord Unit) (p : Fin m → ℝ) (j : Fin m) :
    PowerSeries.coeff 0 (stringLasso φ b p j) = 1 :=
  (PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (constantCoeff_lasso hφ _ b _)

/-- The linear term of the lasso of a string is its letter. -/
theorem coeff_one_stringLasso (hφ : Associator.IsDrinfeldAssociator (1 : K) φ)
    {b : NonAssocWord Unit} (hb : b.length = m) (p : Fin m → ℝ) (j : Fin m) :
    PowerSeries.coeff 1 (stringLasso φ b p j) = FreeAlgebra.ι K j := by
  rw [stringLasso, coeff_one_lasso hφ _ (hb.symm ▸ Fin.isLt _), QTangleDecomposition.placed,
    dif_pos (Fin.isLt _)]
  simp

/-- **The series of chords of a string link.** For a diagram of a string link with the same brackets
at the top and at the bottom, the group of the string link has a homomorphism to series of words
that sends the meridians of the top face to the lassos of the strings. The integral of the diagram
carries the chord of a string at the bottom to the value of the meridian of the bottom face, modulo
diagrams with a cycle. -/
theorem exists_isMarked (hφ : Associator.IsDrinfeldAssociator (1 : K) φ) (hT : T.IsStringLink p)
    (hD : D.Draws (Equiv.sumEmpty (Fin m) (Fin 0)).symm T) {b : NonAssocWord Unit}
    (ht : Level.unsigned D.top = b) (hb : Level.unsigned D.bottom = b)
    {u : Fin m → (GradedCompletion (gradedPart K (Fin m)))ˣ}
    (hu : ∀ j, ((u j).val : PowerSeries (FreeAlgebra K (Fin m))) = stringLasso φ b p j) :
    ∃ ρ : (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ →*
        (GradedCompletion (gradedPart K (Fin m)))ˣ,
      (∀ g, component _ 0 (ρ g : GradedCompletion (gradedPart K (Fin m))) = 1) ∧
        ρ.comp hT.meridianHom = FreeGroup.lift u ∧ ∀ j,
          IsMarked (fun d => component _ d (diagramIntegral (associatorOfSeries K φ) D))
            (ρ (bottomMeridian hT j) : GradedCompletion (gradedPart K (Fin m))).1
            (stringLasso φ b p j) := by
  obtain ⟨g, hg, hgm⟩ := exists_isRegionLabelling hT hD
  have hw := head?_walk_eq_and_getLast?_walk_eq hT hD
  have hup := isUp_eq_false hT hD
  obtain ⟨ρ, hρ0, hρ, hρg⟩ := exists_hom_gap hT hφ hu (c := g 0) (hg.zero 0 (Nat.zero_le _))
    fun x => (hgm x x rfl).1 _ (List.mem_of_mem_head? (hw x).1)
  refine ⟨ρ, hρ0, hρ, fun j => IsMarked.congr (Z := fun d => (completedChordsToJacobi K
    (fun _ : Fin m => false) (D.compositeValue (associatorOfSeries K φ))).1 d) (fun d => ?_)
      fun d => SModEq.sub_mem.1 (component_diagramIntegral_modEq hφ D d)⟩
  let σ : (FundamentalGroup ↥T.complement T.basePoint)ᵐᵒᵖ →*
      (PowerSeries (FreeAlgebra K (Fin m)))ˣ :=
    (Units.map (GradedCompletion (gradedPart K (Fin m))).val.toMonoidHom).comp ρ
  have key := D.sum_stack_lasso_sub_mem_starPart hφ hD.1 (Tuple.sort p).symm (fun x => (hw x).1)
    (fun x => (hw x).2) (fun x => hup true _) (fun x => hup false _) hg σ (fun a => ?_)
    (fun i hi => ?_) j d
  · have e : D.cutWord D.levels.length = b := by
      rw [QTangleDecomposition.cutWord, ← D.joins, List.getD_append_right _ _ _ _ (by simp), ← hb]
      simp
    have e1 := (hgm j j rfl).2 _ (List.mem_of_getLast? (hw j).2)
    rw [e, e1] at key
    exact key
  · exact (PowerSeries.coeff_zero_eq_constantCoeff_apply _).symm.trans (hρ0 a)
  · have e : D.cutWord 0 = b := ht
    rw [e, ← hρg i hi]
    rfl

end FurtherNotions.BracketedIntegral

end
