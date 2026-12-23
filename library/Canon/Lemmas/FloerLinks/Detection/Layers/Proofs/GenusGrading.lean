/-
The double grading of a layered presentation of a knot is at most twice the genus.
-/
import Canon.Lemmas.FloerLinks.Detection.Layers.GenusDetection
import Canon.Lemmas.Grid.TileSurface.Exists

/-!
# The double grading of a layered presentation is at most twice the genus

The top states of a layered presentation and of its half turn lie at most in the grading of the
genus, because integral hat grid homology vanishes above it; their gradings differ by the number
of squares of level `0`.  So rational genus detection needs only, for every knot, a layered
presentation whose double grading is at least twice the genus.

## Main results

* `FloerLinks.Detection.LayeredPresentation.doubleGrading_le_two_mul_genus`.
* `FloerLinks.Detection.genusDetection_of_two_mul_genus_le`.
-/

open scoped Manifold DirectSum
open Grid Grid.Cubical Metric

namespace FloerLinks.Detection

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

open Classical in
/-- **The double grading of a layered presentation of a knot is at most twice its genus.** -/
theorem LayeredPresentation.doubleGrading_le_two_mul_genus (P : LayeredPresentation K) :
    P.doubleGrading ≤ 2 * (Knot.genus K : ℤ) := by
  obtain ⟨T, σ, a, hT, hσ, h⟩ := P.records.exists_isLayeredSystem P.isCurve P.chain
  have hpos := P.records.sum_sign_ne_zero_of_isExactSide P.injective P.solid P.mem_box P.inner
    P.used hT hσ P.exact_neg
  have hneg := P.records.sum_sign_ne_zero_of_isExactSide (σ := fun t => -σ t) P.injective P.solid
    P.mem_box P.inner P.used hT (fun t p => by simp only [Units.val_neg, neg_mul, hσ t p])
    P.exact_pos
  obtain ⟨start, hstart⟩ := Diagram.presents_iff_exists_presentsAt.mp P.presents
  have hKH : P.diagram.halfTurn.Presents K :=
    Diagram.presents_iff_exists_presentsAt.mpr ⟨_, hstart.halfTurn⟩
  have hsub : ∀ {H : Grid.Diagram P.size}, H.Presents K → ∀ i j, H.comp i = H.comp j :=
    fun {H} hH i j => by
    have : Subsingleton H.Component := Fintype.card_le_one_iff_subsingleton.1 hH.card_eq.le
    exact Subsingleton.elim _ _
  obtain ⟨S₀⟩ := nonempty_signAssignment P.size
  obtain ⟨i₀⟩ : Nonempty (Fin P.size) := ⟨start 0⟩
  have hle : ∀ H : Grid.Diagram P.size, H.Presents K → ∀ d t : ℤ,
      Nontrivial (H.gridHomology ℤ S₀.sign {i₀} d fun _ => (t : ℚ)) → t ≤ (Knot.genus K : ℤ) :=
    fun H hH d t ht => H.le_genus_of_nontrivial K hH S₀ i₀
      ((DirectSum.nontrivial_iff_exists _).2 ⟨d, ht⟩)
  obtain ⟨x, hx, hxg⟩ := h.exists_top_le (hsub P.presents) i₀ hpos (hle P.diagram P.presents)
  -- the same for the turned diagram
  have hflip : ∀ y : Equiv.Perm (Fin P.size),
      y⁻¹ ∈ topStates T (fun t => -σ t) Set.univ ↔
        y ∈ topStates (fun t => (T t).flipTile) (fun t => -σ t) Set.univ := fun y => by
    simp only [topStates, Set.mem_ofPred_eq, card_tileColumns_flipTile, Set.mem_univ]
  obtain ⟨y, hy, hyg⟩ := h.halfTurn.exists_top_le (hsub hKH) i₀ (by
    refine fun e => hneg (Eq.trans ?_ e)
    exact Finset.sum_bij' (fun x _ => x⁻¹) (fun x _ => x⁻¹)
      (fun x hx => by simpa [← hflip] using hx) (fun x hx => by simpa [hflip] using hx)
      (fun x _ => inv_inv x) (fun x _ => inv_inv x) fun x _ => by rw [Equiv.Perm.sign_inv])
    (hle P.diagram.halfTurn hKH)
  obtain ⟨c, hc⟩ := h.isTiling.exists_totalAlexander_eq (hsub P.presents)
  have hy' : P.diagram.halfTurn.totalAlexander y =
      -P.diagram.totalAlexander y⁻¹ - ((P.size : ℤ) - 1) := by
    have h' := P.diagram.halfTurn_alexander_inv y⁻¹ i₀
    rw [inv_inv, P.diagram.halfTurn.alexander_eq_totalAlexander (hsub hKH),
      P.diagram.alexander_eq_totalAlexander (hsub P.presents)] at h'
    have hnum : P.diagram.numO (P.diagram.comp i₀) = P.size := by
      unfold Diagram.numO
      rw [Finset.eq_univ_of_forall fun i => P.diagram.mem_columns.2 (hsub P.presents i i₀),
        Finset.card_fin]
    rw [hnum] at h'
    have h'' : ((P.diagram.halfTurn.totalAlexander y : ℤ) : ℚ) =
        ((-P.diagram.totalAlexander y⁻¹ - ((P.size : ℤ) - 1) : ℤ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast h''
  have hdiff : P.diagram.totalAlexander x - P.diagram.totalAlexander y⁻¹ =
      Fintype.card {t // P.level t = 0} := by
    have hy'' := ((hflip y).2 hy).2
    rw [hc, hc, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib,
      Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun t _ => by
        rw [hx.2 t, hy'' t]
        rcases Int.units_eq_one_or (σ t) with e | e <;> simp [e]]
    simp
  simp only [LayeredPresentation.doubleGrading]
  rw [Fintype.card_subtype] at hdiff
  push_cast
  omega

/-- **Rational genus detection**, granted for every knot a layered presentation whose double
grading is at least twice the genus. -/
theorem genusDetection_of_two_mul_genus_le
    (h : ∀ K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1,
      ∃ P : LayeredPresentation K', 2 * (Knot.genus K' : ℤ) ≤ P.doubleGrading)
    (K' : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (n : ℕ)
    (G : Grid.Diagram n) (hG : G.Presents K') (S : SignAssignment n) (c : Fin n) :
    Nontrivial (⨁ d : ℤ, G.gridHomology ℚ S.sign {c} d fun _ => ((Knot.genus K' : ℕ) : ℚ)) :=
  genusDetection_of_layeredPresentation
    (fun K'' => let ⟨P, hP⟩ := h K''; ⟨P, P.doubleGrading_le_two_mul_genus.antisymm hP⟩)
    K' n G hG S c

end FloerLinks.Detection
