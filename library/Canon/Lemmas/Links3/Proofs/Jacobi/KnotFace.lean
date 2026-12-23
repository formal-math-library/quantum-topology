import Canon.Lemmas.Jacobi.Invariance.AnomalyProduct
import Canon.Lemmas.Jacobi.Invariance.FaceAnomalous
import Canon.Lemmas.Jacobi.Invariance.Renaming
import Canon.Published3.Jacobi.AnomalousFace
import Canon.Published3.Jacobi.EdgeFormProduct
import Canon.Published3.Jacobi.KnotPart
import Canon.Published3.Jacobi.TangentAreaForm
import Canon.Published3.Jacobi.UnitScreen

/-!
# Faces of the compactified configurations on a knot

The proofs about the configuration space integrals of a knot have their own faces, screens and
forms.  They agree with the official ones.

## Main results

* `Published3.Links.KnotFace.exists_equiv`: the faces.
* `Published3.Links.KnotFace.screen_equiv`, `Published3.Links.KnotFace.domain_equiv`: their screens
  and their domains.
* `Published3.Links.KnotFace.equiv_anomalousFace`: the face on which all vertices collide.
* `Published3.Links.KnotFace.direction_eq`, `Published3.Links.KnotFace.isNormalised_iff`: the
  normalised representative of a screen.
* `Published3.Links.KnotFace.edgeFormProduct_eq`: the product of the direction forms.
* `Published3.Links.KnotFace.tangentForm_eq`: the area form pulled back by the tangent directions.
* `Published3.Links.KnotFace.knotPart_eq`: the parts of the Chern–Simons series.
-/

open Jacobi Jacobi.Invariance Jacobi.Convergence Jacobi.Compactification

namespace Published3.Links.KnotFace

variable {t s : ℕ}

/-- The official face with the same colliding vertices and the same anchor. -/
def ofFace (F : Face t s) : Published3.KnotFace t s where
  colliding := F.A
  nontrivial := Finset.one_lt_card_iff_nontrivial.1 F.two_le
  anchor := F.a
  anchor_mem := F.a_mem
  isRight_anchor l hl := by
    obtain ⟨l', h⟩ := F.anchor_leg l hl
    rw [h]
    rfl

/-- The faces correspond to the official ones. -/
def equiv : Face t s ≃ Published3.KnotFace t s where
  toFun := ofFace
  invFun F := ⟨F.colliding, F.anchor, F.anchor_mem,
    Finset.one_lt_card_iff_nontrivial.2 F.nontrivial,
    fun l hl => Sum.isRight_iff.1 (F.isRight_anchor l hl)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Faces.**  They are given by the same colliding sets and anchors. -/
theorem exists_equiv : ∃ e : Face t s ≃ Published3.KnotFace t s,
    ∀ F, (e F).colliding = F.A ∧ (e F).anchor = F.a :=
  ⟨equiv, fun _ => ⟨rfl, rfl⟩⟩

/-- **Screens.** -/
theorem screen_equiv (F : Face t s) : (equiv F).screen = F.screen := by
  classical
  funext γ c v
  by_cases h : v ∈ F.moving
  · rw [Face.screen, if_pos h, Published3.KnotFace.screen, Set.indicator_of_mem]
    · rfl
    · exact ⟨Finset.mem_of_mem_erase h, Finset.ne_of_mem_erase h⟩
  · rw [Face.screen, if_neg h, Published3.KnotFace.screen, Set.indicator_of_notMem]
    exact fun h' => h (Finset.mem_erase.2 ⟨h'.2, h'.1⟩)

/-- **Open faces.** -/
theorem domain_equiv (F : Face t s) : (equiv F).domain = F.domain := by
  have hc : (equiv F).collapsed = F.collapsed := by
    funext γ c v
    by_cases h : v ∈ F.A
    · exact (congrArg _ (if_pos h)).trans (if_pos h).symm
    · exact (congrArg _ (if_neg h)).trans (if_neg h).symm
  funext γ
  rw [Published3.KnotFace.domain, hc, screen_equiv]
  exact Set.ext fun c => and_comm

/-- **The anomalous face.** -/
theorem equiv_anomalousFace (t m : ℕ) :
    equiv (anomalousFace t m) = Published3.KnotFace.total t (m + 2) (by omega) :=
  rfl

/-- **The normalised representative of a screen.** -/
theorem direction_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : Finset ι)
    (p : ι → E) : direction A p = unitScreen A p := by
  have hc : ∀ i ∈ A, centred A p i = p i - A.centroid ℝ p := fun i hi => by
    rw [centred, Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ A ⟨i, hi⟩), Finset.smul_sum]
    rfl
  funext i
  by_cases hi : i ∈ A
  · rw [direction, if_pos hi, unitScreen, Set.indicator_of_mem (Finset.mem_coe.2 hi), hc i hi,
      spread, Finset.sum_congr rfl fun j hj => by rw [hc j hj]]
  · rw [direction, if_neg hi, unitScreen, Set.indicator_of_notMem (by exact hi)]

/-- **Normalised tuples.**  The official ones are extended by zero. -/
theorem isNormalised_iff {ι E : Type*} [NormedAddCommGroup E] {A : Finset ι} {u : ι → E} :
    IsNormalised A u ↔ IsUnitScreen A ((A : Set ι).indicator u) := by
  have h : ∀ i ∈ A, (A : Set ι).indicator u i = u i := fun i hi =>
    Set.indicator_of_mem (by exact hi) u
  have h2 : ∑ i ∈ A, ‖(A : Set ι).indicator u i‖ ^ 2 = ∑ i ∈ A, ‖u i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi => by rw [h i hi]
  rw [IsUnitScreen, Finset.sum_congr rfl h, h2]
  exact (and_iff_right fun i hi => Set.indicator_of_notMem (by exact hi) u).symm

/-- **The product of the direction forms.** -/
theorem edgeFormProduct_eq (D : Diagram (Fin t) (Fin s)) (p : Fin t ⊕ Fin s → Space)
    (w : HalfEdge (Fin t) (Fin s) → Fin t ⊕ Fin s → Space) :
    edgeFormProduct D p w = ((2 : ℝ) ^ D.edgeTails.card)⁻¹ * pairForm (pair_involutive D)
      (mem_iff_pair_notMem (isEdgeDirection_edgeTails D))
      (fun h => p (Diagram.vertexOf (D.pair h)) - p (Diagram.vertexOf h)) (edgeVelocity D) w :=
  directionFormValue_eq_pairForm D (isEdgeDirection_edgeTails D) p w

/-- **The area form pulled back by the tangent directions.** -/
theorem tangentForm_eq (Γ : CurveFamily) : tangentForm Γ = tangentAreaForm Γ.curve :=
  rfl

/-- **The parts of the Chern–Simons series.** -/
theorem knotPart_eq (γ : ℝ → Space) (t s : ℕ) : knotPart γ t s = knotConfigurationPart ℝ γ t s := by
  simp only [knotConfigurationPart, knotPart, Algebra.algebraMap_self, RingHom.id_apply,
    finsum_mem_isLoopFree]

end Published3.Links.KnotFace
