/-
Group-like series of chord diagrams among open diagrams.
-/
import Canon.Kontsevich.LoopExpansion
import Canon.Lemmas.ChordDiagram.ConnectedSumGroupLike
import Canon.Lemmas.Jacobi.OneLoop.Components
import Canon.Lemmas.Jacobi.RemoveChordWords
import Canon.Lemmas.Jacobi.Wheeling.WheelingValues
import Canon.Lemmas.Kontsevich.Combinatorial.Comparison
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists
import Canon.Lemmas.Kontsevich.FramedTerms
import Canon.Lemmas.Kontsevich.Invariance.SmallFacts
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.StrandChord.EvenAssociatorComplex

/-!
# Group-like series of chord diagrams among open diagrams

Splitting the diagram of a word in two splits the set of its letters, so the splitting of closed
diagrams restricts to the coproduct of chord diagrams.  A series of chord diagrams whose coproduct
is its square is therefore squared by the doubling of open diagrams, and the logarithm of its
preimage under the symmetrization is a series of connected diagrams.

## Main results

* `Kontsevich.isComulSquare_finalFramedIntegral`: the framed integral of a knot is group-like.
* `Jacobi.splitMap_ofChordSpace`: splitting and the coproduct of chord diagrams.
* `Kontsevich.component_log_symmetrizationInverse_mem_connectedSpan`: the logarithm is connected.
-/

noncomputable section

namespace Jacobi

open TangleDiagram TangleSpace

variable {k : Type*} [CommRing k]

/-- A condition on the letters keeps the condition that every letter occurs twice. -/
theorem count_filter_eq_two {v : List ℕ} (h : ∀ a ∈ v, v.count a = 2) (p : ℕ → Bool) :
    ∀ a ∈ v.filter p, (v.filter p).count a = 2 := fun a ha => by
  rw [List.count_filter (List.mem_filter.mp ha).2]
  exact h a (List.mem_filter.mp ha).1

/-- Colouring the legs of the diagram of a word by their letters colours whole components. -/
theorem isNodeColoring_letters {v : List ℕ} (h : ∀ a ∈ v, v.count a = 2) {ι : Type*}
    (φ : ℕ → ι) :
    (chordTangle v h).IsNodeColoring (Sum.elim (fun x => Fin.elim0 x) fun i => φ (v.get i)) := by
  rintro (⟨x, _⟩ | i)
  · exact Fin.elim0 x
  · exact congrArg φ ((chordPartner_spec h i _).mp rfl).2

/-- The part of one colour of the diagram of a word is the diagram of the letters of that
colour. -/
theorem of_part_letters {v : List ℕ} (h : ∀ a ∈ v, v.count a = 2) {ι : Type} [DecidableEq ι]
    (φ : ℕ → ι) (j : ι) :
    of k (fun _ : Unit => SiteKind.circle)
        ((chordTangle v h).part _ (isNodeColoring_letters h φ) j) =
      of k _ (chordTangle _ (count_filter_eq_two h fun a => decide (φ a = j))) := by
  let L := {i : Fin v.length // φ (v.get i) = j}
  let τ : L → L := fun i => ⟨chordPartner v i.1, by
    rw [((chordPartner_spec h i.1 _).mp rfl).2]
    exact i.2⟩
  have hτ : Function.Involutive τ := fun i => Subtype.ext (chordPartner_involutive h i.1)
  have hτ' : ∀ i, τ i ≠ i := fun i e => chordPartner_ne h i.1 (congrArg Subtype.val e)
  let ls : List L := (List.finRange v.length).filterMap fun i =>
    if hi : φ (v.get i) = j then some ⟨i, hi⟩ else none
  have hls : ls.map (fun i => v.get i.1) = v.filter fun a => decide (φ a = j) := by
    have e : ls.map Subtype.val =
        (List.finRange v.length).filter fun i => φ (v.get i) = j :=
      map_val_filterMap_dite _ _
    calc ls.map (fun i => v.get i.1) = (ls.map Subtype.val).map v.get := (List.map_map ..).symm
      _ = _ := by
        rw [e]
        conv_rhs => rw [← List.map_get_finRange v, List.filter_map]
        rfl
  have hv : ∀ x ∈ ls.map (fun i : L => v.get i.1), (ls.map fun i : L => v.get i.1).count x = 2 := by
    rw [hls]
    exact count_filter_eq_two h fun a => decide (φ a = j)
  let P := (chordTangle v h).part _ (isNodeColoring_letters h φ) j
  have hnd : ls.Nodup := P.legs_nodup ()
  have hmem : ∀ x, x ∈ ls := fun x => P.mem_legs_unit x
  have hiso : Iso (fun _ : Unit => SiteKind.circle) P (pairingTangle τ hτ hτ' ls hnd hmem) := by
    have : IsEmpty P.V := ⟨fun x => Fin.elim0 x.1⟩
    refine Iso.of_pair (D := P) (E := pairingTangle τ hτ hτ' ls hnd hmem)
      (Equiv.equivOfIsEmpty _ (Fin 0)) (Equiv.refl L) ?_ fun _ =>
        SiteKind.SameLegs.of_eq _ (List.map_id _).symm
    rintro (⟨x, _⟩ | (i : L))
    · exact Fin.elim0 x.1
    · have e : P.graph.pair (Sum.inr i) = Sum.inr (τ i) := by
        apply (chordTangle v h).partIncl_injective fun b =>
          Sum.elim (fun x => Fin.elim0 x) (fun i => φ (v.get i)) b = j
        exact (chordTangle v h).partIncl_restrictGraph_pair _
          ((isNodeColoring_letters h φ).isPart j) (Sum.inr i)
      rw [e]
      rfl
  rw [← of_iso hiso, ← of_iso (pairingTangle_iso_chordTangle hτ hτ' ls hnd hmem
    (fun i : L => v.get i.1) (fun i => ((chordPartner_spec h i.1 _).mp rfl).2) hv)]
  exact congrArg _ (chordTangle_eq_of_eq hls _ _)

open scoped TensorProduct in
open ChordDiagram in
/-- **Splitting closed diagrams restricts to the coproduct of chord diagrams.** -/
theorem splitMap_ofChordSpace {M : Type*} [AddCommGroup M] [Module k M]
    (β : ClosedSpace k →ₗ[k] ClosedSpace k →ₗ[k] M) (x : ChordDiagram.Space k 1) :
    splitMap circle_ne_circledAsterisk β (ofChordSpace k x) =
      TensorProduct.lift β (TensorProduct.map (ofChordSpace k) (ofChordSpace k)
        (ChordDiagram.comul k 1 x)) := by
  refine LinearMap.congr_fun (f := (splitMap circle_ne_circledAsterisk β).comp (ofChordSpace k))
    (g := (TensorProduct.lift β).comp ((TensorProduct.map (ofChordSpace k) (ofChordSpace k)).comp
      (ChordDiagram.comul k 1))) (ChordDiagram.Space.hom_ext fun D => ?_) x
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  classical
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    ← Space.ofWords_of_isCode k hw, comul_ofWords k hw, Space.ofWords_of_isCode k hw,
    ofChordSpace_of_mk, splitMap_of, comulWords, map_sum, map_sum, splitSum]
  have hflat : (flat w).toFinset = (w 0).toFinset := by
    ext a
    rw [List.mem_toFinset, List.mem_toFinset, mem_flat]
    exact ⟨fun ⟨c, hc⟩ => (Subsingleton.elim c 0) ▸ hc, fun hc => ⟨0, hc⟩⟩
  rw [hflat]
  have h := count_eq_two_of_isCode hw
  let col : Finset ℕ → (chordTangle (w 0) h).V ⊕ (chordTangle (w 0) h).L → Fin 2 := fun J =>
    Sum.elim (fun x => Fin.elim0 x) fun i => if (w 0).get i ∈ J then 0 else 1
  have hcol : ∀ J, (chordTangle (w 0) h).IsNodeColoring (col J) := fun J =>
    isNodeColoring_letters h fun a => if a ∈ J then (0 : Fin 2) else 1
  symm
  refine Finset.sum_of_injOn col (fun J hJ J' hJ' e => ?_) (fun J _ => Finset.mem_univ _)
    (fun c _ hnot => ?_) fun J hJ => ?_
  · have hJ := Finset.mem_powerset.mp hJ
    have hJ' := Finset.mem_powerset.mp hJ'
    have key : ∀ i : Fin (w 0).length, (w 0).get i ∈ J ↔ (w 0).get i ∈ J' := fun i => by
      have e1 : (if (w 0).get i ∈ J then (0 : Fin 2) else 1) = if (w 0).get i ∈ J' then 0 else 1 :=
        congrFun e (Sum.inr i)
      constructor <;> intro ha <;> by_contra ha'
      · rw [if_pos ha, if_neg ha'] at e1
        exact absurd e1 (by decide)
      · rw [if_neg ha', if_pos ha] at e1
        exact absurd e1 (by decide)
    ext a
    constructor <;> intro ha
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (hJ ha))
      exact (key i).mp ha
    · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (hJ' ha))
      exact (key i).mpr ha
  · refine dif_neg fun hc => hnot ?_
    refine ⟨(Finset.univ.filter fun i : Fin (w 0).length => c (Sum.inr i) = 0).image (w 0).get,
      Finset.mem_powerset.mpr fun a ha => ?_, funext fun x => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
      exact List.mem_toFinset.mpr (List.get_mem _ i)
    · rcases x with x | i
      · exact Fin.elim0 x
      change (if (w 0).get i ∈ _ then (0 : Fin 2) else 1) = c (Sum.inr i)
      have hmem : (w 0).get i ∈ (Finset.univ.filter fun j : Fin (w 0).length =>
          c (Sum.inr j) = 0).image (w 0).get ↔ c (Sum.inr i) = 0 := by
        refine ⟨fun hi => ?_, fun hi => Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩
        obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hi
        by_cases hij : j = i
        · exact hij ▸ (Finset.mem_filter.mp hj).2
        · rw [← (Finset.mem_filter.mp hj).2, ← (chordPartner_spec h i j).mpr ⟨hij, hji⟩]
          exact (hc (Sum.inr i)).symm
      by_cases hi : c (Sum.inr i) = 0
      · rw [if_pos (hmem.mpr hi), hi]
      · rw [if_neg (fun h' => hi (hmem.mp h'))]
        omega
  · rw [dif_pos (hcol J), TensorProduct.map_tmul, TensorProduct.lift.tmul,
      Space.ofWords_of_isCode k (hw.restrict _), Space.ofWords_of_isCode k (hw.restrict _),
      ofChordSpace_of_mk, ofChordSpace_of_mk]
    have hJ := Finset.mem_powerset.mp hJ
    refine (congrArg₂ (fun a b => β a b)
      ((of_part_letters h (fun a => if a ∈ J then (0 : Fin 2) else 1) 0).trans ?_)
      ((of_part_letters h (fun a => if a ∈ J then (0 : Fin 2) else 1) 1).trans ?_)).symm
    · refine congrArg _ (chordTangle_eq_of_eq (List.filter_congr fun a _ => ?_) _ _)
      by_cases ha : a ∈ J <;> simp [ha]
    · refine congrArg _ (chordTangle_eq_of_eq (List.filter_congr fun a ha' => ?_) _ _)
      by_cases ha : a ∈ J <;> simp [ha, List.mem_toFinset.mpr ha']

end Jacobi

namespace Kontsevich

open Jacobi TangleSpace

/-- The symmetrization of the free diagrams on one point to diagrams on the circle. -/
private abbrev symmetrizationCircle :=
  Jacobi.symmetrizationAt ℂ () (fun _ : Unit => SiteKind.asterisk)
    (fun _ : Unit => SiteKind.circle)
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)

/-- The inverse symmetrization in one degree. -/
theorem symmetrizationAt_component_symmetrizationInverse
    (G : ChordDiagram.Space.Completed ℂ 1) (d : ℕ) :
    symmetrizationCircle (GradedCompletion.component _ d (symmetrizationInverse (ofCompletedChordSpace ℂ G))) =
      ofChordSpace ℂ (G d : ChordDiagram.Space ℂ 1) := by
  have h : completedSymmetrization ℂ (symmetrizationInverse (ofCompletedChordSpace ℂ G)) =
      ofCompletedChordSpace ℂ G :=
    LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective (completedSymmetrization ℂ)
      (completedSymmetrization_bijective ℂ)) _
  have h1 := congrArg (GradedCompletion.component _ d) h
  rw [completedSymmetrization, GradedCompletion.component_mapL] at h1
  exact h1.trans (PowerSeries.coeff_mk d fun n => ofChordSpace ℂ (G n : ChordDiagram.Space ℂ 1))

/-- **A series of chord diagrams with coproduct equal to its square is squared by the
doubling.** -/
theorem doubling_component_symmetrizationInverse {G : ChordDiagram.Space.Completed ℂ 1}
    (hG : ChordDiagram.Space.Completed.IsComulSquare G) (d : ℕ) :
    OpenSpace.doubling
        (GradedCompletion.component _ d (symmetrizationInverse (ofCompletedChordSpace ℂ G))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d,
        GradedCompletion.component _ p.1 (symmetrizationInverse (ofCompletedChordSpace ℂ G)) *
          GradedCompletion.component _ p.2
            (symmetrizationInverse (ofCompletedChordSpace ℂ G)) := by
  have hbij : Function.Bijective symmetrizationCircle := symmetrizationAt_bijective_of_circle ⟨Or.inl rfl, rfl⟩ _
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  let e : OpenSpace ℂ ≃ₗ[ℂ] ClosedSpace ℂ := LinearEquiv.ofBijective _ hbij
  have hsymm : ∀ n, e.symm (ofChordSpace ℂ (G n : ChordDiagram.Space ℂ 1)) =
      GradedCompletion.component _ n (symmetrizationInverse (ofCompletedChordSpace ℂ G)) :=
    fun n => e.symm_apply_eq.mpr (symmetrizationAt_component_symmetrizationInverse G n).symm
  let β : ClosedSpace ℂ →ₗ[ℂ] ClosedSpace ℂ →ₗ[ℂ] OpenSpace ℂ :=
    (union ℂ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl)).compl₁₂ e.symm.toLinearMap e.symm.toLinearMap
  have hβ : β.compl₁₂ symmetrizationCircle symmetrizationCircle = union ℂ (fun _ : Unit => SiteKind.asterisk) () (Or.inl rfl) :=
    LinearMap.ext₂ fun x y => congrArg₂ (· * ·) (e.symm_apply_apply x) (e.symm_apply_apply y)
  have hno : ∀ t : Unit, (fun _ : Unit => SiteKind.asterisk) t ≠ SiteKind.circledAsterisk := fun _ h => nomatch h
  have h := splitMap_symmetrizationAt_of_placed (M := OpenSpace ℂ) (κ := (fun _ : Unit => SiteKind.asterisk)) ()
    (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) hno
    circle_ne_circledAsterisk β
    (GradedCompletion.component _ d (symmetrizationInverse (ofCompletedChordSpace ℂ G)))
  rw [hβ, symmetrizationAt_component_symmetrizationInverse, splitMap_ofChordSpace, hG d] at h
  refine h.symm.trans ?_
  simp only [map_sum, TensorProduct.map_tmul, TensorProduct.lift.tmul]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg₂ (· * ·) (hsymm p.1) (hsymm p.2)

/-- The constant term of the preimage of a series that begins with `1`. -/
theorem component_zero_symmetrizationInverse {G : ChordDiagram.Space.Completed ℂ 1}
    (h0 : (G 0 : ChordDiagram.Space ℂ 1) = 1) :
    GradedCompletion.component _ 0 (symmetrizationInverse (ofCompletedChordSpace ℂ G)) = 1 := by
  have hbij : Function.Bijective symmetrizationCircle := symmetrizationAt_bijective_of_circle ⟨Or.inl rfl, rfl⟩ _
    (fun t ht => absurd (Subsingleton.elim t ()) ht)
  apply hbij.1
  rw [symmetrizationAt_component_symmetrizationInverse, h0, ofChordSpace_one]
  exact (symmetrizationAt_of_of_numLegs_le_two ℂ ⟨Or.inl rfl, rfl⟩ _ (TangleDiagram.empty Unit)
    (Nat.zero_le 2)).symm

/-- **The logarithm of the preimage of a group-like series is a series of connected diagrams.** -/
theorem component_log_symmetrizationInverse_mem_connectedSpan
    {G : ChordDiagram.Space.Completed ℂ 1} (h0 : (G 0 : ChordDiagram.Space ℂ 1) = 1)
    (hG : ChordDiagram.Space.Completed.IsComulSquare G) (d : ℕ) :
    GradedCompletion.component _ d
        (GradedCompletion.log (symmetrizationInverse (ofCompletedChordSpace ℂ G))) ∈
      OpenSpace.connectedSpan ℂ d :=
  OpenSpace.component_log_mem_connectedSpan (component_zero_symmetrizationInverse h0)
    (doubling_component_symmetrizationInverse hG) d

open scoped Manifold

open StrandChord in
/-- **The final framed integral of a Morse knot has coproduct equal to its square.** -/
theorem isComulSquare_finalFramedIntegral
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse)
    (w : Fin 1 → ℤ) :
    ChordDiagram.Space.Completed.IsComulSquare (finalFramedIntegral K w) := by
  obtain ⟨Φ, hΦ, hsq, heven⟩ := exists_isAssociator_even_complex
  have h1 : GradedCompletion.component (ChordAlgebra.degreePart ℂ (Fin 3)) 1 Φ = 0 := by
    have h := heven 1
    rw [pow_one, neg_one_smul, neg_eq_iff_add_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  obtain ⟨D, hD⟩ := ParenthesizedDiagram.exists_presents
    (⟨K, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
  have h := D.comul_normalizedCombinatorialIntegral hΦ.component_zero h1 hsq
  rw [hD.normalized_eq_framedLinkIntegral hΦ h1 hsq] at h
  have e : framedLinkIntegral (⟨K, w⟩ : Knot.IntFramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) =
      finalFramedIntegral K w :=
    finalFramedIntegral_eq_of_isotopic_of_isMorse
      (framedLinkIntegral.morsePosition _).2.2 hK (framedLinkIntegral.morsePosition _).2.1.symm w
  rwa [e] at h

/-- The normalised integral of a Morse knot is group-like and begins with `1`. -/
theorem isComulSquare_finalFramedIntegral_mul_inverse
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} (hK : K.IsMorse) :
    ((finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0)) 0 :
        ChordDiagram.Space ℂ 1) = 1 ∧
      ChordDiagram.Space.Completed.IsComulSquare
        (finalFramedIntegral K 0 * Ring.inverse (finalFramedIntegral hump 0)) := by
  have h0 := finalFramedIntegral_apply_zero hump 0
  constructor
  · rw [ChordDiagram.Space.Completed.mul_apply_zero, finalFramedIntegral_apply_zero,
      ChordDiagram.Space.Completed.ringInverse_apply_zero h0, one_mul]
  · rw [ChordDiagram.Space.Completed.mul_eq_connectedSum]
    exact (isComulSquare_finalFramedIntegral hK 0).connectedSum
      ((isComulSquare_finalFramedIntegral Invariance.isMorse_hump 0).ringInverse h0) 0

end Kontsevich

end
