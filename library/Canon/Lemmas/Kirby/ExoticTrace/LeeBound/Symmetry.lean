/-
The canonical classes of the middle orientations of a cable have one level.
-/
import Canon.Lemmas.Diagram.CableNegative
import Canon.Lemmas.Diagram.PlaneNatural
import Canon.Lemmas.Diagram.PlaneReidemeister
import Canon.Lemmas.Kirby.ExoticTrace.CableLink.Parallels
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Movies
import Canon.Lemmas.Kirby.ExoticTrace.LeeBound.Reversal
import Canon.Lemmas.Knot.TubePoints
import Canon.Lemmas.Lee.CanonicalLevels
import Canon.Lemmas.LinkPoly.MortonCromwell.SphereMirror

/-!
# The symmetry of the parallels

Parallels of a knot at any configurations of distinct points of the disc are isotopic, so any two
choices of equally many reversed parallels give diagrams related by moves and a renumbering, and
reversing all components keeps the oriented state.  So in a cable of a diagram of a knot with
`2r + 1` copies the canonical classes of all the orientations with `r` or `r + 1` reversed copies
are of homological degree `0` and lie in the same terms of the filtration of Lee homology.  Their
colours at one arc of each component are as independent as they can be.

## Main results

* `Kirby.ExoticTrace.exists_canonical_levels_of_parallels`: the classes, for any code of parallels.
* `Kirby.ExoticTrace.exists_cable_canonical_levels`: those of a cable.
-/

open Set Diagram Diagram.PD KhovanovB
open scoped Manifold

noncomputable section

namespace Kirby.ExoticTrace

/-- Sets of equal size are carried onto each other by a permutation. -/
theorem exists_perm_comp_eq {ι : Type*} [Fintype ι] {ξ η : ι → Bool}
    (h : (Finset.univ.filter fun i => ξ i).card = (Finset.univ.filter fun i => η i).card) :
    ∃ π : Equiv.Perm ι, ∀ i, ξ (π i) = η i := by
  classical
  have hc : Fintype.card {i // η i = true} = Fintype.card {i // ξ i = true} := by
    rw [Fintype.card_subtype, Fintype.card_subtype, h]
  let e := Fintype.equivOfCardEq hc
  refine ⟨e.extendSubtype, fun i => ?_⟩
  cases hi : η i
  · exact Bool.eq_false_iff.2 (e.extendSubtype_not_mem i (by simp [hi]))
  · exact e.extendSubtype_mem i hi

/-- Signs on the middle sizes: `1` and the `2r + 1` signs are independent functions there. -/
theorem eq_zero_of_forall_middle_sum_eq_zero {ι : Type*} [Fintype ι] {r : ℕ}
    (hι : Fintype.card ι = 2 * r + 1) {c₀ : ℚ} {c : ι → ℚ}
    (h : ∀ ξ : ι → Bool, (Finset.univ.filter fun i => ξ i).card = r ∨
      (Finset.univ.filter fun i => ξ i).card = r + 1 →
      c₀ + ∑ i, (if ξ i then c i else -c i) = 0) :
    c₀ = 0 ∧ c = 0 := by
  classical
  have hc : ∀ a, c a = 0 := fun a => by
    obtain ⟨R, hR, hcard⟩ := Finset.exists_subset_card_eq (s := Finset.univ.erase a) (n := r) (by
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, hι]
      omega)
    have ha : a ∉ R := fun h' => (Finset.mem_erase.1 (hR h')).1 rfl
    have h1 := h (fun i => decide (i ∈ R)) (Or.inl (by simpa using hcard))
    have h2 := h (fun i => decide (i ∈ insert a R)) (Or.inr (by
      rw [show (Finset.univ.filter fun i => decide (i ∈ insert a R) = true) = insert a R by
        ext i
        simp, Finset.card_insert_of_notMem ha, hcard]))
    have hd : ∑ i, ((if decide (i ∈ insert a R) then c i else -c i) -
        if decide (i ∈ R) then c i else -c i) = 2 * c a := by
      rw [Finset.sum_eq_single a]
      · simp [ha]
        ring
      · intro i _ hi
        simp [hi]
      · simp
    rw [Finset.sum_sub_distrib] at hd
    linarith
  obtain ⟨R, -, hcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) (n := r) (by
    rw [Finset.card_univ, hι]
    omega)
  have h1 := h (fun i => decide (i ∈ R)) (Or.inl (by simpa using hcard))
  simp only [hc, neg_zero, ite_self, Finset.sum_const_zero, add_zero] at h1
  exact ⟨h1, funext hc⟩

/-- **The middle orientations of parallels.**  Let the code `Q` present a diagram of a link `N`
whose reversals are the parallels of the tube `T` at `2r + 1` points, mirrored, with all linking
numbers `l`, and be oriented with as many negative crossings as with `r` reversed parallels.
There are `2 * C(2r+1, r)` canonical classes of homological degree `0` that lie in the same terms
of the filtration, such that `1` and the signs of their colours at one arc of each component are
independent. -/
theorem exists_canonical_levels_of_parallels
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {r : ℕ} {q : Fin (2 * r + 1) → ℂ} (hq : Function.Injective q) {Q : PD} {oE : Q.Orientation}
    {D : PlaneDiagram (2 * r + 1)} {comp : Q.Dart → Fin (2 * r + 1)} {par : Q.Dart → ℝ}
    (hm : Q.IsMarking oE D comp par)
    {N : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (2 * r + 1)} {l : ℤ}
    (hlk : ∀ i j, i ≠ j → N.linkingNumber i j = l)
    (hL : ∀ (ε : Fin (2 * r + 1) → Bool)
      (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (2 * r + 1)),
      (∀ i t, (L i t : EuclideanSpace ℝ (Fin 4)) =
        Knot.sphereMirrorMap (T 0 (bif ε i then -t else t, q i))) →
      L.IsotopicB (N.reorient ε).toSphere ∧ (D.reorient ε).IsDiagramOf (N.reorient ε))
    (od : Q.Orientation)
    (hneg : ((Finset.univ.filter fun c => Q.sign od c = -1).card : ℤ) =
      (Finset.univ.filter fun c => Q.sign oE c = -1).card + 2 * l * r * (r + 1)) :
    ∃ S : Finset {x : EnhancedState Q // x.IsAlternating},
      S.card = 2 * Nat.choose (2 * r + 1) r ∧
      (∀ x ∈ S, leeCanonical Q.isPlanar x ∈ leeHomologyDegree Q od 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ m : ℤ,
        (leeCanonical Q.isPlanar x ∈ leeFiltration Q od m ↔
          leeCanonical Q.isPlanar y ∈ leeFiltration Q od m)) ∧
      ∀ f : Q.Component → Q.Edge, (∀ C, Q.edgeComponent (f C) = C) →
        ∀ (c₀ : ℚ) (c : Q.Component → ℚ),
          (∀ x ∈ S, c₀ + ∑ C, (if x.1.colour (f C) then c C else -c C) = 0) →
          c₀ = 0 ∧ c = 0 := by
  classical
  obtain ⟨L₀, hL₀⟩ := T.exists_constLink q hq
  have hmir : ∀ (ξ : Fin (2 * r + 1) → Bool) (l : Fin (2 * r + 1)) (t : ℝ),
      ((L₀.reorient ξ).sphereMirror l t : EuclideanSpace ℝ (Fin 4)) =
        Knot.sphereMirrorMap (T 0 (bif ξ l then -t else t, q l)) := fun ξ l t => by
    show Knot.sphereMirrorMap (L₀ l (Knot.Link.flip (ξ l) t) : EuclideanSpace ℝ (Fin 4)) = _
    rw [hL₀]
    rfl
  have hDN : D.IsDiagramOf N := by
    have h := (hL (fun _ => false) _ (hmir fun _ => false)).2
    rwa [Knot.Link.reorient_false, PlaneDiagram.reorient_false] at h
  choose oξ hoξ using hm.exists_orientation_reorient
  -- the negative crossings of the middle orientations
  have hnξ : ∀ ξ : Fin (2 * r + 1) → Bool, ((Finset.univ.filter fun i => ξ i).card = r ∨
      (Finset.univ.filter fun i => ξ i).card = r + 1) →
      (Finset.univ.filter fun c => Q.sign (oξ ξ) c = -1).card =
        (Finset.univ.filter fun c => Q.sign od c = -1).card :=
    fun ξ hξ => by
    have h := hm.card_negative_reorient_of_linkingNumber hDN (δ := fun _ => false)
      (l := l) (fun i j hij => by rw [hlk i j hij, if_pos rfl]) (hoξ ξ)
    simp only [Bool.false_bne, Bool.false_eq_true, Finset.filter_false, Finset.card_empty] at h
    refine Nat.cast_injective (R := ℤ) (h.trans ?_)
    rw [hneg]
    rcases hξ with hξ | hξ <;> rw [hξ] <;> push_cast <;> ring
  -- the states
  obtain ⟨e, he⟩ := hm.exists_componentEquiv
  obtain ⟨x₀, hx₀⟩ := exists_isAlternating_orientedState Q.isPlanar oE
  choose x hx using fun ξ : Fin (2 * r + 1) → Bool => exists_altDiff_eq
    Q.isNumbering_edgeComponent
    x₀ (fun C => bif ξ (e C) then (1 : ZMod 2) else 0)
  have hinj : Function.Injective x := by
    intro ξ η h
    funext i
    have h1 := congrFun ((hx ξ).symm.trans ((congrArg _ h).trans (hx η))) (e.symm i)
    simp only [Equiv.apply_symm_apply] at h1
    revert h1
    cases ξ i <;> cases η i <;> decide
  have hstate : ∀ ξ, (x ξ).1.state =
      Q.orientedState (oξ ξ) := fun ξ => by
    funext c
    rw [EnhancedState.IsAlternating.state_eq_bne_altDiff x₀ (x ξ) c, hx₀,
      orientedState_eq_bne_of_out_eq (hoξ ξ) c, hx ξ]
    simp only [he]
    cases ξ (comp (c, 0)) <;> cases ξ (comp (c, 1)) <;> rfl
  have hnot : ∀ ξ, (x (fun i => !ξ i)).1.state =
      Q.orientedState (oξ ξ) := fun ξ => by
    rw [hstate]
    funext c
    rw [orientedState_eq_bne_of_out_eq (ε := fun i => !ξ i) (comp := comp) (o := oE) (hoξ _) c,
      orientedState_eq_bne_of_out_eq (hoξ ξ) c]
    cases ξ (comp (c, 0)) <;> cases ξ (comp (c, 1)) <;> rfl
  let A : Finset (Fin (2 * r + 1) → Bool) := middleReversals r fun _ => false
  have hA : ∀ {ξ}, ξ ∈ A ↔ (Finset.univ.filter fun i => ξ i).card = r ∨
      (Finset.univ.filter fun i => ξ i).card = r + 1 := by
    simp [A, middleReversals]
  -- a representative with `r` reversed copies on the same state
  have hrep : ∀ ξ ∈ A, ∃ η : Fin (2 * r + 1) → Bool, (Finset.univ.filter fun i => η i).card = r ∧
      (x ξ).1.state = Q.orientedState (oξ η) := fun ξ hξ => by
    rcases hA.1 hξ with h | h
    · exact ⟨ξ, h, hstate ξ⟩
    · refine ⟨fun i => !ξ i, ?_, ?_⟩
      · have : (Finset.univ.filter fun i => !ξ i) = (Finset.univ.filter fun i => ξ i)ᶜ := by
          ext i
          simp
        rw [this, Finset.card_compl, h, Fintype.card_fin]
        omega
      · simpa using hnot fun i => !ξ i
  -- any two representatives are related by moves
  have hmoves : ∀ ξ η : Fin (2 * r + 1) → Bool,
      (Finset.univ.filter fun i => ξ i).card = (Finset.univ.filter fun i => η i).card →
      ∃ π : Equiv.Perm (Fin (2 * r + 1)),
        ((D.reorient ξ).reindex π).NumberedEquivalentWithin Set.univ (D.reorient η) := by
    intro ξ η h
    obtain ⟨π, hπ⟩ := exists_perm_comp_eq h
    refine ⟨π, ?_⟩
    obtain ⟨hξi, hξd⟩ := hL ξ _ (hmir ξ)
    obtain ⟨hηi, hηd⟩ := hL η _ (hmir η)
    have hc : (L₀.reindex π).IsotopicB L₀ :=
      T.isotopic_constLinks (a := q ∘ π) (hq.comp π.injective) hq
        (fun j t => hL₀ (π j) t) hL₀
    have h1 : ((L₀.reorient ξ).sphereMirror.reindex π).IsotopicB (L₀.reorient η).sphereMirror := by
      have h2 := LinkPoly.MortonCromwell.isotopic_sphereMirror (hc.reorient η)
      rw [Knot.Link.reindex_reorient] at h2
      rwa [show (fun i => η (π.symm i)) = ξ from funext fun i => by
        rw [← hπ, Equiv.apply_symm_apply]] at h2
    have h3 := ((hξi.reindex π).symm.trans h1).trans hηi
    rw [← Knot.Link.toSphere_reindex] at h3
    obtain ⟨M, hM, hDM⟩ := hξd.reindex π
    obtain ⟨M', hM', hDM'⟩ := hηd
    exact Diagram.numberedEquivalent_of_isotopic hDM hDM'
      ((hM.symm.trans (Knot.Link.isotopic_of_isotopic_toSphere h3)).trans hM')
  refine ⟨A.image x, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, card_middleReversals]
  · simp only [Finset.mem_image]
    rintro _ ⟨ξ, hξ, rfl⟩
    refine (mem_leeHomologyDegree_iff od 0 _).2 ⟨⟨leeCanonicalCycle (x ξ).1,
      leeDifferential_leeCanonicalCycle Q.isPlanar (x ξ).2⟩,
      fun y hy => ?_,
      (leeCanonical_eq_mk Q.isPlanar (x ξ)).symm⟩
    rw [leeCanonicalCycle_height _ y hy, sub_eq_zero, ← hnξ ξ (hA.1 hξ)]
    unfold EnhancedState.height
    congr 2
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [congrFun (hstate ξ) c, sign_eq_ite_orientedState (oξ ξ) c]
    cases Q.orientedState (oξ ξ) c <;> simp
  · simp only [Finset.mem_image]
    rintro _ ⟨ξ, hξ, rfl⟩ _ ⟨η, hη, rfl⟩ m
    obtain ⟨ξ', hξ', hsξ⟩ := hrep ξ hξ
    obtain ⟨η', hη', hsη⟩ := hrep η hη
    obtain ⟨π, hπ⟩ := hmoves ξ' η' (hξ'.trans hη'.symm)
    have h := leeCanonical_mem_leeFiltration_iff_of_numberedEquivalent
      (Diagram.PD.Presents.reindex ⟨comp, _, hm.reorient ξ' (hoξ ξ')⟩ π)
      ⟨comp, _, hm.reorient η' (hoξ η')⟩ hπ (x ξ) hsξ (x η) hsη m
    rwa [leeFiltration_congr (hnξ ξ' (Or.inl hξ')), leeFiltration_congr (hnξ η' (Or.inl hη'))]
      at h
  · intro f hf c₀ c hsum
    have hcol : ∀ ξ C, (x ξ).1.colour (f C) = (x₀.1.colour (f C) != ξ (e C)) := fun ξ C => by
      have h := altDiff_comp Q.isNumbering_edgeComponent x₀ (x ξ) (f C)
      rw [hx ξ, hf] at h
      revert h
      cases x₀.1.colour (f C) <;> cases (x ξ).1.colour (f C) <;> cases hξ : ξ (e C) <;>
        simp [hξ]
    have hz := eq_zero_of_forall_middle_sum_eq_zero (Fintype.card_fin (2 * r + 1)) (c₀ := c₀)
      (c := fun i => if x₀.1.colour (f (e.symm i)) then -c (e.symm i) else c (e.symm i))
      fun ξ hξ => by
        refine (congrArg (c₀ + ·) ?_).trans (hsum _ (Finset.mem_image_of_mem x (hA.2 hξ)))
        refine Fintype.sum_equiv e.symm _ _ fun i => ?_
        rw [hcol, e.apply_symm_apply]
        cases x₀.1.colour (f (e.symm i)) <;> cases ξ i <;> simp
    refine ⟨hz.1, funext fun C => ?_⟩
    have h := congrFun hz.2 (e C)
    simp only [Equiv.symm_apply_apply, Pi.zero_apply] at h
    split_ifs at h
    · exact neg_eq_zero.1 h
    · exact h

/-- **The middle orientations of a cable.**  Let the parallel of the tube `T` link the knot as
many times as minus the writhe of the diagram `P` of the mirror image.  In the cable of `P` with
`2r + 1` copies, oriented with as many negative crossings as with `r` reversed copies, there are
`2 * C(2r+1, r)` canonical classes of homological degree `0` that lie in the same terms of the
filtration, such that `1` and the signs of their colours at one arc of each component are
independent. -/
theorem exists_cable_canonical_levels
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (T : Knot.Tube K)
    {P : PD} {o : P.Orientation} (hP : P.IsDiagramOfSphere o K.sphereMirror)
    (hw : P.writhe o = -(T.corePair 0).sphereLinkingNumber 0 1) (r : ℕ)
    (od : (P.cable fun _ => 2 * r + 1).Orientation)
    (hneg : ((Finset.univ.filter fun c => (P.cable fun _ => 2 * r + 1).sign od c = -1).card : ℤ) =
      (2 * r + 1) ^ 2 * (Finset.univ.filter fun c => P.sign o c = -1).card +
        2 * P.writhe o * r * (r + 1)) :
    ∃ S : Finset {x : EnhancedState (P.cable fun _ => 2 * r + 1) // x.IsAlternating},
      S.card = 2 * Nat.choose (2 * r + 1) r ∧
      (∀ x ∈ S, leeCanonical (P.cable fun _ => 2 * r + 1).isPlanar x ∈
        leeHomologyDegree (P.cable fun _ => 2 * r + 1) od 0) ∧
      (∀ x ∈ S, ∀ y ∈ S, ∀ m : ℤ,
        (leeCanonical (P.cable fun _ => 2 * r + 1).isPlanar x ∈
            leeFiltration (P.cable fun _ => 2 * r + 1) od m ↔
          leeCanonical (P.cable fun _ => 2 * r + 1).isPlanar y ∈
            leeFiltration (P.cable fun _ => 2 * r + 1) od m)) ∧
      ∀ f : (P.cable fun _ => 2 * r + 1).Component → (P.cable fun _ => 2 * r + 1).Edge,
        (∀ C, (P.cable fun _ => 2 * r + 1).edgeComponent (f C) = C) →
        ∀ (c₀ : ℚ) (c : (P.cable fun _ => 2 * r + 1).Component → ℚ),
          (∀ x ∈ S, c₀ + ∑ C, (if x.1.colour (f C) then c C else -c C) = 0) →
          c₀ = 0 ∧ c = 0 := by
  obtain ⟨q, oE, D, comp, par, N, hq, hlk, hoE, hm, hL⟩ :=
    exists_cable_of_parallels T hP hw (2 * r + 1)
  refine exists_canonical_levels_of_parallels T hq hm hlk hL od ?_
  rw [hneg, P.card_negative_cable_const o _ oE hoE, hw]
  push_cast
  ring

end Kirby.ExoticTrace

end
