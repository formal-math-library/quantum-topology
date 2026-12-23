/-
Values and first properties of the orientation-reversal maps of chord diagrams on circles.
-/
import Canon.Published2.ChordReversal
import Canon.Lemmas.ChordDiagram.Deframe
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.ChordDiagram.Product
import Canon.Lemmas.FurtherTheory.ReverseCircles
import Canon.Lemmas.Jacobi.CodeDiagram.ChordSpace
import Canon.Lemmas.Jacobi.SupportReversal
import Canon.Lemmas.StrandChord.GlueSupport
import Canon.StrandChord.SignChange

/-!
# Orientation reversal of chord diagrams

The orientation-reversal maps respect the four-term relations and the one-term relations, so their
values are read off from Gauss codes. They are involutions, the reversals of two sets of circles
compose, and the degree is kept.

## Main results

* `Published2.ChordReversal.diagram_mk`, `reversal_of`, `reversal_of_mk`,
  `reducedReversal_toReduced`: the values.
* `Published2.ChordReversal.reversal_reversal`: the composite of two reversals.
-/

noncomputable section

namespace Published2.ChordReversal

open ChordDiagram FurtherTheory.ReverseCircles

variable (R : Type*) [CommRing R] {k : ℕ} (s : Finset (Fin k))

/-- The Gauss code `w` with the words of the circles in `s` read backwards. -/
abbrev reverseOn (w : Fin k → List ℕ) : Fin k → List ℕ :=
  fun c => if c ∈ s then (w c).reverse else w c

/-- The words read backwards form a Gauss code. -/
theorem isCode_reverse {w : Fin k → List ℕ} (hw : IsCode w) : IsCode (reverseOn s w) :=
  isCode_of_perm (fun c => by unfold reverseOn; split_ifs <;> simp) hw

/-- The circles in `s` as a function with values in the truth values. -/
theorem reverseWords_decide (w : Fin k → List ℕ) :
    reverseWords (fun c => decide (c ∈ s)) w = reverseOn s w :=
  funext fun c => by simp only [reverseWords, decide_eq_true_eq]

/-- The reversed diagram is read off from any Gauss code of the diagram. -/
theorem diagram_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    diagram s (OnCircles.mk w hw) = OnCircles.mk (reverseOn s w) (isCode_reverse s hw) := by
  have h := Classical.choose_spec (OnCircles.mk w hw).2
  obtain ⟨r, f, hf, hc⟩ := (OnCircles.mk_eq_mk_iff hw h.1).1 (Subtype.ext h.2)
  have hrot : IsCode (reverseOn s fun c => (w c).rotate (r c)) := isCode_reverse s (hw.rotate r)
  have hmem : ∀ a, a ∈ flat (reverseOn s fun c => (w c).rotate (r c)) ↔ a ∈ flat w := fun a => by
    simp only [mem_flat]
    refine exists_congr fun c => ?_
    by_cases hcs : c ∈ s <;> simp [reverseOn, hcs]
  have h1 : (fun c => if c ∈ s then (Classical.choose (OnCircles.mk w hw).2 c).reverse else
      Classical.choose (OnCircles.mk w hw).2 c) =
        fun c => (reverseOn s (fun c => (w c).rotate (r c)) c).map f := by
    funext c
    by_cases hcs : c ∈ s <;> simp only [reverseOn, hcs, if_true, if_false, hc c, List.map_reverse]
  have h2 := OnCircles.mk_map hrot f fun a ha b hb => hf a ((hmem a).1 ha) b ((hmem b).1 hb)
  have h3 := OnCircles.mk_eq_of_isRotated (isCode_reverse s hw) hrot fun c => by
    by_cases hcs : c ∈ s
    · simp only [reverseOn, if_pos hcs]
      exact List.IsRotated.reverse ⟨r c, rfl⟩
    · simp only [reverseOn, if_neg hcs]
      exact ⟨r c, rfl⟩
  rw [← h3, ← h2]
  exact Subtype.ext (congrArg codes h1)

/-- The number of the ends of chords on the circles in `s` is read off from any Gauss code. -/
theorem sup_length_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    ((OnCircles.mk w hw).1.sup fun w => ∑ c ∈ s, (w c).length) = ∑ c ∈ s, (w c).length := by
  have h : ∀ v ∈ codes w, ∑ c ∈ s, (v c).length = ∑ c ∈ s, (w c).length := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_codes.1 hv
    exact Finset.sum_congr rfl fun c _ => by rw [length_standardize, (hu c).perm.length_eq]
  exact (Finset.sup_congr rfl h).trans (Finset.sup_const ⟨_, standardize_mem_codes w⟩ _)

/-- The linear combinations of chord diagrams reversed with signs, as a map that respects the
four-term relations. -/
theorem exists_reversal : ∃ S : Space R k →ₗ[R] Space R k, ∀ D : OnCircles k,
    S (Space.of R D) =
      (-1 : R) ^ (D.1.sup fun w => ∑ c ∈ s, (w c).length) • Space.of R (diagram s D) := by
  obtain ⟨S, hS⟩ := exists_reverse (fun c => decide (c ∈ s)) R
  refine ⟨S, fun D => ?_⟩
  obtain ⟨w, hw, rfl⟩ := D.exists_mk
  have h := hS w hw
  rw [reverseWords_decide, Space.ofWords_of_isCode R hw,
    Space.ofWords_of_isCode R (isCode_reverse s hw)] at h
  rw [h, sup_length_mk, diagram_mk]
  simp only [feetOn, decide_eq_true_eq, Finset.sum_ite_mem, Finset.univ_inter]

/-- The reversal on the class of a chord diagram. -/
theorem reversal_of (D : OnCircles k) : reversal R s (Space.of R D) =
    (-1 : R) ^ (D.1.sup fun w => ∑ c ∈ s, (w c).length) • Space.of R (diagram s D) := by
  obtain ⟨S, hS⟩ := exists_reversal R s
  have h : Finsupp.linearCombination R (fun D : OnCircles k =>
      (-1 : R) ^ (D.1.sup fun w => ∑ c ∈ s, (w c).length) • Space.of R (diagram s D)) =
        S ∘ₗ Space.mkQ R k := by
    refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
    rw [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
    exact (hS D).symm
  have h4 : fourTerm R k ≤ LinearMap.ker (S ∘ₗ Space.mkQ R k) := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, (Space.mkQ_eq_zero_iff R).2 hx, map_zero]
  refine (LinearMap.liftQOrZero_mk (h ▸ h4) _).trans ?_
  rw [Finsupp.linearCombination_single, one_smul]

/-- The reversal on the class of the diagram of a Gauss code. -/
theorem reversal_of_mk {w : Fin k → List ℕ} (hw : IsCode w) :
    reversal R s (Space.of R (OnCircles.mk w hw)) = (-1 : R) ^ (∑ c ∈ s, (w c).length) •
      Space.of R (OnCircles.mk (reverseOn s w) (isCode_reverse s hw)) := by
  rw [reversal_of, sup_length_mk, diagram_mk]

/-- A diagram with an isolated chord still has one when circles are reversed. -/
theorem hasIsolatedChord_diagram {D : OnCircles k} (hD : D.HasIsolatedChord) :
    (diagram s D).HasIsolatedChord := by
  obtain ⟨w, hwD, c, a, u, t, hc, hu⟩ := OnCircles.hasIsolatedChord_iff_exists.1 hD
  obtain ⟨hw, rfl⟩ := OnCircles.exists_mk_of_mem hwD
  rw [diagram_mk]
  by_cases hcs : c ∈ s
  · refine OnCircles.hasIsolatedChord_mk_of_isRotated _ (c := c) (a := a) (s := u.reverse)
      (v := t.reverse) ?_ fun x hx => by rw [List.count_reverse]; exact hu x (List.mem_reverse.1 hx)
    have h : reverseOn s w c = t.reverse ++ a :: (u.reverse ++ [a]) := by
      simp only [reverseOn, if_pos hcs, hc, List.reverse_cons, List.reverse_append,
        List.append_assoc, List.cons_append, List.nil_append]
    rw [h]
    refine List.isRotated_append.trans ?_
    simp only [List.cons_append, List.append_assoc, List.nil_append]
    exact List.IsRotated.refl _
  · refine OnCircles.hasIsolatedChord_mk_of_isRotated _ (c := c) (a := a) (s := u) (v := t) ?_ hu
    simp only [reverseOn, if_neg hcs, hc]
    exact List.IsRotated.refl _

/-- The reversal of unframed chord diagrams is induced by the reversal of chord diagrams. -/
theorem reducedReversal_toReduced (x : Space R k) :
    reducedReversal R s (Space.toReduced R k x) = Space.toReduced R k (reversal R s x) := by
  set F := Finsupp.linearCombination R fun D : OnCircles k =>
    (-1 : R) ^ (D.1.sup fun w => ∑ c ∈ s, (w c).length) • ReducedSpace.of R (diagram s D) with hF
  have h : F = Space.toReduced R k ∘ₗ reversal R s ∘ₗ Space.mkQ R k := by
    refine Finsupp.lhom_ext' fun D => LinearMap.ext_ring ?_
    rw [hF, LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single, one_smul]
    refine Eq.trans ?_ (congrArg (Space.toReduced R k) (reversal_of R s D)).symm
    rw [map_smul, Space.toReduced_of]
  have hker : fourTerm R k ⊔ oneTerm R k ≤ LinearMap.ker F := by
    refine sup_le (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · rw [h, LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.comp_apply,
        (Space.mkQ_eq_zero_iff R).2 hx, map_zero, map_zero]
    · rintro _ ⟨D, hD, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hF, Finsupp.linearCombination_single,
        ReducedSpace.of_eq_zero_of_hasIsolatedChord R (hasIsolatedChord_diagram s hD), smul_zero,
        smul_zero]
  have h2 : reducedReversal R s ∘ₗ Space.toReduced R k = Space.toReduced R k ∘ₗ reversal R s := by
    refine Space.hom_ext fun D => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Space.toReduced_of]
    exact (LinearMap.liftQOrZero_mk hker _).trans (LinearMap.congr_fun h _)
  exact LinearMap.congr_fun h2 x

/-- Reading words backwards keeps their lengths. -/
theorem length_reverseOn (w : Fin k → List ℕ) (c : Fin k) :
    (reverseOn s w c).length = (w c).length := by
  by_cases hc : c ∈ s <;> simp [reverseOn, hc]

/-- The reversal keeps the number of chords. -/
theorem reversal_mem_degree {n : ℕ} {x : Space R k} (hx : x ∈ Space.degree R k n) :
    reversal R s x ∈ Space.degree R k n := by
  have h : Space.degree R k n ≤ (Space.degree R k n).comap (reversal R s) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨D, hD, rfl⟩
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hD : (OnCircles.mk w hw).order = n := hD
    rw [SetLike.mem_coe, Submodule.mem_comap, reversal_of_mk]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ?_, rfl⟩)
    rw [Set.mem_ofPred_eq, ← hD, OnCircles.order_mk, OnCircles.order_mk]
    simp only [length_reverseOn]
  exact h hx

/-- The sign of a set of circles as a product over all circles. -/
theorem sign_eq_prod (l : Fin k → ℕ) :
    (-1 : R) ^ (∑ c ∈ s, l c) = ∏ c, if c ∈ s then (-1) ^ l c else 1 := by
  rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_ite_mem, Finset.univ_inter]

/-- The composite of the reversals of two sets of circles is the reversal of the circles that lie in
exactly one of the sets. -/
theorem reversal_reversal (t : Finset (Fin k)) (x : Space R k) :
    reversal R s (reversal R t x) = reversal R (symmDiff s t) x := by
  have h : reversal R s ∘ₗ reversal R t = reversal R (symmDiff s t) := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have h1 : reverseOn s (reverseOn t w) = reverseOn (symmDiff s t) w := by
      funext c
      by_cases hs : c ∈ s <;> by_cases ht : c ∈ t <;> simp [reverseOn, Finset.mem_symmDiff, hs, ht]
    rw [LinearMap.comp_apply, reversal_of_mk, map_smul, reversal_of_mk, reversal_of_mk, smul_smul]
    simp only [h1, length_reverseOn]
    congr 1
    rw [sign_eq_prod, sign_eq_prod, sign_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun c _ => ?_
    by_cases hs : c ∈ s <;> by_cases ht : c ∈ t <;> simp [Finset.mem_symmDiff, hs, ht, ← mul_pow]
  exact LinearMap.congr_fun h x

/-- The reversal on the class of a Gauss code. -/
theorem reversal_ofWords {w : Fin k → List ℕ} (hw : IsCode w) :
    reversal R s (Space.ofWords R w) =
      (-1 : R) ^ (∑ c ∈ s, (w c).length) • Space.ofWords R (reverseOn s w) := by
  rw [Space.ofWords_of_isCode R hw, reversal_of_mk, Space.ofWords_of_isCode R (isCode_reverse _ hw)]

open StrandChord in
/-- When each of `k` lines is closed up to a circle, the sign-change operation of a line becomes the
reversal of its circle. -/
theorem closures_signChange (c : Fin k) (x : LinesAlgebra R k) :
    ChordAlgebra.closures R id (fun i => [i]) (signChange R k c x) =
      reversal R {c} (ChordAlgebra.closures R id (fun i => [i]) x) := by
  have h := closures_turn_reverse R (comp := id) (o := fun i => [i]) (o' := fun i => [i])
    (fun s i => List.mem_singleton) (fun i => List.nodup_singleton i) (fun i => decide (i = c))
    (fun i => by split_ifs <;> exact List.IsRotated.refl _) (r := fun _ => false)
    (r' := fun i => decide (i = c)) (fun s => (Bool.false_xor _).symm) (S := reversal R {c})
    (fun w hw => ?_) x
  · rw [ChordAlgebra.glue_self R (fun _ => 0) x] at h
    exact (LinearMap.congr_fun (ChordAlgebra.liftLinear_turnLine R c) x).symm ▸ h
  · rw [reversal_ofWords R {c} hw]
    simp only [feetOn, decide_eq_true_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_singleton]
    congr 2
    funext d
    simp only [reverseOn, reverseWords, Finset.mem_singleton, decide_eq_true_eq]

open Jacobi in
/-- The reversal of one circle is the orientation-reversal map of Jacobi diagrams. -/
theorem ofChordSpace_reversal (c : Fin k) (x : Space R k) :
    SupportSpace.ofChordSpace R k (reversal R {c} x) =
      SupportSpace.reversal R (fun _ => true) c (SupportSpace.ofChordSpace R k x) := by
  have h : SupportSpace.ofChordSpace R k ∘ₗ reversal R {c} =
      SupportSpace.reversal R (fun _ => true) c ∘ₗ SupportSpace.ofChordSpace R k := by
    refine Space.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    set ls : Fin k → List (Σ c : Fin k, Fin (w c).length) := fun d =>
      if d = c then (codePlaces w d).reverse else codePlaces w d with hls
    have hmem : ∀ d p, p ∈ ls d ↔ p ∈ codePlaces w d := fun d p => by
      simp only [hls]
      split_ifs
      · exact List.mem_reverse
      · rfl
    have hnd : ∀ d, (ls d).Nodup := fun d => by
      simp only [hls]
      split_ifs
      · exact List.nodup_reverse.2 (codePlaces_nodup w d)
      · exact codePlaces_nodup w d
    have hdj : ∀ d e, d ≠ e → (ls d).Disjoint (ls e) := fun d e hde p hp hp' =>
      codePlaces_disjoint w d e hde ((hmem d p).1 hp) ((hmem e p).1 hp')
    have hcov : ∀ p, ∃ d, p ∈ ls d := fun p => ⟨p.1, (hmem _ _).2 (mem_codePlaces.2 rfl)⟩
    have hword : (fun d => (ls d).map (placeLetter w)) = reverseOn {c} w := by
      funext d
      simp only [hls, reverseOn, Finset.mem_singleton]
      split_ifs
      · rw [List.map_reverse, map_placeLetter_codePlaces]
      · rw [map_placeLetter_codePlaces]
    have hv : IsCode fun d => (ls d).map (placeLetter w) := hword ▸ isCode_reverse _ hw
    have h3 := pairingFamily_iso_codeTangle (codePartner_involutive hw) (codePartner_ne hw)
      ls hnd hdj hcov (placeLetter w) (fun x => ((codePartner_spec hw x _).1 rfl).2) hv
      (skeletonKinds fun _ : Fin k => true)
    have h4 : SupportSpace.of R (fun _ : Fin k => true) (ListedDiagram.ofCode _ hv) =
        SupportSpace.of R _ ((ListedDiagram.ofCode w hw).reverseAt c) := by
      rw [← SupportSpace.ofTangle_of_codeTangle R hv]
      exact (congrArg _ (TangleSpace.of_iso h3)).trans (SupportSpace.ofTangle_of _)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, reversal_of_mk, map_smul,
      SupportSpace.ofChordSpace_of, SupportSpace.ofChordSpace_of, SupportSpace.chordClass_mk,
      SupportSpace.chordClass_mk, SupportSpace.reversal_of, ← h4, Finset.sum_singleton]
    simp only [hword]
    exact congrArg (fun m => (-1 : R) ^ m • _) (length_codePlaces w c).symm
  exact LinearMap.congr_fun h x

end Published2.ChordReversal

end
