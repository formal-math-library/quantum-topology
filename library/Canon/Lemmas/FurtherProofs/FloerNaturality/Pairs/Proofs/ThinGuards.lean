/-
The circles of a thin triple on the torus are guarded.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Pairs.Proofs.TorusGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.MultiNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.SpinReferences.Proofs.MultiLifts
import Canon.Lemmas.FurtherProofs.NeckTriangles.Classes.Proofs.ThinAdmissible

/-!
# Guards for thin triples

The circles of a thin triple are guarded, since the torus with these circles is admissible.  So are
some of them, in any order, and circles that a homeomorphism with the puncture at rest carries to
them.

## Main results

* `FurtherProofs.FloerNaturality.IsThinSystem.areTorusGuarded`: thin triples.
* `FurtherProofs.FloerNaturality.areTorusGuarded_pair`: the coordinate circles.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab FloerAnalysis.Isotopy
open Manifold3 FurtherProofs.NeckTriangles
open scoped Real

noncomputable section

namespace FurtherProofs.FloerNaturality

namespace AreTorusGuarded

variable {N n : ℕ} {δ δ' : Fin N → Circle → AngleTorus}

/-- Some of guarded circles are guarded, in any order. -/
theorem comp (h : AreTorusGuarded δ) {e : Fin n → Fin N} (he : Injective e) :
    AreTorusGuarded (δ ∘ e) := by
  obtain ⟨G, hG, h⟩ := h
  refine ⟨G ∘ e, fun i => hG (e i), fun v L hL hmin => ?_⟩
  have hs : ∀ y, ∑ a, ((extend e v 0 a : ℤ) : ℝ) * G a y = ∑ i, v i * (G ∘ e) i y := fun y =>
    (Fintype.sum_of_injective e he _ _ (fun a ha => by
      rw [extend_apply' _ _ _ ha, Pi.zero_apply, Int.cast_zero, zero_mul]) fun i => by
        rw [he.extend_apply]
        rfl).symm
  have h0 := h (extend e v 0) L (fun y => (hL y).trans (by rw [hs])) fun y hy => by
    rw [hs, hs]
    exact hmin y fun h' =>
      hy ((iUnion_subset fun i => subset_iUnion (fun a => range (δ a)) (e i)) h')
  exact funext fun i => by
    rw [← he.extend_apply v 0 i, h0]
    rfl

/-- Circles are guarded if a homeomorphism with the puncture at rest carries them to guarded
ones. -/
theorem of_image (h : AreTorusGuarded δ') {ρ : AngleTorus ≃ₜ AngleTorus}
    (hρ : ρ torusCenter = torusCenter) (hδ : ∀ i, ρ '' range (δ i) = range (δ' i)) :
    AreTorusGuarded δ := by
  obtain ⟨G, hG, h⟩ := h
  refine ⟨fun i => G i ∘ ρ, fun i => ?_, fun v L hL hmin => ?_⟩
  · have := (hG i).comp_homeomorph ρ
    rwa [← hδ i, preimage_image_eq _ ρ.injective] at this
  · have hρ' : ρ.symm torusCenter = torusCenter := by rw [ρ.symm_apply_eq, hρ]
    refine h v (L.comp ρ.symm) (fun y => ?_) fun y hy => ?_
    · simpa using hL (ρ.symm y)
    · have := hmin (ρ.symm y) fun h' => hy ?_
      · simpa [hρ, hρ'] using this
      · obtain ⟨i, hi⟩ := mem_iUnion.1 h'
        exact mem_iUnion.2 ⟨i, hδ i ▸ ⟨_, hi, ρ.apply_symm_apply y⟩⟩

end AreTorusGuarded

variable {h R : ℝ} {q : Fin 3 → ℂ}

/-- **The circles of a thin triple are guarded.** -/
theorem areTorusGuarded_thinTriple (h0 : 0 < h) (h1 : h ≤ 1 / 8) (hq : IsThinMarking h q R) :
    AreTorusGuarded (thinTriple h) := by
  set M := thinDiagram h0 h1 hq
  have hM : AreFamilies (M.pair 0 1 (by decide)) M.curve := by
    refine ⟨by norm_num, fun i => ?_, M.transverse, fun _ _ _ => circleSet_inter_eq_empty _⟩
    obtain ⟨j, hj⟩ := exists_ne i
    obtain ⟨a, b, c, d⟩ := isDiagramFamily_upper (M.pair j i hj)
    exact ⟨a, b, c, d⟩
  choose F hF using fun i => exists_cutFamily_of_circles (hM.isDiagramFamily i).isSmoothEmbedding
    (hM.isDiagramFamily i).disjoint
  have hFu : ∀ i, (F i).union = circleSet (M.curve i) := fun i => iUnion_congr (hF i)
  refine ⟨fun i => (F i).cut 0, fun i => hF i 0 ▸ (F i).isCut 0, fun v L hL hmin => ?_⟩
  have hcombo : ∀ i x, (F i).combo (fun _ => v i) x = v i * (F i).cut 0 x := fun i x =>
    Fin.sum_univ_one _
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1
    (show ((L torusCenter - ∑ a, v a * (F a).cut 0 torusCenter : ℝ) : AddCircle (1 : ℝ)) = 0 by
      rw [AddCircle.coe_sub, hL, sub_self])
  have hk0 : ((k : ℝ) : AddCircle (1 : ℝ)) = 0 := (AddCircle.coe_eq_zero_iff _).2 ⟨k, by simp⟩
  let u : (Fin 3 → Fin 1 → ℤ) × C(AngleTorus, ℝ) :=
    (fun i _ => v i, L - ContinuousMap.const _ (k : ℝ))
  have hval : ∀ x, cutValue F x u = L x - k - ∑ a, v a * (F a).cut 0 x := fun x =>
    congrArg (L x - k - ·) (Finset.sum_congr rfl fun i _ => hcombo i x)
  have hu : u ∈ cutLifts F (M.w 0) := by
    refine mem_cutLifts.2 ⟨?_, ?_⟩
    · ext x
      rw [realClass_apply, cutClass_apply]
      show ((L x - k : ℝ) : AddCircle (1 : ℝ)) = ((∑ a, (F a).combo (fun _ => v a) x : ℝ) : _)
      rw [AddCircle.coe_sub, hL, hk0, sub_zero]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => (hcombo i x).symm)
    · rw [hval]
      change L torusCenter - k - ∑ a, v a * (F a).cut 0 torusCenter = 0
      rw [zsmul_one] at hk
      linarith
  obtain ⟨φ, hφ, hv⟩ := hM.exists_isMultiPeriodicDomain (m := (0 : Fin 1)) rfl hFu hu
  have h0 := hM.eq_zero_of_cutValue (q := u) hF fun x hx => by
    rw [hv]
    by_contra hne
    obtain ⟨-, y, hy, hlt⟩ := isAdmissible_thinDiagram h0 h1 hq φ hφ
      ⟨x, hx, fun h => hne (by rw [h, Int.cast_zero])⟩
    have := hmin y fun h' => hy (by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h'
      exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨0, hi⟩⟩)
    rw [← Int.cast_lt (R := ℝ), ← hv, hval, Int.cast_zero] at hlt
    rw [zsmul_one] at hk
    linarith
  exact funext fun i => congrFun (congrFun h0 i) 0

/-- **Thin triples are guarded**, in any order. -/
theorem IsThinSystem.areTorusGuarded {δ : Fin 3 → Circle → AngleTorus} {e : Fin 3 → Fin 3}
    (h : IsThinSystem δ e) (he : Injective e) : AreTorusGuarded δ := by
  obtain ⟨T, ρ, hT, hρ, hδ⟩ := h
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := hT.exists_eq
  have hg : AreTorusGuarded (δ ∘ e) := (areTorusGuarded_thinTriple h0 h1 hq).of_image
    (ρ := ρ.toHomeomorph) (hρ _ (torusCoordinates.point_mem 0)) hδ
  obtain ⟨e', he'⟩ := he.bijective_of_finite.surjective.hasRightInverse
  simpa only [comp_assoc, he'.id, comp_id] using hg.comp he'.injective

/-- **The coordinate circles are guarded.** -/
theorem areTorusGuarded_pair : AreTorusGuarded ![torusLower, torusUpper] := by
  have hpi := Real.pi_pos
  obtain ⟨R, hR⟩ := (eventually_isThinMarking (h := 1 / 8) (s := 1 / 2) (by norm_num)
    (x := ![-(π / 4), π / 4, π]) ⟨by simp; linarith, by simp; linarith⟩
    ⟨by simp; linarith, by simp; linarith⟩ ⟨by simp; linarith, by simp; linarith⟩
    ⟨by norm_num, by norm_num⟩).exists
  have e : thinTriple (1 / 8) ∘ ![0, 2] = ![torusLower, torusUpper] :=
    funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  exact e ▸ (areTorusGuarded_thinTriple (by norm_num) le_rfl hR).comp (by decide)

end FurtherProofs.FloerNaturality

end
