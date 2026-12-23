/-
Hamiltonian isotopy is an equivalence relation.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Constant
import Canon.Lemmas.FurtherProofs.SeidelSmith.Hamiltonian.Symplectomorphism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Hamiltonian isotopy as a relation

Hamiltonian flows are reversed and, after a change of time, performed one after the other.  So
Hamiltonian isotopy is an equivalence relation, for subsets and for maps.

## Main results

* `SeidelSmith.exists_reverse_flow`, `SeidelSmith.exists_concat_flow`.
* `EmbeddedKahler.IsHamiltonianFlow.exists_reverse` and `exists_concat`: the same for flows of
  compact support.
* `EmbeddedKahler.AreHamiltonianIsotopic.refl`, `symm` and `trans`.
* `EmbeddedKahler.AreHamiltonianIsotopicMaps.refl`, `symm` and `trans`.
* `EmbeddedKahler.AreHamiltonianIsotopicMaps.image`: isotopic maps move a compact subset to isotopic
  ones.
-/

open EmbeddedKahler Function Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y : Set E}

/-- **Change of time.**  A Hamiltonian flow run with another speed is a Hamiltonian flow. -/
theorem hasDerivWithinAt_comp_time {H : ℝ → E → ℝ} {Φ : ℝ → E → E}
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) {a : ℝ → ℝ} {a' s : ℝ}
    (ha : HasDerivWithinAt a a' (Icc 0 1) s)
    (hm : MapsTo a (Icc 0 1) (Icc 0 1)) (hs : s ∈ Icc (0 : ℝ) 1) {y : E} (hy : y ∈ Y) :
    ∃ V ∈ tangent Y (Φ (a s) y), HasDerivWithinAt (fun r => Φ (a r) y) V (Icc 0 1) s ∧
      ∀ w ∈ tangent Y (Φ (a s) y),
        symplecticForm V w = a' * fderivWithin ℝ (H (a s)) Y (Φ (a s) y) w := by
  obtain ⟨V, hV, hd, hw⟩ := hΦ.exists_velocity y hy (a s) (hm hs)
  refine ⟨a' • V, Submodule.smul_mem _ _ hV, hd.scomp s ha hm, fun w hw' => ?_⟩
  rw [← hw w hw', symplecticForm, symplecticForm, ← Complex.coe_smul, inner_smul_left,
    Complex.conj_ofReal, Complex.im_ofReal_mul]

/-- **Reversal.**  The flow of `-H (1 - s)` runs a Hamiltonian flow backwards. -/
theorem exists_reverse_flow {H : ℝ → E → ℝ} {Φ : ℝ → E → E}
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) :
    ∃ Φ', IsExactHamiltonianIsotopy Y (fun s y => -H (1 - s) y) Φ' ∧
      ∀ y ∈ Y, ∀ s, Φ' s (Φ 1 y) = Φ (1 - s) y := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb := hΦ.bijOn 1 h1
  have hinv : InvOn (invFunOn (Φ 1) Y) (Φ 1) Y Y := hb.invOn_invFunOn
  have hg : MapsTo (invFunOn (Φ 1) Y) Y Y := hb.surjOn.mapsTo_invFunOn
  have hm : MapsTo (fun r : ℝ => 1 - r) (Icc 0 1) (Icc 0 1) := fun r hr =>
    ⟨by linarith [hr.2], by linarith [hr.1]⟩
  refine ⟨fun s y => Φ (1 - s) (invFunOn (Φ 1) Y y), ⟨hΦ.isSymplecticSubmanifold, ?_,
    fun y hy => ?_, fun s hs => ?_, fun y hy s hs => ?_⟩,
    fun y hy s => congrArg (Φ (1 - s)) (hinv.1 hy)⟩
  · exact (hΦ.contDiffOn.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun p hp => ⟨trivial, hp.2⟩).neg
  · simpa using hinv.2 hy
  · exact (hΦ.bijOn _ (hm hs)).comp (hinv.symm.bijOn hg hb.mapsTo)
  · obtain ⟨V, hV, hd, hw⟩ := hasDerivWithinAt_comp_time hΦ
      (((hasDerivAt_id s).const_sub 1).hasDerivWithinAt) hm hs (hg hy)
    refine ⟨V, hV, hd, fun w hw' => ?_⟩
    exact (hw w hw').trans ((neg_one_mul _).trans (fderivWithin_eq_of_mem_tangent
      (hΦ.hasFDerivWithinAt (1 - s) ((hΦ.bijOn _ (hm hs)).mapsTo (hg hy))).neg hw').symm)

/-- The times of the first of two flows that are performed one after the other. -/
def firstTime (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s)

/-- The times of the second of two flows that are performed one after the other. -/
def secondTime (s : ℝ) : ℝ :=
  Real.smoothTransition (3 * s - 2)

theorem firstTime_mem (s : ℝ) : firstTime s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem secondTime_mem (s : ℝ) : secondTime s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem firstTime_one : firstTime 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

theorem secondTime_one : secondTime 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- **Concatenation.**  After a change of time two Hamiltonian flows are performed one after the
other. -/
theorem exists_concat_flow {H H' : ℝ → E → ℝ} {Φ Φ' : ℝ → E → E}
    (hΦ : IsExactHamiltonianIsotopy Y H Φ) (hΦ' : IsExactHamiltonianIsotopy Y H' Φ') :
    ∃ H'' : ℝ → E → ℝ,
      IsExactHamiltonianIsotopy Y H'' (fun s y => Φ' (secondTime s) (Φ (firstTime s) y)) ∧
      (HasCompactlySupportedPath Y H → HasCompactlySupportedPath Y H' →
        HasCompactlySupportedPath Y H'') := by
  have ha : ContDiff ℝ ∞ firstTime :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
  have hb : ContDiff ℝ ∞ secondTime := Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hΦY : ∀ s, MapsTo (Φ (firstTime s)) Y Y := fun s => (hΦ.bijOn _ (firstTime_mem s)).mapsTo
  have ha1 : ∀ s, 1 / 3 < s → firstTime =ᶠ[𝓝 s] fun _ => 1 := fun s hs => by
    filter_upwards [lt_mem_nhds hs] with r hr
    exact Real.smoothTransition.one_of_one_le (by linarith)
  have hb0 : ∀ s, s < 2 / 3 → secondTime =ᶠ[𝓝 s] fun _ => 0 := fun s hs => by
    filter_upwards [gt_mem_nhds hs] with r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hda := (contDiff_infty_iff_deriv.1 ha).2
  have hdb := (contDiff_infty_iff_deriv.1 hb).2
  refine ⟨fun s y => deriv firstTime s * H (firstTime s) y +
    deriv secondTime s * H' (secondTime s) y,
    ⟨hΦ.isSymplecticSubmanifold, ?_, fun y hy => ?_, fun s _ => ?_, fun y hy s hs => ?_⟩, ?_⟩
  · exact ((hda.comp contDiff_fst).contDiffOn.mul (hΦ.contDiffOn.comp ((ha.comp contDiff_fst).prodMk
      contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩)).add
        ((hdb.comp contDiff_fst).contDiffOn.mul (hΦ'.contDiffOn.comp ((hb.comp contDiff_fst).prodMk
          contDiff_snd).contDiffOn fun p hp => ⟨trivial, hp.2⟩))
  · have h0 : firstTime 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    have h1 : secondTime 0 = 0 := Real.smoothTransition.zero_of_nonpos (by norm_num)
    simp only [h0, h1, hΦ.map_zero y hy, hΦ'.map_zero y hy]
  · exact (hΦ'.bijOn _ (secondTime_mem s)).comp (hΦ.bijOn _ (firstTime_mem s))
  · rcases lt_or_ge s (1 / 2) with hs' | hs'
    · have hb1 := hb0 s (by linarith)
      have hb2 : deriv secondTime s = 0 := hb1.deriv_eq.trans (deriv_const s 0)
      have hz : ∀ r, secondTime r = 0 →
          Φ' (secondTime r) (Φ (firstTime r) y) = Φ (firstTime r) y := fun r hr => by
        rw [hr, hΦ'.map_zero _ (hΦY r hy)]
      obtain ⟨V, hV, hd, hw⟩ := hasDerivWithinAt_comp_time hΦ
        (ha.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt (fun r _ => firstTime_mem r) hs
        hy
      simp only [hz s hb1.self_of_nhds]
      refine ⟨V, hV, hd.congr_of_eventuallyEq ((hb1.filter_mono nhdsWithin_le_nhds).mono hz)
        (hz s hb1.self_of_nhds), fun w hw' => ?_⟩
      rw [hw w hw', hb2]
      simp only [zero_mul, add_zero]
      exact (fderivWithin_eq_of_mem_tangent
        ((hΦ.hasFDerivWithinAt _ (hΦY s hy)).const_mul (deriv firstTime s)) hw').symm
    · have ha2 := ha1 s (by linarith)
      have ha3 : deriv firstTime s = 0 := ha2.deriv_eq.trans (deriv_const s 1)
      have hy1 : Φ 1 y ∈ Y := (hΦ.bijOn 1 (right_mem_Icc.2 zero_le_one)).mapsTo hy
      obtain ⟨V, hV, hd, hw⟩ := hasDerivWithinAt_comp_time hΦ'
        (hb.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt (fun r _ => secondTime_mem r) hs
        hy1
      have hz : ∀ r, firstTime r = 1 →
          Φ' (secondTime r) (Φ (firstTime r) y) = Φ' (secondTime r) (Φ 1 y) := fun r hr => by
        rw [hr]
      simp only [hz s ha2.self_of_nhds]
      refine ⟨V, hV, hd.congr_of_eventuallyEq ((ha2.filter_mono nhdsWithin_le_nhds).mono hz)
        (hz s ha2.self_of_nhds), fun w hw' => ?_⟩
      rw [hw w hw', ha3]
      simp only [zero_mul, zero_add]
      exact (fderivWithin_eq_of_mem_tangent ((hΦ'.hasFDerivWithinAt _
        ((hΦ'.bijOn _ (secondTime_mem s)).mapsTo hy1)).const_mul (deriv secondTime s)) hw').symm
  · rintro ⟨K, hKY, hK, h0⟩ ⟨K', hKY', hK', h0'⟩
    refine ⟨K ∪ K', union_subset hKY hKY', hK.union hK', fun s _ y hy hyK => ?_⟩
    rw [mem_union, not_or] at hyK
    simp only [h0 _ (firstTime_mem s) y hy hyK.1, h0' _ (secondTime_mem s) y hy hyK.2, mul_zero,
      add_zero]

end SeidelSmith

namespace EmbeddedKahler

open SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {Y L L' L'' : Set E}

namespace IsHamiltonianFlow

variable {H H' : ℝ → E → ℝ} {Φ Φ' : ℝ → E → E}

/-- A Hamiltonian flow of compact support can be undone by another one. -/
theorem exists_reverse (hΦ : IsHamiltonianFlow Y H Φ) :
    ∃ (H' : ℝ → E → ℝ) (Φ' : ℝ → E → E), IsHamiltonianFlow Y H' Φ' ∧
      ∀ y ∈ Y, Φ' 1 (Φ 1 y) = y := by
  obtain ⟨K, hKY, hK, h0⟩ := hΦ.hasCompactlySupportedPath
  obtain ⟨Φ', hΦ', h1⟩ := exists_reverse_flow hΦ.toIsExactHamiltonianIsotopy
  refine ⟨_, Φ', ⟨hΦ', K, hKY, hK, fun s hs y hy hyK => ?_⟩, fun y hy => ?_⟩
  · simp only [h0 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ y hy hyK, neg_zero]
  · rw [h1 y hy, sub_self, hΦ.map_zero y hy]

/-- Two Hamiltonian flows of compact support can be performed one after the other. -/
theorem exists_concat (hΦ : IsHamiltonianFlow Y H Φ) (hΦ' : IsHamiltonianFlow Y H' Φ') :
    ∃ (H'' : ℝ → E → ℝ) (Φ'' : ℝ → E → E), IsHamiltonianFlow Y H'' Φ'' ∧
      ∀ y, Φ'' 1 y = Φ' 1 (Φ 1 y) := by
  obtain ⟨H'', hΦ'', h⟩ := exists_concat_flow hΦ.toIsExactHamiltonianIsotopy
    hΦ'.toIsExactHamiltonianIsotopy
  exact ⟨H'', _, ⟨hΦ'', h hΦ.hasCompactlySupportedPath hΦ'.hasCompactlySupportedPath⟩, fun y => by
    simp only [firstTime_one, secondTime_one]⟩

end IsHamiltonianFlow

namespace AreHamiltonianIsotopic

/-- A subset is Hamiltonian isotopic to itself. -/
theorem refl (hY : IsSymplecticSubmanifold Y) (h : L ⊆ Y) : AreHamiltonianIsotopic Y L L :=
  ⟨h, _, _, isHamiltonianFlow_id hY, image_id L⟩

/-- A subset that is isotopic to a subset of the submanifold lies in the submanifold. -/
theorem subset (h : AreHamiltonianIsotopic Y L L') : L' ⊆ Y := by
  obtain ⟨hL, H, Φ, hΦ, rfl⟩ := h
  exact (image_mono hL).trans (hΦ.bijOn 1 (right_mem_Icc.2 zero_le_one)).mapsTo.image_subset

/-- Hamiltonian isotopy is symmetric. -/
theorem symm (h : AreHamiltonianIsotopic Y L L') : AreHamiltonianIsotopic Y L' L := by
  refine ⟨h.subset, ?_⟩
  obtain ⟨hL, H, Φ, hΦ, rfl⟩ := h
  obtain ⟨H', Φ', hΦ', h1⟩ := hΦ.exists_reverse
  exact ⟨H', Φ', hΦ', by rw [image_image, image_congr fun y hy => h1 y (hL hy), image_id']⟩

/-- Hamiltonian isotopy is transitive. -/
theorem trans (h : AreHamiltonianIsotopic Y L L') (h' : AreHamiltonianIsotopic Y L' L'') :
    AreHamiltonianIsotopic Y L L'' := by
  obtain ⟨hL, H, Φ, hΦ, rfl⟩ := h
  obtain ⟨-, H', Φ', hΦ', rfl⟩ := h'
  obtain ⟨H'', Φ'', hΦ'', h1⟩ := hΦ.exists_concat hΦ'
  exact ⟨hL, H'', Φ'', hΦ'', by simp only [h1, image_image]⟩

end AreHamiltonianIsotopic

namespace AreHamiltonianIsotopicMaps

variable {f f' f'' g g' : E → E}

/-- An exact symplectomorphism is isotopic to itself. -/
theorem refl (hf : IsExactSymplectomorphism Y f) : AreHamiltonianIsotopicMaps Y f f :=
  ⟨hf, hf, fun _ _ _ => ⟨_, _, isHamiltonianFlow_id hf.isSymplecticSubmanifold, fun _ _ => rfl⟩⟩

/-- Isotopy of exact symplectomorphisms is symmetric. -/
theorem symm (h : AreHamiltonianIsotopicMaps Y f f') : AreHamiltonianIsotopicMaps Y f' f := by
  obtain ⟨hf, hf', hK⟩ := h
  refine ⟨hf', hf, fun K hKY hKc => ?_⟩
  obtain ⟨H, Φ, hΦ, h1⟩ := hK K hKY hKc
  obtain ⟨H', Φ', hΦ', h2⟩ := hΦ.exists_reverse
  exact ⟨H', Φ', hΦ', fun y hy => by rw [← h1 y hy, h2 _ (hf.bijOn.mapsTo (hKY hy))]⟩

/-- Isotopy of maps is transitive. -/
theorem trans (h : AreHamiltonianIsotopicMaps Y f f') (h' : AreHamiltonianIsotopicMaps Y f' f'') :
    AreHamiltonianIsotopicMaps Y f f'' := by
  refine ⟨h.1, h'.2.1, fun K hKY hKc => ?_⟩
  obtain ⟨H, Φ, hΦ, h1⟩ := h.2.2 K hKY hKc
  obtain ⟨H', Φ', hΦ', h2⟩ := h'.2.2 K hKY hKc
  obtain ⟨H'', Φ'', hΦ'', h3⟩ := hΦ.exists_concat hΦ'
  exact ⟨H'', Φ'', hΦ'', fun y hy => by rw [h3, h1 y hy, h2 y hy]⟩

/-- Isotopy of maps is kept by an exact symplectomorphism that is performed first. -/
theorem comp_right (h : AreHamiltonianIsotopicMaps Y f f') (hg : IsExactSymplectomorphism Y g) :
    AreHamiltonianIsotopicMaps Y (f ∘ g) (f' ∘ g) := by
  refine ⟨h.1.comp hg, h.2.1.comp hg, fun K hKY hKc => ?_⟩
  obtain ⟨H, Φ, hΦ, h1⟩ := h.2.2 (g '' K) ((image_mono hKY).trans hg.bijOn.mapsTo.image_subset)
    (hKc.image_of_continuousOn (hg.contDiffOn.continuousOn.mono hKY))
  exact ⟨H, Φ, hΦ, fun y hy => h1 _ (mem_image_of_mem g hy)⟩

/-- Isotopic maps may be changed away from the submanifold. -/
theorem congr (h : AreHamiltonianIsotopicMaps Y f f') (hf : EqOn f g Y) (hf' : EqOn f' g' Y) :
    AreHamiltonianIsotopicMaps Y g g' := by
  refine ⟨h.1.congr hf, h.2.1.congr hf', fun K hKY hKc => ?_⟩
  obtain ⟨H, Φ, hΦ, h1⟩ := h.2.2 K hKY hKc
  exact ⟨H, Φ, hΦ, fun y hy => by rw [← hf (hKY hy), h1 y hy, hf' (hKY hy)]⟩

/-- **Isotopic maps move a compact subset to isotopic ones.** -/
theorem image (h : AreHamiltonianIsotopicMaps Y f f') (hL : IsCompact L) (hLY : L ⊆ Y) :
    AreHamiltonianIsotopic Y (f '' L) (f' '' L) := by
  obtain ⟨H, Φ, hΦ, h1⟩ := h.2.2 L hLY hL
  exact ⟨(image_mono hLY).trans h.1.bijOn.mapsTo.image_subset, H, Φ, hΦ, by
    rw [image_image, image_congr h1]⟩

end AreHamiltonianIsotopicMaps

end EmbeddedKahler
