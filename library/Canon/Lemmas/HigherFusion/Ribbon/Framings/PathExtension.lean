/-
Extension of families of paths from a closed set of parameters.
-/
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Separation.PerfectlyNormal
import Mathlib.Topology.TietzeExtension

/-!
# Extension of paths of matrices

The paths of a family over a closed set `C` lead to one point of an open set `O`, and lie in `O`
after time zero.  They extend to a family over the whole space, whose further paths lie in `O` at
all times: a continuous extension is run through from a time `r` onwards only, and `r` vanishes
exactly on `C`.

## Main results

* `HigherFusion.exists_starting_time`: the time `r`.
* `HigherFusion.exists_path_extension`: the extension of the paths.
* `HigherFusion.exists_matrixPath_extension`: the case of matrices of positive determinant.
-/

open Set TopologicalSpace unitInterval

universe u v

noncomputable section

namespace HigherFusion

variable {X : Type u} [TopologicalSpace X] [MetrizableSpace X] {C : Set X}

/-- Let the open set `U` contain the points `(w, 1)`, and the points `(w, t)` for `w` in the closed
set `C` and `0 < t`.  There is a continuous time, zero exactly on `C`, after which the points off
`C` lie in `U`. -/
theorem exists_starting_time (hC : IsClosed C) {U : Set (X × I)} (hU : IsOpen U)
    (h1 : ∀ w, (w, 1) ∈ U) (hCU : ∀ w ∈ C, ∀ t, 0 < t → (w, t) ∈ U) :
    ∃ r : X → I, Continuous r ∧ (∀ w, r w = 0 ↔ w ∈ C) ∧ ∀ w ∉ C, ∀ t, r w ≤ t → (w, t) ∈ U := by
  obtain ⟨f, hf, hf'⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance C hC
  obtain ⟨g, hg, hg'⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance
    Uᶜ hU.isClosed_compl
  have hfC : ∀ w, f w = 0 ↔ w ∈ C := fun w => by rw [hf]; rfl
  have hgU : ∀ p, g p = 0 ↔ p ∉ U := fun p => by rw [← mem_compl_iff, hg]; rfl
  -- the function `h` is the time itself where a point is not in `U`, and vanishes over `C`
  let h : X → I → ℝ := fun w t => t * (f w / (f w + g (w, t)))
  have hq : ∀ w t, 0 ≤ f w / (f w + g (w, t)) ∧ f w / (f w + g (w, t)) ≤ 1 := fun w t =>
    ⟨div_nonneg (hf' w).1 (add_nonneg (hf' w).1 (hg' _).1),
      div_le_one_of_le₀ (le_add_of_nonneg_right (hg' _).1) (add_nonneg (hf' w).1 (hg' _).1)⟩
  have hh : Continuous ↿h := continuous_iff_continuousAt.2 fun p => by
    by_cases h0 : f p.1 + g p = 0
    · have hp : p.1 ∈ C ∧ p ∉ U := by
        rw [← hfC, ← hgU]
        exact (add_eq_zero_iff_of_nonneg (hf' _).1 (hg' _).1).1 h0
      have ht : p.2 = 0 := by
        by_contra hne
        exact hp.2 (hCU _ hp.1 _ (unitInterval.pos_iff_ne_zero.2 hne))
      have e : (↿h) p = 0 := by
        show (p.2 : ℝ) * _ = 0
        rw [ht, Icc.coe_zero, zero_mul]
      rw [ContinuousAt, e]
      refine squeeze_zero (fun q => mul_nonneg q.2.2.1 (hq _ _).1)
        (fun q => mul_le_of_le_one_right q.2.2.1 (hq _ _).2) ?_
      have := (continuous_subtype_val.comp (continuous_snd (X := X) (Y := I))).tendsto p
      rwa [Function.comp_apply, ht] at this
    · exact (continuous_subtype_val.comp continuous_snd).continuousAt.mul
        ((f.continuous.comp continuous_fst).continuousAt.div
          ((f.continuous.comp continuous_fst).add g.continuous).continuousAt h0)
  let s : X → ℝ := fun w => sSup (h w '' univ)
  have hs : Continuous s := isCompact_univ.continuous_sSup hh
  have hle : ∀ w t, h w t ≤ s w := fun w t => le_csSup
    (isCompact_univ.image (hh.comp (.prodMk_right w))).bddAbove (mem_image_of_mem _ (mem_univ t))
  have hs0 : ∀ w, 0 ≤ s w := fun w => (mul_nonneg (0 : I).2.1 (hq w 0).1).trans (hle w 0)
  have hsC : ∀ w ∈ C, s w = 0 := fun w hw => by
    have : h w = fun _ => 0 := funext fun t => by simp [h, (hfC w).2 hw]
    simp [s, this]
  refine ⟨fun w => ⟨min 1 (s w + f w), le_min zero_le_one (add_nonneg (hs0 w) (hf' w).1),
    min_le_left _ _⟩, (continuous_const.min (hs.add f.continuous)).subtype_mk _, fun w => ?_,
    fun w hw t (ht : min 1 (s w + f w) ≤ t) => ?_⟩
  · rw [← hfC, Subtype.ext_iff]
    refine ⟨fun h0 => ?_, fun h0 => by simp [hsC w ((hfC w).1 h0), h0]⟩
    have h2 : s w + f w = 0 := ((min_choice 1 _).resolve_left fun h1 => by
      exact one_ne_zero (h1.symm.trans h0)).symm.trans h0
    exact ((add_eq_zero_iff_of_nonneg (hs0 w) (hf' w).1).1 h2).2
  · by_contra hn
    have hfw : 0 < f w := (hf' w).1.lt_of_ne fun h0 => hw ((hfC w).1 h0.symm)
    have ht' : (t : ℝ) ≤ s w := by
      simpa [h, (hgU _).2 hn, hfw.ne'] using hle w t
    have h2 : t = 1 := le_antisymm t.2.2 ((min_le_iff.1 ht).resolve_right (by linarith))
    exact hn (h2 ▸ h1 w)

/-- **Extension of paths.**  Paths over a closed set `C` that end in the point `e` of the open set
`O`, and lie in `O` after time zero, extend to the whole space: all paths end in `e` and lie in `O`
after time zero, and those that are new also at time zero. -/
theorem exists_path_extension {E : Type v} [TopologicalSpace E] [TietzeExtension.{u, v} E]
    (hC : IsClosed C) {O : Set E} (hO : IsOpen O) {e : E} (he : e ∈ O) {K : X → I → E}
    (hK : ContinuousOn ↿K (C ×ˢ univ)) (h1 : ∀ w ∈ C, K w 1 = e)
    (hKO : ∀ w ∈ C, ∀ t, 0 < t → K w t ∈ O) :
    ∃ K' : X → I → E, Continuous ↿K' ∧ (∀ w ∈ C, K' w = K w) ∧ (∀ w, K' w 1 = e) ∧
      ∀ w t, 0 < t ∨ w ∉ C → K' w t ∈ O := by
  classical
  have hCI : IsClosed (C ×ˢ (univ : Set I)) := hC.prod isClosed_univ
  have h1I : IsClosed ((univ : Set X) ×ˢ ({1} : Set I)) := isClosed_univ.prod isClosed_singleton
  let A : X × I → E := fun p => if p.2 = 1 then e else K p.1 p.2
  have hA : ContinuousOn A (C ×ˢ univ ∪ univ ×ˢ {1}) := by
    refine ContinuousOn.union_of_isClosed (hK.congr fun p hp => ?_)
      ((continuousOn_const (c := e)).congr fun p hp => if_pos hp.2) hCI h1I
    show (if p.2 = 1 then e else K p.1 p.2) = K p.1 p.2
    split_ifs with h
    · rw [h, h1 _ hp.1]
    · rfl
  obtain ⟨B, hB⟩ := ContinuousMap.exists_restrict_eq (hCI.union h1I) ⟨_, hA.domRestrict⟩
  have hB' : ∀ p ∈ C ×ˢ univ ∪ univ ×ˢ {1}, B p = A p := fun p hp =>
    congrArg (fun b : C((C ×ˢ univ ∪ univ ×ˢ {1} : Set (X × I)), E) => b ⟨p, hp⟩) hB
  have hB1 : ∀ w, B (w, 1) = e := fun w =>
    (hB' _ (.inr ⟨mem_univ _, mem_singleton _⟩)).trans (if_pos rfl)
  have hBC : ∀ w ∈ C, ∀ t, B (w, t) = K w t := fun w hw t => by
    rw [hB' _ (.inl ⟨hw, mem_univ _⟩)]
    show (if t = 1 then e else K w t) = K w t
    split_ifs with h
    · rw [h, h1 _ hw]
    · rfl
  obtain ⟨r, hr, hrC, hrO⟩ := exists_starting_time hC (hO.preimage B.continuous)
    (fun w => mem_preimage.2 ((hB1 w).symm ▸ he)) fun w hw t ht =>
      mem_preimage.2 ((hBC w hw t).symm ▸ hKO w hw t ht)
  refine ⟨fun w t => B (w, max t (r w)), B.continuous.comp (continuous_fst.prodMk
    (continuous_snd.max (hr.comp continuous_fst))), fun w hw => funext fun t => ?_, fun w => ?_,
    fun w t h => ?_⟩
  · show B (w, max t (r w)) = K w t
    rw [(hrC w).2 hw, max_eq_left (unitInterval.nonneg' : 0 ≤ t), hBC w hw]
  · show B (w, max 1 (r w)) = e
    rw [max_eq_left (unitInterval.le_one' : r w ≤ 1), hB1]
  · show B (w, max t (r w)) ∈ O
    by_cases hw : w ∈ C
    · rw [(hrC w).2 hw, max_eq_left (unitInterval.nonneg' : 0 ≤ t), hBC w hw]
      exact hKO w hw t (h.resolve_right (not_not.2 hw))
    · exact hrO w hw _ (le_max_right _ _)

/-- **Extension of paths of matrices.**  Paths of matrices over a closed set that end in the unit,
with positive determinant after time zero, extend to the whole space: all of them end in the unit
and have positive determinant after time zero, and those that are new also at time zero. -/
theorem exists_matrixPath_extension {n : ℕ} (hC : IsClosed C)
    {K : X → I → Matrix (Fin n) (Fin n) ℝ} (hK : ContinuousOn ↿K (C ×ˢ univ))
    (h1 : ∀ w ∈ C, K w 1 = 1) (hdet : ∀ w ∈ C, ∀ t, 0 < t → 0 < (K w t).det) :
    ∃ K' : X → I → Matrix (Fin n) (Fin n) ℝ, Continuous ↿K' ∧ (∀ w ∈ C, K' w = K w) ∧
      (∀ w, K' w 1 = 1) ∧ ∀ w t, 0 < t ∨ w ∉ C → 0 < (K' w t).det :=
  have : TietzeExtension.{u, 0} (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (TietzeExtension (Fin n → Fin n → ℝ))
  exists_path_extension hC (O := {A : Matrix (Fin n) (Fin n) ℝ | 0 < A.det})
    (isOpen_lt continuous_const (by fun_prop)) (by simp) hK h1 hdet

end HigherFusion

end
