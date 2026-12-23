/-
Gauge transformations at the ends of spin-c structures on bordisms.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Exact
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Union
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Gauge transformations at the ends

A spin-c structure on a bordism which is exactly that of given data on the ends may be changed by
gauge transformations of the slices: there is an isomorphic one of the same kind, and the
isomorphism is a given gauge transformation on each end.

## Main definition

* `FurtherProofs.MonopoleKnot.Bordism.Model.toStructure`: the structure of a model.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.IsExactAt.exists_isIso`: a structure which is exact on a
  late part of an end is isomorphic to that of the datum on the whole end.
* `FurtherProofs.MonopoleKnot.Bordism.Model.exists_isIso`: twisted models.
-/

open scoped Manifold ContDiff
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SmoothReparam (step)

section

variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ModelProd ℝ (EuclideanSpace ℝ (Fin 3))) M]
  [IsManifold (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}

/-- A structure which is that of a datum from the time one on is isomorphic to it on the whole end,
by an isomorphism which is one from the time two on. -/
theorem SpincBundle.IsExactAt.exists_isIso {S : SpincStructure T} {Y : FramedSlice} {N : Y.Datum}
    {ε : ℝ} {e : Y.EndOf T ε} (h : S.bundle.IsExactAt N e) (hε : ε * ε = 1) :
    ∃ g, N.toSliceDatum.spinc.IsIso S.bundle e.map g ∧ ∀ p, 2 ≤ ε * p.1 → g p = 1 := by
  have hε' (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hε, one_mul]
  obtain ⟨O, hO, hOs⟩ := e.exists_source_eq
  have hs : IsOpen {t | 1 < ε * t} := isOpen_lt continuous_const (by fun_prop)
  have h1 := IsIso.of_isIdentification h.plus
  have h0 : (ε * 2, Classical.arbitrary Y.Slice) ∈ e.map.source :=
    (e.mem_source_map _).2 (by simp [hε'])
  obtain ⟨_, _, f, hf⟩ := SpincBundle.HasField.of_restrOpen hO hOs
    (S.isIdentification_frame e.isIdentification) hs ⟨ε * 2, (by simp [hε'] : 1 < ε * (ε * 2)),
      (hOs.le h0).1⟩ ⟨N.contMDiff_field, N.field_ne_zero, 1, h1⟩
  have hf : N.toSliceDatum.spinc.IsIso S.bundle e.map f := hf
  have hf' : N.toSliceDatum.spinc.IsIso S.bundle e.late f :=
    hf.mono (fun _ hp => hp.1) fun _ _ => rfl
  -- the time is kept above one
  set κ : ℝ → ℝ := fun t => (1 - step 1 2 t) * 2 + step 1 2 t * t with hκ
  have h2 (t : ℝ) : 1 < κ t := by
    rcases le_or_gt t 1 with ht | ht
    · simp only [hκ, SmoothReparam.step_of_le one_lt_two ht]
      norm_num
    · exact (convex_Ioi (1 : ℝ)) (mem_Ioi.2 one_lt_two) (mem_Ioi.2 ht)
        (sub_nonneg.2 (SmoothReparam.step_le_one 1 2 t))
        (SmoothReparam.step_nonneg 1 2 t) (sub_add_cancel _ _)
  have h3 : ContDiff ℝ ∞ fun t => ε * κ (ε * t) := by
    have h4 := SmoothReparam.contDiff_step 1 2
    fun_prop
  have h4 (p : ℝ × Y.Slice) : (ε * κ (ε * p.1), p.2) ∈ e.late.source :=
    ⟨(e.mem_source_map _).2 ((one_pos.trans (h2 _)).trans_eq (hε' _).symm),
      (h2 _).trans_eq (hε' _).symm⟩
  have h5 (p : ℝ × Y.Slice) : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (fun p : ℝ × Y.Slice => 1 / f (ε * κ (ε * p.1), p.2)) p :=
    ContMDiffAt.comp p (f := fun p : ℝ × Y.Slice => (ε * κ (ε * p.1), p.2))
      (h1.contMDiffAt_div hf' (h4 p)) (((h3.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd) p)
  refine ⟨_, hf.mul (fun p _ => h5 p) fun p _ => ?_, fun (p : ℝ × Y.Slice) hp => ?_⟩
  · rw [norm_div, hf'.norm_eq_one _ (h4 p), norm_one, div_one]
  · have h6 : (ε * κ (ε * p.1), p.2) = p := Prod.ext (by
      simp only [hκ, SmoothReparam.step_of_ge one_lt_two hp]
      linear_combination hε' p.1) rfl
    have h7 := h4 p
    rw [h6] at h7 ⊢
    exact one_div_mul_cancel (hf'.ne_zero h7)

end

namespace Bordism.Model

variable {m n : ℕ} {Y : Fin m → FramedSlice} {Y' : Fin n → FramedSlice} {X : Bordism Y Y'}
  {N : ∀ i, (Y i).FloerData} {N' : ∀ i, (Y' i).FloerData} (M : X.Model N N')

/-- The spin-c structure on the incoming ends. -/
theorem isExactAt_incoming (i : Fin m) :
    M.bundle.IsExactAt (N i).toDatum (X.incoming i) :=
  SpincBundle.isExactAt_of_map_eq (M.ends.isIdentification_plus (.inl i))
    (M.ends.isIdentification_minus (.inl i)) (by norm_num) fun p hp =>
      ⟨(M.ends.mem_source_map (.inl i) p).2 hp, M.map_incoming i p (by linarith)⟩

/-- The spin-c structure on the outgoing ends. -/
theorem isExactAt_outgoing (i : Fin n) :
    M.bundle.IsExactAt (N' i).toDatum (X.outgoing i) :=
  SpincBundle.isExactAt_of_map_eq (M.ends.isIdentification_plus (.inr i))
    (M.ends.isIdentification_minus (.inr i)) (by norm_num) fun p hp =>
      ⟨(M.ends.mem_source_map (.inr i) p).2 hp, M.map_outgoing i p (by linarith)⟩

/-- A model is a structure with its data at the ends. -/
def toStructure : X.Structure N N' where
  toSpincStructure := M.toSpincStructure
  incoming i := by
    obtain ⟨g, hg, -⟩ := (M.isExactAt_incoming i).exists_isIso (S := M.toSpincStructure)
      (by norm_num)
    exact ⟨(N i).contMDiff_field, (N i).field_ne_zero, g, hg⟩
  outgoing i := by
    obtain ⟨g, hg, -⟩ := (M.isExactAt_outgoing i).exists_isIso (S := M.toSpincStructure)
      (by norm_num)
    exact ⟨(N' i).contMDiff_field, (N' i).field_ne_zero, g, hg⟩

/-- **Twisted models**: the isomorphism is a given gauge transformation of the slice on each end. -/
theorem exists_isIso {v : ∀ i, (Y i).Slice → ℂ} {v' : ∀ i, (Y' i).Slice → ℂ}
    (hv : ∀ i, v i ∈ MonopoleFloer.gaugeGroup (Y i).Slice)
    (hv' : ∀ i, v' i ∈ MonopoleFloer.gaugeGroup (Y' i).Slice) :
    ∃ (M' : X.Model N N') (f : X.Space → ℂ), M'.bundle.IsIso M.bundle (.refl X.Space) f ∧
      (∀ i t y, 2 ≤ t → f ((X.incoming i).map (-t, y)) = v i y) ∧
        ∀ i t y, 2 ≤ t → f ((X.outgoing i).map (t, y)) = v' i y := by
  choose g hg hg1 using fun i => (M.isExactAt_incoming i).exists_isIso (S := M.toSpincStructure)
    (by norm_num)
  choose g' hg' hg1' using fun i => (M.isExactAt_outgoing i).exists_isIso (S := M.toSpincStructure)
    (by norm_num)
  obtain ⟨S₁, f, W, h1, h2, h3, h4, h5⟩ := exists_cobordism M.toSpincStructure
    (fun i => (hg i).mul (fun p _ => ((hv i).1 p.2).comp p contMDiffAt_snd) fun p _ => (hv i).2 p.2)
    (fun i => (hg' i).mul (fun p _ => ((hv' i).1 p.2).comp p contMDiffAt_snd)
      fun p _ => (hv' i).2 p.2) one_pos
  refine ⟨⟨⟨M.frame, M.isIdentification, S₁⟩, W, h4, h5⟩, f, h1, fun i t y ht => ?_,
    fun i t y ht => ?_⟩
  · exact (h2 i t y (one_le_two.trans ht)).trans
      ((congrArg (v i y * ·) (hg1 i (-t, y) (by simpa using ht))).trans (mul_one _))
  · exact (h3 i t y (one_le_two.trans ht)).trans
      ((congrArg (v' i y * ·) (hg1' i (t, y) (by simpa using ht))).trans (mul_one _))

end Bordism.Model

end FurtherProofs.MonopoleKnot
