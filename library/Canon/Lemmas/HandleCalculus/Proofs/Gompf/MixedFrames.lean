/-
Frames of a four-manifold which differ in one vector and in the lengths of the others.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Basic
import Canon.Lemmas.Manifold.FrameVectorHomotopy

/-!
# Frames which differ in the third vector

Two positive frames at a point of a four-manifold whose first, second and fourth vectors have the
same directions are joined by the segment between them.  So closed curves of such frames are
homotopic, and a curve of frames can be changed into the other one over a part of its domain.

## Main definitions

* `HandleCalculus.Gompf.IsMixable`: the relation of two frames.

## Main results

* `HandleCalculus.Gompf.homotopic_of_isMixable`: homotopic curves of frames.
* `HandleCalculus.Gompf.exists_mixed`: frames which are changed over an open set.
-/

open Set Function Filter Topology Module Canon
open HandleCalculus.Wall (framesOn)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M] [ChartedSpace H M]

/-- The components of a tangent vector. -/
def comps (v : TangentBundle I M) : E := v.2

/-- Four tangent vectors at one point have the directions of four others, but for the third one. -/
def IsMixable (e e' : Fin 4 → TangentBundle I M) : Prop :=
  ∀ i, (e' i).proj = (e i).proj ∧ (i ≠ 2 → ∃ c : ℝ, 0 < c ∧ comps (e' i) = c • comps (e i))

/-- The vectors on the segments between those of two frames. -/
def mix (e e' : Fin 4 → TangentBundle I M) (s : ℝ) (i : Fin 4) : TangentBundle I M :=
  ⟨(e i).proj, (1 - s) • comps (e i) + s • comps (e' i)⟩

theorem IsMixable.refl (e : Fin 4 → TangentBundle I M) : IsMixable e e :=
  fun _ => ⟨rfl, fun _ => ⟨1, one_pos, (one_smul ℝ _).symm⟩⟩

theorem IsMixable.symm {e e' : Fin 4 → TangentBundle I M} (h : IsMixable e e') :
    IsMixable e' e := fun i => ⟨(h i).1.symm, fun hi => by
  obtain ⟨c, hc, h1⟩ := (h i).2 hi
  exact ⟨c⁻¹, inv_pos.2 hc, by rw [h1, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩⟩

theorem IsMixable.trans {e e' e'' : Fin 4 → TangentBundle I M} (h : IsMixable e e')
    (h' : IsMixable e' e'') : IsMixable e e'' := fun i => ⟨(h' i).1.trans (h i).1, fun hi => by
  obtain ⟨c, hc, h1⟩ := (h i).2 hi
  obtain ⟨c', hc', h2⟩ := (h' i).2 hi
  exact ⟨c' * c, mul_pos hc' hc, by rw [h2, h1, smul_smul]⟩⟩

theorem isMixable_mix {e e' : Fin 4 → TangentBundle I M} (h : IsMixable e e') {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : IsMixable e (mix e e' s) := fun i => ⟨rfl, fun hi => by
  obtain ⟨c, hc, h1⟩ := (h i).2 hi
  refine ⟨1 - s + s * c, ?_, ?_⟩
  · rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0]; norm_num
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h0 hc)
  · show (1 - s) • comps (e i) + s • comps (e' i) = _
    rw [h1, smul_smul, ← add_smul]⟩

/-- An alternating form which is positive on two tuples of vectors is positive on the segment
between them, if they differ in one vector only and in the lengths of the others. -/
private theorem pos_segment {ι : Type*} [Fintype ι] [DecidableEq ι] (f : E [⋀^ι]→ₗ[ℝ] ℝ) {k : ι}
    {v v' : ι → E} {c : ι → ℝ} (hc : ∀ i, 0 < c i) (h : ∀ i, i ≠ k → v' i = c i • v i)
    (hv : 0 < f v) (hv' : 0 < f v') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < f fun i => (1 - s) • v i + s • v' i := by
  have h1 : ∀ (d : ι → ℝ) (w u : ι → E), (∀ i, 0 < d i) → (∀ i, u i = d i • w i) →
      (0 < f u ↔ 0 < f w) := fun d w u hd hu => by
    rw [show u = fun i => d i • w i from funext hu]
    rw [show f (fun i => d i • w i) = (∏ i, d i) • f w from f.toMultilinearMap.map_smul_univ d w]
    exact mul_pos_iff_of_pos_left (Finset.prod_pos fun i _ => hd i)
  have h2 : 0 < f (update v k (v' k)) := by
    refine (h1 (update c k 1) _ v' (fun i => ?_) fun i => ?_).1 hv'
    · rcases eq_or_ne i k with rfl | hi
      · simp
      · simpa [hi] using hc i
    · rcases eq_or_ne i k with rfl | hi
      · simp
      · simpa [hi] using h i hi
  refine (h1 (update (fun i => 1 - s + s * c i) k 1) (update v k ((1 - s) • v k + s • v' k)) _
    (fun i => ?_) fun i => ?_).2 ?_
  · rcases eq_or_ne i k with rfl | hi
    · simp
    · rw [update_of_ne hi]
      rcases hs.1.eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h0 (hc i))
  · rcases eq_or_ne i k with rfl | hi
    · simp
    · rw [update_of_ne hi, update_of_ne hi, h i hi, smul_smul, ← add_smul]
  · rw [f.map_update_add, f.map_update_smul, f.map_update_smul, update_eq_self, smul_eq_mul,
      smul_eq_mul]
    rcases hs.2.lt_or_eq with h0 | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h0) hv) (mul_nonneg hs.1 h2.le)
    · simpa using h2

variable [IsManifold I 1 M]

/-- The mixed vectors depend continuously on the frames and the parameter. -/
theorem continuous_mix {Y : Type*} [TopologicalSpace Y] {e e' : Y → Fin 4 → TangentBundle I M}
    (he : Continuous e) (he' : Continuous e') (h : ∀ y, IsMixable (e y) (e' y)) {s : Y → ℝ}
    (hs : Continuous s) : Continuous fun y => mix (e y) (e' y) (s y) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun y => e y i := (continuous_apply i).comp he
  refine Bundle.continuous_totalSpace_smul_add_smul (F := E) (E := TangentSpace I)
    ((FiberBundle.continuous_proj E (TangentSpace I)).comp h1) (continuous_const.sub hs) hs h1 ?_
  exact ((continuous_apply i).comp he').congr fun y =>
    Bundle.TotalSpace.ext (h y i).1 (heq_of_eq rfl)

variable [FiniteDimensional ℝ E] {o : Manifold.Orientation I M} {B : Set M}

/-- **The segment between two frames** which differ in the third vector consists of frames. -/
theorem isPositiveTangentFrame_mix {e e' : Fin 4 → TangentBundle I M}
    (he : IsPositiveTangentFrame o.toOther e) (he' : IsPositiveTangentFrame o.toOther e')
    (h : IsMixable e e') {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsPositiveTangentFrame o.toOther (mix e e' s) := by
  obtain ⟨x, hn, hx, f, hf, hfo, hfv⟩ := he
  obtain ⟨x', hn', hx', hpos'⟩ := he'
  obtain rfl : x' = x := by rw [← hx' 0, (h 0).1, hx 0]
  refine ⟨x', hn, hx, f, hf, hfo, ?_⟩
  rw [← hfo] at hpos'
  replace hpos' := (isPositiveFrame_rayOfNeZero hf).1 hpos'
  have h1 : ∀ i, ∃ c : ℝ, 0 < c ∧ (i ≠ Fin.cast hn.symm 2 →
      comps (e' (Fin.cast hn i)) = c • comps (e (Fin.cast hn i))) := fun i => by
    by_cases hi : i = Fin.cast hn.symm 2
    · exact ⟨1, one_pos, fun h => (h hi).elim⟩
    · obtain ⟨c, hc, h2⟩ := (h (Fin.cast hn i)).2 fun h2 =>
        hi (by rw [← h2]; rfl)
      exact ⟨c, hc, fun _ => h2⟩
  choose c hc hvv using h1
  exact pos_segment f hc hvv hfv hpos' hs

variable {Y : Type*} [TopologicalSpace Y] {F : C(Y, ↥(framesOn o B))}

/-- **Maps to the frames are homotopic** if they differ in the third vector only, and in the lengths
of the others. -/
theorem homotopic_of_isMixable {F' : C(Y, ↥(framesOn o B))}
    (h : ∀ y, IsMixable (F y).1.1 (F' y).1.1) : F.Homotopic F' := by
  let G : unitInterval × Y → ↥(framesOn o B) := fun x => ⟨⟨mix (F x.2).1.1 (F' x.2).1.1 x.1,
    isPositiveTangentFrame_mix (F x.2).1.2 (F' x.2).1.2 (h x.2) x.1.2⟩, (F x.2).2⟩
  have hF : ∀ F : C(Y, ↥(framesOn o B)), Continuous fun x : unitInterval × Y => (F x.2).1.1 :=
    fun F => continuous_subtype_val.comp (continuous_subtype_val.comp
      (F.continuous.comp continuous_snd))
  refine ⟨⟨⟨G, ((continuous_mix (hF F) (hF F') (fun x => h x.2)
    (continuous_subtype_val.comp continuous_fst)).subtype_mk _).subtype_mk _⟩, fun y => ?_,
    fun y => ?_⟩⟩
  · refine Subtype.ext (Subtype.ext (funext fun i => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
    show (1 - ((0 : unitInterval) : ℝ)) • comps ((F y).1.1 i) +
      ((0 : unitInterval) : ℝ) • comps ((F' y).1.1 i) = comps ((F y).1.1 i)
    simp
  · refine Subtype.ext (Subtype.ext (funext fun i => Bundle.TotalSpace.ext (h y i).1.symm
      (heq_of_eq ?_)))
    show (1 - ((1 : unitInterval) : ℝ)) • comps ((F y).1.1 i) +
      ((1 : unitInterval) : ℝ) • comps ((F' y).1.1 i) = comps ((F' y).1.1 i)
    simp

open Classical in
/-- **Frames changed over an open set** into frames which differ in the third vector, where a
function is one. -/
theorem exists_mixed {U : Set Y} (hU : IsOpen U) (G : C(↥U, ↥(framesOn o B)))
    (h : ∀ y : ↥U, IsMixable (F y).1.1 (G y).1.1) {χ : C(Y, ℝ)} (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ y ∉ U, χ =ᶠ[𝓝 y] 0) : ∃ F' : C(Y, ↥(framesOn o B)),
      (∀ y, IsMixable (F y).1.1 (F' y).1.1) ∧ ∀ y : ↥U, χ y = 1 → F' y = G y := by
  let K : C(↥U, ↥(framesOn o B)) := ⟨fun y => ⟨⟨mix (F y).1.1 (G y).1.1 (χ y),
    isPositiveTangentFrame_mix (F y).1.2 (G y).1.2 (h y) (hχ y)⟩, (F y).2⟩,
    ((continuous_mix (continuous_subtype_val.comp (continuous_subtype_val.comp
      (F.continuous.comp continuous_subtype_val))) (continuous_subtype_val.comp
        (continuous_subtype_val.comp G.continuous)) h
          (χ.continuous.comp continuous_subtype_val)).subtype_mk _).subtype_mk _⟩
  have hK0 : ∀ y : ↥U, χ y = 0 → K y = F y := fun y hy => by
    refine Subtype.ext (Subtype.ext (funext fun i => Bundle.TotalSpace.ext rfl (heq_of_eq ?_)))
    show (1 - χ y) • comps ((F y).1.1 i) + χ y • comps ((G y).1.1 i) = comps ((F y).1.1 i)
    simp [hy]
  let F' : Y → ↥(framesOn o B) := fun y => if hy : y ∈ U then K ⟨y, hy⟩ else F y
  have hFK : ∀ y : ↥U, F' y = K y := fun y => dif_pos y.2
  refine ⟨⟨F', continuous_iff_continuousAt.2 fun y => ?_⟩, fun y => ?_, fun y hy => ?_⟩
  · by_cases hy : y ∈ U
    · have h1 : ContinuousOn F' U := continuousOn_iff_continuous_domRestrict.2
        (K.continuous.congr fun y => (hFK y).symm)
      exact h1.continuousAt (hU.mem_nhds hy)
    · refine F.continuous.continuousAt.congr ?_
      filter_upwards [hχ0 y hy] with z hz
      by_cases hzU : z ∈ U
      · exact ((hFK ⟨z, hzU⟩).trans (hK0 ⟨z, hzU⟩ hz)).symm
      · exact (show F' z = F z from dif_neg hzU).symm
  · by_cases hy : y ∈ U
    · show IsMixable _ (F' y).1.1
      rw [show F' y = K ⟨y, hy⟩ from hFK ⟨y, hy⟩]
      exact isMixable_mix (h ⟨y, hy⟩) (hχ y)
    · show IsMixable _ (F' y).1.1
      rw [show F' y = F y from dif_neg hy]
      exact .refl _
  · refine (hFK y).trans (Subtype.ext (Subtype.ext (funext fun i =>
      Bundle.TotalSpace.ext (h y i).1.symm (heq_of_eq ?_))))
    show (1 - χ y) • comps ((F y).1.1 i) + χ y • comps ((G y).1.1 i) = comps ((G y).1.1 i)
    simp [hy]

end HandleCalculus.Gompf
