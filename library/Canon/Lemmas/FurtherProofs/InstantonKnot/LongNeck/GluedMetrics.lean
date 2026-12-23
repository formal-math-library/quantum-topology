/-
Smooth families of metrics on a manifold with a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluePerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family

/-!
# Smooth families of metrics on a manifold with a long neck

Families of metrics on the halves which are not changed on the ends glue to a family on the manifold
with the long neck.

* `FurtherProofs.InstantonKnot.LongNeck.exists_isSmoothFamily`: the glued family.
-/

open scoped ContDiff Matrix
open Set Filter Manifold

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] {H'' : Type*}
  [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R]
  [ChartedSpace H'' R] [IsManifold I'' ∞ R] {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {Λ Λ' Λ'' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Λ''] [NormedSpace ℝ Λ'']

section Metrics

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {j : OpenPartialHomeomorph L M} {G : Λ → T'.Stretch}

/-- A matrix which is turned to another frame and back. -/
private theorem conj_conj {A B C : Matrix (Fin n) (Fin n) ℝ} (hB : Bᵀ * B = 1) :
    A * C * Aᵀ = (B * Aᵀ)ᵀ * (B * C * Bᵀ) * (B * Aᵀ) := by
  calc A * C * Aᵀ = A * ((Bᵀ * B) * C * (Bᵀ * B)) * Aᵀ := by rw [hB, one_mul, mul_one]
    _ = _ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- The metrics of a smooth family, carried over by an identification. -/
theorem MetricFrame.IsIdentification.contMDiffAt_turned (h : T'.IsIdentification T j)
    (hG : IsSmoothFamily G) {k : T.Index} {l : Λ} {y : M} (hy : y ∈ j.target) (hk : y ∈ T.source k)
    (i m : Fin n) : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ (fun z : Λ × M =>
      (T.turn k z.2 * (G z.1).toFun (j.symm z.2) * (T.turn k z.2)ᵀ) i m) (l, y) := by
  set q := T'.index (j.symm y)
  have hO := ((j.isOpen_inter_preimage_symm (T'.isOpen_source q)).inter
    (T.isOpen_source k)).mem_nhds ⟨⟨hy, T'.mem_source_index _⟩, hk⟩
  have h1 (a b : Fin n) : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : Λ × M => T'.pushMatrix T j k q z.2 a b) (l, y) :=
    ((contMDiffOn_pushMatrix h.contMDiffOn h.contMDiffOn_symm k q a b).contMDiffAt hO).comp
      (l, y) contMDiffAt_snd
  have h0 : ContMDiffAt (𝓘(ℝ, Λ).prod I) (𝓘(ℝ, Λ).prod I') ∞ (fun z : Λ × M => (z.1, j.symm z.2))
      (l, y) := contMDiffAt_fst.prodMk <|
    (h.contMDiffOn_symm.contMDiffAt (j.open_target.mem_nhds hy)).comp (l, y) contMDiffAt_snd
  have h2 (a b : Fin n) : ContMDiffAt (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : Λ × M => (G z.1).turned q (j.symm z.2) a b) (l, y) := by
    have h3 : ContMDiffAt (𝓘(ℝ, Λ).prod I') 𝓘(ℝ, ℝ) ∞ (fun z : Λ × L => (G z.1).turned q z.2 a b)
      (l, j.symm y) := (hG q a b).contMDiffAt (prod_mem_nhds univ_mem
        ((T'.isOpen_source q).mem_nhds (T'.mem_source_index _)))
    exact (h3.comp (l, y) h0 :)
  refine (contMDiffAt_finsetSum fun a (_ : a ∈ Finset.univ) =>
    (contMDiffAt_finsetSum fun b (_ : b ∈ Finset.univ) => (h1 b i).mul (h2 b a)).mul
      (h1 a m)).congr_of_eventuallyEq ?_
  filter_upwards [(eventually_mem_set.2 hO).prod_inr_nhds l] with z hz
  obtain ⟨x, hx, hxz⟩ : ∃ x ∈ j.source, j x = z.2 :=
    ⟨j.symm z.2, j.map_target hz.1.1, j.right_inv hz.1.1⟩
  have h3 : T'.pushMatrix T j k q z.2 = T'.turn q (j.symm z.2) * (T.turn k z.2)ᵀ := by
    have h3 := T'.pushMatrix_eq (T := T) (j := j) (B := 1) q hz.2 fun i => by
      rw [← hxz, push_apply _ hx, h.mfderiv_frame i x hx]
      simp [Matrix.one_apply]
    rwa [mul_one] at h3
  have h4 : T.turn k z.2 * (G z.1).toFun (j.symm z.2) * (T.turn k z.2)ᵀ =
      (T'.pushMatrix T j k q z.2)ᵀ * (G z.1).turned q (j.symm z.2) *
        T'.pushMatrix T j k q z.2 := by
    rw [h3]
    exact conj_conj (transpose_mul_of_mem (T'.turn_mem q _))
  rw [h4, Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rfl

/-- **Metrics glue** if they are not changed on the ends. -/
theorem LongNeck.exists_isSmoothFamily (X : LongNeck T' s T'' s' T r) {G' : Λ' → T'.Stretch}
    {G'' : Λ'' → T''.Stretch} (hG' : MetricFrame.IsSmoothFamily G')
    (hG'' : MetricFrame.IsSmoothFamily G'') (h' : ∀ l x, 0 ≤ s x → (G' l).toFun x = 1)
    (h'' : ∀ l x, 0 ≤ s' x → (G'' l).toFun x = 1) :
    ∃ G : Λ' × Λ'' → T.Stretch, MetricFrame.IsSmoothFamily G ∧ ∀ l y,
      (X.time y < r → (G l).toFun y = (G' l.1).toFun (X.left.symm y)) ∧
        (-r < X.time y → (G l).toFun y = (G'' l.2).toFun (X.right.symm y)) := by
  classical
  let g (l : Λ' × Λ'') (y : M) : Matrix (Fin n) (Fin n) ℝ :=
    if X.time y < r then (G' l.1).toFun (X.left.symm y) else (G'' l.2).toFun (X.right.symm y)
  have h1 (l y) (hy : X.time y < r) : g l y = (G' l.1).toFun (X.left.symm y) := if_pos hy
  have h2 (l y) (hy : -r < X.time y) : g l y = (G'' l.2).toFun (X.right.symm y) := by
    by_cases hy' : X.time y < r
    · have h3 := (X.isNeckHalf_left.apply_symm hy').2
      have h4 := (X.isNeckHalf_right.apply_symm (y := y) (by linarith)).2
      rw [h1 l y hy', h' _ _ (by linarith), h'' _ _ (by linarith)]
    · exact if_neg hy'
  have hσ : Continuous X.time := X.isNeckTime.contMDiff.continuous
  have key (k : T.Index) (i m : Fin n) : ContMDiffOn (𝓘(ℝ, Λ' × Λ'').prod I) 𝓘(ℝ, ℝ) ∞
      (fun z : (Λ' × Λ'') × M => (T.turn k z.2 * g z.1 z.2 * (T.turn k z.2)ᵀ) i m)
        (univ ×ˢ T.source k) := fun z hz => ContMDiffAt.contMDiffWithinAt <| by
    rcases lt_or_ge (X.time z.2) r with hy | hy
    · refine (X.isNeckHalf_left.toIsIdentification.contMDiffAt_turned (hG'.comp contDiff_fst)
        (X.isNeckHalf_left.apply_symm hy).1 hz.2 i m).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt hσ continuous_const).eventually_mem hy).prod_inr_nhds z.1]
        with w hw
      rw [h1 _ _ hw]
      rfl
    · have hy' : -r < X.time z.2 := by linarith [X.pos]
      refine (X.isNeckHalf_right.toIsIdentification.contMDiffAt_turned (hG''.comp contDiff_snd)
        (X.isNeckHalf_right.apply_symm (by linarith)).1 hz.2 i m).congr_of_eventuallyEq ?_
      filter_upwards [((isOpen_lt continuous_const hσ).eventually_mem hy').prod_inr_nhds z.1]
        with w hw
      rw [h2 _ _ hw]
      rfl
  refine ⟨fun l => ⟨g l, fun y => ?_, fun k i m => (key k i m).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun y hy => ⟨mem_univ l, hy⟩⟩, key,
      fun l y => ⟨h1 l y, h2 l y⟩⟩
  by_cases hy : X.time y < r
  · exact (congrArg Matrix.det (h1 l y hy)).symm ▸ (G' l.1).det_pos _
  · exact (congrArg Matrix.det (h2 l y (by linarith [X.pos]))).symm ▸ (G'' l.2).det_pos _

end Metrics

end FurtherProofs.InstantonKnot
