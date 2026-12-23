/-
Charts of one picture: uniqueness and the signs of points.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.DefectTQFT.Gray.Engine.PictureChart

/-!
# Complexes charted on one picture

Whatever is drawn, two complexes with a chart on the same marked set differ by exactly one
isomorphism over it, and the sign of a point stratum is that of its mark.

## Main results

* `FurtherTheory.ChartedSphere.existsUnique_iso`
* `FurtherTheory.ChartedSphere.orient_support`
-/

noncomputable section

universe u

namespace FurtherTheory.ChartedSphere

open DefectTQFT StratifiedComplex

variable {L : Fin 4 → Type u} {c : ℕ} {P Q : StratifiedComplex L c} {S : Set (Fin 3 → ℝ)}
  {μ : (Fin 3 → ℝ) → Mark L} {n : (Fin 3 → ℝ) → List (Fin 3 → ℝ)}

/-- An isomorphism is determined by its homeomorphism. -/
theorem iso_ext {e e' : Iso P Q} (h : e.toHomeomorph = e'.toHomeomorph) : e = e' := by
  cases e
  cases e'
  cases h
  rfl

/-- Two complexes with charts on one marked set have exactly one isomorphism over it. -/
theorem existsUnique_iso (φ : P.PictureIso S μ n) (ψ : Q.PictureIso S μ n) :
    ∃! e : Iso P Q, ∀ x, ψ.toHomeomorph (e.toHomeomorph x) = φ.toHomeomorph x := by
  let e := φ.toHomeomorph.trans ψ.toHomeomorph.symm
  have over : ∀ x, ψ.toHomeomorph (e x) = φ.toHomeomorph x :=
    fun x => ψ.toHomeomorph.apply_symm_apply _
  refine ⟨{ toHomeomorph := e
            isPL := fun x =>
              (ψ.isPL_symm _).comp (φ.isPL x) φ.toHomeomorph.continuous.continuousAt
            isPL_symm := fun y =>
              (φ.isPL_symm _).comp (ψ.isPL y) ψ.toHomeomorph.continuous.continuousAt
            labelAt_eq := fun x => by rw [ψ.labelAt_eq, over, φ.labelAt_eq]
            orientation_eq := ?_ }, over, fun e' h => iso_ext (Homeomorph.ext fun x =>
              ψ.toHomeomorph.injective ((h x).trans (over x).symm))⟩
  intro s t k hs ht p hsT htT hps hpt hp h0 h0'
  obtain ⟨σ, hσ, hσc⟩ := id hsT
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by
    have := Finset.card_pos.2 (nonempty_of_mem_faces (mem_faces.2 (by rw [hσ]; rfl) : s ∈ P.faces))
    omega⟩
  choose ξ hξ hξe using hp
  obtain ⟨r, hD, hr0, -⟩ := exists_subtuple (f := fun y => (φ.toHomeomorph y).1) φ.isPL
    (continuous_subtype_val.comp φ.toHomeomorph.continuous) k.succ_pos p ξ hξ
  have hdr : frameDet s hs (fun i => (ξ _ (r i).2).1) =
      (Matrix.of fun i j => (r i).1 j).det * frameDet s hs (fun i => (p i).1) := by
    simp only [hξ]
    exact frameDet_sum_smul s hs _ _
  obtain ⟨W, q, hW0, hWD, hq, hφ⟩ := φ.exists_frame hs hsT (fun i => ξ _ (r i).2)
    (fun i => (support_eq_of_pos hps h0 (hr0 i) (hξ _ _)).le) (hdr ▸ mul_ne_zero hD h0)
  -- the map is affine on the hull of the frame
  let R : Fin (k + 1) → Fin (k + 1) → ℝ := fun i => ∑ j, (W i).1 j • (r j).1
  have hR : ∀ i, R i ∈ stdSimplex ℝ (Fin (k + 1)) := fun i =>
    (convex_stdSimplex ℝ _).sum_mem (fun j _ => (W i).2.1 j) (W i).2.2 fun j _ => (r j).2
  have hqR : ∀ i, q i = ξ _ (hR i) := fun i => Subtype.ext (by
    simp only [hq, hξ]
    exact sum_smul_sum (W i).1 (fun j => (r j).1) fun l => (p l).1)
  have he : ∀ w ∈ stdSimplex ℝ (Fin (k + 1)), ∀ x : P.Space, x.1 = ∑ i, w i • (q i).1 →
      (e x).1 = ∑ i, w i • (e (q i)).1 := fun w hw x hx => by
    have hm : ∑ i, w i • R i ∈ stdSimplex ℝ (Fin (k + 1)) :=
      (convex_stdSimplex ℝ _).sum_mem (fun i _ => hw.1 i) hw.2 fun i _ => hR i
    obtain rfl : x = ξ _ hm := Subtype.ext (by
      rw [hx, hξ]
      simp only [hqR, hξ]
      exact sum_smul_sum w R fun l => (p l).1)
    rw [show (e (ξ _ hm)).1 = _ from hξe _ hm]
    simp only [hqR, show ∀ i, (e (ξ _ (hR i))).1 = _ from fun i => hξe _ (hR i)]
    exact (sum_smul_sum w R fun l => (e (p l)).1).symm
  have hds : frameDet s hs (fun i => (q i).1) =
      (Matrix.of R).det * frameDet s hs (fun i => (p i).1) := by
    simp only [hqR, hξ]
    exact frameDet_sum_smul s hs _ _
  have hdt : frameDet t ht (fun i => (e (q i)).1) =
      (Matrix.of R).det * frameDet t ht (fun i => (e (p i)).1) := by
    simp only [hqR, show ∀ i, (e (ξ _ (hR i))).1 = _ from fun i => hξe _ (hR i)]
    exact frameDet_sum_smul t ht _ _
  have hRD : (Matrix.of R).det ≠ 0 := by
    have : Matrix.of R = (Matrix.of fun i j => (W i).1 j) * Matrix.of fun i j => (r i).1 j := by
      ext i l
      simp [R, Matrix.mul_apply, Finset.sum_apply]
    rw [this, Matrix.det_mul]
    exact mul_ne_zero hWD hD
  -- a smaller frame with the sign of the second complex
  obtain ⟨W', q', -, hWD', hq', hψ⟩ := ψ.exists_frame ht htT (fun i => e (q i))
    (fun i => (support_eq_of_pos hpt h0' (fun l => weights_pos (W i).2 fun j => hr0 j l)
      ((congrArg (fun y => (e y).1) (hqR i)).trans (hξe _ _))).le) (hdt ▸ mul_ne_zero hRD h0')
  have hu : (fun _ : Fin (k + 1) => ((k : ℝ) + 1)⁻¹) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    ⟨fun _ => by positivity, by simp; field_simp⟩
  obtain ⟨x', hx', -, h2⟩ := hψ _ hu
  have hm : (∑ i, ((k : ℝ) + 1)⁻¹ • (W' i).1) ∈ stdSimplex ℝ (Fin (k + 1)) :=
    (convex_stdSimplex ℝ _).sum_mem (fun i _ => hu.1 i) hu.2 fun i _ => (W' i).2
  obtain ⟨y, hy, -, h1⟩ := hφ _ hm
  have hyx : e y = x' := Subtype.ext (by
    rw [he _ hm y hy, hx']
    simp only [hq']
    exact (sum_smul_sum _ (fun i => (W' i).1) fun j => (e (q j)).1).symm)
  have hψq : ∀ i, (ψ.toHomeomorph (q' i)).1 =
      ∑ j, (W' i).1 j • (φ.toHomeomorph (q j)).1 := fun i => by
    obtain ⟨z, hz, hz', -⟩ := hφ _ (W' i).2
    rw [← hz', ← over, show e z = q' i from Subtype.ext ((he _ (W' i).2 z hz).trans (hq' i).symm)]
  have h3 := (μ (φ.toHomeomorph y).1).orientValue_means (Matrix.of fun i j => (W' i).1 j)
    (fun i => (W' i).2.2) (fun j => (φ.toHomeomorph (q j)).1) (n (φ.toHomeomorph y).1)
  have hdt' : frameDet t ht (fun i => (q' i).1) =
      (Matrix.of fun i j => (W' i).1 j).det * frameDet t ht (fun i => (e (q i)).1) := by
    simp only [hq']
    exact frameDet_sum_smul t ht _ _
  simp only [Matrix.of_apply] at h3
  rw [← hyx, over] at h2
  simp only [hψq] at h2
  rw [h3, hdt', hdt] at h2
  rw [hds] at h1
  refine pos_of_mul_pos_left (b := ((Matrix.of R).det * (Matrix.of fun i j => (W' i).1 j).det *
    (μ (φ.toHomeomorph y).1).orientValue ((List.ofFn fun a : Fin k =>
      (φ.toHomeomorph (q a.succ)).1 - (φ.toHomeomorph (q 0)).1) ++ n (φ.toHomeomorph y).1)) ^ 2) ?_
    (sq_nonneg _)
  calc (0 : ℝ) < _ := mul_pos h1 h2
    _ = _ := by ring

/-- The sign of a point stratum of a complex with a chart makes the mark, read on the normal
vectors alone, positive. -/
theorem orient_support (φ : P.PictureIso S μ n) (x : P.Space)
    (hx : ((μ (φ.toHomeomorph x).1).stratum.1 : ℕ) = c) :
    0 < ((P.orient (P.support x.1) : ℤ) : ℝ) *
      (μ (φ.toHomeomorph x).1).orientValue (n (φ.toHomeomorph x).1) := by
  have hl : P.label (P.support x.1) = some (μ (φ.toHomeomorph x).1).stratum := φ.labelAt_eq x
  have hpos := Finset.card_pos.2 (nonempty_of_mem_faces x.2.2.2.1)
  have hle := P.card_le hl
  have hs : (P.support x.1).card = 0 + 1 := by omega
  obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hs
  have hxv : x.1 v = 1 := by
    have h := sum_eq_one P x (s := P.support x.1) (Finset.filter_subset _ _) subset_rfl
    rwa [hv, Finset.sum_singleton] at h
  have hd : frameDet (P.support x.1) hs (fun _ => x.1) = 1 := by
    have h : (P.support x.1).orderEmbOfFin hs 0 = v :=
      Finset.mem_singleton.1 (hv ▸ (P.support x.1).orderEmbOfFin_mem hs 0)
    rw [frameDet, Matrix.det_fin_one, Matrix.of_apply, h, hxv]
  obtain ⟨W, q, -, -, hq, hmean⟩ := φ.exists_frame hs ⟨_, hl, by omega⟩ (fun _ => x)
    (fun _ => subset_rfl) (by rw [hd]; exact one_ne_zero)
  have hqx : ∀ i, q i = x := fun i => Subtype.ext ((hq i).trans (by
    simp [show (W i).1 0 = 1 by simpa using (W i).2.2]))
  obtain ⟨y, hy, -, h⟩ := hmean _ (single_mem_stdSimplex ℝ 0)
  obtain rfl : y = x := Subtype.ext (by simpa [hqx] using hy)
  simp only [hqx, hd, mul_one] at h
  simpa using h

end FurtherTheory.ChartedSphere

end
