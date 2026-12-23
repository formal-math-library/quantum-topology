/-
The linear forms of the sector blocks and derivatives of functions with their signs.
-/
import Canon.Lemmas.HandleCalculus.AdaptedBall.Blocks
import Canon.Lemmas.HandleCalculus.Corner.FunctionTube
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Forms of the corner

In coordinates `(P, Q)` of the opened plane the forms `-P`, `Q`, `P - Q` with sum zero are, in turn,
non-negative on their block and vanish there on the face with the preceding one.  A function with
the same signs has at the origin a derivative killing the surface and that face; it is positive
along the other face of the block unless it vanishes.

## Main definitions and results

* `HandleCalculus.blockForm`, `HandleCalculus.mem_sectorBlock_iff_blockForm`.
* `HandleCalculus.derivative_of_blockSigns`.
* `HandleCalculus.nonneg_of_eventually_nonneg_line`.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HandleCalculus

/-- The coordinates `(P, Q)` of the opened plane. -/
def planeCoords : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 2 → ℝ) :=
  (pairEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 2 → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))).comp
      (splitPlane : EuclideanSpace ℝ (Fin 4) →L[ℝ] _))

/-- The point of the opened plane with given coordinates. -/
def planePoint (p : Fin 2 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  splitPlane.symm (0, pairEquiv.symm p)

theorem planeCoords_planePoint (p : Fin 2 → ℝ) : planeCoords (planePoint p) = p := by
  simp [planeCoords, planePoint]

/-- The forms of the three blocks, with sum zero. -/
def blockForm : Fin 3 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  ![-(ContinuousLinearMap.proj 0).comp planeCoords, (ContinuousLinearMap.proj 1).comp planeCoords,
    (ContinuousLinearMap.proj 0).comp planeCoords - (ContinuousLinearMap.proj 1).comp planeCoords]

/-- The values of the forms. -/
theorem blockForm_apply (x : EuclideanSpace ℝ (Fin 4)) :
    blockForm 0 x = -planeCoords x 0 ∧ blockForm 1 x = planeCoords x 1 ∧
      blockForm 2 x = planeCoords x 0 - planeCoords x 1 := by
  simp [blockForm]

/-- A block is where its form is not negative and the next one not positive. -/
theorem mem_sectorBlock_iff_blockForm {c : Fin 3} {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ sectorBlock c ↔ 0 ≤ blockForm c x ∧ blockForm (c + 1) x ≤ 0 := by
  rw [mem_sectorBlock_iff, mem_sector_iff]
  obtain ⟨s0, s1, s2⟩ := sectorForm_eq (splitPlane x).2
  obtain ⟨f0, f1, f2⟩ := blockForm_apply x
  have e : planeCoords x = pairEquiv (splitPlane x).2 := rfl
  rw [e] at f0 f1 f2
  fin_cases c
  · simp [s0, f0, f1]
  · simp [s1, f1, f2]
  · simp [s2, f0, f2]

/-- On a block its form vanishes exactly on the preceding block, the next one exactly on the
next block. -/
theorem blockForm_eq_zero_iff {c : Fin 3} {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ sectorBlock c) :
    (blockForm c x = 0 ↔ x ∈ sectorBlock (c + 2)) ∧
      (blockForm (c + 1) x = 0 ↔ x ∈ sectorBlock (c + 1)) := by
  rw [mem_sectorBlock_iff_blockForm] at hx ⊢
  rw [mem_sectorBlock_iff_blockForm]
  obtain ⟨f0, f1, f2⟩ := blockForm_apply x
  fin_cases c <;> simp [f0, f1, f2] at hx ⊢ <;> refine ⟨?_, ?_⟩ <;> constructor <;> intro h <;>
    first | (constructor <;> linarith [hx.1, hx.2]) | linarith [hx.1, hx.2, h.1, h.2]

/-- A function which is not negative on a short ray from a zero has no negative derivative along
it. -/
theorem nonneg_of_eventually_nonneg_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → ℝ} {p v : E} (hG : DifferentiableAt ℝ G p) (h0 : G p = 0)
    (h : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ G (p + t • v)) : 0 ≤ fderiv ℝ G p v := by
  have hd : HasDerivAt (fun t : ℝ => G (p + t • v)) (fderiv ℝ G p v) 0 :=
    hG.hasFDerivAt.hasLineDerivAt v
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) fun t ht => (mem_Ioi.1 ht).ne')) ?_
  filter_upwards [h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  simp only [slope_def_field, zero_smul, add_zero, h0, sub_zero]
  exact div_nonneg ht ht0.le

/-- The ray between the block `c + 2` and the block `c`. -/
def faceRay : Fin 3 → EuclideanSpace ℝ (Fin 4) :=
  fun c => planePoint (![![0, -1], ![-1, 0], ![1, 1]] c)

theorem planeCoords_faceRay : planeCoords (faceRay 0) = ![0, -1] ∧
    planeCoords (faceRay 1) = ![-1, 0] ∧ planeCoords (faceRay 2) = ![1, 1] := by
  simp [faceRay, planeCoords_planePoint]

/-- Each form is `1` along the other face of its block. -/
theorem blockForm_faceRay_succ (c : Fin 3) : blockForm c (faceRay (c + 1)) = 1 := by
  obtain ⟨r0, r1, r2⟩ := planeCoords_faceRay
  obtain ⟨a0, -, -⟩ := blockForm_apply (faceRay 1)
  obtain ⟨-, b1, -⟩ := blockForm_apply (faceRay 2)
  obtain ⟨-, -, c2⟩ := blockForm_apply (faceRay 0)
  fin_cases c <;> simp [a0, b1, c2, r0, r1, r2]

/-- A ray lies in the two blocks beside it. -/
theorem smul_faceRay_mem {c : Fin 3} {t : ℝ} (ht : 0 ≤ t) :
    t • faceRay c ∈ sectorBlock c ∧ t • faceRay c ∈ sectorBlock (c + 2) := by
  simp only [mem_sectorBlock_iff_blockForm, map_smul, smul_eq_mul]
  obtain ⟨r0, r1, r2⟩ := planeCoords_faceRay
  obtain ⟨a0, a1, a2⟩ := blockForm_apply (faceRay 0)
  obtain ⟨b0, b1, b2⟩ := blockForm_apply (faceRay 1)
  obtain ⟨c0, c1, c2⟩ := blockForm_apply (faceRay 2)
  fin_cases c <;> simp [a0, a1, a2, b0, b1, b2, c0, c1, c2, r0, r1, r2, ht]

/-- A derivative with the signs of a block. -/
theorem derivative_of_blockSigns {c : Fin 3} {G : EuclideanSpace ℝ (Fin 4) → ℝ}
    (hG : DifferentiableAt ℝ G 0) (h0 : G 0 = 0)
    (hpos : ∀ᶠ z in 𝓝 0, z ∈ sectorBlock c → 0 ≤ G z)
    (hneg : ∀ᶠ z in 𝓝 0, z ∈ sectorBlock (c + 2) → G z ≤ 0) :
    fderiv ℝ G 0 (faceRay c) = 0 ∧ 0 ≤ fderiv ℝ G 0 (faceRay (c + 1)) ∧
      (fderiv ℝ G 0 ≠ 0 → 0 < fderiv ℝ G 0 (faceRay (c + 1))) := by
  have hray : ∀ v, Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ (Fin 4))) :=
    fun v => ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ v)).mono_left
      nhdsWithin_le_nhds
  have hge : ∀ v, (∀ t : ℝ, 0 ≤ t → t • v ∈ sectorBlock c) → 0 ≤ fderiv ℝ G 0 v := fun v hv => by
    refine nonneg_of_eventually_nonneg_line hG h0 ?_
    filter_upwards [(hray v).eventually hpos, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
    simpa using ht (hv t ht0.le)
  have hle : ∀ v, (∀ t : ℝ, 0 ≤ t → t • v ∈ sectorBlock (c + 2)) →
      fderiv ℝ G 0 v ≤ 0 := fun v hv => by
    have := nonneg_of_eventually_nonneg_line hG.neg (by simp [h0]) (v := v) (by
      filter_upwards [(hray v).eventually hneg, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
      simpa using ht (hv t ht0.le))
    rw [fderiv_neg] at this
    simpa using this
  have hu : fderiv ℝ G 0 (faceRay c) = 0 :=
    le_antisymm (hle _ fun t ht => (smul_faceRay_mem ht).2)
      (hge _ fun t ht => (smul_faceRay_mem ht).1)
  have hm : 0 ≤ fderiv ℝ G 0 (faceRay (c + 1)) := hge _ fun t ht => by
    have h := (smul_faceRay_mem (c := c + 1) ht).2
    rwa [show c + 1 + 2 = c by fin_cases c <;> rfl] at h
  refine ⟨hu, hm, fun hne => hm.lt_of_ne fun hm0 => hne ?_⟩
  have hker : ∀ v, planeCoords v = 0 → fderiv ℝ G 0 v = 0 := fun v hv => by
    have hv' : ∀ t : ℝ, ∀ d, t • v ∈ sectorBlock d := fun t d => by
      simp only [mem_sectorBlock_iff_blockForm, map_smul, smul_eq_mul]
      obtain ⟨a0, a1, a2⟩ := blockForm_apply v
      fin_cases d <;> simp [a0, a1, a2, hv]
    exact le_antisymm (hle v fun t _ => hv' t _) (hge v fun t _ => hv' t _)
  ext v
  obtain ⟨α, β, hαβ⟩ : ∃ α β : ℝ,
      planeCoords (v - α • faceRay c - β • faceRay (c + 1)) = 0 := by
    obtain ⟨r0, r1, r2⟩ := planeCoords_faceRay
    fin_cases c
    · refine ⟨-planeCoords v 1, -planeCoords v 0, ?_⟩
      ext i
      fin_cases i <;> simp [r0, r1, Matrix.vecHead, Matrix.vecTail]
    · refine ⟨planeCoords v 1 - planeCoords v 0, planeCoords v 1, ?_⟩
      ext i
      fin_cases i <;> simp [r1, r2, Matrix.vecHead, Matrix.vecTail]
    · refine ⟨planeCoords v 0, planeCoords v 0 - planeCoords v 1, ?_⟩
      ext i
      fin_cases i <;> simp [r2, r0, Matrix.vecHead, Matrix.vecTail]
  have := hker _ hαβ
  simpa [hu, ← hm0] using this

/-- The three rays add up to zero. -/
theorem faceRay_sum : faceRay 0 + faceRay 1 + faceRay 2 = 0 := by
  simp only [faceRay, planePoint, ← map_add]
  simp [← map_add, Prod.ext_iff]

end HandleCalculus

end
