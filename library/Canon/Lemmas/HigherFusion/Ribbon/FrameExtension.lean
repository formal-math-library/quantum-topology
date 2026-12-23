/-
Frames with prescribed first two rows, extended near a closed set.
-/
import Canon.HigherFusion.Ribbon.Picture
import Canon.Lemmas.HigherFusion.Ribbon.AlignedNormals
import Canon.Lemmas.HigherFusion.Ribbon.SpreadExtension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.TietzeExtension

/-!
# Extension of frames

A path of matrices of positive determinant is a frame: its first two rows at time zero trivialise
the normal planes of curves.  When these rows are only aligned with a given continuous family of
maps onto the plane, they are moved onto it by multiplying the path with a straight path of
matrices from the correction to the unit; so a frame on a closed set extends to a neighbourhood
with exactly these rows, and on the closed set the straight path between the two frames runs
through positive determinants.

## Main definitions

* `HigherFusion.planeRows A`: the map of space to the plane given by the first two rows of `A`.
* `HigherFusion.setPlaneRows A L`: the matrix with the rows of `L` and the third row of `A`.

## Main results

* `HigherFusion.det_setPlaneRows_pos`: aligned rows keep the determinant positive.
* `HigherFusion.exists_frame_extension`: frames extend from a closed set.
-/

open scoped ContDiff Matrix Topology unitInterval
open Set Filter HigherBord

noncomputable section

namespace HigherFusion

/-- The map of space to the plane given by the first two rows of a matrix. -/
def planeRows (A : Matrix (Fin 3) (Fin 3) ℝ) : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.funLeft ℝ ℝ Fin.castSucc).comp (Matrix.toLin' A))

/-- The values of the first two rows. -/
theorem planeRows_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (i : Fin 2) :
    planeRows A v i = (A *ᵥ v) i.castSucc :=
  rfl

/-- The matrix with the rows of a map to the plane and the third row of a matrix. -/
def setPlaneRows (A : Matrix (Fin 3) (Fin 3) ℝ) (L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (Fin.snoc (fun i j => L (Pi.single j 1) i) (A (Fin.last 2)))

/-- The third row of the matrix with prescribed rows. -/
theorem setPlaneRows_last (A : Matrix (Fin 3) (Fin 3) ℝ) (L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) :
    setPlaneRows A L (Fin.last 2) = A (Fin.last 2) := by
  funext j
  simp only [setPlaneRows, Matrix.of_apply, Fin.snoc_last]

/-- The prescribed rows. -/
theorem setPlaneRows_castSucc (A : Matrix (Fin 3) (Fin 3) ℝ) (L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ)
    (i : Fin 2) : setPlaneRows A L i.castSucc = fun j => L (Pi.single j 1) i := by
  funext j
  simp only [setPlaneRows, Matrix.of_apply, Fin.snoc_castSucc]

/-- The first two rows of the matrix with prescribed rows. -/
@[simp]
theorem planeRows_setPlaneRows (A : Matrix (Fin 3) (Fin 3) ℝ)
    (L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) : planeRows (setPlaneRows A L) = L := by
  refine ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun j => LinearMap.ext_ring ?_)
  funext i
  simp [planeRows_apply, setPlaneRows_castSucc]

/-- Prescribing the rows of a matrix changes nothing. -/
@[simp]
theorem setPlaneRows_planeRows (A : Matrix (Fin 3) (Fin 3) ℝ) :
    setPlaneRows A (planeRows A) = A := by
  ext i j
  cases i using Fin.lastCases with
  | last => rw [setPlaneRows_last]
  | cast i => simp [setPlaneRows_castSucc, planeRows_apply]

/-- The prescribed rows enter affinely. -/
theorem setPlaneRows_combination (A : Matrix (Fin 3) (Fin 3) ℝ)
    (L L' : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) (c : ℝ) :
    setPlaneRows A ((1 - c) • L + c • L') =
      (1 - c) • setPlaneRows A L + c • setPlaneRows A L' := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    simp only [Matrix.add_apply, Matrix.smul_apply, setPlaneRows_last, smul_eq_mul]
    ring
  | cast i => simp [setPlaneRows_castSucc]

/-- The matrix with prescribed rows is continuous in both data. -/
theorem continuous_setPlaneRows :
    Continuous fun p : Matrix (Fin 3) (Fin 3) ℝ × ((Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ) =>
      setPlaneRows p.1 p.2 := by
  refine continuous_matrix fun i j => ?_
  cases i using Fin.lastCases with
  | last =>
    simp only [setPlaneRows_last]
    exact continuous_fst.matrix_elem _ _
  | cast i =>
    simp only [setPlaneRows_castSucc]
    fun_prop

/-- Rows aligned with those of a matrix of positive determinant give one. -/
theorem det_setPlaneRows_pos {A : Matrix (Fin 3) (Fin 3) ℝ}
    {L : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} (hA : 0 < A.det) (h : AreAligned L (planeRows A)) :
    0 < (setPlaneRows A L).det := by
  let f : ℝ → ℝ := fun c => (setPlaneRows A ((1 - c) • planeRows A + c • L)).det
  have hne : ∀ c ∈ Icc (0 : ℝ) 1, f c ≠ 0 := fun c hc h0 => by
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have h1 : planeRows A v = 0 := by
      refine (h.combination hc.1 hc.2).1.eq_zero_iff.1 ?_
      rw [← planeRows_setPlaneRows A ((1 - c) • planeRows A + c • L)]
      exact funext fun i => congrFun hv0 i.castSucc
    refine hA.ne' (Matrix.exists_mulVec_eq_zero_iff.1 ⟨v, hv, funext fun i => ?_⟩)
    cases i using Fin.lastCases with
    | last =>
      simpa only [Matrix.mulVec, setPlaneRows_last] using congrFun hv0 (Fin.last 2)
    | cast i => exact congrFun h1 i
  have hc : Continuous f :=
    (continuous_setPlaneRows.comp (continuous_const.prodMk (by fun_prop))).matrix_det
  have h0 : 0 < f 0 := by simpa [f] using hA
  have h1 : f 1 = (setPlaneRows A L).det := by simp [f]
  by_contra hle
  obtain ⟨c, hc', hc0⟩ := intermediate_value_Icc' zero_le_one hc.continuousOn
    (show (0 : ℝ) ∈ Icc (f 1) (f 0) from ⟨h1 ▸ not_lt.1 hle, h0.le⟩)
  exact hne c hc' hc0

/-- **Extension of frames.**  Let `L` be a continuous family of maps to the plane on the open set
`O`, and `R` one of matrices.  A frame ending at `R` on `M` and on the part of `O` in a closed set
`T`, with rows `L` over `T` and aligned with `L` on `M`, gives a frame ending at `R` with rows `L`
on a neighbourhood, the same over `T` and joined to the given one on `M` by straight paths of
positive determinant. -/
theorem exists_frame_extension {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    {O M T : Set X} (hO : IsOpen O) (hMO : M ⊆ O) (hM : ∀ x ∈ O, x ∈ closure M → x ∈ M)
    (hT : IsClosed T) {L : X → (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} (hL : ContinuousOn L O)
    {R : X → Matrix (Fin 3) (Fin 3) ℝ} (hR : ContinuousOn R O)
    {G : X → I → Matrix (Fin 3) (Fin 3) ℝ}
    (hG : ContinuousOn (fun p : X × I => G p.1 p.2) ((M ∪ O ∩ T) ×ˢ univ))
    (hdet : ∀ x ∈ M ∪ O ∩ T, ∀ t, 0 < (G x t).det) (hend : ∀ x ∈ M ∪ O ∩ T, G x 1 = R x)
    (hrows : ∀ x ∈ O ∩ T, planeRows (G x 0) = L x)
    (hal : ∀ x ∈ M, AreAligned (L x) (planeRows (G x 0))) :
    ∃ (O' : Set X) (G' : X → I → Matrix (Fin 3) (Fin 3) ℝ), IsOpen O' ∧ O' ⊆ O ∧ M ⊆ O' ∧
      O ∩ T ⊆ O' ∧ ContinuousOn (fun p : X × I => G' p.1 p.2) (O' ×ˢ univ) ∧
      (∀ x ∈ O', ∀ t, 0 < (G' x t).det) ∧ (∀ x ∈ O', G' x 1 = R x) ∧
      (∀ x ∈ O', planeRows (G' x 0) = L x) ∧ (∀ x ∈ O ∩ T, ∀ t, G' x t = G x t) ∧
      ∀ x ∈ M, ∀ s t : I, 0 < ((1 - (s : ℝ)) • G x t + (s : ℝ) • G' x t).det := by
  classical
  -- any continuous extension, ending at `R`
  let C : Set (O × I) := {p | (p.1 : X) ∈ M ∪ T}
  have hC : IsClosed C := by
    have h : IsClosed ((↑) ⁻¹' (M ∪ T) : Set O) := by
      refine IsClosed.union ?_ (hT.preimage continuous_subtype_val)
      exact isClosed_of_closure_subset fun x hx => hM x x.2
        (closure_mono (image_preimage_subset _ _) (closure_subtype.1 hx))
    exact h.preimage continuous_fst
  have hCmem : ∀ p ∈ C, (p.1 : X) ∈ M ∪ O ∩ T := fun p hp => hp.imp_right fun h => ⟨p.1.2, h⟩
  let f : C(C, Fin 3 → Fin 3 → ℝ) := ⟨fun p => G p.1.1 p.1.2,
    hG.comp_continuous (f := fun p : C => ((p.1.1 : X), p.1.2)) (by fun_prop)
      fun p => ⟨hCmem p.1 p.2, trivial⟩⟩
  obtain ⟨g, hg⟩ := f.exists_restrict_eq hC
  let g' : X → I → Matrix (Fin 3) (Fin 3) ℝ := fun x t =>
    if h : x ∈ O then g (⟨x, h⟩, t) else 0
  have hg'c : ContinuousOn (fun p : X × I => g' p.1 p.2) (O ×ˢ univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (g.continuous.comp (f := fun p : (O ×ˢ univ : Set (X × I)) =>
      ((⟨p.1.1, p.2.1⟩ : O), p.1.2)) (by fun_prop)).congr fun p => ?_
    exact (dif_pos p.2.1 : g' p.1.1 p.1.2 = _).symm
  have hg'eq : ∀ x ∈ M ∪ O ∩ T, ∀ t, g' x t = G x t := fun x hx t => by
    have hxO : x ∈ O := hx.elim (fun h => hMO h) And.left
    refine (dif_pos hxO).trans ?_
    exact DFunLike.congr_fun hg
      ⟨(⟨x, hxO⟩, t), show x ∈ M ∪ T from hx.imp_right And.right⟩
  let G₁ : X → I → Matrix (Fin 3) (Fin 3) ℝ := fun x t =>
    g' x t + (t : ℝ) • (R x - g' x 1)
  have hG₁c : ContinuousOn (fun p : X × I => G₁ p.1 p.2) (O ×ˢ univ) :=
    hg'c.add ((continuous_subtype_val.comp continuous_snd).continuousOn.smul
      ((hR.comp continuousOn_fst fun p hp => hp.1).sub
        (hg'c.comp (continuous_fst.prodMk continuous_const).continuousOn
          fun p hp => ⟨hp.1, trivial⟩)))
  have hG₁eq : ∀ x ∈ M ∪ O ∩ T, ∀ t, G₁ x t = G x t := fun x hx t => by
    simp [G₁, hg'eq x hx, hend x hx]
  have hG₁one : ∀ x, G₁ x 1 = R x := fun x => by simp [G₁]
  -- the rows at time zero corrected
  let O₀ : Set X := {x ∈ O | (G₁ x 0).det ≠ 0}
  have hG₀c : ContinuousOn (fun x => G₁ x 0) O :=
    hG₁c.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, trivial⟩
  have hO₀ : IsOpen O₀ := by
    exact ((continuous_id.matrix_det.comp_continuousOn hG₀c).isOpen_inter_preimage hO
      isOpen_compl_singleton :)
  let E : X → Matrix (Fin 3) (Fin 3) ℝ := fun x => setPlaneRows (G₁ x 0) (L x) - G₁ x 0
  let G₂ : X → I → Matrix (Fin 3) (Fin 3) ℝ := fun x t =>
    G₁ x t + (1 - (t : ℝ)) • (E x * (G₁ x 0)⁻¹ * G₁ x t)
  have hG₂c : ContinuousOn (fun p : X × I => G₂ p.1 p.2) (O₀ ×ˢ univ) := by
    have hinv : ContinuousOn (fun x => (G₁ x 0)⁻¹) O₀ := fun x hx => by
      refine ((continuousAt_matrix_inv _ ?_).comp_continuousWithinAt
        ((hG₀c x hx.1).mono (sep_subset _ _)) :)
      simpa [Ring.inverse_eq_inv'] using continuousAt_inv₀ hx.2
    have hE : ContinuousOn E O :=
      (continuous_setPlaneRows.comp_continuousOn (hG₀c.prodMk hL)).sub hG₀c
    have h1 := hG₁c.mono (prod_mono_left (sep_subset _ _) : O₀ ×ˢ (univ : Set I) ⊆ O ×ˢ univ)
    exact h1.add ((continuous_const.sub (continuous_subtype_val.comp
      continuous_snd)).continuousOn.smul
        ((((hE.mono (sep_subset _ _)).mul hinv).comp continuousOn_fst fun p hp => hp.1).mul h1))
  let O' : Set X := {x ∈ O₀ | ∀ t, 0 < (G₂ x t).det}
  have hO' : IsOpen O' := by
    refine isOpen_iff_mem_nhds.2 fun x hx => inter_mem (hO₀.mem_nhds hx.1) ?_
    have h := isCompact_univ.eventually_forall_of_forall_eventually
      (P := fun y (t : I) => 0 < (G₂ y t).det) (x₀ := x) fun t _ =>
        ContinuousAt.preimage_mem_nhds
          (f := fun p : X × I => (G₂ p.1 p.2).det) (t := Ioi 0)
          ((continuous_id.matrix_det.comp_continuousOn hG₂c).continuousAt
            ((hO₀.prod isOpen_univ).mem_nhds ⟨hx.1, mem_univ t⟩))
          (isOpen_Ioi.mem_nhds (show (0 : ℝ) < (G₂ x t).det from hx.2 t))
    exact h.mono fun y hy t => hy t (mem_univ t)
  have hT₂ : ∀ x ∈ O ∩ T, ∀ t, G₂ x t = G x t := fun x hx t => by
    have hE : E x = 0 := by
      simp [E, hG₁eq x (Or.inr hx), ← hrows x hx]
    simp [G₂, hE, hG₁eq x (Or.inr hx)]
  -- straight paths on `M`
  have hpath : ∀ x ∈ M, ∀ s t : I, 0 < ((1 - (s : ℝ)) • G x t + (s : ℝ) • G₂ x t).det := by
    intro x hx s t
    have he := hG₁eq x (Or.inl hx)
    set c : ℝ := (s : ℝ) * (1 - (t : ℝ))
    have hc : c ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg s.2.1 (sub_nonneg.2 t.2.2),
        mul_le_one₀ s.2.2 (sub_nonneg.2 t.2.2) (sub_le_self _ t.2.1)⟩
    have hA := hdet x (Or.inl hx) 0
    have heq : (1 - (s : ℝ)) • G x t + (s : ℝ) • G₂ x t =
        setPlaneRows (G x 0) ((1 - c) • planeRows (G x 0) + c • L x) * (G x 0)⁻¹ * G x t := by
      rw [setPlaneRows_combination, setPlaneRows_planeRows]
      simp only [G₂, E, he, c]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul,
        Matrix.mul_nonsing_inv _ (Ne.isUnit hA.ne'), Matrix.one_mul]
      module
    rw [heq, Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact mul_pos (mul_pos (det_setPlaneRows_pos hA
      (convex_setOf_areAligned _ (AreAligned.refl _) (hal x hx) (sub_nonneg.2 hc.2) hc.1
        (sub_add_cancel 1 c))) (inv_pos.2 hA)) (hdet x (Or.inl hx) t)
  have hmemO₀ : ∀ x ∈ M ∪ O ∩ T, x ∈ O₀ := fun x hx =>
    ⟨hx.elim (fun h => hMO h) And.left, by rw [hG₁eq x hx]; exact (hdet x hx 0).ne'⟩
  refine ⟨O', G₂, hO', fun x hx => hx.1.1, fun x hx => ⟨hmemO₀ x (Or.inl hx), fun t => ?_⟩,
    fun x hx => ⟨hmemO₀ x (Or.inr hx), fun t => hT₂ x hx t ▸ hdet x (Or.inr hx) t⟩,
    hG₂c.mono (prod_mono_left fun x hx => hx.1), fun x hx => hx.2, fun x _ => ?_,
    fun x hx => ?_, hT₂, hpath⟩
  · simpa using hpath x hx 1 t
  · simp [G₂, hG₁one]
  · simp [G₂, E, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ (Ne.isUnit hx.1.2)]

end HigherFusion

end
