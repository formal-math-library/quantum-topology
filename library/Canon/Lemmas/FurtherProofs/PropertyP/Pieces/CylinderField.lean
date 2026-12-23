/-
Complex structures on cylinders in a framed four-manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CarriedField
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.CylinderMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PathMap
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SegmentFrame

/-!
# Complex structures on cylinders

A complex structure on a framed four-manifold is, on a cylinder in it, that of one slice up to a
homotopy.  So the inclusion of the cylinder carries the complex structure of the slice, for every
frame of the cylinder which turns against that of the product by the right rotations.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.carriesField_of_motion`
* `FurtherProofs.PropertyP.IsCylinderMap.isPart_comp_symm`
* `FurtherProofs.PropertyP.IsCylinderMap.carriesField_comp_symm`
* `FurtherProofs.PropertyP.IsCylinderMap.exists_carriesField`
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Manifold Manifold.ClosedBall Function InnerProductSpace
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Complex structures after a motion.**  A motion takes each point `x = m (1, x)` of a piece to a
point `m (0, x)` where the frames are joined by a segment.  Then the map carries the complex
structure at the points `m (0, x)`. -/
theorem Piece.IsPart.carriesField_of_motion {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y : Piece G q}
    {φ : X → Y} (hφ : IsPart φ) {m : ℝ × X → X} (hm : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ m)
    (hm1 : ∀ x, m (1, x) = x) (hmG : ∀ (g : G) t x, m (t, g • x) = g • m (t, x))
    (h : ∀ x, ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • A).det ≠ 0) ∧
        ∀ i, mfderiv (𝓡 4) (𝓡 4) φ (m (0, x)) (X.frame i (m (0, x))) =
          ∑ j, A i j • Y.frame j (φ (m (0, x)))) {u : Y → ℍ[ℝ]} (hu : IsField u) :
    CarriesField φ (fun x => u (φ (m (0, x)))) u := by
  obtain ⟨B, hB, hB0, hBG, hB'⟩ := hφ.exists_matrixFun
  obtain ⟨w, hw, hw1, hw0, hwu, hwG⟩ := exists_conj_path (q := fun p => u (φ (m p)))
    (hu.contMDiff.comp (hφ.contMDiff.comp hm)) fun p => hu.mul_self _
  have hwG' : ∀ (g : G) t x, w (t, g • x) = w (t, x) := fun g t x =>
    hwG _ _ (fun t => by rw [hmG, hφ.map_smul, hu.smul]) t
  let χ : ℝ → ℝ := Real.smoothTransition
  have hχ : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)) ∞ fun p : ℝ × X => (χ p.1, p.2) :=
    (Real.smoothTransition.contDiff.comp_contMDiff contMDiff_fst).prodMk contMDiff_snd
  have h0 : ContMDiff (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ fun p : ℝ × X => m (0, p.2) :=
    hm.comp (contMDiff_const.prodMk contMDiff_snd)
  refine ⟨{
    left := fun x => w (1, x)
    right := fun _ => 1
    path := fun p => ((1 - χ p.1) • 1 + χ p.1 • B (m (0, p.2))) * (B (m (0, p.2)))⁻¹ *
      B (m (χ p.1, p.2)) * (pairTurn (w (χ p.1, p.2)) 1)ᵀ
    contMDiff_left := hw.comp (contMDiff_const.prodMk contMDiff_id)
    contMDiff_right := contMDiff_const
    contMDiff_path := fun i j p => by
      have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ fun p : ℝ × X => χ p.1 :=
        Real.smoothTransition.contDiff.comp_contMDiff contMDiff_fst
      refine contMDiffAt_mul_apply (contMDiffAt_mul_apply (contMDiffAt_mul_apply (fun i j => ?_)
        (contMDiffAt_inv_apply (fun i j => (hB i j).comp h0 p) (hB0 _).ne'))
          fun i j => (hB i j).comp (hm.comp hχ) p) (fun i j =>
            contMDiffAt_pairTurn (hw.comp hχ p) contMDiffAt_const j i) i j
      exact ((contMDiff_const.sub h1).mul contMDiff_const).add (h1.mul ((hB i j).comp h0)) p
    norm_left := fun _ => hw1 _
    norm_right := fun _ => norm_one
    det_ne_zero := fun p => by
      obtain ⟨A, hA, hA'⟩ := h p.2
      have h1 : B (m (0, p.2)) = A := matrix_eq_of_sum_smul_eq Y.isLocalFrameOn fun i =>
        (hB' _ i).symm.trans (hA' i)
      simp only [Matrix.det_mul, Matrix.det_transpose, det_pairTurn, hw1, norm_one, one_pow,
        mul_one, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      refine mul_ne_zero (mul_ne_zero ?_ (inv_ne_zero (hB0 _).ne')) (hB0 _).ne'
      rw [h1]
      exact hA _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    left_smul := fun g x => hwG' g 1 x
    right_smul := fun _ _ => rfl
    path_smul := fun g t x => by simp only [hmG, hBG, hwG']
    path_zero := fun x => by
      simp [χ, hw0, Matrix.nonsing_inv_mul _ (hB0 (m (0, x))).ne'.isUnit] }, fun i x => ?_,
    fun x => ?_⟩
  · have h1 := pairTurn_star_mul (hw1 (1, x)) norm_one
    rw [← transpose_pairTurn] at h1
    simp only [SpinTurn.matrix, χ, Real.smoothTransition.one, sub_self, zero_smul, zero_add,
      one_smul, mul_assoc, h1, mul_one, hm1]
    rw [← mul_assoc, Matrix.mul_nonsing_inv _ (hB0 _).ne'.isUnit, one_mul]
    exact hB' x i
  · have h1 := hwu 1 x
    rwa [hm1] at h1

variable {N E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {G : Type} [Group G] [MulAction G N] {q q' : G → ℍ[ℝ]}
  {P : Piece G q} {Φ : ℝ × N → P} (h : IsCylinderMap (𝓡 4) J G univ Φ)

section Part

variable {R : Piece G q} {τ : R → ℝ} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
  {k : OpenPartialHomeomorph (ℝ × N) R} (hk : IsProductPart G f R.frame univ τ A k)

include hk

/-- A product part for all times is a product. -/
private theorem IsProductPart.exists_eq_and_symm_apply :
    (∀ x, ∃ p, k p = x) ∧ (∀ p, k.symm (k p) = p) ∧
      ContMDiff (𝓡 4) (𝓘(ℝ, ℝ).prod J) ∞ k.symm := by
  have h1 : k.target = univ := hk.target_eq.trans (eq_univ_of_forall fun _ => trivial)
  exact ⟨fun x => ⟨_, k.right_inv (h1.superset trivial)⟩,
    fun p => k.left_inv (hk.mem_source trivial), contMDiffOn_univ.1 (h1 ▸ hk.contMDiffOn_symm)⟩

include h

/-- The inclusion of a cylinder in the frames. -/
private theorem IsCylinderMap.mfderiv_comp_symm (p : ℝ × N) {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : ∀ i, mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) =
      ∑ j, M i j • P.frame j (Φ p)) (i : Fin 4) :
    mfderiv (𝓡 4) (𝓡 4) (fun x => Φ (k.symm x)) (k p) (R.frame i (k p)) =
      ∑ j, ((A p.2)ᵀ * M) i j • P.frame j (Φ p) := by
  obtain ⟨-, hk1, hks⟩ := hk.exists_eq_and_symm_apply
  have h0 : ContMDiff (𝓡 4) (𝓡 4) ∞ fun x => Φ (k.symm x) :=
    ContMDiff.comp (contMDiffOn_univ.1 (by simpa using h.contMDiffOn)) hks
  have h1 := mfderiv_comp_apply p ((h0 (k p)).mdifferentiableAt (by simp))
    ((hk.contMDiffAt (p := p) trivial).mdifferentiableAt (by simp)) (turnedFrame f A i p)
  rw [hk.mfderiv_turnedFrame trivial, show (fun x => Φ (k.symm x)) ∘ k = Φ from
    funext fun p => congrArg Φ (hk1 p)] at h1
  refine h1.symm.trans ?_
  rw [turnedFrame, map_sum]
  simp only [_root_.map_smul, hM]
  exact sum_smul_sum_smul _ _ _ _

/-- **The inclusion of a cylinder** is an embedding for every frame of the cylinder. -/
theorem IsCylinderMap.isPart_comp_symm (hpos : ∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) = ∑ j, A i j • P.frame j (Φ p)) :
    Piece.IsPart fun x => Φ (k.symm x) := by
  obtain ⟨hk0, hk1, hks⟩ := hk.exists_eq_and_symm_apply
  refine ⟨fun x y hxy => ?_, ContMDiff.comp (contMDiffOn_univ.1 (by simpa using h.contMDiffOn)) hks,
    fun g x => ?_, fun x => ?_⟩ <;> obtain ⟨p, rfl⟩ := hk0 x
  · obtain ⟨p', rfl⟩ := hk0 y
    simp only [hk1] at hxy
    rw [h.injOn trivial trivial hxy]
  · rw [← hk.smul g p.1 p.2 trivial, hk1, hk1]
    exact h.smul g p.1 p.2 trivial
  · obtain ⟨M, hM, hM'⟩ := hpos p
    refine ⟨(A p.2)ᵀ * M, ?_, fun i => ?_⟩
    · rwa [Matrix.det_mul, Matrix.det_transpose,
        (Matrix.mem_specialOrthogonalGroup_iff.1 (hk.turn_mem _)).2, one_mul]
    · rw [hk1]
      exact h.mfderiv_comp_symm hk p hM' i

end Part

include h in
/-- **A cylinder carries the complex structure** of a slice if its frame turns against that of the
product by rotations which are joined by segments to the derivatives on the slice. -/
theorem IsCylinderMap.carriesField_comp_symm {R : Piece G q} {τ : R → ℝ}
    {A : N → Matrix (Fin 4) (Fin 4) ℝ} {k : OpenPartialHomeomorph (ℝ × N) R}
    (hk : IsProductPart G f R.frame univ τ A k)
    (hpos : ∀ p, ∃ B : Matrix (Fin 4) (Fin 4) ℝ, 0 < B.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) = ∑ j, B i j • P.frame j (Φ p))
    (hA : ∀ y, ∃ B : Matrix (Fin 4) (Fin 4) ℝ,
      (∀ t ∈ Icc (0 : ℝ) 1, ((1 - t) • A y + t • B).det ≠ 0) ∧ ∀ i,
        mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ (0, y) (cylinderFrame f i (0, y)) =
          ∑ j, B i j • P.frame j (Φ (0, y))) {u : P → ℍ[ℝ]} (hu : Piece.IsField u) :
    Piece.CarriesField (fun x => Φ (k.symm x)) (fun x => u (Φ (0, (k.symm x).2))) u := by
  obtain ⟨hk0, hk1, hks⟩ := hk.exists_eq_and_symm_apply
  have h1 := (h.isPart_comp_symm hk hpos).carriesField_of_motion
    (m := fun p => k (p.1 * (k.symm p.2).1, (k.symm p.2).2))
    (ContMDiff.comp (fun p => hk.contMDiffAt trivial)
      ((contMDiff_fst.mul (contMDiff_fst.comp (hks.comp contMDiff_snd))).prodMk
        (contMDiff_snd.comp (hks.comp contMDiff_snd)))) (fun x => ?_) (fun g t x => ?_)
    (fun x => ?_) hu
  · simpa only [hk1, zero_mul] using h1
  · obtain ⟨p, rfl⟩ := hk0 x
    simp [hk1]
  · obtain ⟨p, rfl⟩ := hk0 x
    rw [← hk.smul g p.1 p.2 trivial, hk1, hk1, hk.smul g _ _ trivial]
  · obtain ⟨B, hB, hB'⟩ := hA (k.symm x).2
    rw [zero_mul, hk1]
    refine ⟨(A (k.symm x).2)ᵀ * B, fun t ht h0 => hB t ht ?_, h.mfderiv_comp_symm hk _ hB'⟩
    have h2 := Matrix.mem_specialOrthogonalGroup_iff.1 (hk.turn_mem (k.symm x).2)
    have h3 : (1 - t) • (1 : Matrix (Fin 4) (Fin 4) ℝ) + t • ((A (k.symm x).2)ᵀ * B) =
        (A (k.symm x).2)ᵀ * ((1 - t) • A (k.symm x).2 + t • B) := by
      rw [mul_add, Matrix.mul_smul, Matrix.mul_smul, (Matrix.mem_orthogonalGroup_iff' _ _).1 h2.1]
    rwa [h3, Matrix.det_mul, Matrix.det_transpose, h2.2, one_mul] at h0

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [BoundarylessManifold J N]

include h in
/-- **Cylinders carry complex structures.**  There are rotations so that the inclusion of a cylinder
carries the complex structure of a slice whenever the frame of the cylinder turns against that of
the product by these rotations. -/
theorem IsCylinderMap.exists_carriesField (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f q')
    (hpos : ∀ p, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i,
      mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡 4) Φ p (cylinderFrame f i p) = ∑ j, A i j • P.frame j (Φ p))
    {u : P → ℍ[ℝ]} (hu : Piece.IsField u) :
    ∃ A : N → Matrix (Fin 4) (Fin 4) ℝ, (∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k) ∧
      (∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) ∧ (∀ (g : G) y, A (g • y) = A y) ∧
      ∀ ⦃R : Piece G q⦄ ⦃τ : R → ℝ⦄ ⦃k : OpenPartialHomeomorph (ℝ × N) R⦄,
        IsProductPart G f R.frame univ τ A k → Piece.IsPart (fun x => Φ (k.symm x)) ∧
          Piece.CarriesField (fun x => Φ (k.symm x)) (fun x => u (Φ (0, (k.symm x).2))) u := by
  have hΦ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod J) (𝓡 4) ∞ Φ := fun p =>
    h.isLocalDiffeomorphAt isOpen_univ p trivial
  obtain ⟨M, hM, -, hM'⟩ := exists_frameMatrix hΦ (isLocalFrameOn_cylinderFrame hf) P.isLocalFrameOn
  have hM0 : ∀ p, 0 < (M p).det := fun p => by
    obtain ⟨B, hB, hB'⟩ := hpos p
    rwa [matrix_eq_of_sum_smul_eq P.isLocalFrameOn fun i => (hM' p i).symm.trans (hB' i)]
  have hMG : ∀ (g : G) y, M (0, g • y) = M (0, y) := fun g y =>
    matrix_eq_of_sum_smul_eq (w := Φ (0, g • y)) P.isLocalFrameOn fun i => by
      have h1 := h.mfderiv_smul_mfderiv isOpen_univ P.isTwist ht g (p := (0, y)) trivial i
      rw [hM', map_sum] at h1
      refine (hM' _ i).symm.trans (h1.symm.trans (Finset.sum_congr rfl fun j _ => ?_))
      rw [_root_.map_smul, P.isTwist.mfderiv_smul, ← h.smul g 0 y trivial]
  -- the rotations
  let w : N → Fin 4 → EuclideanSpace ℝ (Fin 4) := fun y i => WithLp.toLp 2 (M (0, y) i)
  let A : N → Matrix (Fin 4) (Fin 4) ℝ := fun y =>
    Matrix.of fun i k => gramSchmidtNormed ℝ (w y) i k
  have hw : ∀ y, w y ∈ PositiveFrames 4 := fun y => mem_positiveFrames_iff.2 (hM0 _)
  have hws : ContMDiff J 𝓘(ℝ, Fin 4 → EuclideanSpace ℝ (Fin 4)) ∞ w := contMDiff_pi_space.2 fun i =>
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.contMDiff.comp (contMDiff_pi_space.2 fun j =>
      (hM i j).comp (contMDiff_const.prodMk contMDiff_id))
  have hA : ∀ y, A y ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := fun y =>
    gramSchmidtNormed_mem (hw y)
  refine ⟨A, fun i k y => ?_, hA, fun g y => by simp only [A, w, hMG], fun R τ k hk => ?_⟩
  · have h1 := ContDiffAt.comp_contMDiffAt (g := fun w => gramSchmidtNormed ℝ w i) (f := w)
      (contDiffAt_gramSchmidtNormed (PositiveFrames.linearIndependent_and_span_eq_top (hw y)).1 i)
        (hws y)
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.contMDiff.contMDiffAt.comp y h1
  refine ⟨h.isPart_comp_symm hk hpos, h.carriesField_comp_symm hk hpos (fun y => ⟨_, fun t ht => ?_,
    hM' (0, y)⟩) hu⟩
  refine (lt_of_lt_of_eq (mem_positiveFrames_iff.1 (PositiveFrames.lineMap_gramSchmidtNormed_mem
    (hw y) (sub_nonneg.2 ht.2) (sub_le_self 1 ht.1))) (congrArg Matrix.det ?_)).ne'
  ext i j
  simp [A, w, add_comm]

end FurtherProofs.PropertyP
