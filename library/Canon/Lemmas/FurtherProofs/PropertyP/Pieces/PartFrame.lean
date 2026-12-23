/-
Frames of a piece which continue the frame of a part.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Spin

/-!
# Changes of the frame of a part, cut off

Let `φ` embed the piece `R` in the piece `X`.  A change of the frame of `R` by homotopic unit
functions and a homotopy is cut off, so that `X` has a frame which is that of `R` on a compact
subset of `R` and that of `X` off a larger one.

## Main definitions

* `FurtherProofs.PropertyP.IsUnitHomotopy H w`: homotopies from one to an invariant unit function.

## Main results

* `FurtherProofs.PropertyP.Piece.IsPart.exists_path`: the homotopy, cut off.
* `FurtherProofs.PropertyP.Piece.IsPart.exists_spinTurn`: the change of the frame, cut off.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X R : Piece G q}

namespace SpinTurn

variable (T : SpinTurn X)

/-- A path of invertible matrices from one consists of matrices of positive determinant. -/
theorem det_path_pos (p : ℝ × X) : 0 < (T.path p).det := by
  have hc : Continuous fun t : ℝ => (T.path (t, p.2)).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      (T.contMDiff_path i j).continuous.comp (Continuous.prodMk_left p.2))
  by_contra! h
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0) ⟨p.1, h⟩
    ⟨0, by simp [T.path_zero]⟩
  exact T.det_ne_zero (t, p.2) ht

theorem contMDiff_matrix (i j : Fin 4) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun x => T.matrix x i j := fun x =>
  contMDiffAt_mul_apply (fun i j => (T.contMDiff_path i j).comp
    (contMDiff_const.prodMk contMDiff_id) x) (fun i j => contMDiffAt_pairTurn (T.contMDiff_left x)
      (T.contMDiff_right x) i j) i j

theorem det_matrix_pos (x : X) : 0 < (T.matrix x).det := by
  rw [matrix, Matrix.det_mul, det_pairTurn, T.norm_left, T.norm_right]
  simpa using T.det_path_pos (1, x)

theorem matrix_smul (g : G) (x : X) : T.matrix (g • x) = T.matrix x := by
  simp only [matrix, T.path_smul, T.left_smul, T.right_smul]

variable {T} in
/-- Changes of the frame within its spin structure preserve the orientation. -/
theorem IsTurn.isPart {Y : Piece G q} {f : X → Y} (hT : T.IsTurn f) (hf : Function.Injective f)
    (hfs : ContMDiff (𝓡 4) (𝓡 4) ∞ f) (hfG : ∀ (g : G) x, f (g • x) = g • f x) :
    Piece.IsPart f where
  injective := hf
  contMDiff := hfs
  map_smul := hfG
  exists_matrix x := ⟨T.matrix x, T.det_matrix_pos x, fun i => hT i x⟩

/-- The changed frame. -/
def frame (i : Fin 4) (x : X) : TangentSpace (𝓡 4) x := ∑ j, T.matrix x i j • X.frame j x

theorem isLocalFrameOn_frame : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ T.frame univ :=
  (isLocalFrameOn_sum_smul X.isLocalFrameOn T.contMDiff_matrix T.det_matrix_pos).1

theorem isTwist_frame : IsTwist T.frame q where
  contMDiff_smul := X.isTwist.contMDiff_smul
  eq_one_of_smul_eq := X.isTwist.eq_one_of_smul_eq
  mfderiv_smul g i x := by
    rw [frame, map_sum, frame, T.matrix_smul]
    exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, X.isTwist.mfderiv_smul]
  norm_eq_one := X.isTwist.norm_eq_one
  mul := X.isTwist.mul

variable {T} in
theorem IsReflAt.frame_eq {x : X} (h : T.IsReflAt x) (i : Fin 4) : T.frame i x = X.frame i x := by
  simp [frame, h.matrix_eq_one, Matrix.one_apply]

end SpinTurn

/-- The functions `H` join one to the invariant unit function `w`. -/
structure IsUnitHomotopy (H : ℝ × X → ℍ[ℝ]) (w : X → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℍ[ℝ]) ∞ H
  norm_eq (p : ℝ × X) : ‖H p‖ = 1
  smul_eq (g : G) (t : ℝ) (x : X) : H (t, g • x) = H (t, x)
  apply_zero (x : X) : H (0, x) = 1
  apply_one (x : X) : H (1, x) = w x

namespace Piece.IsPart

variable {φ : R → X} (hφ : IsPart φ)
include hφ

/-- Where the frames correspond, a part is an identification. -/
theorem exists_identification [Nonempty R] {O : Set R} (hO : IsOpen O)
    (h : ∀ x ∈ O, ∀ i, mfderiv (𝓡 4) (𝓡 4) φ x (R.frame i x) = X.frame i (φ x)) :
    ∃ j : OpenPartialHomeomorph R X, ⇑j = φ ∧ j.source = O ∧
      IsFrameIdentification R.frame X.frame j := by
  obtain ⟨j, h1, -, h2, h3, h4⟩ := exists_openPartialHomeomorph_of_injOn hO hφ.injective.injOn
    fun x _ => hφ.isLocalDiffeomorph x
  refine ⟨j, h2, h1, h3, h4, fun x hx i => ?_⟩
  rw [h2]
  exact h x (h1.subset hx) i

/-- A function on a part which is the restriction of a function off a set with closed image is
continued by this function. -/
theorem contMDiff_extend_of_isClosed {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : R → V}
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ g) {c : X → V} (hc : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ c) {K : Set R}
    (hK : IsClosed (φ '' K)) (hgK : ∀ x ∉ K, g x = c (φ x)) :
    ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ (Function.extend φ g c) := fun y => by
  by_cases hy : y ∈ φ '' K
  · obtain ⟨x, -, rfl⟩ := hy
    have h1 : ContMDiffAt (𝓡 4) 𝓘(ℝ, V) ∞ (Function.extend φ g c ∘ φ) x := by
      rw [Function.extend_comp hφ.injective]
      exact hg x
    exact (hφ.isLocalDiffeomorph x).contMDiffAt_comp_iff.1 h1
  · refine (hc y).congr_of_eventuallyEq ?_
    filter_upwards [hK.isOpen_compl.mem_nhds hy] with z hz
    by_cases h : ∃ x, φ x = z
    · obtain ⟨x, rfl⟩ := h
      rw [hφ.injective.extend_apply]
      exact hgK x fun hx => hz ⟨x, hx, rfl⟩
    · exact Function.extend_apply' _ _ _ h

/-- A function on a part which is the restriction of a function off a compact subset is continued by
this function. -/
theorem contMDiff_extend {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : R → V}
    (hg : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ g) {c : X → V} (hc : ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ c) {K : Set R}
    (hK : IsCompact K) (hgK : ∀ x ∉ K, g x = c (φ x)) :
    ContMDiff (𝓡 4) 𝓘(ℝ, V) ∞ (Function.extend φ g c) :=
  hφ.contMDiff_extend_of_isClosed hg hc (hK.image hφ.contMDiff.continuous).isClosed hgK

/-- A homotopy of the frame of a part, cut off. -/
theorem exists_path (T : SpinTurn R) {χ : R → ℝ} (hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ)
    (hχG : ∀ (g : G) x, χ (g • x) = χ x) {K : Set R} (hK : IsClosed (φ '' K))
    (hχK : ∀ x ∉ K, χ x = 0) :
    ∃ m : ℝ × X → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ fun p => m p i j) ∧ (∀ p, 0 < (m p).det) ∧
      (∀ (g : G) t y, m (t, g • y) = m (t, y)) ∧ (∀ t x, m (t, φ x) = T.path (t * χ x, x)) ∧
      ∀ t, ∀ y ∉ φ '' K, m (t, y) = 1 := by
  let m : ℝ × X → Matrix (Fin 4) (Fin 4) ℝ := fun p =>
    Function.extend φ (fun x => T.path (p.1 * χ x, x)) (fun _ => 1) p.2
  have hm1 : ∀ t x, m (t, φ x) = T.path (t * χ x, x) := fun t x => hφ.injective.extend_apply _ _ x
  have hm2 : ∀ t y, (∀ x, φ x ≠ y) → m (t, y) = 1 := fun t y hy =>
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy x hx
  have hm3 : ∀ t, ∀ y ∉ φ '' K, m (t, y) = 1 := fun t y hy => by
    by_cases h : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [hm1, hχK x fun hx => hy ⟨x, hx, rfl⟩, mul_zero, T.path_zero]
    · exact hm2 t y fun x hx => h ⟨x, hx⟩
  refine ⟨m, fun i j p => ?_, fun ⟨t, y⟩ => ?_, fun g t y => ?_, hm1, hm3⟩
  · obtain ⟨t, y⟩ := p
    by_cases hy : y ∈ φ '' K
    · obtain ⟨x, -, rfl⟩ := hy
      have h1 : IsLocalDiffeomorphAt (𝓘(ℝ).prod (𝓡 4)) (𝓘(ℝ).prod (𝓡 4)) ∞
          (Prod.map (Diffeomorph.refl 𝓘(ℝ) ℝ ∞) φ) (t, x) :=
        ((Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph t).prodMap (hφ.isLocalDiffeomorph x)
      refine h1.contMDiffAt_comp_iff.1 (ContMDiff.contMDiffAt ?_)
      refine ((T.contMDiff_path i j).comp ((contMDiff_fst.mul (hχ.comp contMDiff_snd)).prodMk
        contMDiff_snd)).congr fun p => congrArg (fun A => A i j) (hm1 p.1 p.2)
    · refine (contMDiffAt_const (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually
        (hK.isOpen_compl.mem_nhds hy)] with z hz
      exact congrArg (fun A => A i j) (hm3 z.1 z.2 hz)
  · by_cases h : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [hm1]
      exact T.det_path_pos _
    · rw [hm2 t y fun x hx => h ⟨x, hx⟩, Matrix.det_one]
      exact one_pos
  · by_cases h : ∃ x, φ x = y
    · obtain ⟨x, rfl⟩ := h
      rw [← hφ.map_smul, hm1, hm1, hχG, T.path_smul]
    · rw [hm2 t y fun x hx => h ⟨x, hx⟩, hm2 t (g • y) fun x hx => h ⟨g⁻¹ • x, by
        rw [hφ.map_smul, hx, inv_smul_smul]⟩]

/-- A unit function on a part which is homotopic to one, cut off. -/
theorem exists_unit {u : R → ℍ[ℝ]} {H : ℝ × R → ℍ[ℝ]} (hH : IsUnitHomotopy H u) {χ : R → ℝ}
    (hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ) (hχG : ∀ (g : G) x, χ (g • x) = χ x) {C : Set R}
    (hC : IsCompact C) (hχC : ∀ x ∉ C, χ x = 0) :
    ∃ w : X → ℍ[ℝ], ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ w ∧ (∀ x, ‖w x‖ = 1) ∧
      (∀ (g : G) x, w (g • x) = w x) ∧ (∀ x, w (φ x) = H (χ x, x)) ∧ ∀ x ∉ φ '' C, w x = 1 := by
  let w : X → ℍ[ℝ] := Function.extend φ (fun x => H (χ x, x)) fun _ => 1
  have h1 : ∀ x, w (φ x) = H (χ x, x) := fun x => hφ.injective.extend_apply _ _ x
  have h2 : ∀ y, (∀ x, φ x ≠ y) → w y = 1 := fun y hy =>
    Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hy x hx
  have h3 : ∀ x ∉ C, H (χ x, x) = 1 := fun x hx => by rw [hχC x hx, hH.apply_zero]
  refine ⟨w, hφ.contMDiff_extend (hH.contMDiff.comp (hχ.prodMk contMDiff_id)) contMDiff_const hC h3,
    fun y => ?_, fun g y => ?_, h1, fun y hy => ?_⟩ <;> by_cases h : ∃ x, φ x = y
  · obtain ⟨x, rfl⟩ := h
    rw [h1, hH.norm_eq]
  · rw [h2 y fun x hx => h ⟨x, hx⟩, norm_one]
  · obtain ⟨x, rfl⟩ := h
    rw [← hφ.map_smul, h1, h1, hχG, hH.smul_eq]
  · rw [h2 y fun x hx => h ⟨x, hx⟩, h2 (g • y) fun x hx => h ⟨g⁻¹ • x, by
      rw [hφ.map_smul, hx, inv_smul_smul]⟩]
  · obtain ⟨x, rfl⟩ := h
    exact (h1 x).trans (h3 x fun hx => hy ⟨x, hx, rfl⟩)
  · exact h2 y fun x hx => h ⟨x, hx⟩

/-- **A change of the frame of a part, cut off**, if its unit functions are homotopic to one. -/
theorem exists_spinTurn (T : SpinTurn R) {H K : ℝ × R → ℍ[ℝ]} (hH : IsUnitHomotopy H T.left)
    (hK : IsUnitHomotopy K T.right) {χ : R → ℝ} (hχ : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ χ)
    (hχG : ∀ (g : G) x, χ (g • x) = χ x) {C : Set R} (hC : IsCompact C) (hχC : ∀ x ∉ C, χ x = 0) :
    ∃ S : SpinTurn X, (∀ x, χ x = 1 → S.left (φ x) = T.left x ∧ S.right (φ x) = T.right x ∧
      ∀ t, S.path (t, φ x) = T.path (t, x)) ∧ ∀ x ∉ φ '' C, S.IsReflAt x := by
  obtain ⟨u, hu, hu1, huG, huφ, huC⟩ := hφ.exists_unit hH hχ hχG hC hχC
  obtain ⟨v, hv, hv1, hvG, hvφ, hvC⟩ := hφ.exists_unit hK hχ hχG hC hχC
  obtain ⟨m, hm, hdet, hmG, hmφ, hmC⟩ := hφ.exists_path T hχ hχG
    (hC.image hφ.contMDiff.continuous).isClosed hχC
  refine ⟨{
    left := u
    right := v
    path := m
    contMDiff_left := hu
    contMDiff_right := hv
    contMDiff_path := hm
    norm_left := hu1
    norm_right := hv1
    det_ne_zero := fun p => (hdet p).ne'
    left_smul := huG
    right_smul := hvG
    path_smul := hmG
    path_zero := fun x => by
      by_cases h : x ∈ φ '' C
      · obtain ⟨y, -, rfl⟩ := h
        rw [hmφ, zero_mul, T.path_zero]
      · exact hmC 0 x h }, fun x hx => ⟨?_, ?_, fun t => ?_⟩,
    fun x hx => ⟨huC x hx, hvC x hx, fun t => hmC t x hx⟩⟩
  · exact (huφ x).trans (by rw [hx, hH.apply_one])
  · exact (hvφ x).trans (by rw [hx, hK.apply_one])
  · exact (hmφ t x).trans (by rw [hx, mul_one])

end Piece.IsPart

end FurtherProofs.PropertyP
