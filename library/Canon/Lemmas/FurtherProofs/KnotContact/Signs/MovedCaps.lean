/-
Coefficients near an operator with one end, and moved equations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Admissible
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CapPieces
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.MovedEquations
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.NearFrames
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.NearInvertible

/-!
# Problems near an operator, with moved equations

A problem near an operator with one end remains framed, with bounds that depend on the operator
alone, if its equations read their values at points that are moved by little, and its sign is one.

## Main results

* `KnotContact.EndOperator.IsCap.exists_hasSign_cut_moved`: coefficients that are cut off, with
  moved equations.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact.EndOperator.IsCap

open Gluing (endWeight)
open ScaledHalfPlane (BorderedOperator scale)

variable {C : EndOperator} {v : Vec}

/-- Coefficients near those of an operator, with its equations, are invertible in the weighted
spaces of one marked point. -/
private theorem exists_isInvertible_of_isClose (h : C.IsCap v)
    {f : Fin C.index → ℂ →₀ (Vec →L[ℝ] ℝ)} (hf : ∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf)
    (hfC : C.forms = fun i ξ => (f i).sum fun z ℓ => ℓ (ξ z)) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ A M η : ℝ, 0 < η ∧
      ∀ (F : ℝ → (Fin 3 → ℝ) →L[ℝ] Vec) (B : ℂ → Vec →L[ℝ] Vec), ContDiff ℝ ∞ F →
        ContDiffOn ℝ ∞ B upperHalf → IsClose {-Complex.I} univ η C.frame F C.potential B →
          let P : BorderedOperator 3 (Fin 0) (Fin C.index) := ⟨{-Complex.I},
            endWeight {-Complex.I} δ 0, fun s => (F s).range, B, Fin.elim0, f⟩
          (∀ s, ‖F s‖ ≤ A ∧ scale {-Complex.I} s * ‖deriv F s‖ ≤ A) ∧ P.IsAdmissible 1 A ∧
            P.IsInvertible M := by
  have hX : (C.toProblem.problem v).IsMarkedBy {-Complex.I} :=
    C.toProblem.isMarkedBy v (by simp) (by simp)
  have hf' : ∀ i, ∀ z ∈ (f i).support, z ∈ puncturedHalf (Fin.elim0 : Fin 0 → ℝ) :=
    fun i z hz => ⟨hf i z hz, fun i => i.elim0⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.hasIndex.isFramedBy_iff hX
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.hasIndex.exists_isAdmissible hX
  obtain ⟨A₁, hA₁⟩ : ∃ A, IsTameFrame {-Complex.I} A C.frame := h.hasEnds.exists_isTameFrame hX
    ⟨C.toProblem, h.isFramed.1, h.isFramed.2.1, h.isFramed.2.2.1, 0, fun _ _ => rfl,
      fun _ _ _ => rfl⟩ fun i => i.elim0
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ => ?_⟩
  obtain ⟨M₀, hM₀⟩ := (h₁ δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ C.index f hf').1
    (hfC ▸ h.isFramed.2.2.2)
  obtain ⟨C₀, hC₀⟩ := h₂ δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ f hf'
  have hC₁ := hC₀.mono le_rfl (le_max_left C₀ A₁)
  obtain ⟨η, M, hη, hM⟩ := BorderedOperator.exists_isInvertible_of_isNear (U := Fin 0)
    (Q := Fin C.index) 3 1 (max C₀ A₁ + 1) 1 M₀
  obtain ⟨c, hc⟩ := exists_frameField A₁
  set η' := min 1 (η / (1 + |c|)) with hη'def
  have hη' : 0 < η' := by positivity
  have hle {b : ℝ} (hb : b ≤ 1 + |c|) : b * η' ≤ η :=
    (mul_le_mul hb (min_le_right _ _) hη'.le (by positivity)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  refine ⟨max C₀ A₁ + 1, M, η', hη', fun F B hF hB hFB => ?_⟩
  intro P
  have hXs (s : ℝ) : (s : ℂ) ∉ ({-Complex.I} : Finset ℂ) := notMem_neg_I (Complex.ofReal_im s).ge
  have h3 (z : ℂ) : 0 ≤ scale {-Complex.I} z := ScaledHalfPlane.scale_nonneg _ z
  have h1' : η' ≤ 1 := min_le_left _ _
  have hA' : A₁ ≤ max C₀ A₁ := le_max_right _ _
  obtain ⟨G, hG, hGF, hGb⟩ := hc (O' := univ) ⟨_, Finset.mem_singleton_self _⟩ isOpen_univ
    (fun _ _ _ => mem_univ _) hη'.le hA₁ hF.contDiffOn hFB
  have hP : P.IsAdmissible 1 (max C₀ A₁ + 1) := { hC₁.mono le_rfl (lt_add_one _).le with
    continuousOn_term := hB.continuousOn.mono sdiff_subset
    norm_term_le := fun z hz => ?_ }
  · refine ⟨fun s => ⟨?_, ?_⟩, hP, hM _ P (hC₁.mono le_rfl (lt_add_one _).le) hP hM₀
      ⟨fun z _ => ?_, G, hG, fun s hs => ?_, fun z hz => ⟨?_, ?_, ?_⟩⟩ (fun j => j.elim0) rfl⟩
    · linarith [norm_le_norm_add_norm_sub' (F s) (C.frame s), hA₁.norm_le s (hXs s),
        hFB.frame s ⟨mem_univ _, hXs s⟩]
    · have h4 := mul_le_mul_of_nonneg_left
        (norm_le_norm_add_norm_sub' (deriv F s) (deriv C.frame s)) (h3 s)
      rw [mul_add] at h4
      linarith [hA₁.norm_deriv_le s (hXs s), hFB.deriv s ⟨mem_univ _, hXs s⟩]
    · simp only [one_mul]
      exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · exact (LinearMap.range_comp _ _).symm.trans
        (congrArg LinearMap.range (LinearMap.ext (hGF s hs)))
    · exact (hGb z hz).1.trans (hle (by linarith [le_abs_self c]))
    · exact (hGb z hz).2.trans (hle (by linarith [le_abs_self c]))
    · exact (hFB.potential z hz).trans ((one_mul η').symm.trans_le
        (hle (by linarith [abs_nonneg c])))
  · have h4 := mul_le_mul_of_nonneg_left
      (norm_le_norm_add_norm_sub' (B z) (C.potential z)) (h3 z)
    rw [mul_add] at h4
    have h5 := hC₁.norm_term_le z hz
    have h6 := hFB.potential z ⟨⟨mem_univ _, hz.1⟩, hz.2⟩
    exact h4.trans ((add_le_add h5 h6).trans (by linarith))

/-- **Coefficients near an operator, with moved equations**: cut off far out, they are those of a
framed problem, with bounds that depend on the operator alone, and with the sign one, if the
equations of the operator read their values at points that are moved by little. -/
theorem exists_hasSign_cut_moved (h : C.IsCap v) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∃ (N : ℕ) (A M η : ℝ), 0 < η ∧
      ∀ (T : Coefficients ((Fin 3 → ℝ) →L[ℝ] Vec) (Vec →L[ℝ] Vec)) (g : ℂ → ℂ), ∀ κ ≥ 1,
        ContDiff ℝ ∞ T.1 → ContDiffOn ℝ ∞ T.2 upperHalf →
        IsNearBy (scale {-Complex.I}) {z | ‖z‖ ≤ 2 * κ} η (C.frame, C.potential) T →
        (∀ z ∈ upperHalf, ‖z‖ ≤ A → g z ∈ upperHalf ∧ ‖g z - z‖ ≤ η) →
          let T' := Coefficients.cut κ T (C.frame, C.potential)
          let Z : EndProblem :=
            ⟨T'.1, T'.2, 0, Fin.elim0, C.index, fun i ξ => C.forms i fun z => ξ (g z)⟩
          Z.IsComparable C v ∧ Z.HasSign C v 1 ∧ Z.IsPiece N A M δ := by
  choose f hf hfC using fun i => exists_finsupp_of_mem_discForms (h.isFramed.2.2.2.2.1 i)
  have hf' : ∀ i, ∀ z ∈ (f i).support, z ∈ upperHalf := fun i z hz => (hf i z hz).1
  obtain ⟨r, hr⟩ : ∃ r, ∀ i, ∀ z ∈ (f i).support, ‖z‖ ≤ r := by
    obtain ⟨r, hr⟩ := ((finite_iUnion fun i => (f i).support.finite_toSet).image norm).bddAbove
    exact ⟨r, fun i z hz => hr ⟨z, mem_iUnion.2 ⟨i, hz⟩, rfl⟩⟩
  obtain ⟨K, hK, hcut⟩ := exists_isNearBy_cut
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨δ₁, hδ₁, h₁⟩ := h.exists_hasSign_cut
  obtain ⟨δ₂, hδ₂, h₂⟩ := h.exists_isInvertible_of_isClose hf' (funext hfC)
  obtain ⟨δ₃, hδ₃, h₃⟩ := h.exists_hasSign_of_isPiece
  refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun δ ⟨hδ, hδ'⟩ => ?_⟩
  rw [lt_min_iff, lt_min_iff] at hδ'
  obtain ⟨N, A₁, M₁, η₁, hη₁, h₁⟩ := h₁ δ ⟨hδ, hδ'.1⟩
  obtain ⟨A₂, M, η₂, hη₂, h₂⟩ := h₂ δ ⟨hδ, hδ'.2.1⟩
  obtain ⟨η₃, A₃, hη₃, hA₃, h₄⟩ := exists_isInvertible_of_moved 1 A₂ M
  set η := min 1 (min η₁ (min (η₂ / K) η₃)) with hηdef
  have hη : 0 < η := by positivity
  obtain ⟨A, hA₁', hA₃', hrA, h1A⟩ : ∃ A, A₁ ≤ A ∧ A₃ ≤ A ∧ r + 1 ≤ A ∧ 1 ≤ A :=
    ⟨max (max A₁ A₃) (max (r + 1) 1), by simp, by simp, by simp, by simp⟩
  refine ⟨max N 1, A, 2 * M, η, hη, fun T g κ hκ hT hT' hnear hg => ?_⟩
  intro T' Z
  have hκ0 : 0 < κ := one_pos.trans_le hκ
  have h3 (z : ℂ) : 0 ≤ scale {-Complex.I} z := ScaledHalfPlane.scale_nonneg _ z
  obtain ⟨hcomp, hsign, hpiece⟩ := h₁ T κ hκ hT hT' (hnear.mono subset_rfl le_rfl hη.le
    ((one_mul η).trans_le (by simp [hηdef])) fun z _ => (one_mul _).ge)
  have hclose : IsClose {-Complex.I} univ η₂ C.frame T'.1 C.potential T'.2 := by
    rw [isClose_iff, ← mul_div_cancel₀ η₂ hK0.ne']
    refine hcut hκ0 (div_pos hη₂ hK0).le (fun z _ => ⟨h3 z, fun h5 => ?_⟩)
      (fun s _ _ _ => ⟨(hT.differentiable (by simp)).differentiableAt,
        (h.isFramed.1.differentiable (by simp)).differentiableAt⟩)
      (hnear.mono (fun z hz => hz.2) le_rfl hη.le ((one_mul η).trans_le (by simp [hηdef]))
        fun z _ => (one_mul _).ge) (.refl (div_pos hη₂ hK0).le)
    rw [scale_singleton]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_neg, Complex.norm_I]
    linarith
  obtain ⟨hF, hadm, hinv⟩ := h₂ T'.1 T'.2 hcomp.isOver.contDiff_frame
    hcomp.isOver.contDiffOn_potential hclose
  have htame : IsTameFrame {-Complex.I} A T'.1 := by
    obtain ⟨-, -, X, f', a', b', hX, hX', -⟩ := id hpiece
    refine ⟨hcomp.isOver.contDiff_frame.contDiffOn, fun s _ => (hF s).1.trans (hA₃.trans hA₃'),
      fun s _ => (hF s).2.trans (hA₃.trans hA₃'), fun s _ a b => (hX'.le_norm s (fun hs => ?_) a
        b).trans (mul_le_mul_of_nonneg_right hA₁' (norm_nonneg _))⟩
    exact (hX _ hs).1.ne (Complex.ofReal_im s)
  have key : ∀ t ∈ Icc (0 : ℝ) 1, EndProblem.IsPiece ⟨T'.1, T'.2, 0, Fin.elim0, C.index,
      fun i ξ => C.forms i fun z => ξ (z + t • (g z - z))⟩ (max N 1) A (2 * M) δ := fun t ht => by
    have hm : ∀ i, ∀ z ∈ (f i).support, z + t • (g z - z) ∈ upperHalf ∧
        ‖z + t • (g z - z) - z‖ ≤ η := fun i z hz => by
      obtain ⟨h5, h6⟩ := hg z (hf' i z hz) ((hr i z hz).trans (by linarith))
      refine ⟨ScaledHalfPlane.convex_upperHalf.add_smul_sub_mem (hf' i z hz) h5 ht, ?_⟩
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h6
    obtain ⟨h5, h6⟩ := h₄ _ (fun z => z + t • (g z - z)) hadm hinv fun i z hz =>
      ⟨(hm i z hz).1, (hm i z hz).2.trans <| (show η ≤ η₃ by simp [hηdef]).trans <|
        le_mul_of_one_le_right hη₃.le <| by
          have h7 : 0 ≤ z.im := hf' i z hz
          have h8 := Complex.im_le_norm (z - -Complex.I)
          rw [Complex.sub_im, Complex.neg_im, Complex.I_im] at h8
          rw [scale_singleton]
          linarith⟩
    refine ⟨Nat.zero_le _, hpiece.2.1.trans (le_max_left _ _), {-Complex.I},
      fun i => (f i).mapDomain fun z => z + t • (g z - z), fun _ => 1, fun _ => 1, fun x hx => ?_,
      htame, fun _ => one_pos, fun _ => one_pos, fun j => j.elim0, fun i z hz => ?_,
      fun i ξ => (congrFun (hfC i) _).trans (Finsupp.sum_mapDomain_index
        (h := fun z (ℓ : Vec →L[ℝ] ℝ) => ℓ (ξ z)) (fun _ => rfl) fun _ _ _ => rfl).symm, ?_⟩
    · rw [Finset.mem_singleton.1 hx]
      simpa using h1A
    · classical
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hz)
      refine ⟨(hm i x hx).1, (norm_le_insert' _ x).trans ?_⟩
      have h7 : η ≤ 1 := min_le_left _ _
      linarith [hr i x hx, (hm i x hx).2]
    · simp only [one_smul]
      exact ⟨h5.mono (le_max_right N 1) hA₃', h6⟩
  obtain ⟨h5, h6⟩ := h₃ δ ⟨hδ, hδ'.2.2⟩ (max N 1) A (2 * M)
    { C.toProblem with frame := T'.1, potential := T'.2 } 1 f g hcomp (fun j => j.elim0) hsign
    (fun i ξ => congrFun (hfC i) ξ) (fun i z hz => ⟨hf' i z hz, (hg z (hf' i z hz)
      ((hr i z hz).trans (by linarith))).1⟩) key
  have h7 := key 1 ⟨zero_le_one, le_rfl⟩
  simp only [one_smul, add_sub_cancel] at h7
  exact ⟨h5, h6, h7⟩

end KnotContact.EndOperator.IsCap

end
