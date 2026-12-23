/-
Frames of a piece which are given on two parts, and changes of the frame which are given on a part.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.PartFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Restrict
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SegmentFrame

/-!
# Glued frames

A frame of a piece is put together from the frames of two parts.  A change of the frame which does
nothing near the boundary of an open subset is continued to the whole piece.

## Main results

* `FurtherProofs.PropertyP.Piece.exists_reframe`: frames are glued.
* `FurtherProofs.PropertyP.SpinTurn.exists_pullback`: changes of the frame are pulled back.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

/-- **A frame is given by its restrictions** to two parts which cover the piece. -/
theorem Piece.exists_reframe {X L R : Piece G q} {l : L → X} {r : R → X} (hl : IsPart l)
    (hr : IsPart r) (hX : ∀ z, z ∈ range l ∨ z ∈ range r)
    (h : ∀ x y, l x = r y → ∀ i, (mfderiv (𝓡 4) (𝓡 4) l x (L.frame i x) :
      EuclideanSpace ℝ (Fin 4)) = mfderiv (𝓡 4) (𝓡 4) r y (R.frame i y)) :
    ∃ (e : Fin 4 → (z : X) → TangentSpace (𝓡 4) z)
      (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (ht : IsTwist e q),
      (∀ z, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, 0 < A.det ∧ ∀ i, e i z = ∑ j, A i j • X.frame j z) ∧
      IsEmbedding (Y := X.reframe he ht) l ∧ IsEmbedding (Y := X.reframe he ht) r := by
  obtain ⟨A, hA, hA0, hAG, hA1⟩ := hl.exists_matrixFun
  obtain ⟨B, hB, hB0, hBG, hB1⟩ := hr.exists_matrixFun
  obtain ⟨M, hMl, hMr, hM⟩ := exists_function (J := 𝓘(ℝ, Fin 4 → Fin 4 → ℝ)) hl.injective
    hl.isLocalDiffeomorph hr.injective hr.isLocalDiffeomorph hX (f := fun x i j => A x i j)
    (g := fun x i j => B x i j) (fun x y hxy => by
      have h1 : A x = B y := matrix_eq_of_sum_smul_eq X.isLocalFrameOn (w := l x) fun i => by
        refine (hA1 x i).symm.trans ((h x y hxy i).trans ((hB1 y i).trans ?_))
        rw [hxy]
      rw [h1]) (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hA i j)
    (contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hB i j)
  have hM' (i j) : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ fun z => M z i j :=
    contMDiff_pi_space.1 (contMDiff_pi_space.1 hM i) j
  have hM0 (z) : 0 < (Matrix.of (M z)).det := by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hX z
    · rw [hMl]
      exact hA0 x
    · rw [hMr]
      exact hB0 x
  have hMG (g : G) (z) : M (g • z) = M z := by
    obtain ⟨x, rfl⟩ | ⟨x, rfl⟩ := hX z
    · rw [← hl.map_smul, hMl, hMl, hAG]
    · rw [← hr.map_smul, hMr, hMr, hBG]
  refine ⟨fun i z => ∑ j, M z i j • X.frame j z,
    (isLocalFrameOn_sum_smul X.isLocalFrameOn (m := fun z => Matrix.of (M z)) hM' hM0).1,
    ⟨X.isTwist.contMDiff_smul, X.isTwist.eq_one_of_smul_eq, fun g i z => ?_, X.isTwist.norm_eq_one,
      X.isTwist.mul⟩, fun z => ⟨Matrix.of (M z), hM0 z, fun _ => rfl⟩,
    ⟨hl.injective, hl.contMDiff, hl.map_smul, fun i x => ?_⟩,
    ⟨hr.injective, hr.contMDiff, hr.map_smul, fun i x => ?_⟩⟩
  · rw [map_sum, hMG]
    exact Finset.sum_congr rfl fun j _ => by rw [_root_.map_smul, X.isTwist.mfderiv_smul]
  · refine (hA1 x i).trans ?_
    show _ = ∑ j, M (l x) i j • X.frame j (l x)
    rw [hMl]
  · refine (hB1 x i).trans ?_
    show _ = ∑ j, M (r x) i j • X.frame j (r x)
    rw [hMr]

namespace SpinTurn

variable {X Y : Piece G q}

/-- The matrix of a change of the frame depends only on its parts. -/
theorem matrix_congr {S : SpinTurn Y} {T : SpinTurn X} {y : Y} {x : X}
    (h : S.left y = T.left x ∧ S.right y = T.right x ∧ ∀ t, S.path (t, y) = T.path (t, x)) :
    S.matrix y = T.matrix x := by
  simp only [matrix, h.1, h.2.1, h.2.2]

/-- A change of the frame and the inverse of the same change do nothing together. -/
theorem isReflAt_comp_symm {S : SpinTurn Y} {T : SpinTurn X} {f : X → Y}
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) (hfG : ∀ (g : G) x, f (g • x) = g • f x) {x : X}
    (h : S.left (f x) = T.left x ∧ S.right (f x) = T.right x ∧
      ∀ t, S.path (t, f x) = T.path (t, x)) :
    ((S.symm (g := (id : Y → Y)) contMDiff_id fun _ _ => rfl).comp hf hfG T).IsReflAt x := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 := pairTurn_mul_star (T.norm_left x) (T.norm_right x)
  refine ⟨?_, ?_, fun t => ?_⟩
  · show T.left x * star (S.left (f x)) = 1
    rw [h1, self_mul_star_of_norm_eq_one (T.norm_left x)]
  · show T.right x * star (S.right (f x)) = 1
    rw [h2, self_mul_star_of_norm_eq_one (T.norm_right x)]
  · show T.path (t, x) * (pairTurn (T.left x) (T.right x) * (pairTurn (star (S.left (f x)))
      (star (S.right (f x))) * (S.path (t, f x))⁻¹ * pairTurn (S.left (f x)) (S.right (f x))) *
        (pairTurn (T.left x) (T.right x))ᵀ) = 1
    rw [h1, h2, h3, transpose_pairTurn]
    simp only [mul_assoc]
    rw [h4, mul_one, ← mul_assoc (pairTurn _ _), h4, one_mul,
      Matrix.mul_nonsing_inv _ (T.det_ne_zero _).isUnit]

/-- The complex structure in the changed frame. -/
theorem carriesField_frame (S : SpinTurn X) (s : X → ℍ[ℝ]) :
    Piece.CarriesField (X := X.reframe S.isLocalFrameOn_frame S.isTwist_frame) (Y := X)
      (id : X → X) (fun x => S.left x * s x * star (S.left x)) s := by
  refine ⟨⟨S.left, S.right, S.path, S.contMDiff_left, S.contMDiff_right, S.contMDiff_path,
    S.norm_left, S.norm_right, S.det_ne_zero, S.left_smul, S.right_smul, S.path_smul,
    S.path_zero⟩, fun i x => congrArg (fun B => B (S.frame i x)) (mfderiv_id (M := X)),
    fun x => ?_⟩
  have h := star_mul_self_of_norm_eq_one (S.norm_left x)
  show s x = star (S.left x) * (S.left x * s x * star (S.left x)) * S.left x
  rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]

/-- **A change of the frame is pulled back** along a map on the open subset `O` if it does nothing
near the complement. -/
theorem exists_pullback (T : SpinTurn Y) {g : X → Y} {O D : Set X}
    (hO : IsOpen O) (hOG : ∀ (a : G), ∀ x ∈ O, a • x ∈ O) (hg : ContMDiffOn (𝓡 4) (𝓡 4) ∞ g O)
    (hgG : ∀ (a : G), ∀ x ∈ O, g (a • x) = a • g x) (hD : IsOpen D) (hOD : Oᶜ ⊆ D)
    (h : ∀ x ∈ O, x ∈ D → T.IsReflAt (g x)) :
    ∃ S : SpinTurn X, (∀ x ∈ O, S.left x = T.left (g x) ∧ S.matrix x = T.matrix (g x)) ∧
      ∀ x ∈ D, S.IsReflAt x := by
  classical
  have hOc (a : G) (x : X) (hx : x ∉ O) : a • x ∉ O := fun h1 =>
    hx (by simpa using hOG a⁻¹ _ h1)
  have hgx (x) (hx : x ∈ O) : ContMDiffAt (𝓡 4) (𝓡 4) ∞ g x := hg.contMDiffAt (hO.mem_nhds hx)
  -- the parts of the new change
  let u (b : Y → ℍ[ℝ]) (x : X) : ℍ[ℝ] := if x ∈ O then b (g x) else 1
  have hu {b : Y → ℍ[ℝ]} (hb : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
      (hb1 : ∀ x ∈ O, x ∈ D → b (g x) = 1) : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (u b) := fun x => by
    by_cases hx : x ∈ O
    · refine ((hb _).comp x (hgx x hx)).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hx] with y hy using if_pos hy
    · refine (contMDiffAt_const (c := (1 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [hD.mem_nhds (hOD hx)] with y hy
      by_cases hy' : y ∈ O
      · exact (if_pos hy').trans (hb1 y hy' hy)
      · exact if_neg hy'
  let p (z : ℝ × X) : Matrix (Fin 4) (Fin 4) ℝ := if z.2 ∈ O then T.path (z.1, g z.2) else 1
  have hp1 (t x) (hx : x ∈ O) : p (t, x) = T.path (t, g x) := if_pos hx
  have hp2 (t x) (hx : x ∉ O) : p (t, x) = 1 := if_neg hx
  have hu1 (b : Y → ℍ[ℝ]) (x) (hx : x ∈ O) : u b x = b (g x) := if_pos hx
  have hu2 (b : Y → ℍ[ℝ]) (x) (hx : x ∉ O) : u b x = 1 := if_neg hx
  have hnorm {b : Y → ℍ[ℝ]} (hb : ∀ y, ‖b y‖ = 1) (x) : ‖u b x‖ = 1 := by
    by_cases hx : x ∈ O
    · rw [hu1 b x hx, hb]
    · rw [hu2 b x hx, norm_one]
  have hsmul {b : Y → ℍ[ℝ]} (hb : ∀ (a : G) y, b (a • y) = b y) (a : G) (x) :
      u b (a • x) = u b x := by
    by_cases hx : x ∈ O
    · rw [hu1 b x hx, hu1 b _ (hOG a x hx), hgG a x hx, hb]
    · rw [hu2 b x hx, hu2 b _ (hOc a x hx)]
  let S : SpinTurn X :=
    { left := u T.left
      right := u T.right
      path := p
      contMDiff_left := hu T.contMDiff_left fun x hx hx' => (h x hx hx').1
      contMDiff_right := hu T.contMDiff_right fun x hx hx' => (h x hx hx').2.1
      contMDiff_path := fun i j ⟨t, x⟩ => by
        by_cases hx : x ∈ O
        · refine ((T.contMDiff_path i j _).comp (t, x) (contMDiffAt_fst.prodMk
            ((hgx x hx).comp (t, x) contMDiffAt_snd))).congr_of_eventuallyEq ?_
          filter_upwards [continuous_snd.continuousAt.eventually (hO.mem_nhds hx)] with z hz
          exact congrArg (fun A => A i j) (hp1 z.1 z.2 hz)
        · refine (contMDiffAt_const
            (c := (1 : Matrix (Fin 4) (Fin 4) ℝ) i j)).congr_of_eventuallyEq ?_
          filter_upwards [continuous_snd.continuousAt.eventually (hD.mem_nhds (hOD hx))] with z hz
          by_cases hz' : z.2 ∈ O
          · exact congrArg (fun A => A i j) ((hp1 z.1 z.2 hz').trans ((h _ hz' hz).2.2 _))
          · exact congrArg (fun A => A i j) (hp2 z.1 z.2 hz')
      norm_left := hnorm T.norm_left
      norm_right := hnorm T.norm_right
      det_ne_zero := fun ⟨t, x⟩ => by
        by_cases hx : x ∈ O
        · rw [hp1 t x hx]
          exact T.det_ne_zero _
        · rw [hp2 t x hx, Matrix.det_one]
          exact one_ne_zero
      left_smul := hsmul T.left_smul
      right_smul := hsmul T.right_smul
      path_smul := fun a t x => by
        by_cases hx : x ∈ O
        · rw [hp1 t x hx, hp1 t _ (hOG a x hx), hgG a x hx, T.path_smul]
        · rw [hp2 t x hx, hp2 t _ (hOc a x hx)]
      path_zero := fun x => by
        by_cases hx : x ∈ O
        · rw [hp1 0 x hx, T.path_zero]
        · exact hp2 0 x hx }
  refine ⟨S, fun x hx => ⟨hu1 _ x hx, ?_⟩, fun x hx => ?_⟩
  · show p (1, x) * pairTurn (u T.left x) (u T.right x) = _
    rw [hp1 1 x hx, hu1 _ x hx, hu1 _ x hx]
    rfl
  · by_cases hx' : x ∈ O
    · obtain ⟨h1, h2, h3⟩ := h x hx' hx
      exact ⟨(hu1 _ x hx').trans h1, (hu1 _ x hx').trans h2, fun t => (hp1 t x hx').trans (h3 t)⟩
    · exact ⟨hu2 _ x hx', hu2 _ x hx', fun t => hp2 t x hx'⟩

end SpinTurn

end FurtherProofs.PropertyP
