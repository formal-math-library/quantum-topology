import Canon.Bridge.Proofs.Clasper.BraidBallStrand
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LayerTracks
import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.LevelDiffeomorph

/-!
# The boxes of geometric braids

The geometric braid `Braid.geometricBraid w` of a word is drawn by half turns over the places
`0, …, n - 1` in the box `Braid.braidBox n`, and `Canon.BraidWord.geometricBraid w` by slides over
the places `1, …, n` in the larger box `Canon.BraidWord.box n`. For a pure word a diffeomorphism of
space carries the one box with its braid onto the other.

## Main results

* `Published2.Links.Braid.exists_diffeomorph_geometricBraid`
-/

noncomputable section

open scoped ContDiff Manifold
open Set Function

namespace Published2.Links.Braid

open _root_.Braid (strandPerm braidBox)
open Canon.BraidWord (box)
open Canon.PlaneMotion (point shadow slotPoint slots rect)
open Clasper.BraidBall (widen blend)

variable {n : ℕ}

/-- The change of the first coordinate is a diffeomorphism of space. -/
private theorem exists_diffeomorph_widen (n : ℕ) :
    ∃ W : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      ∀ x, W x = !₂[widen n (x 0), x 1, x 2] := by
  obtain ⟨g, hg, -, hl, hr⟩ := Clasper.BraidBall.exists_inverse_widen n
  have hc : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f →
      ContMDiff (𝓡 3) (𝓡 3) ∞ fun x : EuclideanSpace ℝ (Fin 3) =>
        (!₂[f (x 0), x 1, x 2] : EuclideanSpace ℝ (Fin 3)) := fun hf => by
    refine ContDiff.contMDiff (contDiff_euclidean.2 fun j => ?_)
    fin_cases j <;> simp
    exacts [hf.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff,
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff]
  refine ⟨{ toFun := fun x => !₂[widen n (x 0), x 1, x 2]
            invFun := fun x => !₂[g (x 0), x 1, x 2]
            left_inv := fun x => ?_
            right_inv := fun x => ?_
            contMDiff_toFun := hc (Clasper.BraidBall.contDiff_widen n)
            contMDiff_invFun := hc hg }, fun _ => rfl⟩
  all_goals
    ext j
    fin_cases j <;> simp [hl, hr]

/-- The real and imaginary parts of the strands between the slides and the half turns. -/
private theorem blend_mem_compact (w : List (Fin (n - 1) × Bool)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (p : Fin n) (t : ℝ) :
    blend w u p t + 1 ∈ Icc (1 : ℝ) n ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2) := by
  obtain ⟨⟨a₀, a₁⟩, a₂⟩ := Canon.BraidWord.strand_mem_box w p t
  obtain ⟨b₀, b₁⟩ := _root_.Braid.strand_re_mem w p t
  have b₂ := _root_.Braid.strand_abs_im_le w p t
  rw [abs_le] at a₂ b₂
  obtain ⟨u₀, u₁⟩ := hu
  have u₁' : 0 ≤ 1 - u := by linarith
  simp [blend, Complex.mem_reProdIm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith

open Classical in
/-- The tracks of the places `1, …, n` under the strands between the slides and the half turns. -/
private def boxTrack (w : List (Fin (n - 1) × Bool)) (s : ℝ) (q : ℂ) (z : ℝ) : ℂ :=
  if h : ∃ p : Fin n, slotPoint p = q then
    blend w (Real.smoothTransition s) h.choose (w.length * (1 - z)) + 1
  else q

private theorem boxTrack_slotPoint (w : List (Fin (n - 1) × Bool)) (s : ℝ) (p : Fin n) (z : ℝ) :
    boxTrack w s (slotPoint p) z =
      blend w (Real.smoothTransition s) p (w.length * (1 - z)) + 1 := by
  have h : ∃ k : Fin n, slotPoint k = slotPoint p := ⟨p, rfl⟩
  have hp : h.choose = p :=
    Fin.ext (Canon.PlaneMotion.slotPoint_injective h.choose_spec)
  rw [boxTrack, dif_pos h, hp]

private theorem homotopic_boxTrack {w : List (Fin (n - 1) × Bool)} (hw : strandPerm w = 1) :
    Canon.PlaneMotion.Homotopic (Icc (1 : ℝ) n ×ℂ Icc (-(1 / 2) : ℝ) (1 / 2)) (slots n)
      (boxTrack w 0) (boxTrack w 1) := by
  have hs : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hsm : ∀ p : Fin n, ContDiff ℝ ∞ fun x : ℝ × ℝ => boxTrack w x.1 (slotPoint p) x.2 :=
    fun p => by
      simp only [boxTrack_slotPoint]
      exact ((Clasper.BraidBall.contDiff_blend w p).comp
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
          (contDiff_const.mul (contDiff_const.sub contDiff_snd)))).add contDiff_const
  refine .single ⟨boxTrack w, ?_, fun s => ⟨?_, ?_, ?_, ?_⟩, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro _ ⟨p, rfl⟩
    exact hsm p
  · rintro _ ⟨p, rfl⟩
    exact (hsm p).comp (f := fun z : ℝ => (s, z)) (contDiff_const.prodMk contDiff_id)
  · rintro _ ⟨p, rfl⟩ z hz
    have ht : (w.length : ℝ) * (1 - z) ≤ 0 ∨ (w.length : ℝ) ≤ w.length * (1 - z) := by
      rcases not_and_or.1 hz with h | h <;> rw [not_lt] at h
      · exact .inr (le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith))
      · exact .inl (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith))
    rw [boxTrack_slotPoint, Clasper.BraidBall.blend_of_outside hw _ p ht]
    apply Complex.ext <;> simp [slotPoint]
  · rintro _ ⟨p, rfl⟩ z
    rw [boxTrack_slotPoint]
    exact blend_mem_compact w (hs s) p _
  · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ z h
    rw [boxTrack_slotPoint, boxTrack_slotPoint] at h
    rw [Clasper.BraidBall.blend_injective w (hs s) _ (add_right_cancel h)]

/-- **The boxes with their braids agree.** For every pure word `w` on at least one strand there is a
diffeomorphism of space that carries the box of `Braid.geometricBraid w`, and in it this braid, onto
the box of `Canon.BraidWord.geometricBraid w` with its braid. -/
theorem exists_diffeomorph_geometricBraid (hn : n ≠ 0) {w : List (Fin (n - 1) × Bool)}
    (hw : strandPerm w = 1) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      Ψ ⁻¹' box n = braidBox n ∧
        Ψ ⁻¹' Canon.BraidWord.geometricBraid w = _root_.Braid.geometricBraid w := by
  obtain ⟨W, hW⟩ := exists_diffeomorph_widen n
  have hU : IsOpen (Ioo (0 : ℝ) (n + 1) ×ℂ Ioo (-1 : ℝ) 1) := isOpen_Ioo.reProdIm isOpen_Ioo
  obtain ⟨Φ, hΦ₂, hΦ, hΦt⟩ := Canon.PlaneMotion.exists_diffeomorph_of_homotopic
    (finite_range _) (isCompact_Icc.reProdIm isCompact_Icc) hU (fun z hz => by
      obtain ⟨⟨h₀, h₁⟩, h₂, h₃⟩ := hz
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩) (homotopic_boxTrack hw)
  -- the inner part of the box is kept, and the points of the strands are exchanged
  have hin : ∀ y, ¬ (shadow y ∉ Ioo (0 : ℝ) (n + 1) ×ℂ Ioo (-1 : ℝ) 1 ∨ y 2 ∉ Ioo (0 : ℝ) 1) →
      y ∈ box n := fun y hy => by
    push Not at hy
    exact ⟨Ioo_subset_Icc_self hy.1.1, Ioo_subset_Icc_self hy.1.2, Ioo_subset_Icc_self hy.2⟩
  have hbox : ∀ y, Φ.symm y ∈ box n ↔ y ∈ box n := fun y => by
    obtain ⟨y, rfl⟩ := Φ.surjective y
    change Φ.symm (Φ y) ∈ box n ↔ Φ y ∈ box n
    rw [Φ.symm_apply_apply]
    by_cases hy : shadow y ∉ Ioo (0 : ℝ) (n + 1) ×ℂ Ioo (-1 : ℝ) 1 ∨ y 2 ∉ Ioo (0 : ℝ) 1
    · rw [hΦ y hy]
    · refine iff_of_true (hin y hy) ?_
      by_contra h
      have e : Φ y = y := Φ.injective (hΦ _ (not_not.1 fun h' => h (hin _ h')))
      exact h (show Φ y ∈ box n by rw [e]; exact hin y hy)
  have hstrand : ∀ p z, Φ (Canon.BraidWord.strand w p z) =
      !₂[(_root_.Braid.strand w p (w.length * (1 - z))).re + 1,
        (_root_.Braid.strand w p (w.length * (1 - z))).im, z] := fun p z => by
    have h := hΦt _ ⟨p, rfl⟩ z
    rw [boxTrack_slotPoint, boxTrack_slotPoint, Real.smoothTransition.zero,
      Real.smoothTransition.one, Clasper.BraidBall.blend_one] at h
    have e : Canon.BraidWord.strand w p z = point (blend w 0 p (w.length * (1 - z)) + 1) z := by
      ext j
      fin_cases j <;> simp [Canon.BraidWord.strand, point, blend]
    rw [e, h]
    simp [point]
  refine ⟨W.trans Φ.symm, ?_, ?_⟩
  · ext x
    rw [mem_preimage, Diffeomorph.coe_trans, comp_apply, hbox, hW]
    simp only [box, braidBox, mem_ofPred_eq]
    have h := Clasper.BraidBall.widen_mem_Icc_iff hn (u := x 0)
    simp [mem_Icc] at h ⊢
    tauto
  · ext x
    rw [mem_preimage, Diffeomorph.coe_trans, comp_apply, hW]
    have hwid : ∀ k t, widen n (_root_.Braid.strand w k t).re =
        (_root_.Braid.strand w k t).re + 1 := fun k t =>
      Clasper.BraidBall.widen_of_mem (_root_.Braid.strand_re_mem w k t).1
        (_root_.Braid.strand_re_mem w k t).2
    constructor
    · intro h
      obtain ⟨p, z, hz, h⟩ := mem_iUnion.1 h
      have h' := congrArg Φ h
      rw [Φ.apply_symm_apply, hstrand, ← hwid] at h'
      refine ⟨p, 1 - z, by linarith [hz.2], by linarith [hz.1], ?_⟩
      ext j
      have hj := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h'
      fin_cases j <;> simp at hj ⊢
      exacts [(Clasper.BraidBall.strictMono_widen n).injective hj.symm, hj.symm, hj.symm]
    · rintro ⟨k, s, h0, h1, rfl⟩
      refine mem_iUnion.2 ⟨k, 1 - s, ⟨by linarith, by linarith⟩, Φ.injective ?_⟩
      change Φ _ = Φ (Φ.symm _)
      rw [Φ.apply_symm_apply, hstrand, ← hwid, sub_sub_cancel]
      simp

end Published2.Links.Braid
