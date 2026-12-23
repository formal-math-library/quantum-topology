/-
Tubes that narrow away from their ends are locally flat at the ends.
-/
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Ends
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Reflection
import Canon.Lemmas.FurtherNotions.ShadowDrawing.Stretch
import Canon.Lemmas.TopManifold.FlatSideSubmanifold
import Canon.Lemmas.Topology.FundamentalShadowLink.Slab

/-!
# The ends of thin tubes

A tube is attached to a locally flat part of the 3-sphere along a triangle.  If it is made thinner
away from the triangle, the union is locally flat at the boundary of the triangle: pushing the
triangle into the tube gives it from the part without the tube.

## Main results

* `FurtherNotions.ShadowDrawing.isFlatSideAt_end`.
-/

noncomputable section

open Metric Set Topology

open FundamentalShadowLink

open scoped unitInterval

namespace FurtherNotions.ShadowDrawing

variable {b : C(Block, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {t : C(stdSimplex ℝ (Fin 3) × I, sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {π : Equiv.Perm (Fin 4)}

/-- The lines through the triangle at the start of a tube, on both sides. -/
theorem exists_lines (hb : Function.Injective b) (ht : Function.Injective t)
    (h0 : ∀ w, t (w, 0) = b (permBlock π (slab 1 w)))
    (hbt : ∀ w k p, t (w, k) = b p → k = 0 ∨ k = 1) :
    ∃ C : stdSimplex ℝ (Fin 3) × Icc (-1 : ℝ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous C ∧ Function.Injective C ∧
        IsOpen (C '' {x | x.1 ∈ {w | ∀ j, 0 < w.1 j} ∧ |(x.2 : ℝ)| < 1}) ∧
        (∀ w (s : Icc (-1 : ℝ) 1), (s : ℝ) ≤ 0 → C (w, s) ∈ range b) ∧
        ∀ w (s : Icc (-1 : ℝ) 1) (k : I), 0 ≤ (s : ℝ) → (k : ℝ) = s / 2 → C (w, s) = t (w, k) := by
  let C : stdSimplex ℝ (Fin 3) × Icc (-1 : ℝ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun x => if (x.2 : ℝ) ≤ 0
      then b (permBlock π (slab (projIcc 0 1 zero_le_one (1 + (x.2 : ℝ))) x.1))
      else t (x.1, projIcc 0 1 zero_le_one ((x.2 : ℝ) / 2))
  have hp0 : ∀ s : Icc (-1 : ℝ) 1, (s : ℝ) ≤ 0 →
      (projIcc (0 : ℝ) 1 zero_le_one (1 + (s : ℝ)) : ℝ) = 1 + s := fun s hs => by
    rw [projIcc_of_mem _ ⟨by linarith [s.2.1], by linarith⟩]
  have hp1 : ∀ s : Icc (-1 : ℝ) 1, 0 ≤ (s : ℝ) →
      (projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) / 2) : ℝ) = s / 2 := fun s hs => by
    rw [projIcc_of_mem _ ⟨by linarith, by linarith [s.2.2]⟩]
  have hmid : ∀ x : stdSimplex ℝ (Fin 3) × Icc (-1 : ℝ) 1, (x.2 : ℝ) = 0 →
      b (permBlock π (slab (projIcc 0 1 zero_le_one (1 + (x.2 : ℝ))) x.1)) =
        t (x.1, projIcc 0 1 zero_le_one ((x.2 : ℝ) / 2)) := fun x hx => by
    have h1 : projIcc (0 : ℝ) 1 zero_le_one (1 + (x.2 : ℝ)) = 1 :=
      Subtype.ext ((hp0 _ hx.le).trans (by rw [hx, add_zero]; rfl))
    have h2 : projIcc (0 : ℝ) 1 zero_le_one ((x.2 : ℝ) / 2) = 0 :=
      Subtype.ext ((hp1 _ hx.ge).trans (by rw [hx, zero_div]; rfl))
    rw [h1, h2, h0]
  have h1 : ∀ w (s : Icc (-1 : ℝ) 1) (k : I), 0 ≤ (s : ℝ) → (k : ℝ) = s / 2 →
      C (w, s) = t (w, k) := by
    intro w s k hs hk
    have h2 : projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) / 2) = k :=
      Subtype.ext ((hp1 _ hs).trans hk.symm)
    by_cases h3 : (s : ℝ) ≤ 0
    · exact (if_pos h3).trans ((hmid (w, s) (le_antisymm h3 hs)).trans (by rw [h2]))
    · exact (if_neg h3).trans (by rw [h2])
  have hC : Continuous C := by
    have h2 : Continuous fun x : stdSimplex ℝ (Fin 3) × Icc (-1 : ℝ) 1 =>
        projIcc (0 : ℝ) 1 zero_le_one (1 + (x.2 : ℝ)) := continuous_projIcc.comp (by fun_prop)
    have h3 : Continuous fun x : stdSimplex ℝ (Fin 3) × Icc (-1 : ℝ) 1 =>
        projIcc (0 : ℝ) 1 zero_le_one ((x.2 : ℝ) / 2) := continuous_projIcc.comp (by fun_prop)
    exact Continuous.if_le (b.continuous.comp ((continuous_permBlock _).comp
      (continuous_slab.comp (h2.prodMk continuous_fst))))
      (t.continuous.comp (continuous_fst.prodMk h3)) (by fun_prop) continuous_const hmid
  have hC' : Function.Injective C := by
    have key : ∀ x y : stdSimplex ℝ (Fin 3) × Icc (-1 : ℝ) 1, (x.2 : ℝ) ≤ 0 → ¬(y.2 : ℝ) ≤ 0 →
        C x ≠ C y := by
      intro x y hx hy h
      simp only [C, if_pos hx, if_neg hy] at h
      have h2 := hp1 y.2 (not_le.1 hy).le
      rcases hbt _ _ _ h.symm with h3 | h3
      · rw [h3, Icc.coe_zero] at h2
        exact hy (by linarith)
      · rw [h3, Icc.coe_one] at h2
        linarith [y.2.2.2]
    intro x y h
    by_cases hx : (x.2 : ℝ) ≤ 0 <;> by_cases hy : (y.2 : ℝ) ≤ 0
    · simp only [C, if_pos hx, if_pos hy] at h
      obtain ⟨h2, h3⟩ := slab_injective (injective_permBlock _ (hb h))
      have h4 := congrArg Subtype.val h2
      rw [hp0 _ hx, hp0 _ hy] at h4
      exact Prod.ext h3 (Subtype.ext (add_left_cancel h4))
    · exact (key x y hx hy h).elim
    · exact (key y x hy hx h.symm).elim
    · simp only [C, if_neg hx, if_neg hy] at h
      obtain ⟨h3, h2⟩ := Prod.mk.inj (ht h)
      have h4 := congrArg Subtype.val h2
      rw [hp1 _ (not_le.1 hx).le, hp1 _ (not_le.1 hy).le] at h4
      exact Prod.ext h3 (Subtype.ext (by linarith))
  refine ⟨C, hC, hC', ?_, fun w s hs => ?_, h1⟩
  · let c : stdSimplex ℝ (Fin 3) × Icc (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) := fun x =>
      prismCoord (x.1, ⟨((x.2 : ℝ) + 1) / 2, by linarith [x.2.2.1], by linarith [x.2.2.2]⟩)
    have hc : Continuous c := continuous_prismCoord.comp (by fun_prop)
    have hc' : Function.Injective c := fun x y h => by
      obtain ⟨h2, h3⟩ := Prod.mk.inj (injective_prismCoord h)
      replace h3 : ((x.2 : ℝ) + 1) / 2 = ((y.2 : ℝ) + 1) / 2 := congrArg Subtype.val h3
      exact Prod.ext h2 (Subtype.ext (by linarith))
    have hU : nhd ∩ {z | 0 < z 0} = c '' {x | (∀ j, 0 < x.1.1 j) ∧ |(x.2 : ℝ)| < 1} := by
      ext z
      constructor
      · rintro ⟨hz, h2 : 0 < z 0⟩
        obtain ⟨w, k, hk, rfl⟩ := exists_prismCoord_eq hz h2.le
        have h3 := prismCoord_mem_nhd_iff.1 hz
        have h4 : (k : ℝ) < 1 := h3.2
        rw [← hk] at h2
        refine ⟨(w, ⟨2 * k - 1, by linarith, by linarith⟩), ⟨h3.1, abs_lt.2 ⟨?_, ?_⟩⟩, ?_⟩
        · change -1 < 2 * (k : ℝ) - 1
          linarith
        · change 2 * (k : ℝ) - 1 < 1
          linarith
        · refine congrArg (fun k => prismCoord (w, k)) (Subtype.ext ?_)
          change (2 * (k : ℝ) - 1 + 1) / 2 = k
          ring
      · rintro ⟨⟨w, s⟩, ⟨h2, h3⟩, rfl⟩
        rw [abs_lt] at h3
        refine ⟨prismCoord_mem_nhd_iff.2 ⟨h2, ?_⟩, ?_⟩
        · change ((s : ℝ) + 1) / 2 < 1
          linarith [h3.2]
        · change 0 < ((s : ℝ) + 1) / 2
          linarith [h3.1]
    have hr : nhd ∩ {z | 0 < z 0} ⊆ range c := hU.trans_subset (image_subset_range _ _)
    let e : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      fun _ => t (stdSimplex.vertex 0, 0)
    have h := isOpen_image finrank_euclideanSpace_fin
      (isOpen_nhd.inter (isOpen_lt continuous_const (by fun_prop)))
      ((continuousOn_extend hc hc' hC e).mono hr) ((injOn_extend hc' hC' e).mono hr)
    rw [hU, image_image] at h
    simp only [hc'.extend_apply] at h
    exact h
  · exact ⟨_, (if_pos hs).symm⟩

/-- **A tube that narrows at its start is locally flat there**: if the tube starts at a triangle in
the boundary of a locally flat part of the 3-sphere, then this part with the points of the tube at a
height at most `h` is locally flat at the boundary of the triangle. -/
theorem isFlatSideAt_end (hb : Function.Injective b) (ht : Function.Injective t)
    (h0 : ∀ w, t (w, 0) = b (permBlock π (slab 1 w)))
    {P Q U : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hbP : range b ⊆ P)
    (htP : ∀ w k, t (w, k) ∈ P → k = 0 ∨ k = 1) {h : stdSimplex ℝ (Fin 3) → ℝ} (hh : Continuous h)
    (hh0 : ∀ w, 0 ≤ h w) (hh1 : ∀ w, (∃ j, w.1 j = 0) → h w = 0) {w : stdSimplex ℝ (Fin 3)}
    (hw : ∃ j, w.1 j = 0) (hx : TopManifold.IsFlatSideAt 2 P (t (w, 0))) (hU : IsOpen U)
    (hxU : t (w, 0) ∈ U) (hQ : ∀ y ∈ U, y ∈ Q ↔ y ∈ P ∨ ∃ w, ∃ k : I, k ≤ h w ∧ t (w, k) = y) :
    TopManifold.IsFlatSideAt 2 Q (t (w, 0)) := by
  obtain ⟨C, hC, hC', hCU, h1, h2⟩ := exists_lines hb ht h0 fun w k p h =>
    htP w k (hbP ⟨p, h.symm⟩)
  -- the height in the coordinates of the lines
  let H : stdSimplex ℝ (Fin 3) → ℝ := fun w => min (2 * h w) (1 / 2)
  have hH0 : ∀ w, 0 ≤ H w := fun w => le_min (by linarith [hh0 w]) (by norm_num)
  have hH1 : ∀ w, H w < 1 := fun w => (min_le_right _ _).trans_lt (by norm_num)
  obtain ⟨Φ, h3, h4⟩ := exists_stretch hC hC' hCU (h := H) (by fun_prop) hH0 hH1 fun w hw => by
    obtain ⟨j, hj⟩ := not_forall.1 hw
    have h5 : h w = 0 := hh1 w ⟨j, le_antisymm (not_lt.1 hj) (w.2.1 j)⟩
    simp [H, h5]
  have hCP : ∀ w (s : Icc (-1 : ℝ) 1), C (w, s) ∈ P ↔ (s : ℝ) ≤ 0 := by
    refine fun w s => ⟨fun h5 => not_lt.1 fun hs => ?_, fun hs => hbP (h1 w s hs)⟩
    rw [h2 w s ⟨s / 2, by linarith, by linarith [s.2.2]⟩ hs.le rfl] at h5
    rcases htP _ _ h5 with h6 | h6
    · linarith [show (s : ℝ) / 2 = 0 from congrArg Subtype.val h6]
    · linarith [show (s : ℝ) / 2 = 1 from congrArg Subtype.val h6, s.2.2]
  -- near the triangle the tube runs along the lines
  have hCt : ∀ w (k : I), k ≤ h w → h w < 1 / 4 →
      ∃ s : Icc (-1 : ℝ) 1, s = 2 * (k : ℝ) ∧ C (w, s) = t (w, k) := fun w k hk hw =>
    ⟨⟨2 * k, by linarith [k.2.1], by linarith⟩, rfl, h2 _ _ _ (by simpa using k.2.1) (by simp)⟩
  have hx0 : Φ (t (w, 0)) = t (w, 0) := by
    have h5 := hh1 w hw
    obtain ⟨s, hs, hs'⟩ := hCt w 0 h5.ge (h5.trans_lt (by norm_num))
    rw [← hs', h4]
    refine congrArg (fun s => C (w, s)) (Subtype.ext ?_)
    change (s : ℝ) + H w * (1 - |(s : ℝ)|) = s
    simp [H, h5]
  rw [← hx0]
  refine TopManifold.IsFlatSideAt.of_eq_near (P := Φ.symm ⁻¹' P)
    (.of_isOpenEmbedding Φ.isOpenEmbedding ?_)
    (hU.inter (t := (t '' {x | 1 / 4 ≤ h x.1})ᶜ) ?_) ⟨hx0.symm ▸ hxU, ?_⟩ ?_
  · rwa [← preimage_comp, Φ.symm_comp_self]
  · exact ((isClosed_le continuous_const (hh.comp continuous_fst)).isCompact.image
      t.continuous).isClosed.isOpen_compl
  · rw [hx0]
    rintro ⟨x, hx, h5⟩
    rw [ht h5] at hx
    linarith [hh1 w hw, show 1 / 4 ≤ h w from hx]
  · intro y hy
    obtain ⟨y, rfl⟩ := Φ.surjective y
    have h5 : ∀ w (k : I), t (w, k) = Φ y → h w < 1 / 4 := fun w k h5 =>
      not_le.1 fun h6 => hy.2 ⟨_, h6, h5⟩
    rw [hQ _ hy.1, mem_preimage, Φ.symm_apply_apply]
    by_cases hyC : y ∈ range C
    · obtain ⟨⟨w, s⟩, rfl⟩ := hyC
      rw [h4] at h5 ⊢
      rw [hCP, hCP]
      have h6 := mul_nonneg (hH0 w) (sub_nonneg.2 (abs_le.2 s.2))
      constructor
      · intro hs
        refine or_iff_not_imp_left.2 fun hs' => ?_
        have h7 := (stretch_mem (hH0 w) (hH1 w) s.2).2
        replace hs' : 0 < (s : ℝ) + H w * (1 - |(s : ℝ)|) := not_le.1 hs'
        refine ⟨w, ⟨((s : ℝ) + H w * (1 - |(s : ℝ)|)) / 2, by linarith, by linarith⟩, ?_,
          (h2 _ _ _ hs'.le rfl).symm⟩
        change ((s : ℝ) + H w * (1 - |(s : ℝ)|)) / 2 ≤ h w
        rw [abs_of_nonpos hs]
        linarith [min_le_left (2 * h w) (1 / 2), mul_nonpos_of_nonneg_of_nonpos (hH0 w) hs]
      · rintro (hs | ⟨w', k, hk, hk'⟩)
        · change (s : ℝ) + H w * (1 - |(s : ℝ)|) ≤ 0 at hs
          linarith
        · obtain ⟨s', hs, hs'⟩ := hCt w' k hk (h5 _ _ hk')
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hC' (hs'.trans hk'))
          have h7 : H w' = 2 * h w' := min_eq_left (by linarith [h5 _ _ hk'])
          refine not_lt.1 fun h8 => ?_
          change (s : ℝ) + H w' * (1 - |(s : ℝ)|) = 2 * k at hs
          rw [abs_of_pos h8] at hs
          nlinarith [mul_pos h8 (sub_pos.2 (hH1 w'))]
    · rw [h3 y hyC] at h5 ⊢
      refine (or_iff_left ?_).symm
      rintro ⟨w, k, hk, hk'⟩
      obtain ⟨s, -, hs⟩ := hCt w k hk (h5 _ _ hk')
      exact hyC ⟨_, hs.trans hk'⟩

end FurtherNotions.ShadowDrawing
