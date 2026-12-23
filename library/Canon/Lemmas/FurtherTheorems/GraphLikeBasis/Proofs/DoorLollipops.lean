/-
Lollipops round a hole of a cut cylinder exist.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.SectorTangles.SideTangles
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorChart
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorPictures

/-!
# Lollipops round a hole of a cut cylinder

A cylinder over a surface with one banded point is cut round a hole below the lines over the point.
The pictures of the lollipops that hang from the incoming end and run round the hole lie in the
incoming part, those of the lollipops that stand on the outgoing end lie in the outgoing part, off
the rings round their petals.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_isLowerLollipop`
* `FurtherTheorems.GraphLikeBasis.exists_upperTangle`
-/

noncomputable section

open BordismB hiding cylinder
open Function GilmerMasbaum Set
open Canon.BHMVPlanar (PetalBox mirror netHeight petalCentre slabMap)
open Canon.Skein.LineKink (Space)
open FurtherNotions.QuantumAction (cylinder)
open WRT (BandedPoints)

namespace FurtherTheorems.GraphLikeBasis

variable {S T : ExtendedSurface} {P : BandedPoints S} {i : Fin P.count} {c : Fin P.count → ℕ}
  {D : ExtendedBordismB S T} {C : ExtendedBordismB T S}
  {l₁ : D.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {l₂ : C.toBordismB.carrier → (cylinder S).toBordismB.carrier}
  {Φ : Space → (cylinder S).toBordismB.carrier} {τ : ℝ → ℝ} {d : ℝ}

variable (hP : P.count = 1) (hDC : D.IsGluing C (cylinder S) l₁ l₂)
  (hΦ : IsDoorChart P i (range l₁) (range l₂) Φ τ d) (hd : d ≤ 1 / 20)
  (hτ : ∀ v ∈ Icc (-22 : ℝ) 22, τ (v - 7) = stripLevel v)

include hP in
/-- A flat picture at the only banded point draws a tangle. -/
theorem isDrawnTangle_picture {c c' : Fin P.count → ℕ} {N M : ℕ}
    {T : Set (ℝ × ℝ)} {b : Fin N → ℝ × ℝ → ℝ × ℝ} {a : Fin M → ℝ × ℝ → ℝ × ℝ}
    (h : IsFlatPicture (c i) (c' i) (stripLines (c i) (c' i) T) b a) :
    IsDrawnTangle P c c' (fun _ => T)
      (pictureChart P stripLevel i '' (Skein.bandSet b ∪ Skein.arcSet a)) := by
  have : Subsingleton (Fin P.count) := by rw [hP]; infer_instance
  refine ⟨_, _, fun _ => b, fun _ => a, fun l => Subsingleton.elim i l ▸ h, subset_antisymm
    (subset_iUnion_of_subset i subset_rfl) (iUnion_subset fun l => ?_)⟩
  rw [Subsingleton.elim l i]

include hΦ hτ in
/-- The coordinates round the hole show the strip over the banded point. -/
theorem IsDoorChart.chart_eq {z : ℝ × ℝ} (hz : z ∈ Icc (3 / 2 : ℝ) (9 / 2) ×ˢ Icc (-22 : ℝ) 22) :
    Φ !₂[z.1, z.2 - 7, 1 / 2] = pictureChart P stripLevel i z := by
  obtain ⟨h1, h2⟩ := hΦ.line _ (window_arg_mem hz.1) (z.2 - 7)
  rw [show 3 + 3 / 2 * ((z.1 - 3) / (3 / 2)) = z.1 by ring] at h1 h2
  obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) stripLevel_spec.1 i
    (p := z) ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
  exact cylinder_ext (h1.trans ((hτ _ hz.2).trans c1.symm)) (h2.trans c2.symm)

include hP hDC hΦ hd hτ in
/-- **Lower lollipops exist** over all planar tangles that make smooth pictures off the hole. -/
theorem exists_isLowerLollipop {e m : ℕ} {T₁ : Set (ℝ × ℝ)} (hT₀ : ∀ z ∈ T₁, -2 ≤ z.2)
    (hT : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack m 0 (lowerSet e m T₁) succ γ)
    (hT' : ∀ z ∈ lowerSet e m T₁, z.2 < 3 / 2 ∧ 1 + 1 / 20 < (z.1 - 3) ^ 2 + z.2 ^ 2) :
    ∃ W, IsLowerLollipop P i c l₁ l₂ e m T₁ W := by
  obtain ⟨N, M, b, a, hp, hsub⟩ := exists_lowerPicture hT₀ hT hT'
  set V := pictureChart P stripLevel i '' (Skein.bandSet b ∪ Skein.arcSet a) with hV
  have hside : ∀ x ∈ V, x ∉ range l₂ := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hsub hz
    have hw := hp.subset_pictureWindow hz
    rcases le_or_gt z.2 22 with h | h
    · rw [← hΦ.chart_eq hτ ⟨hw.1, by linarith, h⟩]
      exact hΦ.notMem_right _ ⟨by simp; linarith, by simp; linarith⟩
        (by simpa using abs_le.2 ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩)
        (by simp; linarith) (by simp; linarith)
    · obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) stripLevel_spec.1 i hw.2
      refine (hΦ.stem _ (window_arg_mem hw.1) _ c2).1 ?_
      rw [c1, show (3 / 2 : ℝ) = 17 / 2 - 7 by norm_num, hτ _ (by constructor <;> norm_num)]
      exact stripLevel_spec.1.bounds.2.2.1.antitoneOn (by constructor <;> norm_num) hw.2
        (by linarith)
  have hW : l₁ '' (l₁ ⁻¹' V) = V := image_preimage_eq_of_subset fun x hx =>
    (hDC.1.range_union.ge (mem_univ x)).resolve_right (hside x hx)
  exact ⟨l₁ ⁻¹' V, hW.symm ▸ isDrawnTangle_picture hP (by simpa using hp),
    hW.symm ▸ disjoint_left.2 hside⟩

include hP hΦ hτ in
/-- **Upper lollipops exist** over all planar tangles that make smooth pictures off the cylinder of
the rings. -/
theorem exists_upperTangle {a b : ℕ}
    (B : PetalBox (netHeight 1) (petalCentre (0 : Fin 1)) a b) {e n : ℕ} {T₂ : Set (ℝ × ℝ)}
    (hT₀ : ∀ z ∈ T₂, z.2 ≤ 9)
    (hT : ∃ (ι : Type) (_ : Finite ι) (succ : Equiv.Perm ι) (γ : ι → ℝ → ℝ × ℝ),
      IsPictureTrack 0 n (upperSet e n T₂) succ γ)
    (hT' : ∀ z ∈ upperSet e n T₂, 11 / 2 < z.2)
    (hB : Disjoint (upperSet e n T₂) (B.chart '' {q | |q.1| = 3 / 4 ∧ |q.2| ≤ 4 / 5})) :
    ∃ V, IsDrawnTangle P (update c i n) (fun _ => 0) (fun _ => upperDrawing e T₂) V ∧
      Disjoint V (range l₁) ∧
      Disjoint V ((Φ ∘ turnOver ∘ slabMap B.chart) ''
        {q : Space | q 0 ^ 2 + q 2 ^ 2 = 9 / 16 ∧ |q 1| ≤ 4 / 5}) := by
  have hY : netHeight 1 = 7 := by norm_num [netHeight]
  have hm : ∀ z, mirror (netHeight 1) (mirror (netHeight 1) z) = z := fun z =>
    Prod.ext rfl (sub_sub_cancel _ _)
  have hG : ∀ q : ℝ × ℝ, |q.1| ≤ 1 → (B.chart q).2 ∈ Ioo (-1 : ℝ) 8 := fun q hq => by
    obtain ⟨h1, h2⟩ := (B.chart_mem q hq).2
    exact ⟨by linarith, by linarith⟩
  -- the cylinder of the rings in the drawing
  set tube : Set (ℝ × ℝ) := {q | |q.1| = 3 / 4 ∧ |q.2| ≤ 4 / 5}
  have htube : IsCompact tube :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1)
      ).of_isClosed_subset ((isClosed_eq continuous_fst.abs continuous_const).inter
        (isClosed_le continuous_snd.abs continuous_const)) fun q hq =>
      ⟨abs_le.1 (hq.1.le.trans (by norm_num)), abs_le.1 (hq.2.trans (by norm_num))⟩
  have hK : IsClosed (mirror (netHeight 1) '' (B.chart '' tube)) :=
    ((htube.image B.contDiff.continuous).image (continuous_fst.prodMk
      (continuous_const.sub continuous_snd) : Continuous (mirror (netHeight 1)))).isClosed
  obtain ⟨N, M, b', a', hp, hsub⟩ := exists_upperPicture hT₀ hT hT' hK (by
    rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    have := (hG q (hq.1.le.trans (by norm_num))).2
    simp only [mirror]
    linarith) (disjoint_left.2 fun x hx ⟨t, ht, hxt⟩ => by
      subst hxt
      refine disjoint_left.1 hB ?_ ht
      rcases hx with ⟨z, hz, h⟩ | h
      · rw [← hm t, ← h, hm]
        exact Or.inl (Or.inl hz)
      · exact Or.inl (Or.inr ⟨_, h, hm t⟩))
  have hw := hp.subset_pictureWindow
  refine ⟨pictureChart P stripLevel i '' (Skein.bandSet b' ∪ Skein.arcSet a'),
    isDrawnTangle_picture hP (by simpa using hp), disjoint_left.2 ?_, disjoint_left.2 ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) stripLevel_spec.1 i (hw hz).2
    refine (hΦ.stem _ (window_arg_mem (hw hz).1) _ c2).2 ?_
    rw [c1, show (-(11 / 2) : ℝ) = 3 / 2 - 7 by norm_num, hτ _ (by constructor <;> norm_num)]
    exact stripLevel_spec.1.bounds.2.2.1.antitoneOn (hw hz).2 (by constructor <;> norm_num)
      (hsub hz).1.le
  · rintro _ ⟨z, hz, rfl⟩ ⟨q, ⟨hq, hq1⟩, he⟩
    set p := turnOver (slabMap B.chart q) with hpq
    have he : Φ p = pictureChart P stripLevel i z := he
    obtain ⟨c1, c2⟩ := pictureChart_coords (P := P) stripLevel_spec.1 i (hw hz).2
    rw [← he] at c1 c2
    have hz0 : 3 + 3 / 2 * ((z.1 - 3) / (3 / 2)) = z.1 := by ring
    obtain ⟨h0, h2⟩ := hΦ.eq_of_interval p _ (window_arg_mem (hw hz).1) c2
    obtain ⟨h1, -⟩ := hΦ.line _ (window_arg_mem (hw hz).1) (p 1)
    rw [show !₂[3 + 3 / 2 * ((z.1 - 3) / (3 / 2)), p 1, 1 / 2] = p by
      ext k
      fin_cases k <;> simp [h0, h2], c1] at h1
    -- the point lies in the middle of the slab
    have hq2 : q 2 = 0 := by
      have : 1 - (1 / 2 + 2 * q 2) = 1 / 2 := h2
      linarith
    have hq0 : |q 0| = 3 / 4 := by
      rw [← abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num), ← sq_eq_sq_iff_abs_eq_abs]
      rw [hq2] at hq
      linarith
    obtain ⟨g1, g2⟩ := hG (q 0, q 1) (hq0.le.trans (by norm_num))
    have hp1 : p 1 = -(B.chart (q 0, q 1)).2 := rfl
    have hz2 : z.2 = p 1 + 7 := by
      refine stripLevel_spec.1.bounds.2.2.1.injOn (hw hz).2 ⟨by linarith, by linarith⟩ ?_
      rw [h1, ← hτ _ ⟨by linarith, by linarith⟩, add_sub_cancel_right]
    refine (hsub hz).2 ⟨_, ⟨(q 0, q 1), ⟨hq0, hq1⟩, rfl⟩, Prod.ext ?_ ?_⟩
    · exact (h0.trans hz0 : (B.chart (q 0, q 1)).1 = z.1)
    · rw [hz2, hp1, ← hY]
      exact sub_eq_neg_add _ _

end FurtherTheorems.GraphLikeBasis

end
