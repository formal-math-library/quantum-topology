/-
Lines detect fibrations: the induction over a hierarchy.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.Fold
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.NormStep
import Canon.Lemmas.FurtherProofs.InstantonKnot.Fibred.Proofs.Seam
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.Visibility
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.ConnectedLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.Visible

/-!
# Lines detect fibrations

In a theory with lines a map to the circle is homotopic to one without critical points if the part
on which its bound is taken is a line.  This passes from the doubles to the manifold.  There the
maps with `2 k + 1` and `2 k + 3` sheets along the seams are fibred, and the one function of the
line takes its bound on them and on the mirror image of the first.  So their complexities add up as
their classes do, the angle is fibred, and the double folds onto the manifold.

## Main definition and results

* `FurtherProofs.InstantonKnot.DetectsFibration`
* `FurtherProofs.InstantonKnot.isFibredMap_of_sheets`
* `FurtherProofs.InstantonKnot.IsLineTheory.isInductive`
-/

noncomputable section

open Set Filter Function Topology Complex Canon Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.InstantonKnot

open PropertyP

section Sheets

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {E Φ : N → ℂ} {r : ℝ} {k : ℕ}

/-- Odd powers of the angle on the mirror image of a double. -/
private theorem conj_mul_pow (F : IsFold 3 E r) (z : ℂ) (k : ℕ) (y : F.Double) :
    conj (z * F.angle (F.regularZero.reflection y) ^ (2 * k + 1)) =
      -1 * conj z * F.angle y ^ (2 * k + 1) := by
  rw [map_mul, map_pow, F.angle_reflection, map_neg, conj_conj, Odd.neg_pow ⟨k, rfl⟩]
  ring

/-- The mirror image of a map with an odd number of sheets at the seams. -/
private theorem conj_reflection {F : IsFold 3 E r} {G : F.Double → ℂ} {u : F.Double → ℝ}
    (h : ∀ y, G y = Φ (F.proj y) * F.angle y ^ (2 * k + 1) * exp (u y * I)) (y : F.Double) :
    conj (G (F.regularZero.reflection y)) = -1 * conj (Φ (F.proj y)) * F.angle y ^ (2 * k + 1) *
      exp ((-u (F.regularZero.reflection y) : ℝ) * I) := by
  rw [h, map_mul, conj_mul_pow, ← exp_conj, map_mul, conj_ofReal, conj_I, ofReal_neg, mul_neg,
    neg_mul (u (F.regularZero.reflection y) : ℂ)]
  rfl

/-- **Three maps on a double.**  Let maps on the double of the complement of a fibre of `E` have
`2 k + 1` and `2 k + 3` sheets along the seams and else be one map from below, up to homotopy.  If
they are fibred, and one homomorphism takes its bound on them, on the mirror image of the first and
on the seams, then `E` is fibred. -/
theorem isFibredMap_of_sheets [T2Space N] [CompactSpace N] [ConnectedSpace N]
    (o : Manifold.Orientation (𝓡 3) N) (hE : IsConnectedFibre E) {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    [ConnectedSpace S] {J : S × ℝ → N} {ρ : ℝ} (hJ : IsCollar E J ρ) {F : IsFold 3 E r}
    (hr : Real.pi - ρ < r) (hD : ConnectedSpace F.Double) (hΦ : ∀ y, ‖Φ (F.proj y)‖ = 1)
    {G G' : F.Double → ℂ} {u u' : F.Double → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u')
    (h : ∀ y, G y = Φ (F.proj y) * F.angle y ^ (2 * k + 1) * exp (u y * I))
    (h' : ∀ y, G' y = Φ (F.proj y) * F.angle y ^ (2 * (k + 1) + 1) * exp (u' y * I))
    (hG : IsConnectedFibre G) (hG' : IsConnectedFibre G')
    (hG'' : IsConnectedFibre fun y => conj (G (F.regularZero.reflection y)))
    {K : (F.Double → ℂ) → ℂ} (hK : IsAdditive K) (hKE : K F.angle = complexity E)
    (hKG : K G = complexity G) (hKG' : K G' = complexity G')
    (hKG'' : K (fun y => conj (G (F.regularZero.reflection y))) =
      complexity fun y => conj (G (F.regularZero.reflection y)))
    (hf : IsFibredMap G) (hf' : IsFibredMap G') : IsFibredMap E := by
  obtain ⟨o', -⟩ := F.regularZero.exists_orientation o
  -- the seam as a fibre
  obtain ⟨ρ', -, hρ, hr', hJ'⟩ := hJ.exists_lt_pi F hr
  obtain ⟨c, δ, -, hc, -⟩ := hJ'.exists_isCollar_double hρ F hr'
  have hI : exp ((-(Real.pi / 2) : ℝ) * I) = -I := by
    rw [ofReal_neg, ofReal_div, ofReal_ofNat, neg_mul, exp_neg, exp_pi_div_two_mul_I, inv_I]
  have hang : IsCircleMap F.angle := ⟨F.contMDiff_angle, F.norm_angle⟩
  have hA : IsCircleMap fun y => -I * F.angle y := by
    simpa only [hI] using (IsCircleMap.exp (f := fun _ => -(Real.pi / 2)) contMDiff_const).mul hang
  have hKA : K (fun y => -I * F.angle y) = complexity fun y => -I * F.angle y := by
    rw [hc.complexity_eq, ← hJ.complexity_eq, ← hKE, ← hI, hK.mul (.exp contMDiff_const) hang,
      hK.exp contMDiff_const, zero_add]
  -- the classes
  have hf₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => u' y - u y + Real.pi :=
    (hu'.sub hu).add contMDiff_const
  have hf₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => u y - u (F.regularZero.reflection y) :=
    hu.sub (hu.comp F.regularZero.reflection.contMDiff)
  have h1 : ∀ y, G' y = G y * (-I * F.angle y) ^ 2 * exp ((u' y - u y + Real.pi : ℝ) * I) :=
    fun y => by
      rw [h, h', ofReal_add, ofReal_sub, add_mul, sub_mul, exp_add, exp_sub, exp_pi_mul_I, mul_pow,
        neg_sq, I_sq]
      have := exp_ne_zero (u y * I)
      field_simp
      ring
  have h2 : ∀ y, G y * conj (G (F.regularZero.reflection y)) = (-I * F.angle y) ^
      (2 * (2 * k + 1)) * exp ((u y - u (F.regularZero.reflection y) : ℝ) * I) := fun y => by
    have h3 : Φ (F.proj y) * conj (Φ (F.proj y)) = 1 := by
      rw [mul_conj, normSq_eq_norm_sq, hΦ, one_pow, ofReal_one]
    rw [conj_reflection h, h, pow_mul, mul_pow, neg_sq, I_sq, mul_pow, Odd.neg_one_pow ⟨k, rfl⟩,
      sub_eq_add_neg, ofReal_add, add_mul, exp_add]
    linear_combination (-(F.angle y ^ 2) ^ (2 * k + 1) * exp (u y * I) *
      exp ((-u (F.regularZero.reflection y) : ℝ) * I)) * h3
  refine isFibredMap_of_double o hE hJ F hr hD (isFibredMap_of_mul o' (hc.isConnectedFibre hA
    (hJ'.hasDualCurves hρ.le hE.hasDualCurves)) hG hG' hG'' hf₁ hf₂ h1 h2 (by omega) ?_ ?_ hf hf')
  · have h3 := congrArg K (funext h1)
    rw [hK.mul (hG.toIsCircleMap.mul (hA.pow 2)) (.exp hf₁), hK.exp hf₁, add_zero,
      hK.mul hG.toIsCircleMap (hA.pow 2), hK.pow hA, hKG, hKG', hKA, nsmul_eq_mul] at h3
    exact_mod_cast h3
  · have h3 := congrArg K (funext h2)
    rw [hK.mul hG.toIsCircleMap hG''.toIsCircleMap, hK.mul (hA.pow _) (.exp hf₂), hK.exp hf₂,
      add_zero, hK.pow hA, hKG, hKG'', hKA, nsmul_eq_mul] at h3
    exact_mod_cast h3

end Sheets

variable {B : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → ((N → ℂ) → ℂ) → Prop}
  {odd : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N],
      Set N → (N → ℂ) → Prop}
  {line : ∀ (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
      [IsManifold (𝓡 3) ∞ N], Manifold.Orientation (𝓡 3) N → Set N → (N → ℂ) → ℤ → Prop}

variable (B odd line) in
/-- The theory detects whether the map `E` is fibred: for every curve that is odd on the fibre the
bound is taken, and `E` is fibred if the part on which it is taken is a line. -/
def DetectsFibration (N : Type) [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (E : N → ℂ) : Prop :=
  ∀ [IsManifold (𝓡 3) ∞ N] (o : Manifold.Orientation (𝓡 3) N) w, odd N w E →
    (∃ K, B N o w K ∧ K E = complexity E) ∧ (line N o w E (complexity E) → IsFibredMap E)

/-- **Lines detect fibrations.**  This passes from the doubles to the manifold. -/
theorem IsLineTheory.isInductive (hB : IsLineTheory B odd line) :
    IsInductive fun N _ _ _ _ E => DetectsFibration B odd line N E where
  congr := by
    intro N _ _ _ _ _ _ o₀ a b E E' hE hE' h1 h2 h _ o w hw
    have hE₀ := hE.isConnectedFibre.toIsCircleMap
    have hE₀' := hE'.isConnectedFibre.toIsCircleMap
    obtain ⟨f, hf, he⟩ := hE₀.exists_eq_mul_exp hE₀' h1 h2
    have hw' : odd N w E' := hB.odd_of_mul (F := fun _ => 1) (f := fun x => -f x) hE₀'
      ⟨contMDiff_const, fun _ => norm_one⟩ hf.neg (by
        convert hw using 2 with x
        rw [he, one_pow, one_mul, mul_assoc, ← exp_add, ofReal_neg, neg_mul, add_neg_cancel,
          exp_zero, mul_one])
    have h3 : complexity E' = complexity E := by
      rw [complexity, complexity, show {x | E' x = 1} = {x | E x = 1} from
        Subset.antisymm h1 fun x hx => (h2 x hx).self_of_nhds.trans hx]
    have h4 : ∀ K, B N o w K → K E' = K E := fun K hK => (hB.isAdditive hK).congr hE₀ hE₀' h1 h2
    obtain ⟨⟨K, hK, hKE⟩, h5⟩ := h o w hw'
    rw [h3] at hKE h5
    exact ⟨⟨K, hK, (h4 K hK).symm.trans hKE⟩, fun hl => (h5 (hB.line_of_imp hE₀ hE₀'
      (fun K hK h6 => (h4 K hK).symm.trans h6) hl)).congr hE₀ hE₀' h1 h2⟩
  of_mfderiv_ne_zero := by
    intro N _ _ _ _ _ _ o₀ a b E hE h _ o w hw
    have h1 : (fun y => E y * exp ((0 : ℝ) * I)) = E := funext fun y => by simp
    exact ⟨hB.of_mfderiv_ne_zero o hE.isConnectedFibre hw h, fun _ => ⟨fun _ => 0, contMDiff_const,
      by rwa [h1], by rw [h1]⟩⟩
  of_hasDoubles := by
    intro N _ _ _ _ _ _ o₀ a b E C hE hD hC _ o w hw
    obtain ⟨R, _, _, _, _, _, _, J, ρ, r, g, g', F, Φ, hJ, hg, hg', hr, hconn, hΦ, hΦ1, K₀, hK₀⟩ :=
      hD
    obtain ⟨o', -⟩ := F.regularZero.exists_orientation o
    obtain ⟨K₁, hK₁⟩ := hB.isVisibility.of_double o hE hJ hg hg' F hr
    obtain ⟨K₂, hK₂⟩ := hB.exists_apply_angle hJ hg hg' F hr hconn
    obtain ⟨K₃, hK₃⟩ := hB.exists_apply_angle hJ hg.star hg'.star F hr hconn
    obtain ⟨k, hk0, hk1, hk2, hk3⟩ : ∃ k, K₀ ≤ k ∧ K₁ ≤ k ∧ K₂ ≤ k ∧ K₃ ≤ k :=
      ⟨max (max K₀ K₁) (max K₂ K₃), by omega, by omega, by omega, by omega⟩
    obtain ⟨h, G, u, hG, hcG, hG1, hG2, hu, hGu⟩ := hK₀ k hk0
    replace hGu y := hGu y (notMem_empty _)
    have hV := hC _ o' _ _ _ _ hG hcG
    refine ⟨hK₁ k hk1 G hG.toIsOddFibre hG1 hG2 (fun o w hw => (hV o w hw).1) o w hw, fun hl => ?_⟩
    -- the map with two sheets more, and the mirror image
    obtain ⟨h', G', u', hG', hcG', hG1', hG2', hu', hGu'⟩ := hK₀ (k + 1) (by omega)
    replace hGu' y := hGu' y (notMem_empty _)
    have hM := hG.mirror F.regularZero.reflection
    have hGc := hG.toIsOddFibre.isConnectedFibre
    have hGc' := hG'.toIsOddFibre.isConnectedFibre
    have hGc'' := hM.toIsOddFibre.isConnectedFibre
    have hang : IsCircleMap F.angle := ⟨F.contMDiff_angle, F.norm_angle⟩
    have hΦc : IsCircleMap (Φ ∘ F.proj) := ⟨hΦ, hΦ1⟩
    replace hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u := contMDiff_of_mul_exp_eq
      (hΦc.mul (hang.pow (2 * k + 1))).contMDiff hGc.contMDiff (fun y => norm_ne_zero_iff.1
        (((hΦc.mul (hang.pow _)).norm_eq_one y).trans_ne one_ne_zero)) hu fun y => (hGu y).symm
    replace hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u' := contMDiff_of_mul_exp_eq
      (hΦc.mul (hang.pow (2 * (k + 1) + 1))).contMDiff hGc'.contMDiff (fun y => norm_ne_zero_iff.1
        (((hΦc.mul (hang.pow _)).norm_eq_one y).trans_ne one_ne_zero)) hu' fun y => (hGu' y).symm
    -- one orientation and one curve that is odd on the three fibres
    obtain ⟨o₁, w₁, hw', hle, hl₁⟩ := hB.line_double o hE.isConnectedFibre hw hl hJ F hr hconn hg'
      (hE.contMDiff_right.comp (hJ.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
      (fun s => hE.norm_right _) (k + 1) hGc' hG2'
    have hw₁ : odd F.Double w₁ G := by
      refine hB.odd_of_mul hGc.toIsCircleMap hang (hu'.sub hu) ?_
      convert hw' using 2 with y
      rw [hGu, hGu', ofReal_sub, sub_mul, exp_sub]
      have := exp_ne_zero (u y * I)
      field_simp
      ring
    have hw'' : odd F.Double w₁ fun y => conj (G (F.regularZero.reflection y)) := by
      refine hB.odd_of_mul hGc''.toIsCircleMap (hΦc.mul hang) ((hu'.add
        (hu.comp F.regularZero.reflection.contMDiff)).add (contMDiff_const (c := Real.pi))) ?_
      convert hw' using 2 with y
      have h3 : Φ (F.proj y) * conj (Φ (F.proj y)) = 1 := by
        rw [mul_conj, normSq_eq_norm_sq, hΦ1, one_pow, ofReal_one]
      have h4 : exp ((-u (F.regularZero.reflection y) : ℝ) * I) *
          exp (u (F.regularZero.reflection y) * I) = 1 := by
        rw [← exp_add, ofReal_neg, neg_mul, neg_add_cancel, exp_zero]
      simp only [conj_reflection hGu, hGu', Pi.add_apply, comp_apply, ofReal_add, add_mul, exp_add,
        exp_pi_mul_I]
      linear_combination (Φ (F.proj y) * F.angle y ^ (2 * (k + 1) + 1) * exp (u' y * I)) * h3 +
        (Φ (F.proj y) ^ 2 * conj (Φ (F.proj y)) * F.angle y ^ (2 * (k + 1) + 1) *
          exp (u' y * I)) * h4
    -- functions that take the bound on one of them take it on the seams
    obtain ⟨⟨K, hK, hKG⟩, hf⟩ := hV o₁ w₁ hw₁
    obtain ⟨⟨K', hK', hKG'⟩, hf'⟩ := hC _ o' _ _ _ _ hG' hcG' o₁ w₁ hw'
    obtain ⟨⟨K'', hK'', hKG''⟩, -⟩ :=
      hC _ o' _ _ _ _ hM (hcG.mirror F.regularZero.reflection) o₁ w₁ hw''
    have hA : ∀ K, B F.Double o₁ w₁ K → K G = complexity G → K F.angle = complexity E :=
      fun K hK h4 => by
        obtain ⟨n, hn, hnE⟩ := hle K hK
        rw [hn, hK₂ k hk2 1 norm_one G hGc (by simpa using hG1) (by simpa using hG2) o₁ w₁ hw₁ K hK
          h4 n hn hnE]
    have hA' : ∀ K, B F.Double o₁ w₁ K → K G' = complexity G' → K F.angle = complexity E :=
      fun K hK h4 => by
        obtain ⟨n, hn, hnE⟩ := hle K hK
        rw [hn, hK₂ (k + 1) (by omega) 1 norm_one G' hGc' (by simpa using hG1')
          (by simpa using hG2') o₁ w₁ hw' K hK h4 n hn hnE]
    have hA'' : K'' F.angle = complexity E := by
      obtain ⟨n, hn, hnE⟩ := hle K'' hK''
      rw [hn, hK₃ k hk3 (-1) (by simp) _ hGc'' (fun y s t ht hy => by
        rw [hG1 (F.regularZero.reflection y) s t ht hy, conj_mul_pow]) (fun y s t ht hy => by
          rw [hG2 (F.regularZero.reflection y) s t ht hy, conj_mul_pow]) o₁ w₁ hw'' K'' hK'' hKG'' n
        hn hnE]
    -- so the three functions are one
    exact isFibredMap_of_sheets o hE.isConnectedFibre hJ hr hconn hΦ1 hu hu' hGu hGu' hGc hGc' hGc''
      (hB.isAdditive hK) (hA K hK hKG) hKG ((hB.eq_of_line hang hl₁ hK hK' (hA K hK hKG)
        (hA' K' hK' hKG') hGc'.toIsCircleMap).trans hKG')
      ((hB.eq_of_line hang hl₁ hK hK'' (hA K hK hKG) hA'' hGc''.toIsCircleMap).trans hKG'')
      (hf (hB.line_of_imp hang hGc.toIsCircleMap hA hl₁))
      (hf' (hB.line_of_imp hang hGc'.toIsCircleMap hA' hl₁))

end FurtherProofs.InstantonKnot

end
