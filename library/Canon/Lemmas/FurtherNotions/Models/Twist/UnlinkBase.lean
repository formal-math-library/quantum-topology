/-
Algebras that pass to split unions ignore the framings of unlinks.
-/
import Canon.Lemmas.Knot.UnitUnlink
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndLink
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.Base.UnlinkGeometry
import Canon.Lemmas.Lasagna.Twist.Reduction.Framed
import Canon.Lemmas.Lasagna.Twist.Winding.Agree
import Canon.Lemmas.FurtherNotions.Models.Twist.GreatCircle

/-!
# Unlinks with any framings

A translation of space carries each circle of the standard unlink to a great circle, on which
every framing is ignored, and each circle lies in a chart ball off the circles before it.  So an
algebra whose ignored framings pass to split unions ignores every framing of every unlink.

## Main definitions and results

* `Lasagna.sliceChart`: the chart of the sphere by the slice.
* `Lasagna.Theory.ignoresFraming_of_isFramedBy_unlink`: the unlinks.
-/

open scoped Manifold ContDiff
open Metric Set Function Module
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ³`. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The chart of space on the slice. -/
def spaceOfSlice : Slice ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => !₂[p.1.re, p.1.im, p.2]
      invFun := fun x => (⟨x 0, x 1⟩, x 2)
      map_add' := fun p q => by ext i; fin_cases i <;> simp
      map_smul' := fun a p => by ext i; fin_cases i <;> simp
      left_inv := fun p => by simp
      right_inv := fun x => by ext i; fin_cases i <;> simp }

/-- The chart of the sphere by the slice. -/
def sliceChart (p : Slice) : S3 := Knot.stereoInv (spaceOfSlice p)

/-- The centre of the chart ball of the `j`-th circle. -/
private def circleCentre (j : ℕ) : Slice := (((3 * j : ℝ) : ℂ), 0)

theorem contMDiff_sliceChart : ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ sliceChart :=
  Knot.contMDiff_stereoInv.comp spaceOfSlice.contDiff.contMDiff

theorem sliceChart_injective : Injective sliceChart :=
  Knot.stereoInv_injective.comp spaceOfSlice.injective

theorem mfderiv_sliceChart_injective (p : Slice) :
    Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) sliceChart p) := by
  rw [show sliceChart = Knot.stereoInv ∘ spaceOfSlice from rfl,
    mfderiv_comp p (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
      ((spaceOfSlice.contDiff (n := ∞)).contMDiff.mdifferentiable (by simp) _),
    mfderiv_eq_fderiv, spaceOfSlice.fderiv]
  exact (Knot.mfderiv_stereoInv_injective _).comp spaceOfSlice.injective

/-- The circle number `i` meets the chart ball of number `j` only if `i = j`, and then inside. -/
private theorem unlinkCurve_mem_ball_iff {i j : ℕ} (hij : i ≤ j) (t : ℝ) :
    (Knot.stereoInv (Knot.unlinkCurve i t) ∈
        sliceChart '' closedBall (circleCentre j) (5 / 4) ↔ i = j) ∧
      (i = j → Knot.stereoInv (Knot.unlinkCurve i t) ∈
        sliceChart '' ball (circleCentre j) (5 / 4)) := by
  have hc := Real.cos_sq_add_sin_sq t
  have hin : i = j → Knot.stereoInv (Knot.unlinkCurve i t) ∈
      sliceChart '' ball (circleCentre j) (5 / 4) := by
    rintro rfl
    refine ⟨(⟨3 * (i : ℝ) + Real.cos t, Real.sin t⟩, 0), ?_, congrArg Knot.stereoInv ?_⟩
    · rw [mem_ball, Prod.dist_eq, max_lt_iff, circleCentre]
      refine ⟨?_, by simp⟩
      rw [dist_eq_norm, ← abs_norm, ← sq_lt_sq₀ (abs_nonneg _) (by norm_num), sq_abs,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp
      nlinarith
    · rfl
  refine ⟨⟨?_, fun h => image_mono ball_subset_closedBall (hin h)⟩, hin⟩
  rintro ⟨p, hp, e⟩
  by_contra hne
  have e' : spaceOfSlice p = Knot.unlinkCurve i t := Knot.stereoInv_injective e
  have h0 : p.1.re = 3 * (i : ℝ) + Real.cos t := congrArg (fun x : E3 => x 0) e'
  rw [mem_closedBall, Prod.dist_eq, max_le_iff, dist_eq_norm] at hp
  have h1 := (Complex.abs_re_le_norm (p.1 - (circleCentre j).1)).trans hp.1
  rw [Complex.sub_re, show (circleCentre j).1.re = 3 * (j : ℝ) from Complex.ofReal_re _] at h1
  have h2 : (i : ℝ) + 1 ≤ j := by exact_mod_cast lt_of_le_of_ne hij hne
  linarith [(abs_le.1 h1).1, Real.cos_le_one t]

namespace Theory

variable {R : Type w} [CommRing R] {N : ℕ}

/-- The link without points. -/
theorem ignoresFraming_of_carrier_eq_empty (A : Theory.{v} R N) {K : SphereLink}
    (hK : K.carrier = ∅) : A.IgnoresFraming K := by
  refine A.ignoresFraming_of_turns (fun p hp => absurd hp (hK ▸ notMem_empty p)) ?_ ?_
    fun r h0 h1 m k n₀ _ => ?_
  · simpa [hK] using isPreconnected_empty
  · simpa [hK] using isPreconnected_empty
  · obtain ⟨f, hfo, hf, hfix, hfd, -⟩ := TurnedPlane.exists_turn h0 h1 m
    have hc : K.cone r = ∅ := eq_empty_iff_forall_notMem.2 fun x ⟨p, hp, _⟩ =>
      notMem_empty p (hK ▸ hp)
    exact ⟨f, hfo, hfix, by rw [hc, image_empty], fun x hx => absurd hx (hc ▸ notMem_empty x)⟩

/-- One circle of the unlink with any framing. -/
private theorem ignoresFraming_of_carrier_eq_circle (A : Theory.{v} R N) {K : SphereLink} (j : ℕ)
    (hK : K.carrier = Knot.stereoInv '' range (Knot.unlinkCurve j)) : A.IgnoresFraming K := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨g, hg, hge⟩ := exists_spaceShift (-(3 * (j : ℝ)))
  obtain ⟨K', hK'⟩ := K.exists_isMappedTo g
  refine (ignoresFraming_iff_of_isMappedTo hg hK').2
    (A.ignoresFraming_of_carrier_eq_greatCircle ?_)
  have hmove : ∀ t, g (Knot.stereoInv (Knot.unlinkCurve j t)) =
      Knot.stereoInv (Knot.unlinkCurve 0 t) := fun t => by
    rw [hge]
    refine congrArg _ ?_
    ext i
    fin_cases i <;> simp [Knot.unlinkCurve]
  have hunit : ∀ t, ‖Knot.unlinkCurve 0 t‖ = 1 := fun t => by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Knot.norm_sq_eq_sum_three]
    simp [Knot.unlinkCurve]
  rw [OrientedFramedLink.carrier_eq_image hK', hK, image_image, ← range_comp]
  refine Subset.antisymm (range_subset_iff.2 fun t => ?_) fun p hp => ?_
  · show _ ∈ {p : S3 | _}
    simp only [comp_apply, hmove, mem_ofPred_eq, Knot.stereoInv_of_norm_eq_one (hunit t)]
    simp [Knot.unlinkCurve]
  · obtain ⟨h2, h3⟩ := hp
    have hn := Knot.norm_sq_eq_sum_four (p : EuclideanSpace ℝ (Fin 4))
    rw [norm_eq_of_mem_sphere, h2, h3] at hn
    let z : ℂ := ⟨(p : EuclideanSpace ℝ (Fin 4)) 0, (p : EuclideanSpace ℝ (Fin 4)) 1⟩
    have hz : ‖z‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      simp only [z]
      linarith
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (hz.trans_ne one_ne_zero)
    refine ⟨z.arg, Subtype.ext ?_⟩
    rw [comp_apply, hmove, Knot.stereoInv_of_norm_eq_one (hunit _)]
    ext i
    fin_cases i <;>
      simp [Knot.unlinkCurve, Complex.cos_arg hz0, Complex.sin_arg, hz, h2, h3, z]

/-- **Unlinks with any framings.**  If ignored framings pass to unions of a link in a chart ball
with one off its closure, every framing of an unlink is ignored. -/
theorem ignoresFraming_of_isFramedBy_unlink (A : Theory.{v} R N)
    (hsplit : ∀ {q : Slice → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {a : Slice} {r : ℝ}
        {K H U : SphereLink},
      ContMDiff 𝓘(ℝ, Slice) (𝓡 3) ∞ q → Injective q →
      (∀ p, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) → 0 < r →
      H.carrier ⊆ q '' ball a r → Disjoint K.carrier (q '' closedBall a r) →
      U.tangents = K.tangents ∪ H.tangents → U.framing = K.framing ∪ H.framing →
      A.IgnoresFraming K → A.IgnoresFraming H → A.IgnoresFraming U)
    {n : ℕ} {V : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)} {K : SphereLink}
    (hK : IsFramedBy K (Knot.unlink n) V) : A.IgnoresFraming K := by
  induction n generalizing K with
  | zero =>
    refine A.ignoresFraming_of_carrier_eq_empty ?_
    rw [hK.carrier_eq]
    exact eq_empty_iff_forall_notMem.2 fun p ⟨i, _⟩ => i.elim0
  | succ n ih =>
    set B := sliceChart '' closedBall (circleCentre n) (5 / 4)
    set O := sliceChart '' ball (circleCentre n) (5 / 4)
    have hB : IsClosed B :=
      ((isCompact_closedBall _ _).image contMDiff_sliceChart.continuous).isClosed
    have hO : IsOpen O :=
      (Knot.isOpenEmbedding_stereoInv.isOpenMap.comp spaceOfSlice.toHomeomorph.isOpenMap) _
        isOpen_ball
    have hOB : O ⊆ B := image_mono ball_subset_closedBall
    have hmem : ∀ (i : Fin (n + 1)) (t : ℝ),
        (Knot.stereoInv (Knot.unlinkCurve i t) ∈ B ↔ i = Fin.last n) ∧
        (i = Fin.last n → Knot.stereoInv (Knot.unlinkCurve i t) ∈ O) := fun i t => by
      obtain ⟨h1, h2⟩ := unlinkCurve_mem_ball_iff (Nat.lt_succ_iff.1 i.isLt) t
      have hi : i = Fin.last n ↔ (i : ℕ) = n := by simp [Fin.ext_iff]
      exact ⟨h1.trans hi.symm, fun h => h2 (hi.1 h)⟩
    have hcar : K.carrier ∩ B ⊆ O := by
      rintro p ⟨hp, hpB⟩
      rw [hK.carrier_eq] at hp
      obtain ⟨i, t, rfl⟩ := hp
      exact (hmem i t).2 ((hmem i t).1.1 hpB)
    obtain ⟨H, hHt, hHf⟩ := K.exists_part hB hO hOB hcar
    obtain ⟨K₀, hKt, hKf⟩ := K.exists_part hO.isClosed_compl hB.isOpen_compl
      (compl_subset_compl.2 hOB) fun p hp hpB => hp.2 (hcar ⟨hp.1, hpB⟩)
    have hout : ∀ (i : Fin (n + 1)) (t : ℝ),
        Knot.stereoInv (Knot.unlinkCurve i t) ∈ Oᶜ ↔ i ≠ Fin.last n := fun i t =>
      ⟨fun h e => h ((hmem i t).2 e), fun h e => h ((hmem i t).1.1 (hOB e))⟩
    have hL : ∀ {m : ℕ} (i : Fin m), Knot.unlink m i = Knot.unlinkCurve i := fun _ => rfl
    have hK₀ : IsFramedBy K₀ (Knot.unlink n) fun i => V i.castSucc := by
      constructor
      · rw [hKt, hK.tangents_eq]
        simp only [hL]
        ext v
        constructor
        · rintro ⟨⟨i, t, l, hl, rfl⟩, hv⟩
          rw [spaceVec_proj] at hv
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 ((hout i t).1 hv)
          exact ⟨i', t, l, hl, by simp only [Fin.val_castSucc]⟩
        · rintro ⟨i, t, l, hl, rfl⟩
          refine ⟨⟨i.castSucc, t, l, hl, by simp only [Fin.val_castSucc]⟩, ?_⟩
          rw [spaceVec_proj]
          simpa using (hout i.castSucc t).2 (Fin.castSucc_lt_last i).ne
      · rw [hKf, hK.framing_eq]
        simp only [hL]
        ext v
        constructor
        · rintro ⟨⟨i, t, rfl⟩, hv⟩
          rw [spaceVec_proj] at hv
          obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.2 ((hout i t).1 hv)
          exact ⟨i', t, by simp only [Fin.val_castSucc]⟩
        · rintro ⟨i, t, rfl⟩
          refine ⟨⟨i.castSucc, t, by simp only [Fin.val_castSucc]⟩, ?_⟩
          rw [spaceVec_proj]
          simpa using (hout i.castSucc t).2 (Fin.castSucc_lt_last i).ne
    have hHc : H.carrier = Knot.stereoInv '' range (Knot.unlinkCurve n) := by
      rw [OrientedFramedLink.carrier, hHt]
      ext p
      constructor
      · rintro ⟨v, ⟨hv, hvB⟩, rfl⟩
        rw [hK.tangents_eq] at hv
        obtain ⟨i, t, l, -, rfl⟩ := hv
        rw [spaceVec_proj, hL] at hvB ⊢
        obtain rfl := (hmem i t).1.1 hvB
        exact mem_image_of_mem _ ⟨t, by simp only [Fin.val_last]⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        refine ⟨spaceVec (Knot.unlink (n + 1) (Fin.last n) t)
          ((1 : ℝ) • deriv (Knot.unlink (n + 1) (Fin.last n)) t), ⟨?_, ?_⟩, ?_⟩
        · rw [hK.tangents_eq]
          exact ⟨_, t, 1, one_pos, rfl⟩
        · rw [spaceVec_proj, hL]
          exact (hmem (Fin.last n) t).1.2 rfl
        · simp only [spaceVec_proj, hL, Fin.val_last]
    refine hsplit (q := sliceChart) (a := circleCentre n) (r := 5 / 4) (K := K₀) (H := H)
      contMDiff_sliceChart sliceChart_injective mfderiv_sliceChart_injective (by norm_num)
      ?_ ?_ ?_ ?_ (ih hK₀) (A.ignoresFraming_of_carrier_eq_circle n hHc)
    · rw [hHc]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      simpa only [Fin.val_last] using (hmem (Fin.last n) t).2 rfl
    · rw [hK₀.carrier_eq, Set.disjoint_left]
      rintro p ⟨i, t, rfl⟩ hpB
      rw [hL] at hpB
      exact (Fin.castSucc_lt_last i).ne ((hmem i.castSucc t).1.1 hpB)
    · rw [hKt, hHt]
      ext v
      refine ⟨fun hv => ?_, fun hv => hv.elim And.left And.left⟩
      by_cases h : v.proj ∈ O
      · exact Or.inr ⟨hv, hOB h⟩
      · exact Or.inl ⟨hv, h⟩
    · rw [hKf, hHf]
      ext v
      refine ⟨fun hv => ?_, fun hv => hv.elim And.left And.left⟩
      by_cases h : v.proj ∈ O
      · exact Or.inr ⟨hv, hOB h⟩
      · exact Or.inl ⟨hv, h⟩

end Theory

end Lasagna

end
