/-
Odd tori in necks are removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PartInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.BandHoles
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.ConnectedTori
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePart
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.PuncturedTube
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CutPart

/-!
# Odd tori in necks are removed

The torus over a circle in the middle of a neck around a surface is removed if the covering is
connected over it: its neighbourhood is cut out of the twisted space, and the product of the torus
and the plane without a point is put in its place.

## Main results

* `FurtherProofs.PropertyP.hasBandHoles`
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold TopologicalSpace

noncomputable section

namespace FurtherProofs.PropertyP

open Canon (IsAnnularBand)

theorem logRadius_zero : logRadius 0 = 0 := by
  rw [logRadius, tubeTime_eq_self (by norm_num), zero_div, add_zero, Real.log_one, zero_div]

namespace SurfaceNeck.Tube

variable {K : SurfaceNeck} (T : K.Tube)

/-- The points of the torus. -/
theorem exists_point_eq_iff {w : ℂ × K} :
    (∃ s, T.point (s, 0) = w) ↔ ‖w.1‖ = 1 ∧ ∃ t, w.2 = T.band (t, 0) := by
  refine ⟨?_, fun ⟨h1, t, h2⟩ => ?_⟩
  · rintro ⟨s, rfl⟩
    refine ⟨(Complex.norm_exp _).trans ?_, s 1, rfl⟩
    exact (congrArg Real.exp logRadius_zero).trans Real.exp_zero
  · obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).1 h1
    have h3 : ((T.sign : ℤ) : ℝ) * (T.sign : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self _
    refine ⟨![(T.sign : ℤ) * (θ / (2 * Real.pi) - T.slope * t), t], Prod.ext ?_ h2.symm⟩
    rw [← hθ]
    show Complex.exp ⟨logRadius 0, 2 * Real.pi * ((T.sign : ℤ) * ((T.sign : ℤ) *
      (θ / (2 * Real.pi) - T.slope * t)) + T.slope * t)⟩ = _
    rw [logRadius_zero, ← mul_assoc ((T.sign : ℤ) : ℝ), h3, one_mul, sub_add_cancel,
      mul_div_cancel₀ _ Real.two_pi_pos.ne', Complex.mk_eq_add_mul_I, Complex.ofReal_zero, zero_add]

/-- The neighbourhood of the torus does not reach the ends of the neck. -/
theorem exists_isCompact :
    ∃ C : Set K.piece, IsCompact C ∧ ∀ y p, K.base y = T.point p → y ∈ C := by
  have h1 : IsCompact {z : ℂ | 1 / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ 2} := by
    refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
    simpa using hz.2
  have h2 : 2 < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  refine ⟨_, K.isCompact_preimage_base (h1.prod isCompact_univ) fun w hw => ⟨?_, ?_⟩,
    fun y p hy => ⟨?_, trivial⟩⟩
  · refine lt_of_lt_of_le ?_ hw.1.1
    rw [Real.exp_neg, one_div]
    exact inv_strictAnti₀ two_pos h2
  · exact hw.1.2.trans_lt h2
  · rw [hy]
    have h3 : 8 * (‖(T.point p).1‖ ^ 2 - 1) = tubeTime p.2.im := T.planeTime_point p
    obtain ⟨h4, h5⟩ := abs_lt.1 (abs_tubeTime_lt p.2.im)
    have h6 := norm_nonneg (T.point p).1
    exact ⟨by nlinarith, by nlinarith⟩

end SurfaceNeck.Tube

/-- **Odd tori are removed from necks** if the numbers of unions with the product of a torus and the
plane are those of unions with the product of the torus and the plane without a point, up to one
sign. -/
theorem hasBandHoles {n : Counting} (hn : IsInvariant n)
    (hc : ∀ (m : Fin 2 → ℤ) (L : TwistedHalf (slicesFrame 1) (slicesTurn m) fun _ => unitI)
      (X Y : TwistedSpace) i k i' k', L.IsUnion (torusHalf (.whole 1) m) X i k 1 →
      L.IsUnion (torusHalf .punctured m) Y i' k' 1 → X.IsConnected → Y.IsConnected →
      ∃ ε : ℤˣ, ∀ (b : List (Place L.toPiece)) b₁ b₂, (∀ p ∈ b, p.region ⊆ {x | L.neckTime x < 0}) →
        List.Forall₂ (Place.IsImage (Y := X.toPiece) i) b b₁ →
        List.Forall₂ (Place.IsImage (Y := Y.toPiece) i') b b₂ → IsSeparated b₁ →
        n Y b₂ = ε * n X b₁) : HasBandHoles n := by
  intro K X k e d hk hX he hd hed
  obtain ⟨a, ha⟩ := exists_hasDegree (f := K.left) (c := fun t => e (t, 0))
    (K.contMDiff_left.continuous.comp (he.contMDiff.continuous.comp (by fun_prop)))
    (fun t => K.norm_left _) fun t => he.periodic t 0
  obtain ⟨T, rfl, -⟩ := K.exists_tube he (a := -a) (by rwa [neg_neg]) hd hed
  obtain ⟨m, φ, hφ, hφc, hφT⟩ := T.exists_isPart_torusHalf
  have hkφ := hk.isPart.comp hφ
  obtain ⟨L, l, hL⟩ := X.exists_isComplement_torusHalf hkφ (hk.carriesField.comp hφc hk.isPart hφ)
  obtain ⟨g, hg, hgt, hgn, hgm, hgr, -⟩ := exists_isPart_torusHalf_whole .punctured m
  obtain ⟨Y, i, j, σ, hf, h1, h2⟩ := TwistedHalf.exists_isNeckFamily (fun _ : Unit => L)
    (fun _ : Unit => torusHalf .punctured m) le_rfl
  have hu : L.IsUnion (torusHalf .punctured m) (Y () ()) (i () ()) (j () ()) 1 :=
    ⟨le_rfl, ⟨σ () (), hf.isLongNeck () ()⟩, hf.apply_eq () (), fun x hx => (h1 () () x hx).2,
      fun x hx => (h2 () () x hx).2⟩
  have hY := hL.isConnected_torusHalf hkφ hu hX
  obtain ⟨ψ, hψ, hψc, hψr, hψj, -, ε, hε⟩ := hL.exists_isPart_right hkφ hu hg hgt hgn hgm
    (fun _ => rfl) hn hX hY fun X' i' k' h' hX' => hc m L X' _ i' k' _ _ h' hu hX' hY
  let U : Opens X.toPiece := ⟨range ψ, hψ.isOpenEmbedding.isOpen_range⟩
  have hU (g : Fin 2 → ℤˣ) : ∀ x ∈ U, g • x ∈ U := by
    rintro _ ⟨y, rfl⟩
    exact ⟨g • y, hψ.map_smul g y⟩
  obtain ⟨h, hψh, hh, hhc⟩ := hψ.exists_inverse hψc U hU subset_rfl
  have hUk (x) : x ∈ U ↔ ∀ y t, ‖K.plane y‖ = 1 → (K.base y).2 = T.band (t, 0) → k y ≠ x := by
    refine (iff_of_eq (congrArg (x ∈ ·) hψr)).trans ⟨fun hx y t hy ht hyx => hx ?_, fun hx => ?_⟩
    · obtain ⟨s, hs⟩ := T.exists_point_eq_iff.2 ⟨hy, t, ht⟩
      obtain ⟨γ, hγ⟩ := SurfaceNeck.base_eq_iff.1 ((hφT 1 (s, 0)).trans hs)
      refine ⟨γ • sheetCoordinates m 1 (s, 0), ?_, ?_⟩
      · rw [smul_sheetCoordinates, mem_compl_iff, hgr]
        simp
      · rw [comp_apply, hφ.map_smul, hγ, hyx]
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨ζ, p, rfl⟩ := (isTorusAtlas_sheetCoordinates m).exists_eq w
      have h3 : p.2 = 0 := by simpa [hgr] using hw
      obtain ⟨h4, t, h5⟩ := T.exists_point_eq_iff.1 ⟨p.1, (congrArg (fun z => T.point (p.1, z))
        h3.symm).trans (hφT ζ p).symm⟩
      exact hx _ t h4 h5 rfl
  have hψU (y) : h ⟨ψ y, y, rfl⟩ = y := hψ.injective (hψh _)
  refine ⟨Y () (), U, hU, h, hY, ⟨hh, fun y => ⟨_, hψU y⟩, hhc, fun x => ?_, ?_, fun t => ?_, ε,
    fun l l₁ l₂ hl hl₁ hlv hlh => ?_⟩, hUk⟩
  · refine or_iff_not_imp_left.2 fun hx => ?_
    rw [hUk] at hx
    push Not at hx
    obtain ⟨y, t, hy, -, hyx⟩ := hx
    exact ⟨y, hy, hyx⟩
  · have h3 : ((1 : ℂ), T.band (0, 1)) ∈ K.region := by
      show Real.exp (-1) < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < Real.exp 1
      rw [norm_one]
      exact ⟨Real.exp_lt_one_iff.2 (by norm_num), Real.one_lt_exp_iff.2 one_pos⟩
    obtain ⟨y, hy⟩ := SurfaceNeck.range_base.superset h3
    refine ⟨y, (congrArg (fun w => ‖w.1‖) hy).trans norm_one, (hUk _).2 fun y' t _ ht hyy => ?_⟩
    rw [hk.isPart.injective hyy, hy] at ht
    exact one_ne_zero (he.injective_mod _ _ ht).1
  · let w := ((torusHalf .punctured m).ends (0 : Fin 1)).toFun (max t 0 + 1, 0)
    have h3 : 0 < max t 0 + 1 := by positivity
    have h4 : (torusHalf .punctured m).neckTime w = -1 := TwistedHalf.neckTime_toFun _ _ h3 _
    have h5 : ψ (j () () w) = k (φ (g w)) := hψj w (by rw [h4]; norm_num)
    refine ⟨φ (g w), ⟨_, h5⟩, ?_⟩
    rw [show h ⟨k (φ (g w)), _, h5⟩ = j () () w from hψ.injective ((hψh _).trans h5.symm),
      (h2 () () w ?_).1]
    · exact ((le_max_left t 0).trans_lt (lt_add_one _)).trans_eq
        ((torusHalf .punctured m).time_toFun _ _ _ h3).symm
    · rw [(hf.isLongNeck () ()).right.source_eq]
      exact h4.trans_lt (by norm_num)
  · have h3 : List.Forall₂ (Place.IsImage ψ) l₂ l₁ := by
      have h3 : (Subtype.val : U → X) = ψ ∘ h := funext fun y => (hψh y).symm
      rw [h3] at hlv
      clear hl hl₁
      induction hlv generalizing l₂ with
      | nil =>
        obtain rfl := List.forall₂_nil_left_iff.1 hlh
        exact .nil
      | cons hp _ ih =>
        obtain ⟨p₂, l₂, hp₂, hl₂, rfl⟩ := List.forall₂_cons_left_iff.1 hlh
        refine .cons ⟨?_, ?_⟩ (ih l₂ hl₂)
        · rw [hp.region_eq, hp₂.region_eq, image_comp]
        · rw [hp₂.region_eq]
          rintro _ ⟨x, hx, rfl⟩
          exact (hp.apply_eq x hx).trans (hp₂.apply_eq x hx).symm
    refine hε l₂ l₁ ((IsSeparated.of_isImage hh hlh).1 hl) h3 fun p hp => (hl₁ p hp).mono_right ?_
    obtain ⟨C, hC, hC'⟩ := T.exists_isCompact
    refine (closure_minimal ?_ (hC.image hk.isPart.contMDiff.continuous).isClosed).trans
      (image_subset_range k C)
    rintro _ ⟨w, rfl⟩
    obtain ⟨ζ, p, rfl⟩ := (isTorusAtlas_sheetCoordinates m).exists_eq w
    exact ⟨_, hC' _ p (hφT ζ p), rfl⟩

end FurtherProofs.PropertyP
