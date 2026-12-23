import Canon.Lemmas.FurtherProofs.SeidelSmith.MotionClasses
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.AngleDegree
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.FlatEnds
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkGradings
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Links

/-!
# Links are joins, up to one diffeomorphism

Graded exact submanifolds of one fibre are linked to two submanifolds of another fibre that are
exact for the same potential.  One diffeomorphism of that fibre, from Moser's theorem, turns both of
them into exact submanifolds for the flat form to which the first ones are joined, and it keeps the
degrees of their common points.

## Main results

* `SeidelSmith.LinkedAlong.exists_joinedAlong`
* `SeidelSmith.exists_flattening`
-/

open Set Function Module EmbeddedKahler SymplecticKhovanov FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov SeidelSmith.Transport
open scoped ContDiff

noncomputable section

namespace SeidelSmith

section Family

variable {B E W : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup E]
  [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup W] [NormedSpace ℂ W]
  [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B} {d : ℕ} {b₀ : B} {N : ℝ} {Ψ : E → ℝ}
  {g g' : ℝ → E → E} {K : Set E}

/-- Moser's theorem for the potentials between the flat one and `Ψ` moves a submanifold that is
exact for `Ψ` to its flat copy, through submanifolds that are exact for these potentials. -/
theorem IsMoserFamily.isPotentialPath
    (hg : IsMoserFamily G (fun _ => b₀) (Icc 0 1) N (potentialSegment N Ψ) g g')
    (h : IsTameFamily G O) (hb₀ : b₀ ∈ O)
    (hK : IsPotentialPath d (fun _ => level G b₀) (fun _ => Ψ) K fun _ => id) :
    IsPotentialPath d (fun _ => level G b₀) (fun r => potentialSegment N Ψ (1 - r)) K
      fun r y => g (1 - r) (g' 1 y) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hr : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → 1 - r ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨sub_nonneg.2 h.2, sub_le_self 1 h.1⟩
  obtain ⟨κ, hκ, hθ⟩ := hg.exact
  obtain ⟨k, hk, he⟩ := hK.exact
  have hgd := differentiable_of_uncurry hg.contDiff
  have hgd' := differentiable_of_uncurry hg.contDiff_inverse
  have hg1 : ContDiff ℝ ∞ (g' 1) := hg.contDiff_inverse.comp (contDiff_prodMk_right 1)
  have hs : ContDiff ℝ ∞ fun q : ℝ × E => (1 - q.1, g' 1 q.2) :=
    (contDiff_const.sub contDiff_fst).prodMk (hg1.comp contDiff_snd)
  have hD : ∀ r y v, fderiv ℝ (fun y => g (1 - r) (g' 1 y)) y v =
      fderiv ℝ (g (1 - r)) (g' 1 y) (fderiv ℝ (g' 1) y v) := fun r y v =>
    congrArg (fun T : E →L[ℝ] E => T v) (fderiv_fun_comp y (hgd _ _) (hgd' 1 y))
  have hi := fun r => fderiv_fderiv_of_leftInverse (hgd' r) (hgd r) (hg.left_inverse r)
  have hi' := fun r => fderiv_fderiv_of_leftInverse (hgd r) (hgd' r) (hg.right_inverse r)
  refine ⟨hK.isCompact, hK.isSubmanifold, hg.contDiff.comp hs, fun y _ => ?_, fun r h =>
    ((hg.mapsTo _ (hr h)).comp (hg.mapsTo_inverse 1 h1)).comp (hK.mapsTo 0 h0), fun r _ y _ z _ h =>
    LeftInverse.injective (hg.right_inverse 1) (LeftInverse.injective (hg.left_inverse _) h),
    fun r _ y _ v _ h => ?_, fun r y => k 0 y - κ 1 (g' 1 y) + κ (1 - r) (g' 1 y), ?_,
    fun r hr' y hy v hv => ?_⟩
  · rw [sub_zero, hg.right_inverse]
  · rw [hD] at h
    rw [← hi' 1 y v, ← hi (1 - r) (g' 1 y) (fderiv ℝ (g' 1) y v), h, map_zero, map_zero]
  · have hk0 : ContDiff ℝ ∞ fun q : ℝ × E => k 0 q.2 :=
      hk.comp (contDiff_const.prodMk contDiff_snd)
    exact (hk0.sub (hκ.comp (contDiff_const.prodMk (hg1.comp contDiff_snd)))).add (hκ.comp hs)
  · have hy' : y ∈ level G b₀ := hK.mapsTo 0 h0 hy
    have hz := hg.mapsTo_inverse 1 h1 hy'
    have hw := (h.mem_tangent_iff hb₀ hz _).1 (fderiv_mem_tangent (hgd' 1 y)
      (hg.mapsTo_inverse 1 h1) (Submodule.span_mono (tangentConeAt_mono (hK.mapsTo 0 h0)) hv))
    have e1 := hθ 1 h1 _ hz _ hw
    have e2 := hθ (1 - r) (hr hr') _ hz _ hw
    have e3 := he 0 h0 y hy v hv
    have e4 : potentialSegment N Ψ 1 = Ψ := funext fun y => by simp [potentialSegment]
    have hκd := differentiable_of_uncurry hκ
    have h2 := fun r => (hκd r (g' 1 y)).hasFDerivAt.comp y (hgd' 1 y).hasFDerivAt
    have h3 : HasFDerivAt (fun y => k 0 y - κ 1 (g' 1 y) + κ (1 - r) (g' 1 y)) _ y :=
      ((differentiable_of_uncurry hk 0 y).hasFDerivAt.sub (h2 1)).add (h2 (1 - r))
    rw [hi', hg.right_inverse, e4] at e1
    simp only [fderiv_id, id, ContinuousLinearMap.id_apply] at e3
    rw [h3.fderiv, hD, e2]
    simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
    linarith

end Family

variable {m : ℕ} {x y : UnorderedConfigurationSpace (Fin (2 * m)) ℂ} {p : Path x y}
  {L K : Set (Slice m)} {a b : Slice m → ℝ} {ν : Fin (2 * m) → ℂ} {Ψ : Slice m → ℝ}
  {g g' : ℝ → Slice m → Slice m}

/-- A graded submanifold to which a flat exact one is linked, and which is exact for `Ψ`, moves to a
flat copy, to which the flat exact one is joined. -/
theorem LinkedAlong.exists_joinedAlong (hm : 1 ≤ m) (h : LinkedAlong p L a K b)
    (hL : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ L, ∀ v ∈ tangent L y,
      liouvilleForm y v = fderiv ℝ k y v) (hν : IsConfigurationOf ν y) (hK : IsExactFor Ψ K)
    (hΨ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) (Icc 0 1) 1 (potentialSegment 1 Ψ))
    (hg : IsMoserFamily (fibreEquation m) (fun _ => ν) (Icc 0 1) 1 (potentialSegment 1 Ψ) g g')
    (hfix : EqOn (g 0) id (fibre m ν)) :
    ∃ θ : Slice m → ℝ → ℝ, IsGradedPotentialPath (fibreVolume m)
        (fun _ => level (fibreEquation m) ν) (fun r => potentialSegment 1 Ψ (1 - r)) K
        (fun r z => g (1 - r) (g' 1 z)) θ ∧
      (∀ z ∈ K, θ z 0 = b z) ∧ JoinedAlong p L a (g' 1 '' K) fun z => θ (g 1 z) 1 := by
  have hG := isTameFamily_fibreEquation hm
  have hη := isVolumeFamily_fibreEquation hm
  have hlev := level_fibreEquation hm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hb := h.isGrading
  obtain ⟨Φ, h⟩ := linkedAlong_iff.1 h
  -- the flat exact submanifold rests
  have hL' : LinkedThrough (fun _ y => 1 * ‖y‖ ^ 2 / 4) (Path.refl x) L a L a := by
    obtain ⟨c, q, f, θ, -, hq, -, -, hf, ha, -⟩ := h
    obtain ⟨k, hk, he⟩ := hL
    have hc := hq 0
    rw [q.source] at hc
    have hf0 : f 0 '' L = L := (image_congr hf.zero).trans (image_id' _)
    have hp := hf.member h0
    rw [hf0] at hp
    refine ⟨fun _ => c 0, Path.refl x, fun _ => id, fun z _ => a z, contDiff_const, fun _ => hc,
      .refl _, isPotentialFamily_flat one_pos, { hp with
        exact := ⟨fun _ => k, hk.comp contDiff_snd, fun _ _ z hz v hv => ?_⟩
        continuousOn := (hf.continuousOn.comp (f := fun q : Slice m × ℝ => (q.1, (0 : ℝ)))
          (by fun_prop) fun q hq => ⟨hq.1, h0⟩).congr fun q hq => (ha q.1 hq.1).symm
        hasSquaredPhase := fun z hz _ _ => ?_ }, fun _ _ => rfl, image_id L, fun _ _ => rfl⟩
    · have hLc : L ⊆ level (fibreEquation m) (c 0) := (hlev (c 0)).symm ▸ hp.mapsTo 0 h0
      rw [fderiv_id, ContinuousLinearMap.id_apply, ← he z hz v hv]
      exact (potentialForm_of_flat hG hc.1 (((contDiff_const.mul (contDiff_norm_sq ℂ)).div_const
        4).differentiable (n := 1) (by simp) z) (hLc hz) (.of_forall fun _ => rfl)
        ((hG.mem_tangent_iff hc.1 (hLc hz) v).1
          (Submodule.span_mono (tangentConeAt_mono hLc) hv))).trans (one_mul _)
    · have h2 := hf.hasSquaredPhase z hz 0 h0
      rw [hf0, hf.zero z hz, ha z hz] at h2
      rw [image_id]
      exact h2
  -- the other one moves to its flat copy
  have hKν : K ⊆ fibre m ν := by
    obtain ⟨c, q, f, θ, -, hq, -, -, hf, -, rfl, -⟩ := h
    have h2 := hq 1
    rw [q.target] at h2
    obtain ⟨e, he⟩ := exists_perm_of_isConfigurationOf h2 hν
    rw [← fibre_comp_perm ν e, ← he]
    exact (hf.mapsTo 1 h1).image_subset
  have hKp : IsPotentialPath (2 * m) (fun _ => level (fibreEquation m) ν) (fun _ => Ψ) K
      fun _ => id := by
    obtain ⟨c, q, f, θ, -, hq, -, -, hf, -, rfl, -⟩ := h
    obtain ⟨k, hk, he⟩ := hK
    exact { hf.member h1 with
      mapsTo := fun _ _ => (hlev ν).symm ▸ hKν
      exact := ⟨fun _ => k, hk.comp contDiff_snd, fun _ _ z hz v hv => by
        simpa using he z hz v hv⟩ }
  have hΨ' : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) (Icc 0 1) 1
      fun r => potentialSegment 1 Ψ (1 - r) :=
    hΨ.comp (ι := fun r : ℝ => 1 - r) (by fun_prop) fun r hr =>
      ⟨sub_nonneg.2 hr.2, sub_le_self 1 hr.1⟩
  obtain ⟨θ, hθ, hθ0⟩ := (hg.isPotentialPath hG hν.1 hKp).exists_isGradedPotentialPath hG hη
    (c := fun _ => ν) (fun _ _ => hν.1) hΨ' hb
  have hK' : LinkedThrough (fun r => potentialSegment 1 Ψ (1 - r)) (Path.refl y) K b (g' 1 '' K)
      fun z => θ (g 1 z) 1 := by
    have h2 : ∀ z ∈ K, g (1 - 1) (g' 1 z) = g' 1 z := fun z hz => by
      rw [sub_self]
      exact hfix (hlev ν ▸ hg.mapsTo_inverse 1 h1 ((hlev ν).symm ▸ hKν hz))
    exact ⟨fun _ => ν, Path.refl y, _, θ, contDiff_const, fun _ => hν, .refl _, hΨ',
      by simpa only [hlev] using hθ, hθ0, image_congr h2, fun z hz => by
        simp only [h2 z hz, hg.right_inverse]⟩
  refine ⟨θ, hθ, hθ0, ?_⟩
  obtain ⟨c, q, f, θ₁, hc, hq, hqp, hΦ, hf, ha, hfL, ha'⟩ := (hL'.trans h).trans hK'
  refine ⟨c, q, hc, hq, (hqp.trans (.trans_refl _)).trans (.refl_trans p), ?_⟩
  simp only [← hlev] at hf ⊢
  rw [← hfL]
  exact hf.areJoined hG hη hc (fun r hr => (hq ⟨r, hr⟩).1) hΦ (fun y => by
      rw [junction_of_nonpos _ _ le_rfl, junction_of_nonpos _ _ le_rfl])
    (fun y => by
      rw [junction_of_one_le _ _ le_rfl]
      simp [potentialSegment]) ha ha'

/-- **One family of diffeomorphisms flattens two links** of flat submanifolds with submanifolds that
are exact for one potential. -/
theorem exists_flattening (hm : 1 ≤ m) {p₀ p₁ : Path x y} {L₀ L₁ K₀ K₁ : Set (Slice m)}
    {c₀ c₁ b₀ b₁ : Slice m → ℝ} (h₀ : LinkedAlong p₀ L₀ c₀ K₀ b₀) (h₁ : LinkedAlong p₁ L₁ c₁ K₁ b₁)
    (hL₀ : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y,
      liouvilleForm y v = fderiv ℝ k y v)
    (hL₁ : ∃ k : Slice m → ℝ, ContDiff ℝ ∞ k ∧ ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y,
      liouvilleForm y v = fderiv ℝ k y v) {ν : Fin (2 * m) → ℂ} (hν : IsConfigurationOf ν y)
    {Ψ : Slice m → ℝ}
    (hΨ : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) univ 1 fun _ => Ψ)
    (hK₀ : IsExactFor Ψ K₀) (hK₁ : IsExactFor Ψ K₁) :
    ∃ (g : ℝ → Slice m → Slice m) (g' : Slice m → Slice m) (R : ℝ) (κ a₀ a₁ : Slice m → ℝ),
      ContDiff ℝ ∞ (uncurry g) ∧ EqOn (g 0) id (fibre m ν) ∧
      (∀ r ∈ Icc (0 : ℝ) 1, MapsTo (g r) (fibre m ν) (fibre m ν)) ∧ ContDiff ℝ ∞ g' ∧
      ContDiff ℝ ∞ κ ∧ (∀ y, g' (g 1 y) = y ∧ g 1 (g' y) = y) ∧ (∀ y, R ≤ ‖y‖ → g 1 y = y) ∧
      MapsTo g' (fibre m ν) (fibre m ν) ∧
      (∀ y ∈ fibre m ν, ∀ v ∈ tangent (fibre m ν) y,
        potentialForm Ψ (g 1 y) (fderiv ℝ (g 1) y v) = liouvilleForm y v + fderiv ℝ κ y v) ∧
      JoinedAlong p₀ L₀ c₀ (g' '' K₀) a₀ ∧ JoinedAlong p₁ L₁ c₁ (g' '' K₁) a₁ ∧
      ∀ q ∈ K₀ ∩ K₁, ∀ k : ℤ,
        HasAngleDegree (fibre m ν) q (tangent K₀ q) (b₀ q) (tangent K₁ q) (b₁ q) k →
          HasMaslovDegree (fibre m ν) (g' q) (tangent (g' '' K₀) (g' q)) (a₀ (g' q))
            (tangent (g' '' K₁) (g' q)) (a₁ (g' q)) k := by
  have hG := isTameFamily_fibreEquation hm
  have hlev := level_fibreEquation hm
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hS : IsPotentialFamily (fibreEquation m) (fun _ : ℝ => ν) (Icc 0 1) 1
      (potentialSegment 1 Ψ) :=
    (isPotentialFamily_flat one_pos).convex (hΨ.comp contDiff_id fun _ _ => mem_univ _) contDiff_id
      fun _ h => h
  obtain ⟨g, g', κ, R, hg, hg', hκ, hinv, hR, hgl, hθ, hfix⟩ :=
    exists_moser hG contDiff_const isCompact_Icc (fun _ _ => hν.1) hS
  have hM : IsMoserFamily (fibreEquation m) (fun _ => ν) (Icc 0 1) 1 (potentialSegment 1 Ψ) g g' :=
    ⟨hg, hg', fun p y => (hinv p y).1, fun p y => (hinv p y).2, fun p hp y hy => (hgl p hp y hy).1,
      fun p hp y hy => (hgl p hp y hy).2, κ, hκ, hθ⟩
  have hg0 : EqOn (g 0) id (fibre m ν) := hlev ν ▸
    hfix 0 (left_mem_Icc.2 zero_le_one) fun y _ => by simp [potentialSegment]
  obtain ⟨θ₀, hθ₀, hb₀, hJ₀⟩ := h₀.exists_joinedAlong hm hL₀ hν hK₀ hS hM hg0
  obtain ⟨θ₁, hθ₁, hb₁, hJ₁⟩ := h₁.exists_joinedAlong hm hL₁ hν hK₁ hS hM hg0
  refine ⟨g, g' 1, R, κ 1, _, _, hg, hg0, hlev ν ▸ hM.mapsTo, hg'.comp (contDiff_prodMk_right 1),
    hκ.comp (contDiff_prodMk_right 1), hinv 1, hR 1, hlev ν ▸ hM.mapsTo_inverse 1 h1,
    fun z hz v hv => ?_, hJ₀, hJ₁, fun q hq k hk => ?_⟩
  · rw [← hlev] at hz hv
    have h2 := hθ 1 h1 z hz v ((hG.mem_tangent_iff hν.1 hz v).1 hv)
    have h3 : potentialSegment 1 Ψ 1 = Ψ := funext fun y => by simp [potentialSegment]
    rwa [h3, one_mul] at h2
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
    have hqν : q ∈ level (fibreEquation m) ν := hθ₀.zero q hq.1 ▸ hθ₀.mapsTo 0 h0 hq.1
    have hy := hM.mapsTo_inverse 1 h1 hqν
    have hY := hG.isRegularFibre hν.1
    have hf1 : ∀ z ∈ level (fibreEquation m) ν, g (1 - 1) (g' 1 z) = g' 1 z := fun z hz => by
      rw [sub_self]
      exact hg0 (hlev ν ▸ hM.mapsTo_inverse 1 h1 hz)
    have hgd := differentiable_of_uncurry hg
    have hgd' := differentiable_of_uncurry hg'
    have hinj := LeftInverse.injective
      (fderiv_fderiv_of_leftInverse (hgd 1) (hgd' 1) (hM.right_inverse 1) q)
    have key : ∀ {p : Path x y} {L K : Set (Slice m)} {a : Slice m → ℝ} {θ : Slice m → ℝ → ℝ},
        IsGradedPotentialPath (fibreVolume m) (fun _ => level (fibreEquation m) ν)
          (fun r => potentialSegment 1 Ψ (1 - r)) K (fun r z => g (1 - r) (g' 1 z)) θ → q ∈ K →
        JoinedAlong p L a (g' 1 '' K) (fun z => θ (g 1 z) 1) →
          (fun z => g (1 - 1) (g' 1 z)) '' K = g' 1 '' K ∧
          tangent (g' 1 '' K) (g' 1 q) ≤ tangent (level (fibreEquation m) ν) (g' 1 q) ∧
          (∀ v ∈ tangent (g' 1 '' K) (g' 1 q), ∀ w ∈ tangent (g' 1 '' K) (g' 1 q),
            symplecticForm v w = 0) ∧
          tangent (g' 1 '' K) (g' 1 q) =
            (tangent K q).map (fderiv ℝ (g' 1) q : Slice m →ₗ[ℝ] Slice m) := by
      rintro p L K a θ hθ hq ⟨c, -, -, -, -, hJ⟩
      have hK : K ⊆ level (fibreEquation m) ν := fun z hz => hθ.zero z hz ▸ hθ.mapsTo 0 h0 hz
      exact ⟨image_congr fun z hz => hf1 z (hK hz), Submodule.span_mono (tangentConeAt_mono
        ((hM.mapsTo_inverse 1 h1).mono_left hK).image_subset),
        fun v hv w hw =>
          (areJoined_right hJ).1.symplecticForm_eq_zero (mem_image_of_mem _ hq) hv hw,
        (isSubmanifold_image hθ.isCompact hθ.isSubmanifold (f := g' 1)
          (hg'.comp (contDiff_prodMk_right 1))
          (LeftInverse.injective (hM.right_inverse 1)).injOn fun z _ v _ hv => by
            rw [← fderiv_fderiv_of_leftInverse (hgd 1) (hgd' 1) (hM.right_inverse 1) z v, hv,
              map_zero]).2 q hq⟩
    obtain ⟨e₀, hle₀, hω₀, hT₀⟩ := key hθ₀ hq.1 hJ₀
    obtain ⟨e₁, hle₁, hω₁, hT₁⟩ := key hθ₁ hq.2 hJ₁
    have hp₀ := hθ₀.hasSquaredPhase q hq.1 1 h1
    have hp₁ := hθ₁.hasSquaredPhase q hq.2 1 h1
    rw [e₀, hf1 q hqν] at hp₀
    rw [e₁, hf1 q hqν] at hp₁
    obtain ⟨k', hk'⟩ := exists_hasMaslovDegree (hY.finrank_ker (finrank_slice_eq_add m) hy)
      (SetLike.ext fun v => (hY.mem_tangent_iff hy).symm) hle₀ hle₁ hω₀ hω₁
        (by rw [hT₀, hT₁, ← Submodule.map_inf _ hinj, hk.inf_eq_bot, Submodule.map_bot]) hp₀ hp₁
    have h2 : k = k' := by
      refine hθ₀.degree_eq hθ₁ hG (finrank_slice_eq_add m) (fun _ _ => hν.1)
        (hS.comp (ι := fun r : ℝ => 1 - r) (by fun_prop) fun r hr => ⟨sub_nonneg.2 hr.2,
          sub_le_self 1 hr.1⟩) hq.1 hq.2 (fun r _ => LeftInverse.injective
            (fderiv_fderiv_of_leftInverse (g := fun z => g 1 (g' (1 - r) z))
              ((hgd 1).comp (hgd' _)) ((hgd _).comp (hgd' 1)) (fun z =>
                (congrArg (g 1) (hinv _ _).1).trans (hinv 1 z).2) q))
        ?_ ?_
      · rw [hb₀ q hq.1, hb₁ q hq.2, hlev]
        exact hk
      · rw [e₀, e₁, hf1 q hqν]
        obtain ⟨d, e, α, he, h⟩ := hk'
        exact ⟨d, e, α, he.linearIndependent, h⟩
    rw [h2, hinv 1 q |>.2, ← hlev]
    exact hk'

end SeidelSmith
