/-
The first two balls of a diagram in standard position.
-/
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Lasagna.Decomposition.LinkEuler
import Canon.Lemmas.Lasagna.Twist.Base.SphereShift
import Canon.Lemmas.Lasagna.Twist.Base.SplitCentre
import Canon.Lemmas.Lasagna.Twist.Base.Transport
import Canon.Lemmas.Lasagna.Twist.ToRecord
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.RadialChange
import Canon.Lemmas.Manifold.DiscPush
import Canon.Lemmas.FurtherNotions.Models.Twist.ForwardRule

/-!
# Diagrams in axial position

An isotopy of the ball that is fixed near the sphere carries the first two balls of a lasagna
diagram, with collars, to round balls about two points of an axis; round each of them the surface
is a cone over a link of the hemisphere that faces away from the other.  The remaining balls go
near the sphere, and the values of the diagram do not change.

## Main results

* `Lasagna.exists_supportedFamily_discs`: disjoint discs are carried to disjoint discs.
* `Lasagna.exists_disc`: a ball with a collar as part of a disc.
* `Lasagna.SphereLink.exists_inSplitHemisphere`: a link moves into a hemisphere.
* `Lasagna.Diagram.exists_axial_position`: the position of a diagram.
-/

open scoped Manifold ContDiff Topology DirectSum
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- A map with positive Jacobian determinant preserves the orientation. -/
private theorem preservesAt_of_det_pos {f : E4 → E4} {x : E4} (h : 0 < (fderiv ℝ f x).det) :
    (Manifold.Orientation.euclidean 4).PreservesAt (Manifold.Orientation.euclidean 4) f x := by
  let A : E4 ≃L[ℝ] E4 := (fderiv ℝ f x).toContinuousLinearEquivOfDetNeZero h.ne'
  obtain ⟨B, hB, hBo⟩ := Manifold.Orientation.euclidean_preserves_of_det_pos A h x
  refine ⟨B, fun v => (hB v).trans ?_, hBo⟩
  rw [mfderiv_eq_fderiv, mfderiv_eq_fderiv, A.fderiv]
  rfl

/-- The family of a push of space. -/
private theorem exists_supportedFamily_of_isPush {U : Set E4} {Φ : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4}
    (h : Manifold.IsPush (Manifold.Orientation.euclidean 4) U Φ) :
    ∃ ψ : ℝ → E4 → E4, Manifold.IsSupportedFamily U ψ ∧ ∀ x, ψ 1 x = Φ x := by
  obtain ⟨ψ, h1, h2, -, h4, h5, C, hC, hCU, hid⟩ := h
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h1 h2
  exact ⟨fun t => ψ t, ⟨contMDiff_iff_contDiff.1 h1, h4, ⟨fun t => (ψ t).symm,
    contMDiff_iff_contDiff.1 h2, fun t x => ⟨(ψ t).symm_apply_apply x, (ψ t).apply_symm_apply x⟩⟩,
    C, hC, hCU, hid⟩, h5⟩

/-- **Disjoint discs of a connected open set** correspond, up to any radius below one, to as many
others under a family supported in that set. -/
theorem exists_supportedFamily_discs {ι : Type} [Finite ι] {W : Set E4} (hWo : IsOpen W)
    (hW : IsPreconnected W) {I J : ι → E4 → E4}
    (hI : ∀ i, ContDiff ℝ ∞ (I i)) (hJ : ∀ i, ContDiff ℝ ∞ (J i))
    (hIi : ∀ i, Injective (I i)) (hJi : ∀ i, Injective (J i))
    (hId : ∀ i x, 0 < (fderiv ℝ (I i) x).det) (hJd : ∀ i x, 0 < (fderiv ℝ (J i) x).det)
    (hIb : ∀ i, I i '' ball 0 1 ⊆ W) (hJb : ∀ i, J i '' ball 0 1 ⊆ W)
    (hIp : Pairwise fun i j => Disjoint (I i '' ball 0 1) (I j '' ball 0 1))
    (hJp : Pairwise fun i j => Disjoint (J i '' ball 0 1) (J j '' ball 0 1))
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1) :
    ∃ F : ℝ → E4 → E4, Manifold.IsSupportedFamily W F ∧
      ∀ i, ∀ v ∈ closedBall (0 : E4) a, F 1 (I i v) = J i v := by
  have h0 : (0 : E4) ∈ ball (0 : E4) 1 := mem_ball_self one_pos
  have hinj : ∀ {K : ι → E4 → E4},
      (Pairwise fun i j => Disjoint (K i '' ball 0 1) (K j '' ball 0 1)) →
      Injective fun i => K i 0 := fun {K} hK i j h => by
    by_contra hne
    exact disjoint_left.1 (hK hne) (mem_image_of_mem _ h0) (by
      rw [show K i 0 = K j 0 from h]
      exact mem_image_of_mem _ h0)
  obtain ⟨Φ, hΦ, hΦe⟩ := Manifold.exists_isPush_forall_comp_eventuallyEq
    (o := Manifold.Orientation.euclidean 4) (by rw [finrank_euclideanSpace_fin]; norm_num)
    hWo hW (P := ∅) finite_empty
    (f := I) (g := J) (fun i => (hI i).contMDiff) (fun i => (hJ i).contMDiff)
    (fun i => preservesAt_of_det_pos (hId i 0)) (fun i => preservesAt_of_det_pos (hJd i 0))
    (hinj hIp) (hinj hJp) (fun i => ⟨hIb i (mem_image_of_mem _ h0), notMem_empty _⟩)
    (fun i => ⟨hJb i (mem_image_of_mem _ h0), notMem_empty _⟩)
  rw [sdiff_empty] at hΦ
  obtain ⟨ψ, hψ, hψ1⟩ := exists_supportedFamily_of_isPush hΦ
  -- one small scale for all the germs
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (eventually_all.2 hΦe : ∀ᶠ v in 𝓝 (0 : E4), ∀ i, Φ (I i v) = J i v)
  set ε : ℝ := min δ (1 / 2)
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min hδ (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨Θ, -, κ, -, hΘ, -⟩ := exists_isRadialChange ⟨ha, ha1⟩ hε
  have hconj : ∀ {K : ι → E4 → E4}, (∀ i, ContDiff ℝ ∞ (K i)) → (∀ i, Injective (K i)) →
      (∀ i x, 0 < (fderiv ℝ (K i) x).det) → (∀ i, K i '' ball 0 1 ⊆ W) →
      (Pairwise fun i j => Disjoint (K i '' ball 0 1) (K j '' ball 0 1)) →
      ∃ A : ℝ → E4 → E4, Manifold.IsSupportedFamily W A ∧
        ∀ i, ∀ v ∈ closedBall (0 : E4) a, A 1 (K i v) = K i ((ε / a) • v) := by
    intro K h1 h2 h3 h4 h5
    choose R hR hRK using fun i => hΘ.supported.exists_conj isOpen_ball (h1 i).contDiffOn
      (h2 i).injOn fun x _ =>
        ((fderiv ℝ (K i) x).toContinuousLinearEquivOfDetNeZero (h3 i x).ne').bijective
    obtain ⟨A, hA, hAR⟩ := Manifold.exists_supportedFamily_iUnion h5 hR
    refine ⟨A, hA.mono (iUnion_subset h4), fun i v hv => ?_⟩
    have hv1 : v ∈ ball (0 : E4) 1 := closedBall_subset_ball ha1 hv
    rw [hAR i 1 _ (mem_image_of_mem _ hv1), hRK i 1 v hv1,
      hΘ.apply_of_le v (mem_closedBall_zero_iff.1 hv)]
  obtain ⟨A, hA, hAI⟩ := hconj hI hIi hId hIb hIp
  obtain ⟨B, hB, hBJ⟩ := hconj hJ hJi hJd hJb hJp
  obtain ⟨B', hB', hinv⟩ := hB.exists_inverse
  refine ⟨_, hB'.comp (hψ.comp hA), fun i v hv => ?_⟩
  have hv' : (ε / a) • v ∈ closedBall (0 : E4) δ := by
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg (div_pos hε.1 ha).le, div_mul_eq_mul_div, div_le_iff₀ ha]
    exact mul_le_mul (min_le_left _ _) hv (norm_nonneg _) hδ.le
  show B' 1 (ψ 1 (A 1 (I i v))) = J i v
  rw [hAI i v hv, hψ1, hball hv' i, ← hBJ i v hv, (hinv 1 _).1]

/-- **Links move into a hemisphere.** -/
theorem SphereLink.exists_inSplitHemisphere (K : SphereLink) (b : Bool) :
    ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ p ∈ K.carrier, InSplitHemisphere b (g p) := by
  -- the far pole
  have hn : ‖splitCentre b‖ = 1 / 2 := norm_splitCentre b
  let m : S3 := ⟨(-2 : ℝ) • splitCentre b, by
    rw [mem_sphere_zero_iff_norm, norm_smul, hn]; norm_num⟩
  have hpole : -(Pole.pole : E4) ∈ sphere (0 : E4) 1 := by simp
  have hm : (m : E4) ≠ -(Pole.pole : E4) := fun h => by
    have := congrArg (· 3) h
    simp [m, splitCentre, Pole.pole] at this
  obtain ⟨q, hq, hqS⟩ := GlTwo.exists_notMem_carrier_of_finite K
    (finite_singleton (⟨_, hpole⟩ : S3))
  let g₁ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 := (Pole.sphereTurn q).trans (Pole.sphereTurn m).symm
  have hg₁ : Manifold.IsSmoothlyIsotopicRefl g₁ :=
    (isSmoothlyIsotopicRefl_sphereTurn fun e => hqS (Subtype.ext e)).trans
      (isSmoothlyIsotopicRefl_sphereTurn hm).symm
  have hg₁q : ∀ p ∈ K.carrier, g₁ p ≠ m := fun p hp h => by
    have h1 : Pole.sphereTurn q p = Pole.sphereTurn m m :=
      ((Pole.sphereTurn m).apply_symm_apply _).symm.trans (congrArg (Pole.sphereTurn m) h)
    rw [(Pole.sphereTurn_eq_pole_iff m m).2 rfl] at h1
    exact hq ((Pole.sphereTurn_eq_pole_iff q p).1 h1 ▸ hp)
  -- a level below the pole
  have hK : IsCompact K.carrier := by
    obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
    exact isCompact_iff_compactSpace.2 e.compactSpace
  have hcont : Continuous fun p : S3 => 1 - inner ℝ (m : E4) (g₁ p : E4) :=
    continuous_const.sub (continuous_const.inner
      (continuous_subtype_val.comp g₁.continuous))
  obtain ⟨δ, hδ, hle⟩ := hK.exists_forall_le' (a := (0 : ℝ)) hcont.continuousOn fun p hp =>
    sub_pos.2 (inner_lt_one_iff_real_of_norm_eq_one (norm_eq_of_mem_sphere m)
      (norm_eq_of_mem_sphere (g₁ p)) |>.2 fun e => hg₁q p hp (Subtype.ext e).symm)
  set s : ℝ := 1 - min δ 1 / 2
  have hs0 : 0 ≤ s := by have := min_le_right δ 1; simp only [s]; linarith
  have hs1 : s < 1 := by have := lt_min hδ one_pos; simp only [s]; linarith
  obtain ⟨g₂, hg₂, hg₂e⟩ := exists_centreShift (c := s • (m : E4)) (by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hs0]
    exact hs1)
  refine ⟨g₁.trans g₂, hg₁.trans hg₂, fun p hp => ?_⟩
  show 0 < inner ℝ (splitCentre b) (g₂ (g₁ p) : E4)
  have hlt : inner ℝ (m : E4) (g₁ p : E4) < s := by
    have h1 := hle p hp
    have h2 := min_le_left δ 1
    have h3 := lt_min hδ one_pos
    simp only [s]
    linarith
  have hmm : inner ℝ (m : E4) (m : E4) = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have hc : splitCentre b = -(1 / 2 : ℝ) • (m : E4) := by
    simp [m, smul_smul]
  have hne : (g₁ p : E4) - s • (m : E4) ≠ 0 := fun h => by
    have h1 := congrArg (inner ℝ (m : E4)) h
    rw [inner_sub_right, real_inner_smul_right, hmm, mul_one, inner_zero_right] at h1
    linarith
  rw [hg₂e, real_inner_smul_right, hc, real_inner_smul_left, inner_sub_right,
    real_inner_smul_right, hmm]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) (by linarith)

/-- A straight diagram is straight at every larger radius. -/
theorem Diagram.IsStraight.enlarge {ι : Type} [Finite ι] {L : ι → SphereLink}
    {T : SphereLink} {D : Diagram L T} {a b : ℝ} (h : D.IsStraight a) (hab : a ≤ b) (hb : b < 1) :
    D.IsStraight b := by
  have hn : ∀ (p : S3) {t : ℝ}, a ≤ t → ‖t • (p : E4)‖ = t := fun p t ht => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (h.pos.le.trans ht)]
  refine ⟨h.pos.trans_le hab, hb, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_,
    fun i => (h.image_subset i).trans (closedBall_subset_closedBall hab)⟩
  · rintro x ⟨hx, hxb⟩
    obtain ⟨p, hp, t, ht, rfl⟩ := h.carrier_inter.subset ⟨hx, hab.trans hxb⟩
    exact ⟨p, hp, t, ⟨(hn p ht.1) ▸ hxb, ht.2⟩, rfl⟩
  · rintro _ ⟨p, hp, t, ht, rfl⟩
    exact ⟨(h.carrier_inter.symm.subset ⟨p, hp, t, ⟨hab.trans ht.1, ht.2⟩, rfl⟩).1,
      ht.1.trans_eq (hn p (hab.trans ht.1)).symm⟩
  · rintro x ⟨hx, hxb⟩
    obtain ⟨v, hv, t, ht, rfl⟩ := h.normal_inter.subset ⟨hx, hab.trans hxb⟩
    exact ⟨v, hv, t, ⟨(hn v.proj ht.1) ▸ hxb, ht.2⟩, rfl⟩
  · rintro _ ⟨v, hv, t, ht, rfl⟩
    exact ⟨(h.normal_inter.symm.subset ⟨v, hv, t, ⟨hab.trans ht.1, ht.2⟩, rfl⟩).1,
      ht.1.trans_eq (hn v.proj (hab.trans ht.1)).symm⟩

/-- Small balls near the unit sphere. -/
private theorem exists_outer_balls (κ : Type) [Finite κ] :
    ∃ (u : κ → E4) (r : ℝ), 0 < r ∧ (∀ i, ∀ x ∈ ball (u i) r, 1 / 2 < ‖x‖ ∧ ‖x‖ < 1) ∧
      Pairwise fun i j => Disjoint (ball (u i) r) (ball (u j) r) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  set d : ℝ := n + 1
  have hd : 0 < d := by positivity
  let s : κ → ℝ := fun i => 1 / 2 + ((e i : ℕ) + 1) / (2 * d)
  have hs0 : ∀ i, 0 ≤ s i := fun i => by positivity
  have h1 : ‖(EuclideanSpace.single 0 1 : E4)‖ = 1 := by simp
  have hlt : ∀ i, ((e i : ℕ) : ℝ) + 1 ≤ n := fun i => by exact_mod_cast (e i).2
  refine ⟨fun i => s i • EuclideanSpace.single 0 1, 1 / (4 * d), by positivity, fun i x hx => ?_,
    fun i j hij => ball_disjoint_ball ?_⟩
  · have hx' : |‖x‖ - s i| < 1 / (4 * d) := by
      have h2 := abs_norm_sub_norm_le x (s i • (EuclideanSpace.single 0 1 : E4))
      rw [norm_smul, h1, mul_one, Real.norm_of_nonneg (hs0 i)] at h2
      exact h2.trans_lt (mem_ball_iff_norm.1 hx)
    obtain ⟨h3, h4⟩ := abs_lt.1 hx'
    have h5 : 1 / (4 * d) ≤ ((e i : ℕ) + 1) / (2 * d) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (e i : ℕ)) hd.le]
    have h6 : ((e i : ℕ) + 1) / (2 * d) + 1 / (4 * d) ≤ 1 / 2 := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) two_pos]
      have := hlt i
      simp only [d]
      nlinarith
    constructor
    · simp only [s] at h3; linarith
    · simp only [s] at h4; linarith
  · rw [dist_eq_norm, ← sub_smul, norm_smul, h1, mul_one, Real.norm_eq_abs]
    have hne : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h =>
      hij (e.injective (Fin.ext (by omega)))
    have h2 : (1 : ℝ) ≤ |((e i : ℕ) : ℝ) - (e j : ℕ)| := by
      exact_mod_cast Int.one_le_abs hne
    have h3 : s i - s j = (((e i : ℕ) : ℝ) - (e j : ℕ)) / (2 * d) := by simp only [s]; ring
    rw [h3, abs_div, abs_of_pos (show 0 < 2 * d by positivity), ← two_mul, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-- **Discs from collars.**  The parametrisation of a ball whose part of radius `ρ` lies in an open
set extends to one of a disc in that set in which this part has a given radius `σ`. -/
theorem exists_disc (B : Ball (Manifold.Orientation.euclidean 4)) {ρ σ : ℝ}
    (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioo (0 : ℝ) 1) {O : Set E4} (hO : IsOpen O)
    (hBO : ∀ p ∈ closedBall (0 : E4) 1, B.toFun (ρ • p) ∈ O) :
    ∃ (I : E4 → E4) (κ : ℝ → ℝ), ContDiff ℝ ∞ I ∧ Injective I ∧ (∀ x, 0 < (fderiv ℝ I x).det) ∧
      I '' ball 0 1 ⊆ B.image ∩ O ∧ (∀ p ∈ closedBall (0 : E4) 1, I (σ • p) = B.toFun (ρ • p)) ∧
      ∀ p : S3, ∀ t ∈ Icc σ 1, κ t ∈ Icc ρ 1 ∧ I (t • (p : E4)) = B.toFun (κ t • (p : E4)) := by
  obtain ⟨U, hU, hUc, hb, hinj, hdet⟩ := GlTwo.det_fderiv_ball_pos B
  obtain ⟨Θ₀, hΘ₀, hev⟩ := Manifold.exists_supportedFamily_eqOn_ball hU hUc hb hinj
    (fun x hx => ((fderiv ℝ B.toFun x).toContinuousLinearEquivOfDetNeZero
      (hdet x hx).ne').bijective)
    (hdet 0 (hUc (mem_closedBall_self zero_le_one)))
  have hB : ∀ p ∈ closedBall (0 : E4) 1, Θ₀ 1 p = B.toFun p := hev.self_of_nhdsSet
  -- a slightly larger part in the open set
  have hsub : closedBall (0 : E4) ρ ⊆ Θ₀ 1 ⁻¹' O := fun x hx => by
    have h1 : ρ⁻¹ • x ∈ closedBall (0 : E4) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.1.le]
      exact (inv_mul_le_one₀ hρ.1).2 (mem_closedBall_zero_iff.1 hx)
    have h2 := hBO _ h1
    rw [smul_inv_smul₀ hρ.1.ne'] at h2
    rwa [mem_preimage, hB x (closedBall_subset_closedBall hρ.2.le hx)]
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_closedBall (0 : E4) ρ).exists_cthickening_subset_open
    (hO.preimage (hΘ₀.contDiff 1).continuous) hsub
  rw [cthickening_closedBall hδ.le hρ.1.le] at hδO
  obtain ⟨c, hc, hc1⟩ := exists_between (lt_min (lt_add_of_pos_left ρ hδ) hρ.2)
  have hc0 : 0 < c := hρ.1.trans hc
  have hcO : closedBall (0 : E4) c ⊆ Θ₀ 1 ⁻¹' O :=
    (closedBall_subset_closedBall (hc1.le.trans (min_le_left _ _))).trans hδO
  have hc1 : c < 1 := hc1.trans_le (min_le_right _ _)
  obtain ⟨Θ, -, κ, -, hΘ, -⟩ :=
    exists_isRadialChange hσ (b := ρ / c) ⟨div_pos hρ.1 hc0, (div_lt_one hc0).2 hc⟩
  have hd₀ := (hΘ₀.contDiff 1).differentiable (by simp)
  have hs : ContDiff ℝ ∞ fun x => c • Θ 1 x := (hΘ.supported.contDiff 1).const_smul c
  have hle : ∀ x : E4, ‖x‖ ≤ 1 → c • x ∈ closedBall (0 : E4) c := fun x hx => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hc0.le]
    exact mul_le_of_le_one_right hc0.le hx
  have hBc : ∀ x : E4, ‖x‖ ≤ 1 → Θ₀ 1 (c • x) = B.toFun (c • x) := fun x hx =>
    hB _ (closedBall_subset_closedBall hc1.le (hle x hx))
  refine ⟨fun x => Θ₀ 1 (c • Θ 1 x), fun t => c * κ t, (hΘ₀.contDiff 1).comp hs,
    (hΘ₀.bijective 1).1.comp
      ((smul_right_injective _ hc0.ne').comp (hΘ.supported.bijective 1).1), fun x => ?_, ?_,
    fun p hp => ?_, fun p t ht => ⟨?_, ?_⟩⟩
  · have h1 : fderiv ℝ (fun x => c • Θ 1 x) x = c • fderiv ℝ (Θ 1) x :=
      fderiv_const_smul ((hΘ.supported.contDiff 1).differentiable (by simp) x) c
    rw [show (fun x => Θ₀ 1 (c • Θ 1 x)) = Θ₀ 1 ∘ fun x => c • Θ 1 x from rfl,
      fderiv_comp x (hd₀ _) (hs.differentiable (by simp) x), h1, ContinuousLinearMap.det,
      ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp,
      ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
    exact mul_pos (hΘ₀.det_fderiv_pos 1 _)
      (mul_pos (pow_pos hc0 _) (hΘ.supported.det_fderiv_pos 1 x))
  · rintro _ ⟨x, hx, rfl⟩
    have hx' := (mem_ball_zero_iff.1 (hΘ.supported.mapsTo 1 hx)).le
    exact ⟨⟨_, closedBall_subset_closedBall hc1.le (hle _ hx'), (hBc _ hx').symm⟩, hcO (hle _ hx')⟩
  · rw [mem_closedBall_zero_iff] at hp
    have h1 : ‖σ • p‖ ≤ σ := by
      rw [norm_smul, Real.norm_of_nonneg hσ.1.le]
      exact mul_le_of_le_one_right hσ.1.le hp
    have h2 : Θ 1 (σ • p) = (ρ / c) • p := by
      rw [hΘ.apply_of_le _ h1, smul_smul, div_mul_cancel₀ _ hσ.1.ne']
    have h3 : ‖(ρ / c) • p‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_pos hρ.1 hc0).le]
      exact mul_le_one₀ ((div_lt_one hc0).2 hc).le (norm_nonneg _) hp
    show Θ₀ 1 (c • Θ 1 (σ • p)) = _
    rw [h2, hBc _ h3, smul_smul, mul_div_cancel₀ _ hc0.ne']
  · have := hΘ.mapsTo ht
    exact ⟨(div_le_iff₀' hc0).1 this.1, mul_le_one₀ hc1.le (this.1.trans' (div_pos hρ.1 hc0).le)
      this.2⟩
  · have := hΘ.mapsTo ht
    show Θ₀ 1 (c • Θ 1 (t • (p : E4))) = _
    rw [hΘ.apply_smul t (hσ.1.le.trans ht.1) _ (norm_eq_of_mem_sphere p), hBc, smul_smul]
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg ((div_pos hρ.1 hc0).le.trans this.1)]
    exact this.2

/-- In a collar the surface is the product of the link with an interval. -/
theorem Diagram.IsCollar.mem_iff {ι : Type} [Finite ι] {L : ι → SphereLink} {T : SphereLink}
    {E : Diagram L T} {i : ι} {B : Ball (Manifold.Orientation.euclidean 4)} {ρ : ℝ}
    (h : E.IsCollar i B ρ) (q : S3) {t : ℝ} (ht : t ∈ Icc ρ 1) :
    B.toFun (t • (q : E4)) ∈ E.surface.carrier ↔ q ∈ (L i).carrier := by
  have hn : ∀ (y : S3) {z : ℝ}, 0 < z → ‖z • (y : E4)‖ = z := fun y z hz => by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hz.le]
  have ht0 : 0 < t := h.pos.trans_le ht.1
  have hmem : ∀ (y : S3) {z : ℝ}, z ∈ Icc ρ 1 → z • (y : E4) ∈ closedBall (0 : E4) 1 :=
    fun y z hz => mem_closedBall_zero_iff.2 ((hn y (h.pos.trans_le hz.1)).trans_le hz.2)
  constructor
  · intro hx
    obtain ⟨_, ⟨q', hq', t', ht', rfl⟩, hy⟩ :=
      h.carrier_inter.subset ⟨hx, mem_image_of_mem _ (hmem q ht)⟩
    have e := GlTwo.eq_of_ball_eq B (hmem q' ht') (hmem q ht) hy
    have e1 : t' = t := by rw [← hn q' (h.pos.trans_le ht'.1), e, hn q ht0]
    rw [e1] at e
    exact Subtype.ext (smul_right_injective _ ht0.ne' e) ▸ hq'
  · exact fun hq => (h.carrier_inter.symm.subset ⟨_, ⟨q, hq, _, ht, rfl⟩, rfl⟩).1

variable {k : Type} [CommRing k] {N : ℕ}

/-- **Axial position.**  A diagram has the values of one whose first two balls are small balls
about the points `(±1/4, 0, 0, 0)`, round which the surface is a cone over a link of the far
hemisphere, and whose other balls are outside the radius `1/2`. -/
theorem Diagram.exists_axial_position (P : Theory.{0} k N) {κ : Type} [Fintype κ]
    [LinearOrder (Bool ⊕ κ)] {L : Bool ⊕ κ → SphereLink} {T : SphereLink} (D : Diagram L T) :
    ∃ (D' : Diagram L T) (M : Bool → Set S3),
      (∀ d v, DirectSum.of (fun p => P.space T p) (D'.surface.degree N d) (P.evaluate D' d v) =
        DirectSum.of (fun p => P.space T p) (D.surface.degree N d) (P.evaluate D d v)) ∧
      (∀ b, ∀ p ∈ M b, InSplitHemisphere b p) ∧
      (∀ i, Disjoint (D'.ball (.inr i)).image (closedBall 0 (1 / 2))) ∧
      (∀ b, (D'.ball (.inl b)).image ⊆ Metric.ball ((1 / 2 : ℝ) • splitCentre b) (1 / 96)) ∧
      ∀ b (p : S3), ∀ t ∈ Icc (1 / 96 : ℝ) (1 / 8),
        (1 / 2 : ℝ) • splitCentre b + t • (p : E4) ∈ D'.surface.carrier ↔ p ∈ M b := by
  obtain ⟨f, E₁, a, hf, hE₁, him₁⟩ := D.exists_isStraight_image
  obtain ⟨-, -, -, hv₁⟩ := P.exists_homeomorph_of_isImageUnder hf him₁
  have ha : a < (a + 1) / 2 := by linarith [hE₁.lt_one]
  obtain ⟨E, B, ρ, -, -, -, hcol, hdisj, -, -, hv₂⟩ :=
    (hE₁.enlarge ha.le (by linarith [hE₁.lt_one])).exists_collars
      (fun i => (hE₁.image_subset i).trans (closedBall_subset_ball ha)) P
  -- the collars, and the links moved into their hemispheres
  have hσ : (1 / 17 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  choose I τ hI hIi hId hIb hIσ hIτ using fun i =>
    exists_disc (B i) ⟨(hcol i).pos, (hcol i).lt_one⟩ hσ isOpen_univ fun _ _ => mem_univ _
  have hg : ∀ i, ∃ g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3, Manifold.IsSmoothlyIsotopicRefl g ∧
      ∀ b, i = .inl b → ∀ p ∈ (L i).carrier, InSplitHemisphere b (g p) := by
    rintro (b | i)
    · obtain ⟨g, h1, h2⟩ := (L (.inl b)).exists_inSplitHemisphere b
      exact ⟨g, h1, fun b' e => Sum.inl_injective e ▸ h2⟩
    · exact ⟨_, .refl, fun b e => (Sum.inr_ne_inl e).elim⟩
  choose g hgi hgL using hg
  choose Ψ hΨo hΨn hΨ using fun i => exists_shellExtension_of_pos (hgi i) hσ.1
  -- the balls in the target
  obtain ⟨u, r, hr, hur, hud⟩ := exists_outer_balls κ
  let c : Bool ⊕ κ → E4 := Sum.elim (fun b => (1 / 2 : ℝ) • splitCentre b) u
  let s : Bool ⊕ κ → ℝ := Sum.elim (fun _ => 1 / 6) fun _ => r
  have hs : ∀ i, 0 < s i := by
    rintro (b | i)
    exacts [show (0 : ℝ) < 1 / 6 by norm_num, hr]
  have hc : ∀ b, ∀ x ∈ Metric.ball (c (.inl b)) (s (.inl b)), ‖x‖ < 1 / 2 := fun b x hx => by
    have h1 : ‖x - (1 / 2 : ℝ) • splitCentre b‖ < 1 / 6 := mem_ball_iff_norm.1 hx
    have h2 : ‖(1 / 2 : ℝ) • splitCentre b‖ = 1 / 4 := by
      rw [norm_smul, norm_splitCentre]
      norm_num
    linarith [norm_sub_norm_le x ((1 / 2 : ℝ) • splitCentre b)]
  have hcd : Pairwise fun i j => Disjoint (Metric.ball (c i) (s i)) (Metric.ball (c j) (s j)) := by
    rintro (b | i) (b' | j) hij
    · refine ball_disjoint_ball ?_
      have h1 : ‖(1 / 2 : ℝ) • splitCentre b - (1 / 2 : ℝ) • splitCentre b'‖ = 1 / 2 := by
        have h2 : splitCentre b' = -splitCentre b := by
          cases b <;> cases b' <;> first | exact absurd rfl hij | skip
          all_goals
            ext j
            fin_cases j <;> simp [splitCentre]
        rw [h2, smul_neg, sub_neg_eq_add, ← add_smul, norm_smul, norm_splitCentre]
        norm_num
      show (1 / 6 : ℝ) + 1 / 6 ≤ dist ((1 / 2 : ℝ) • splitCentre b) ((1 / 2 : ℝ) • splitCentre b')
      rw [dist_eq_norm, h1]
      norm_num
    · exact disjoint_left.2 fun x hx hx' => ((hur j x hx').1.trans (hc b x hx)).false
    · exact disjoint_left.2 fun x hx hx' => ((hur i x hx).1.trans (hc b' x hx')).false
    · exact hud fun e => hij (congrArg _ e)
  have hc1 : ∀ i, Metric.ball (c i) (s i) ⊆ Metric.ball 0 1 := by
    rintro (b | i) x hx
    · exact mem_ball_zero_iff.2 ((hc b x hx).trans (by norm_num))
    · exact mem_ball_zero_iff.2 (hur i x hx).2
  let J : Bool ⊕ κ → E4 → E4 := fun i x => c i + s i • Ψ i x
  have hJn : ∀ i x, ‖J i x - c i‖ = s i * ‖x‖ := fun i x => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hs i).le, hΨn]
  have hJb : ∀ i, J i '' Metric.ball 0 1 ⊆ Metric.ball (c i) (s i) := by
    rintro i _ ⟨x, hx, rfl⟩
    rw [mem_ball_iff_norm, hJn]
    exact mul_lt_of_lt_one_right (hs i) (mem_ball_zero_iff.1 hx)
  have hJ : ∀ i, ContDiff ℝ ∞ (J i) := fun i =>
    contDiff_const.add ((Ψ i).contMDiff.contDiff.const_smul (s i))
  obtain ⟨F, hF, hFJ⟩ := exists_supportedFamily_discs (W := Metric.ball (0 : E4) 1) isOpen_ball
    (convex_ball _ _).isPreconnected (I := I) (J := J) hI hJ hIi
    (fun i x y h => (Ψ i).injective (smul_right_injective _ (hs i).ne' (add_left_cancel h))) hId
    (fun i x => by
      have h1 : fderiv ℝ (J i) x = s i • fderiv ℝ (Ψ i) x := by
        rw [fderiv_const_add]
        exact fderiv_const_smul ((Ψ i).contMDiff.contDiff.differentiable (by simp) x) (s i)
      rw [h1, ContinuousLinearMap.det, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul]
      exact mul_pos (pow_pos (hs i) _)
        (GlTwo.det_fderiv_pos_of_euclidean_preservesAt
          (Manifold.Orientation.preserves_iff_forall_preservesAt.1 (hΨo i) x)))
    (fun i => (hIb i).trans (inter_subset_left.trans (hcol i).image_subset))
    (fun i => (hJb i).trans (hc1 i)) (fun i j hij =>
      (hdisj hij).mono ((hIb i).trans inter_subset_left) ((hIb j).trans inter_subset_left))
    (fun i j hij => (hcd hij).mono (hJb i) (hJb j)) (a := 3 / 4) (by norm_num) (by norm_num)
  -- the diagram
  have hiso := isBallIsotopy_of_supportedFamily hF
  obtain ⟨D', him, -⟩ := hiso.exists_image_diagram 1 E
  obtain ⟨-, -, -, hv₃⟩ := P.exists_homeomorph_of_isImageUnder hiso him
  have hdist : ∀ i, ∀ x ∈ (D'.ball i).image, ‖x - c i‖ ≤ s i / 17 := by
    rintro i _ ⟨p, hp, rfl⟩
    have hp1 := mem_closedBall_zero_iff.1 hp
    have hn : ‖(1 / 17 : ℝ) • p‖ = ‖p‖ / 17 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      ring
    rw [him.1 i p hp, (hcol i).ball_eq p hp, ← hIσ i p hp,
      hFJ i _ (mem_closedBall_zero_iff.2 (by rw [hn]; linarith)), hJn, hn, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (hs i).le hp1) (by norm_num)
  refine ⟨D', fun b => g (.inl b) '' (L (.inl b)).carrier,
    fun d v => (hv₃ d v).trans ((hv₂ d v).trans (hv₁ d v)), ?_, fun i => ?_, fun b x hx => ?_,
    fun b p t ht => ?_⟩
  · rintro b _ ⟨q, hq, rfl⟩
    exact hgL _ b rfl q hq
  · refine disjoint_left.2 fun x hx hx' => ?_
    have h1 : x ∈ Metric.ball (u i) r :=
      mem_ball_iff_norm.2 ((hdist _ x hx).trans_lt (div_lt_self hr (by norm_num)))
    exact ((hur i x h1).1.trans_le (mem_closedBall_zero_iff.1 hx')).false
  · exact mem_ball_iff_norm.2 ((hdist _ x hx).trans_lt
      (show (1 / 6 : ℝ) / 17 < 1 / 96 by norm_num))
  · set i : Bool ⊕ κ := .inl b
    set q : S3 := (g i).symm p
    have hq : g i q = p := (g i).apply_symm_apply p
    have ht6 : 6 * t ∈ Icc (1 / 17 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    obtain ⟨hτ, hτB⟩ := hIτ i q _ ht6
    have hn : ∀ (y : S3) {z : ℝ}, 0 < z → ‖z • (y : E4)‖ = z := fun y z hz => by
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hz.le]
    have hx : F 1 (I i ((6 * t) • (q : E4))) = (1 / 2 : ℝ) • splitCentre b + t • (p : E4) := by
      rw [hFJ i _ (mem_closedBall_zero_iff.2 (by
        rw [hn q (by linarith [ht.1])]
        linarith [ht.2]))]
      show c i + s i • Ψ i ((6 * t) • (q : E4)) = _
      rw [hΨ i q _ ht6.1, hq, smul_smul]
      show (1 / 2 : ℝ) • splitCentre b + ((1 / 6 : ℝ) * (6 * t)) • (p : E4) = _
      rw [← mul_assoc, one_div_mul_cancel (by norm_num), one_mul]
    rw [← hx, ← him.2.1, (hF.bijective 1).1.mem_set_image, hτB, (hcol i).mem_iff q hτ]
    exact ⟨fun h => ⟨q, h, hq⟩, fun ⟨q', hq', e⟩ => (g i).injective (e.trans hq.symm) ▸ hq'⟩

end Lasagna

end
