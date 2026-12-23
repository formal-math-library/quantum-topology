/-
A tubed disc in the 4-ball forces the zero framing on the boundary knot.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Knot.ConcordanceComplement.Framing
import Canon.Lemmas.Knot.SphereFramingLinking
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.SingularHomology.TubeCoreComplement

/-!
# The framing of a disc in the 4-ball

Let `D` embed a thickened disc in the 4-ball and restrict on the boundary to the twist by `n` of
a tube of the knot.  Continued radially, it embeds the product of two planes in `ℝ⁴`; without the
centre this is a tube of a closed punctured plane in `ℝ⁴ \ {pt}`, around which the meridian of
the knot has infinite order, while the twisted parallel bounds a pushed copy of the disc.  So if
the parallel of the tube does not link the knot, then `n = 0`.

## Main results

* `Knot.Tube.eq_zero_of_twisted_discTube`: the twist vanishes.
-/

open Set Metric Filter Function Topology AlgebraicTopology FundamentalGroup
open scoped Manifold unitInterval

noncomputable section

namespace Knot

namespace DiscTube

/-- The plane squeezed into a small disc. -/
def squeeze (ε : ℝ) (w : ℂ) : ℂ := (ε / (1 + ‖w‖)) • w

/-- The squeezing is continuous. -/
theorem continuous_squeeze (ε : ℝ) : Continuous (squeeze ε) :=
  (continuous_const.div (continuous_const.add continuous_norm) fun w =>
    (add_pos_of_pos_of_nonneg one_pos (norm_nonneg w)).ne').smul continuous_id

/-- The squeezed plane lies in the disc. -/
theorem norm_squeeze_le {ε : ℝ} (hε : 0 ≤ ε) (w : ℂ) : ‖squeeze ε w‖ ≤ ε := by
  rw [squeeze, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

/-- The squeezing is injective. -/
theorem injective_squeeze {ε : ℝ} (hε : 0 < ε) : Injective (squeeze ε) := by
  intro a b h
  have hn : ‖squeeze ε a‖ = ‖squeeze ε b‖ := congrArg norm h
  simp only [squeeze, norm_smul, Real.norm_of_nonneg
    (div_nonneg hε.le (add_nonneg zero_le_one (norm_nonneg _)))] at hn
  have hab : ‖a‖ = ‖b‖ := by
    field_simp at hn
    linarith
  rw [squeeze, squeeze, hab] at h
  exact smul_right_injective ℂ (show ε / (1 + ‖b‖) ≠ 0 by positivity) h

/-- The radial continuation of a thickened disc. -/
def extension (D : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) (ε : ℝ) (p : ℂ × ℂ) :
    EuclideanSpace ℝ (Fin 4) :=
  if ‖p.1‖ ≤ 1 then D (p.1, squeeze ε p.2) else ‖p.1‖ • D (‖p.1‖⁻¹ • p.1, squeeze ε p.2)

variable {D : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)} {ε : ℝ}

/-- Over the unit disc the continuation is the disc itself. -/
theorem extension_of_le {p : ℂ × ℂ} (h : ‖p.1‖ ≤ 1) :
    extension D ε p = D (p.1, squeeze ε p.2) := if_pos h

/-- A squeezed point over the disc lies in the thickened disc. -/
theorem mem_closedBall_prod (hε : 0 ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ 1) (w : ℂ) :
    (z, squeeze ε w) ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε :=
  ⟨mem_closedBall_zero_iff.2 hz, mem_closedBall_zero_iff.2 (norm_squeeze_le hε w)⟩

/-- The radial projection has norm one. -/
theorem norm_inv_norm_smul {z : ℂ} (hz : 1 ≤ ‖z‖) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith)]

/-- The continuation is continuous. -/
theorem continuous_extension (hε : 0 ≤ ε)
    (hc : ContinuousOn D (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε)) :
    Continuous (extension D ε) := by
  refine continuous_if_le (continuous_fst.norm) continuous_const ?_ ?_ ?_
  · exact hc.comp (continuous_fst.prodMk ((continuous_squeeze ε).comp continuous_snd)).continuousOn
      fun p hp => mem_closedBall_prod hε hp _
  · refine (continuous_fst.norm.continuousOn).smul (hc.comp ?_ fun p (hp : 1 ≤ ‖p.1‖) =>
      mem_closedBall_prod hε (norm_inv_norm_smul hp).le _)
    exact ((continuous_fst.norm.continuousOn.inv₀ fun p (hp : 1 ≤ ‖p.1‖) => by positivity).smul
      continuous_fst.continuousOn).prodMk ((continuous_squeeze ε).comp continuous_snd).continuousOn
  · intro p hp
    simp [hp]

variable (hε : 0 < ε) (hinj : InjOn D (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε))
  (hin : ∀ z w, ‖z‖ < 1 → ‖w‖ ≤ ε → ‖D (z, w)‖ < 1)
  (hbd : ∀ z w, ‖z‖ = 1 → ‖w‖ ≤ ε → ‖D (z, w)‖ = 1)

include hε hbd in
/-- Outside the open disc the continuation keeps the norm. -/
theorem norm_extension_of_one_le {p : ℂ × ℂ} (h : 1 ≤ ‖p.1‖) :
    ‖extension D ε p‖ = ‖p.1‖ := by
  rcases h.lt_or_eq with h | h
  · rw [extension, if_neg h.not_ge, norm_smul, norm_norm,
      hbd _ _ (norm_inv_norm_smul h.le) (norm_squeeze_le hε.le _), mul_one]
  · rw [extension_of_le h.ge, hbd _ _ h.symm (norm_squeeze_le hε.le _), h]

include hε hin in
/-- Over the open disc the continuation lies in the open ball. -/
theorem norm_extension_lt_one {p : ℂ × ℂ} (h : ‖p.1‖ < 1) : ‖extension D ε p‖ < 1 := by
  rw [extension_of_le h.le]
  exact hin _ _ h (norm_squeeze_le hε.le _)

include hε hinj hin hbd in
/-- The continuation is injective. -/
theorem injective_extension : Injective (extension D ε) := by
  intro p q hpq
  have key : ∀ {p : ℂ × ℂ}, ‖extension D ε p‖ < 1 → ‖p.1‖ < 1 := fun {p} h => by
    by_contra h'
    rw [norm_extension_of_one_le hε hbd (not_lt.1 h')] at h
    exact h' h
  by_cases hp : ‖p.1‖ ≤ 1
  · have hq : ‖q.1‖ ≤ 1 := by
      by_contra hq
      have h2 : ‖extension D ε p‖ ≤ 1 := by
        rcases hp.lt_or_eq with h | h
        · exact (norm_extension_lt_one hε hin h).le
        · rw [norm_extension_of_one_le hε hbd h.ge, h]
      rw [hpq, norm_extension_of_one_le hε hbd (not_le.1 hq).le] at h2
      exact hq h2
    rw [extension_of_le hp, extension_of_le hq] at hpq
    have h := hinj (mem_closedBall_prod hε.le hp _) (mem_closedBall_prod hε.le hq _) hpq
    exact Prod.ext (Prod.ext_iff.1 h).1 (injective_squeeze hε (Prod.ext_iff.1 h).2)
  · have hq : ¬‖q.1‖ ≤ 1 := fun hq => by
      have h1 := congrArg norm hpq
      rw [norm_extension_of_one_le hε hbd (not_le.1 hp).le] at h1
      rcases hq.lt_or_eq with h | h
      · exact hp (h1 ▸ (norm_extension_lt_one hε hin h).le)
      · rw [norm_extension_of_one_le hε hbd h.ge, h] at h1
        exact hp h1.le
    have hn := congrArg norm hpq
    rw [norm_extension_of_one_le hε hbd (not_le.1 hp).le,
      norm_extension_of_one_le hε hbd (not_le.1 hq).le] at hn
    rw [extension, if_neg hp, extension, if_neg hq, ← hn] at hpq
    have hne : ‖p.1‖ ≠ 0 := by linarith [not_le.1 hp]
    have h := hinj (mem_closedBall_prod hε.le (norm_inv_norm_smul (not_le.1 hp).le).le _)
      (mem_closedBall_prod hε.le (hn ▸ (norm_inv_norm_smul (not_le.1 hq).le).le) _)
      (smul_right_injective _ hne hpq)
    exact Prod.ext (smul_right_injective ℂ (inv_ne_zero hne) (Prod.ext_iff.1 h).1)
      (injective_squeeze hε (Prod.ext_iff.1 h).2)

include hε hinj hin hbd in
/-- The continuation is an open embedding. -/
theorem isOpenEmbedding_extension
    (hc : ContinuousOn D (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε)) :
    IsOpenEmbedding (extension D ε) := by
  refine .of_continuous_injective_isOpenMap (continuous_extension hε.le hc)
    (injective_extension hε hinj hin hbd) fun U hU => ?_
  exact Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp [Complex.finrank_real_complex]) hU
    (continuous_extension hε.le hc).continuousOn
    (injective_extension hε hinj hin hbd).injOn

/-- The polar coordinates of the punctured plane. -/
def polarMap (p : Circle × ℝ × ℂ) : ℂ × ℂ := (Real.exp p.2.1 • (p.1 : ℂ), p.2.2)

/-- The norm of a point in polar coordinates. -/
theorem norm_exp_smul (s : ℝ) (x : Circle) : ‖Real.exp s • (x : ℂ)‖ = Real.exp s := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (Real.exp_pos s).le]

/-- Polar coordinates are an open embedding. -/
theorem isOpenEmbedding_polarMap : IsOpenEmbedding polarMap := by
  have hne : ∀ p : ({q : ℂ × ℂ | q.1 ≠ 0} : Set (ℂ × ℂ)), ‖(p : ℂ × ℂ).1‖ ≠ 0 :=
    fun p => norm_ne_zero_iff.2 p.2
  let h : Circle × ℝ × ℂ ≃ₜ ({q : ℂ × ℂ | q.1 ≠ 0} : Set (ℂ × ℂ)) :=
    { toFun := fun p => ⟨polarMap p, smul_ne_zero (Real.exp_pos _).ne' (Circle.coe_ne_zero _)⟩
      invFun := fun q => (⟨‖(q : ℂ × ℂ).1‖⁻¹ • (q : ℂ × ℂ).1, mem_sphere_zero_iff_norm.2 (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne q)])⟩,
        Real.log ‖(q : ℂ × ℂ).1‖, (q : ℂ × ℂ).2)
      left_inv := fun p => by
        refine Prod.ext (Subtype.ext ?_) (Prod.ext ?_ rfl)
        · change ‖Real.exp p.2.1 • (p.1 : ℂ)‖⁻¹ • (Real.exp p.2.1 • (p.1 : ℂ)) = (p.1 : ℂ)
          rw [norm_exp_smul, smul_smul, inv_mul_cancel₀ (Real.exp_pos _).ne', one_smul]
        · change Real.log ‖Real.exp p.2.1 • (p.1 : ℂ)‖ = p.2.1
          rw [norm_exp_smul, Real.log_exp]
      right_inv := fun q => Subtype.ext (Prod.ext (by
        change Real.exp (Real.log ‖(q : ℂ × ℂ).1‖) •
          (‖(q : ℂ × ℂ).1‖⁻¹ • (q : ℂ × ℂ).1) = (q : ℂ × ℂ).1
        rw [Real.exp_log (by have := hne q; positivity), smul_smul, mul_inv_cancel₀ (hne q),
          one_smul]) rfl)
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        unfold polarMap
        fun_prop
      continuous_invFun := by
        have hz : Continuous fun q : ({q : ℂ × ℂ | q.1 ≠ 0} : Set (ℂ × ℂ)) => (q : ℂ × ℂ).1 :=
          continuous_fst.comp continuous_subtype_val
        exact ((hz.norm.inv₀ hne).smul hz).subtype_mk _ |>.prodMk
          ((hz.norm.log hne).prodMk (continuous_snd.comp continuous_subtype_val)) }
  exact ((isOpen_ne.preimage continuous_fst).isOpenEmbedding_subtypeVal).comp h.isOpenEmbedding

include hε hbd in
/-- The continued disc is closed. -/
theorem isClosed_range_extension_plane (hcG : Continuous (extension D ε)) :
    IsClosed (range fun z => extension D ε (z, 0)) := by
  have hc' : Continuous fun z => extension D ε (z, 0) := by fun_prop
  refine IsClosedMap.isClosed_range (IsProperMap.isClosedMap ?_)
  refine isProperMap_iff_tendsto_cocompact.2 ⟨hc', tendsto_cocompact_cocompact_of_norm fun r => ?_⟩
  refine ⟨max r 1, fun z hz => ?_⟩
  rw [norm_extension_of_one_le hε hbd (p := (z, 0)) (le_of_max_le_right hz.le)]
  exact (le_max_left r 1).trans_lt hz

end DiscTube

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- If the parallel of a tube does not link the knot, then in the homology of the knot
complement the parallel of the twist by `n` is `n` times the meridian. -/
theorem Tube.loopClass_parallel_twist_eq (T : Tube K)
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0) (n : ℤ)
    (τ : C(Circle × Circle, ↥(range (K 0))ᶜ))
    (hτ : ∀ p, (τ p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.twist (fun _ => n) 0 (Complex.arg (p.1 : ℂ), (p.2 : ℂ))) :
    SingularHomology.integralH1.map τ
      (Hurewicz.loopClass (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv
        ((1, 1) : Circle × Circle)
        (Additive.ofMul ((torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1) *
          (torusEquiv 1 1).symm (1, Multiplicative.ofAdd (-n))))) = 0 := by
  have hb : ((τ (1, 1) : ↥(range (K 0))ᶜ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, 1) := by
    rw [hτ, Circle.coe_one, Complex.arg_one, Tube.twist_apply_zero]
  set l := T.framingLoop 0 hb 1 0
  set l' := (torusParallelLoop (1, 1)).map τ.continuous
  set μ := (torusMeridianLoop (1, 1)).map τ.continuous
  have hl : ∀ s : I, (l s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (2 * Real.pi * s, 1) := fun s => by
    rw [Tube.framingLoop_apply]
    simp
  have hμ : ∀ s : I, (μ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T 0 (0, Complex.exp (2 * Real.pi * s * Complex.I)) := fun s => by
    show (τ (1, 1 * Circle.exp (2 * Real.pi * s))).1 = _
    rw [hτ, Circle.coe_one, Complex.arg_one, Tube.twist_apply_zero, one_mul, Circle.coe_exp]
    push_cast
    rfl
  have hl' : ∀ s : I, (l' s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      T.twist (fun _ => n) 0 (2 * Real.pi * s, 1) := fun s => by
    show (τ (1 * Circle.exp (2 * Real.pi * s), 1)).1 = _
    rw [hτ, one_mul, Circle.coe_one, Tube.apply_arg_exp]
  have h := T.abelianization_parallel_twist (fun _ => n) 0 l μ l' hl hμ hl'
  rw [(T.abelianization_parallel_eq_one_iff 0 l hl).2 hlk, one_mul] at h
  rw [TubeCores.map_loopClass]
  refine loopClass_eq_zero_of_abelianization ?_
  have hM : (torusEquiv 1 1).symm (1, Multiplicative.ofAdd (-n)) =
      (torusEquiv 1 1).symm (1, Multiplicative.ofAdd 1) ^ (-n) := by
    rw [← map_zpow]
    refine congrArg _ (Prod.ext ?_ ?_) <;> simp [← ofAdd_zsmul]
  rw [hM, torusEquiv_symm_eq_loops.1, torusEquiv_symm_eq_loops.2, map_mul, map_zpow, map_mul,
    map_zpow]
  change Abelianization.of (fromPath (Path.Homotopic.Quotient.mk l')) *
    Abelianization.of (fromPath (Path.Homotopic.Quotient.mk μ)) ^ (-n) = 1
  rw [h, zpow_neg, mul_inv_cancel]

/-- **A thickened disc in the 4-ball carries the zero framing.** -/
theorem Tube.eq_zero_of_twisted_discTube (T : Tube K)
    (hlk : (T.corePair 0).sphereLinkingNumber 0 1 = 0) (n : ℤ)
    (D : ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) {ε : ℝ} (hε : 0 < ε)
    (hc : ContinuousOn D (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε))
    (hinj : InjOn D (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) ε))
    (hin : ∀ z w, ‖z‖ < 1 → ‖w‖ ≤ ε → ‖D (z, w)‖ < 1)
    (hT : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ε → D ((Circle.exp t : ℂ), w) =
      (T 0 (t, (Circle.exp (n * t) : ℂ) * w) : EuclideanSpace ℝ (Fin 4))) : n = 0 := by
  have hT' : ∀ (x : Circle) (w : ℂ), ‖w‖ ≤ ε → D ((x : ℂ), w) =
      (T.twist (fun _ => n) 0 (Complex.arg (x : ℂ), w) : EuclideanSpace ℝ (Fin 4)) := by
    intro x w hw
    have h := hT (Complex.arg (x : ℂ)) w hw
    rw [Circle.exp_arg] at h
    rw [h, Tube.twist_apply, Circle.coe_exp]
    push_cast
    rfl
  have hbd : ∀ z w, ‖z‖ = 1 → ‖w‖ ≤ ε → ‖D (z, w)‖ = 1 := fun z w hz hw => by
    rw [show D (z, w) = _ from hT' ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ w hw]
    exact norm_eq_of_mem_sphere _
  set G := DiscTube.extension D ε with hG
  have hGo : IsOpenEmbedding G := DiscTube.isOpenEmbedding_extension hε hinj hin hbd hc
  have hGc : ∀ (x : Circle) (w : ℂ), G ((x : ℂ), w) =
      (T.twist (fun _ => n) 0 (Complex.arg (x : ℂ), DiscTube.squeeze ε w) :
        EuclideanSpace ℝ (Fin 4)) := fun x w => by
    rw [hG, DiscTube.extension_of_le (p := ((x : ℂ), w)) (Circle.norm_coe x).le]
    exact hT' x _ (DiscTube.norm_squeeze_le hε.le w)
  set p₀ := G (0, 0)
  set e : Fin 1 → Circle × ℝ × ℂ → ↥({p₀}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) := fun _ p =>
    ⟨G (DiscTube.polarMap p), fun h => smul_ne_zero (Real.exp_pos p.2.1).ne'
      (Circle.coe_ne_zero p.1) (Prod.ext_iff.1 (hGo.injective h)).1⟩
  have he : ∀ i, IsOpenEmbedding (e i) := fun _ =>
    IsOpenEmbedding.of_comp _ (isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
      (hGo.comp DiscTube.isOpenEmbedding_polarMap)
  have hd : Pairwise (Function.onFun Disjoint fun i => range (e i)) := fun i j hij =>
    absurd (Subsingleton.elim i j) hij
  have hcore : ∀ i, e i '' {p | p.2.2 = 0} =
      Subtype.val ⁻¹' range fun z => G (z, 0) := fun i => by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, congrArg G (Prod.ext rfl (Eq.symm hp))⟩
    · rintro ⟨z, hz⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact y.2 hz.symm
      obtain ⟨p, hp⟩ : (z, (0 : ℂ)) ∈ range DiscTube.polarMap :=
        ⟨(⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz0)])⟩,
          Real.log ‖z‖, 0), Prod.ext (by
            show Real.exp (Real.log ‖z‖) • (‖z‖⁻¹ • z) = z
            rw [Real.exp_log (norm_pos_iff.2 hz0), smul_smul,
              mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_smul]) rfl⟩
      refine ⟨p, (Prod.ext_iff.1 hp).2, Subtype.ext ?_⟩
      show G (DiscTube.polarMap p) = y.1
      rw [hp]
      exact hz
  have hK : ∀ i, IsClosed (e i '' {p | p.2.2 = 0}) := fun i => by
    rw [hcore i]
    exact (DiscTube.isClosed_range_extension_plane hε hbd hGo.continuous).preimage
      continuous_subtype_val
  let S := (e 0 '' {p | p.2.2 = 0})ᶜ
  let j : C(↥(TubeCores.compl e), ↥S) :=
    ⟨fun y => ⟨y.1, fun hy => y.2 (mem_iUnion.2 ⟨0, hy⟩)⟩, continuous_subtype_val.subtype_mk _⟩
  -- the knot complement in the complement of the plane
  have hF : ∀ y : ↥(range (K 0))ᶜ, ∀ z : ℂ,
      G (z, 0) ≠ ((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)) := by
    intro y z hz
    have h1 : ‖G (z, 0)‖ = 1 := by rw [hz]; exact norm_eq_of_mem_sphere _
    rcases lt_trichotomy ‖z‖ 1 with h | h | h
    · exact absurd h1 (DiscTube.norm_extension_lt_one hε hin (p := (z, 0)) h).ne
    · obtain ⟨x, rfl⟩ : ∃ x : Circle, (x : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩
      refine y.2 ⟨Complex.arg (x : ℂ), Subtype.ext (Eq.trans ?_ hz)⟩
      rw [hGc, DiscTube.squeeze, smul_zero, Tube.core]
    · rw [DiscTube.norm_extension_of_one_le hε hbd (p := (z, 0)) h.le] at h1
      exact h.ne' h1
  let F : C(↥(range (K 0))ᶜ, ↥S) :=
    ⟨fun y => ⟨⟨((y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)),
        fun h => hF y 0 h.symm⟩, fun hy => by
        obtain ⟨z, hz⟩ := (hcore 0).subset hy
        exact hF y z hz⟩,
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  -- the tori of the twisted tube
  have hTc : Continuous fun p : Circle × ℂ =>
      T.twist (fun _ => n) 0 (Complex.arg (p.1 : ℂ), p.2) := by
    simpa using (T.twist fun _ => n).continuous_apply_int_mul_arg 0 1
  let torusOfRadius : ∀ r : ℝ, 0 < r → C(Circle × Circle, ↥(range (K 0))ᶜ) := fun r hr =>
    ⟨fun p => ⟨T.twist (fun _ => n) 0 (Complex.arg (p.1 : ℂ), r • (p.2 : ℂ)),
        Tube.apply_notMem_range _ _ _ (smul_ne_zero hr.ne' (Circle.coe_ne_zero _))⟩,
      (hTc.comp (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).const_smul
        r))).subtype_mk _⟩
  have hhom : (torusOfRadius 1 one_pos).Homotopic (torusOfRadius (ε / 2) (half_pos hε)) := by
    have hr : ∀ s : I, 0 < (1 - (s : ℝ)) + (s : ℝ) * (ε / 2) := fun s => by
      rcases s.2.2.lt_or_eq with h | h
      · nlinarith [s.2.1]
      · rw [h]; linarith
    refine ⟨⟨⟨fun q => ⟨T.twist (fun _ => n) 0 (Complex.arg (q.2.1 : ℂ),
        ((1 - (q.1 : ℝ)) + (q.1 : ℝ) * (ε / 2)) • (q.2.2 : ℂ)),
        Tube.apply_notMem_range _ _ _ (smul_ne_zero (hr q.1).ne' (Circle.coe_ne_zero _))⟩,
      (hTc.comp (continuous_snd.fst.prodMk ?_)).subtype_mk _⟩, fun p => ?_, fun p => ?_⟩⟩
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul
        (continuous_subtype_val.comp continuous_snd.snd)
    · simp [torusOfRadius]
    · simp [torusOfRadius]
  have hjt : F.comp (torusOfRadius (ε / 2) (half_pos hε)) = j.comp (TubeCores.torus he hd 0) := by
    refine ContinuousMap.ext fun p => Subtype.ext (Subtype.ext ?_)
    show (T.twist (fun _ => n) 0 (Complex.arg (p.1 : ℂ), (ε / 2) • (p.2 : ℂ)) :
      EuclideanSpace ℝ (Fin 4)) = G (Real.exp 0 • (p.1 : ℂ), (p.2 : ℂ))
    rw [Real.exp_zero, one_smul, hGc, DiscTube.squeeze, Circle.norm_coe, one_add_one_eq_two]
  -- the pushed disc
  let disc : C(closedBall (0 : ℂ) 1, ↥S) :=
    ⟨fun z => ⟨⟨G ((z : ℂ), 1), fun h => one_ne_zero (Prod.ext_iff.1 (hGo.injective h)).2⟩,
        fun hz => by
          obtain ⟨z', hz'⟩ := (hcore 0).subset hz
          exact zero_ne_one (Prod.ext_iff.1 (hGo.injective hz')).2⟩,
      ((hGo.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk
        _).subtype_mk _⟩
  have hP : FundamentalGroup.map (j.comp (TubeCores.torus he hd 0)) (1, 1)
      ((torusEquiv 1 1).symm (Multiplicative.ofAdd 1, 1)) = 1 := by
    rw [torusEquiv_symm_eq_loops.1]
    let one' : closedBall (0 : ℂ) 1 := ⟨1, by simp⟩
    let q : Path one' one' :=
      { toFun := fun s => ⟨(Circle.exp (2 * Real.pi * s) : ℂ),
          mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := Subtype.ext (by simp [one'])
        target' := Subtype.ext (by simp [one']) }
    have hcv : ContractibleSpace (closedBall (0 : ℂ) 1) :=
      (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
    have hv : j.comp (TubeCores.torus he hd 0) (1, 1) = disc one' := by
      refine Subtype.ext (Subtype.ext ?_)
      show G (Real.exp 0 • ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = G (1, 1)
      simp
    have hpath : (torusParallelLoop (1, 1)).map (j.comp (TubeCores.torus he hd 0)).continuous =
        (q.map disc.continuous).cast hv hv := by
      refine Path.ext (funext fun s => Subtype.ext (Subtype.ext ?_))
      show G (Real.exp 0 • ((1 * Circle.exp (2 * Real.pi * s) : Circle) : ℂ), ((1 : Circle) : ℂ)) =
        G ((Circle.exp (2 * Real.pi * s) : ℂ), 1)
      simp
    show fromPath (Path.Homotopic.Quotient.mk ((torusParallelLoop (1, 1)).map
      (j.comp (TubeCores.torus he hd 0)).continuous)) = 1
    rw [hpath]
    refine (congrArg fromPath (Quotient.sound (((SimplyConnectedSpace.paths_homotopic q
      (Path.refl one')).map disc).pathCast hv hv))).trans ?_
    exact congrArg fromPath (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun _ =>
      hv.symm)))
  -- the meridian has infinite order
  have : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of ↥({p₀}ᶜ : Set (EuclideanSpace ℝ (Fin 4))))) :=
    subsingleton_singularHomology_compl_singleton (d := 3) two_ne_zero (by norm_num) p₀
  have h := congrArg (SingularHomology.integralH1.map F)
    (T.loopClass_parallel_twist_eq hlk n (torusOfRadius 1 one_pos) fun p => by
      simp [torusOfRadius])
  rw [map_zero, ← SingularHomology.integralH1.map_comp_apply,
    SingularHomology.integralH1.map_eq_of_homotopic ((ContinuousMap.Homotopic.refl F).comp hhom),
    hjt, ofMul_mul, map_add, map_add, TubeCores.map_loopClass, hP, ofMul_one, map_zero, zero_add,
    TubeCores.map_loopClass] at h
  exact neg_eq_zero.1
    (TubeCores.eq_zero_of_loopClass_meridian he hd hK 0 (-n) j (fun _ => rfl) h)

end Knot

end
