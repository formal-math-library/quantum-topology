/-
The surface cut along the circle of a crossing map and capped.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.BandPoint
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CrossingBand
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Degree
import Canon.Lemmas.Surface.SmallTypesNull

/-!
# The capped surface of a crossing map

The circle on which a crossing map of a surface is `-1` does not separate the surface.  The surface
cut along this circle and capped by two discs has positive genus.

## Main results

* `FurtherProofs.PropertyP.IsCrossing.exists_capped`: the capped surface.
-/

open Set Function Filter Topology Complex
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- An annulus is a band. -/
private theorem isAnnularBand_comp_bandPoint {c : ℂ → S}
    (hi : InjOn c {u | |Real.log ‖u‖| < Real.pi ∧ u ≠ 0})
    (hc : ∀ u, |Real.log ‖u‖| < Real.pi → u ≠ 0 → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c u) :
    Canon.IsAnnularBand (𝓡 2) (c ∘ bandPoint) where
  contMDiff q := (hc _ (bandPoint_mem q).1 (bandPoint_mem q).2).contMDiffAt.comp q
    contDiff_bandPoint.contMDiff.contMDiffAt
  periodic x s := congrArg c (bandPoint_eq_iff.2 ⟨rfl, 1, by simp⟩)
  injective_mod p q h :=
    (bandPoint_eq_iff.1 (hi (bandPoint_mem p) (bandPoint_mem q) h)).imp_right fun ⟨m, hm⟩ =>
      ⟨-m, by simp [hm]⟩
  bijective_mfderiv q := by
    have h1 := hc _ (bandPoint_mem q).1 (bandPoint_mem q).2
    rw [mfderiv_comp q (h1.contMDiffAt.mdifferentiableAt (by simp))
      (contDiff_bandPoint.contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
    exact (h1.mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      (bijective_fderiv_bandPoint q)

/-- The middle of a band is a simple closed curve. -/
private def middleCurve {e : ℝ × ℝ → S} (he : Canon.IsAnnularBand (𝓡 2) e) :
    Canon.SimpleClosedCurve (𝓡 2) S where
  toFun := fun x => e (x, 0)
  contMDiff_toFun := he.contMDiff.comp (contMDiff_id.prodMk_space contMDiff_const)
  periodic := fun x => he.periodic x 0
  injective_mod := fun _ _ h => (he.injective_mod _ _ h).2
  immersion := fun x h => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => (x, (0 : ℝ))) x
        ((ContinuousLinearMap.id ℝ ℝ).prod 0) :=
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const 0 x)).hasMFDerivAt
    have h2 := ((he.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp x h1).mfderiv
    have h3 := (he.bijective_mfderiv (x, 0)).injective.eq_iff.1
      ((DFunLike.congr_fun h2 1).symm.trans (h.trans (map_zero _).symm))
    exact one_ne_zero (congrArg Prod.fst h3)

private theorem arg_exp_two_arctan (s : ℝ) :
    arg (exp ((2 * Real.arctan s : ℝ) * I)) = 2 * Real.arctan s := by
  rw [arg_exp_mul_I, toIocMod_eq_self]
  constructor <;> linarith [Real.neg_pi_div_two_lt_arctan s, Real.arctan_lt_pi_div_two s]

private theorem neg_exp_two_arctan_eq_iff (s : ℝ) :
    -exp ((2 * Real.arctan s : ℝ) * I) = -1 ↔ s = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  have h1 := arg_exp_two_arctan s
  rw [neg_inj.1 h, arg_one] at h1
  exact Real.arctan_eq_zero_iff.1 (by linarith)

/-- The circle of a crossing map does not separate the surface. -/
private theorem isConnected_ne_neg_one [CompactSpace S] {g b : S → ℂ} (hg : IsCrossing g b)
    {e : ℝ × ℝ → S} (he : Continuous e)
    (hge : ∀ q, g (e q) = -exp ((2 * Real.arctan q.2 : ℝ) * I)) (hran : {s | g s ≠ 1} ⊆ range e) :
    IsConnected {s | g s ≠ -1} := by
  have key : ∀ (l : Filter ℝ) [l.NeBot] {U : Set ℝ}, IsPreconnected U → U ∈ l →
      Tendsto (fun s => g (e (0, s))) l (𝓝 1) →
        IsPreconnected ({s | g s = 1} ∪ e '' (univ ×ˢ U)) := fun l _ U hU hl h => by
    have h1 : (1 : ℂ) ∈ closure (g '' (e '' (univ ×ˢ U))) := mem_closure_of_tendsto h
      (mem_of_superset hl fun s hs => ⟨_, ⟨(0, s), ⟨mem_univ _, hs⟩, rfl⟩, rfl⟩)
    obtain ⟨x, hx, hgx⟩ := hg.contMDiff.continuous.isClosedMap.closure_image_subset _ h1
    have h2 := hg.isConnected.isPreconnected.union x hgx (mem_insert x _)
      (((isPreconnected_univ.prod hU).image e he.continuousOn).subset_closure (subset_insert x _)
        (insert_subset hx subset_closure))
    rwa [union_insert, insert_eq_of_mem (mem_union_left _ (show x ∈ {s | g s = 1} from hgx))] at h2
  have hlim : ∀ {l : Filter ℝ} {a : ℝ}, Tendsto Real.arctan l (𝓝 a) →
      -exp ((2 * a : ℝ) * I) = 1 → Tendsto (fun s => g (e (0, s))) l (𝓝 1) := fun h ha => by
    rw [← ha]
    simp only [hge]
    have h1 : Continuous fun a : ℝ => -exp ((2 * a : ℝ) * I) := by fun_prop
    exact (h1.tendsto _).comp h
  have h1 := key atTop isPreconnected_Ioi (Ioi_mem_atTop (0 : ℝ))
    (hlim (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds) (by
      rw [mul_div_cancel₀ _ two_ne_zero, exp_pi_mul_I, neg_neg]))
  have h2 := key atBot isPreconnected_Iio (Iio_mem_atBot (0 : ℝ))
    (hlim (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds) (by
      rw [mul_neg, mul_div_cancel₀ _ two_ne_zero, ofReal_neg, neg_mul, exp_neg, exp_pi_mul_I]
      norm_num))
  obtain ⟨x, hx⟩ := hg.isConnected.nonempty
  refine ⟨⟨x, by rw [mem_ofPred_eq, show g x = 1 from hx]; norm_num⟩, ?_⟩
  convert! h1.union x (Or.inl hx) (Or.inl hx) h2
  ext s
  constructor
  · intro (hs : g s ≠ -1)
    by_cases h1 : g s = 1
    · exact Or.inl (Or.inl h1)
    obtain ⟨q, rfl⟩ := hran h1
    rw [hge, ne_eq, neg_exp_two_arctan_eq_iff] at hs
    rcases lt_or_gt_of_ne hs with h | h
    · exact Or.inr (Or.inr ⟨q, ⟨mem_univ _, h⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨q, ⟨mem_univ _, h⟩, rfl⟩)
  · have h3 : ∀ q : ℝ × ℝ, q.2 ≠ 0 → g (e q) ≠ -1 := fun q hq => by
      rwa [hge, ne_eq, neg_exp_two_arctan_eq_iff]
    have h4 : g s = 1 → g s ≠ -1 := fun h => by rw [h]; norm_num
    rintro ((h | ⟨q, hq, rfl⟩) | (h | ⟨q, hq, rfl⟩))
    exacts [h4 h, h3 q hq.2.ne', h4 h, h3 q hq.2.ne]

/-- **The capped surface of a crossing map** `g`.  The surface `X` with the centres of the discs `d`
removed is the surface with the circle `{g = -1}` removed. -/
theorem IsCrossing.exists_capped [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡 2) S) {g b : S → ℂ} (hg : IsCrossing g b) (hb : Continuous b)
    (hb1 : ∀ s, ‖b s‖ = 1) :
    ∃ (X : BordismB.ClosedOrientedManifold 2) (k : ℕ) (d : Bool → ℂ → X.carrier)
      (φ : X.carrier → S), Surface.IsOfType X.carrier (k + 1) 0 0 ∧
      (∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (d i) ∧ Injective (d i)) ∧
      Disjoint (range (d false)) (range (d true)) ∧
      InjOn φ {x | ∀ i, x ≠ d i 0} ∧
      (∀ x, (∀ i, x ≠ d i 0) → IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ φ x ∧ g (φ x) ≠ -1 ∧
        (g (φ x) = 1 ∨ ∃ i w, d i w = x)) ∧
      (∀ w ≠ 0, g (φ (d false w)) = -exp ((2 * Real.arctan ‖w‖ : ℝ) * I) ∧
        g (φ (d true w)) = -exp (-(2 * Real.arctan ‖w‖ : ℝ) * I)) ∧
      IsSquareTimes {0}ᶜ (fun w => w) fun w => b (φ (d false w)) := by
  obtain ⟨c, r, hcs, hci, hc, hr, himg⟩ := hg.exists_annulus hb hb1
  have he := isAnnularBand_comp_bandPoint hci fun u h h0 => (hc u h h0).1
  have hge : ∀ q, g (c (bandPoint q)) = -exp ((2 * Real.arctan q.2 : ℝ) * I) := fun q => by
    rw [(hc _ (bandPoint_mem q).1 (bandPoint_mem q).2).2.1, log_norm_bandPoint]
  have hran : range (c ∘ bandPoint) = {s | g s ≠ 1} := by
    rw [range_comp, ← himg, range_bandPoint]
  let M : Canon.ClosedOrientedManifold 2 := { carrier := S, orientation := o.toOther }
  let γ : Canon.SimpleClosedCurve (𝓡 2) M.carrier := middleCurve he
  have hγ : γ.rangeᶜ = {s | g s ≠ -1} := by
    ext s
    refine not_congr ⟨?_, fun h => ?_⟩
    · rintro ⟨t, rfl⟩
      exact (hge (t, 0)).trans ((neg_exp_two_arctan_eq_iff 0).2 rfl)
    · obtain ⟨q, rfl⟩ : s ∈ range (c ∘ bandPoint) := by
        rw [hran, mem_ofPred_eq, h]
        norm_num
      exact ⟨q.1, congrArg (c ∘ bandPoint)
        (Prod.ext rfl ((neg_exp_two_arctan_eq_iff _).1 ((hge q).symm.trans h)).symm)⟩
  obtain ⟨C, hC⟩ := γ.exists_cutAndCap_band (S := M) he fun t => rfl
  have : ConnectedSpace C.surface.carrier := C.connectedSpace_surface
    (hγ ▸ isConnected_ne_neg_one hg he.contMDiff.continuous hge hran.ge)
  obtain ⟨n, hn⟩ := exists_isOfType (.ofOther C.surface.orientation)
  -- the discs
  have hoff : ∀ q : ℝ × ℝ, q.2 ≠ 0 → c (bandPoint q) ∈ γ.rangeᶜ := fun q hq => by
    rw [hγ, mem_ofPred_eq, hge, ne_eq, neg_exp_two_arctan_eq_iff]
    exact hq
  have hpol : ∀ w : ℂ, Canon.turnPolar (w.arg / (2 * Real.pi), ‖w‖) =
      orthonormalBasisOneI.repr w := fun w => by
    rw [Canon.turnPolar, mul_div_cancel₀ _ Real.two_pi_pos.ne', norm_mul_exp_arg_mul_I]
  have hd₁ : ∀ w ≠ 0, C.invFun (C.disc₁ (orthonormalBasisOneI.repr w)) =
      c (bandPoint (w.arg / (2 * Real.pi), ‖w‖)) := fun w hw => by
    have h0 := norm_pos_iff.2 hw
    rw [← hpol, ← C.toFun_band_pos _ h0, hC]
    exact C.leftInvOn (hoff _ h0.ne')
  have hd₂ : ∀ w ≠ 0, C.invFun (C.disc₂ (orthonormalBasisOneI.repr w)) =
      c (bandPoint (w.arg / (2 * Real.pi), -‖w‖)) := fun w hw => by
    have h0 := neg_neg_of_pos (norm_pos_iff.2 hw)
    have h1 := C.toFun_band_neg (w.arg / (2 * Real.pi), -‖w‖) h0
    rw [neg_neg, hpol] at h1
    rw [← h1, hC]
    exact C.leftInvOn (hoff _ h0.ne)
  have hmem : ∀ x, x ∈ C.centres ↔ x = C.disc₁ 0 ∨ x = C.disc₂ 0 := fun x => Iff.rfl
  have hn0 : n ≠ 0 := by
    rintro rfl
    obtain ⟨w, κ, hw, hw1, hwg, hκ, hκw⟩ := hg.exists_handle
    have hκ' : ∀ t, κ t ∈ γ.rangeᶜ := fun t => by
      rw [hγ, mem_ofPred_eq, show g (κ t) = 1 from hκ.mem t]
      norm_num
    classical
    let W : C.surface.carrier → ℂ := fun x => if x ∈ C.centres then 1 else w (C.invFun x)
    have hWc : ∀ x q, C.invFun x = c (bandPoint q) → W x = 1 := fun x q hq => by
      by_cases hx : x ∈ C.centres
      · exact if_pos hx
      · refine (if_neg hx).trans (by_contra fun h => ?_)
        exact hran.subset ⟨q, hq.symm⟩ (hwg _ h)
    have hWd : ∀ v, W (C.disc₁ v) = 1 ∧ W (C.disc₂ v) = 1 := fun v => by
      by_cases hv : v = 0
      · exact ⟨if_pos (Or.inl (congrArg _ hv)), if_pos (Or.inr (congrArg _ hv))⟩
      · obtain ⟨v, rfl⟩ := orthonormalBasisOneI.repr.surjective v
        have hv : v ≠ 0 := fun h => hv (by rw [h, map_zero])
        exact ⟨hWc _ _ (hd₁ v hv), hWc _ _ (hd₂ v hv)⟩
    have hW : Continuous W := continuous_iff_continuousAt.2 fun x => by
      by_cases hx : x ∈ C.centres
      · refine continuousAt_const.congr (f := fun _ => (1 : ℂ)) ?_
        rcases hx with rfl | rfl
        · filter_upwards [C.isLocalDiffeomorph_disc₁.isOpen_range.mem_nhds (mem_range_self 0)]
          rintro _ ⟨v, rfl⟩
          exact (hWd v).1.symm
        · filter_upwards [C.isLocalDiffeomorph_disc₂.isOpen_range.mem_nhds (mem_range_self 0)]
          rintro _ ⟨v, rfl⟩
          exact (hWd v).2.symm
      · refine (hw.continuousAt.comp (C.contMDiffAt_invFun hx).continuousAt).congr ?_
        filter_upwards [C.isOpen_compl_centres.mem_nhds hx] with y hy
        exact (if_neg hy).symm
    have hW1 : ∀ x, ‖W x‖ = 1 := fun x => by
      simp only [W]
      split_ifs
      exacts [norm_one, hw1 _]
    obtain ⟨F, hF⟩ := hn.isNull_of_genus_zero
      ⟨fun x => ⟨W x, mem_sphere_zero_iff_norm.2 (hW1 x)⟩, hW.subtype_mk _⟩
    have h0 : HasDegree w κ 0 := by
      refine ⟨fun t => F (C.toFun (κ t)) / (2 * Real.pi), ?_, fun t => ?_, fun t => ?_⟩
      · exact (F.continuous.comp (C.contMDiffOn_toFun.continuousOn.comp_continuous hκ.continuous
          hκ')).div_const _
      · simp only [hκ.periodic t, Int.cast_zero, add_zero]
      · have h1 := congrArg Subtype.val (hF (C.toFun (κ t)))
        have h2 : W (C.toFun (κ t)) = w (κ t) :=
          (if_neg (C.mapsTo_toFun (hκ' t))).trans (congrArg w (C.leftInvOn (hκ' t)))
        rw [← h2, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_mul, mul_div_cancel₀ _ Real.two_pi_pos.ne']
        exact h1.trans (Circle.coe_exp _)
    exact one_ne_zero (hκw.unique h0)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  let d : Bool → ℂ → C.surface.carrier := fun i w =>
    (bif i then C.disc₂ else C.disc₁) (orthonormalBasisOneI.repr w)
  have hd : ∀ i, IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (d i) ∧ Injective (d i) := by
    have hL := (orthonormalBasisOneI.repr.toContinuousLinearEquiv.toDiffeomorph).isLocalDiffeomorph
    rintro (_ | _)
    · exact ⟨fun w => (hL w).comp (𝓡 2) C.surface.carrier (C.isLocalDiffeomorph_disc₁ _),
        C.injective_disc₁.comp orthonormalBasisOneI.repr.injective⟩
    · exact ⟨fun w => (hL w).comp (𝓡 2) C.surface.carrier (C.isLocalDiffeomorph_disc₂ _),
        C.injective_disc₂.comp orthonormalBasisOneI.repr.injective⟩
  have hcen : {x | ∀ i, x ≠ d i 0} = C.centresᶜ := by
    ext x
    simp [d, hmem]
  refine ⟨{ carrier := C.surface.carrier, orientation := .ofOther C.surface.orientation }, k, d,
    C.invFun, hn, hd, ?_, ?_, ?_, ?_, ?_⟩
  · exact C.disjoint_discs.mono (range_comp_subset_range _ _) (range_comp_subset_range _ _)
  · rw [hcen]
    exact C.rightInvOn.injOn
  · intro x hx
    replace hx : x ∈ C.centresᶜ := hcen ▸ hx
    refine ⟨⟨{
      toFun := C.invFun
      invFun := C.toFun
      source := C.centresᶜ
      target := γ.rangeᶜ
      map_source' := C.mapsTo_invFun
      map_target' := C.mapsTo_toFun
      left_inv' := C.rightInvOn
      right_inv' := C.leftInvOn
      open_source := C.isOpen_compl_centres
      open_target := γ.isCompact_range.isClosed.isOpen_compl
      contMDiffOn_toFun := C.contMDiffOn_invFun
      contMDiffOn_invFun := C.contMDiffOn_toFun }, hx, fun _ _ => rfl⟩, ?_, ?_⟩
    · exact hγ.subset (C.mapsTo_invFun hx)
    · refine or_iff_not_imp_left.2 fun h1 => ?_
      obtain ⟨q, hq⟩ := hran.superset h1
      have h2 : C.toFun (c (bandPoint q)) = x := (congrArg C.toFun hq).trans (C.rightInvOn hx)
      have h3 : q.2 ≠ 0 := fun h0 => hγ.subset (C.mapsTo_invFun hx)
        ((congrArg g hq).symm.trans ((hge q).trans ((neg_exp_two_arctan_eq_iff _).2 h0)))
      rcases lt_or_gt_of_ne h3 with h | h
      · refine ⟨true, orthonormalBasisOneI.repr.symm (Canon.turnPolar (q.1, -q.2)), ?_⟩
        refine (congrArg C.disc₂ (LinearIsometryEquiv.apply_symm_apply _ _)).trans ?_
        rw [← C.toFun_band_neg q h, hC]
        exact h2
      · refine ⟨false, orthonormalBasisOneI.repr.symm (Canon.turnPolar q), ?_⟩
        refine (congrArg C.disc₁ (LinearIsometryEquiv.apply_symm_apply _ _)).trans ?_
        rw [← C.toFun_band_pos q h, hC]
        exact h2
  · intro w hw
    refine ⟨(congrArg g (hd₁ w hw)).trans (hge _), (congrArg g (hd₂ w hw)).trans ((hge _).trans ?_)⟩
    simp [Real.arctan_neg]
  · let ρ : ℂ → ℝ := fun w => Real.exp (2 * Real.arctan ‖w‖) / ‖w‖
    have hρ : ∀ w ≠ 0, 0 < ρ w := fun w hw => div_pos (Real.exp_pos _) (norm_pos_iff.2 hw)
    have hb0 : ∀ s, b s ≠ 0 := fun s h => by
      have := hb1 s
      rw [h, norm_zero] at this
      exact zero_ne_one this
    have hpt : ∀ w ≠ 0, bandPoint (w.arg / (2 * Real.pi), ‖w‖) = ρ w * w := fun w hw => by
      have h1 : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
      have h2 : exp (w.arg * I) = w / ‖w‖ := by
        rw [eq_div_iff h1, mul_comm, norm_mul_exp_arg_mul_I]
      rw [bandPoint, mul_div_cancel₀ _ Real.two_pi_pos.ne', mk_eq_add_mul_I, exp_add, ← ofReal_exp,
        h2, ofReal_div, mul_div_assoc', div_mul_eq_mul_div]
    have hρc : ContinuousOn ρ {0}ᶜ := ContinuousOn.div (Real.continuous_exp.comp
      (continuous_const.mul (Real.continuous_arctan.comp continuous_norm))).continuousOn
        continuous_norm.continuousOn fun w hw => norm_ne_zero_iff.2 hw
    have hval : ∀ w ≠ 0, b (C.invFun (d false w)) = (r (ρ w * w) * √(ρ w)) ^ 2 * w := fun w hw => by
      have h1 := (hc _ (bandPoint_mem (w.arg / (2 * Real.pi), ‖w‖)).1 (bandPoint_mem _).2).2.2
      rw [← hd₁ w hw, hpt w hw] at h1
      refine h1.trans ?_
      rw [mul_pow, ← ofReal_pow, Real.sq_sqrt (hρ w hw).le]
      ring
    refine ⟨fun w => r (ρ w * w) * √(ρ w), ?_, fun w hw => ⟨fun h => ?_, hval w hw⟩⟩
    · refine (hr.comp ((continuous_ofReal.comp_continuousOn hρc).mul continuousOn_id) fun w hw =>
        ?_).mul (continuous_ofReal.comp_continuousOn hρc.sqrt)
      rw [← range_bandPoint]
      exact ⟨_, hpt w hw⟩
    · refine hb0 (C.invFun (d false w)) ?_
      rw [hval w hw, show r (ρ w * w) * √(ρ w) = 0 from h]
      simp

end FurtherProofs.PropertyP
