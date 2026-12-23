/-
The lifts of the spheres of chains to the covering of the exterior.
-/
import Canon.Lemmas.Knot.AlexanderOne.Chain.CoreLabel
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.CurveData
import Canon.Lemmas.FurtherProofs.UpsilonSplit.SliceDisc.Proofs.ExteriorLifts

/-!
# The lifts of the spheres of chains

A chain whose movies start at the curves of the compression data, with fields small signed
multiples of the normal, low heights up to time one half and tops above the pushed surface, meets
the trace exactly at its tops.  There it passes from the side `-e` to the side `+e` of the normal,
`e` the sign of the top, so minus the label of the level below is a potential of the core: with it
the core lifts to the covering of the exterior.

## Main results

* `Knot.AlexanderOne.CutData.OffsetData.exists_potential_chain`
-/

open Set Metric Filter Topology TopManifold Multiplicative Real
open scoped Manifold
open TopManifold.Compression (Coords)
open Knot.AlexanderOne.Rim (exterior)
open Knot.AlexanderOne.Chain (MovieChain branch_of_ge levelTime height height_of_le height_one)
open VanKampen (IsSideTransport collarSide collarSide_of_pos collarSide_of_nonpos)

noncomputable section

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

namespace FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData

open _root_.Knot _root_.Knot.AlexanderOne
open FurtherProofs.UpsilonSplit

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {D : CutData K}

/-- A point given by direction and distance is on the trace when the direction is in the surface
and the distance is not below the pushed surface. -/
theorem mem_surface_of_depthPoint_mem_surfaceTrace {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hR : 0 < R) (h : depthPoint (x, R) ∈ Subtype.val '' D.surfaceTrace) :
    x ∈ D.surface ∧ 1 - D.depth (stereoInv x) ≤ R := by
  obtain ⟨p, hp, he⟩ := h
  obtain ⟨-, hG, hn⟩ := (mem_pushTrace_iff D.isPushDepth).1 hp
  rw [he, depthPoint, pushDir_smul hR] at hG hn
  rw [norm_smul_sphere hR.le] at hn
  exact ⟨stereoInv_injective.mem_set_image.1 hG, hn⟩

namespace OffsetData

variable (C : D.OffsetData)

/-- The floor is below the pushed surface over every point. -/
theorem floor_le_one_sub_depth {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ D.surface) :
    C.floor ≤ 1 - D.depth (stereoInv x) := by
  have h := C.floor_le_norm (pushMap D.isPushDepth ⟨_, mem_image_of_mem stereoInv hx⟩)
    ⟨_, mem_image_of_mem stereoInv hx, rfl⟩
  rwa [pushMap, norm_smul_sphere
    (by linarith [D.isPushDepth.lt_one _ (mem_image_of_mem stereoInv hx)])] at h

/-- **The label is a potential of the core of a chain.**  Below some amount of the shifts: minus
the label of the number of tops below, off the tops, extends to a potential of any map to the
exterior that reads the core. -/
theorem exists_potential_chain :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ C.width ∧ ∀ {τ : PathTransport ↥(D.pushedᶜ) (Multiplicative ℤ)},
      IsSideTransport D.sideCollar D.offTrace τ →
      ∀ (Q : MovieChain) (label : Fin Q.pieces → Option (Fin D.genus ⊕ Fin D.genus))
        (e : Fin Q.pieces → ℤ) (shift : Fin Q.pieces → ℝ) (L : Fin (Q.pieces + 1) → ℤ),
      (∀ p, e p = 1 ∨ e p = -1) → (∀ p, 0 < shift p ∧ shift p ≤ δ) →
      (∀ p, L p.succ = L p.castSucc + e p) →
      (∀ p, Q.curve p 0 = C.curve (label p)) →
      (∀ p, Q.field p 0 = fun t => ((e p : ℝ) * shift p) • D.normal (C.curve (label p) t)) →
      Q.slope < Q.base → Q.base + Q.slope < C.floor →
      (∀ p, 1 - D.level < Q.base + Q.slope + Q.raise p) →
      ∀ {ρ : Fin D.genus → OpenPartialHomeomorph Coords (EuclideanSpace ℝ (Fin 4))}
        {f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → exterior D.ballCompl ρ} (hf : Continuous f),
      (∀ u, (f u : EuclideanSpace ℝ (Fin 4)) = depthPoint (Q.point (u, 0))) →
      ∃ n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℤ,
        (∀ u, (∀ p : Fin Q.pieces, Q.coreLevel u ≠ 2 * (p : ℝ)) → n u = -L (Q.topsBelow u)) ∧
        (∀ u, (∀ p : Fin Q.pieces, Q.coreLevel u ≠ 2 * (p : ℝ)) →
          (f u : EuclideanSpace ℝ (Fin 4)) ∉ Subtype.val '' D.surfaceTrace) ∧
        ∀ {a a' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (α : Path a a'),
          (τ.comap D.toPushed).toFun (α.map hf) = (ofAdd (n a))⁻¹ * ofAdd (n a') := by
  classical
  have hA : IsCompact (⋃ x, range (C.curve x)) := isCompact_iUnion fun x => by
    rw [← (C.periodic x).image_Icc (by positivity) 0]
    exact isCompact_Icc.image (C.contDiff x).continuous
  have hAF : (⋃ x, range (C.curve x)) ⊆ D.surface \ D.knot.carrier :=
    iUnion_subset fun x => range_subset_iff.2 (C.mem x)
  obtain ⟨δ₀, hδ₀, hpot⟩ := D.exists_potential_width hA hAF
  refine ⟨min δ₀ C.width, lt_min hδ₀ C.width_pos, min_le_right _ _, ?_⟩
  intro τ hτ Q label e shift L he hshift hL hcurve hfield hbase hfloor htop ρ f hf hfQ
  -- the core near a movie after its moving time
  have hnear : ∀ u (p : Fin Q.pieces), |Q.coreLevel u - 2 * (p : ℝ)| < 1 →
      -1 / 8 ≤ levelTime (Q.coreLevel u) → ∃ t,
      Q.point (u, 0) = (C.curve (label p) t + ((Q.coreLevel u - 2 * (p : ℝ)) *
          ((e p : ℝ) * shift p)) • D.normal (C.curve (label p) t),
        height Q.base Q.slope (Q.raise p) (levelTime (Q.coreLevel u))) := by
    intro u p hp hc
    refine ⟨(toComplex (Chain.planePart (u : EuclideanSpace ℝ (Fin 3)))).arg, ?_⟩
    simp only [MovieChain.coreLevel] at hc ⊢
    rw [Q.point_zero_of_near hp, branch_of_ge hc, hcurve, hfield]
    rw [smul_smul]
  have habs : ∀ (p : Fin Q.pieces) (a : ℝ), |a| < 1 →
      |a * ((e p : ℝ) * shift p)| ≤ min δ₀ C.width := fun p a ha => by
    have h1 : |(e p : ℝ)| = 1 := by rcases he p with h | h <;> simp [h]
    rw [abs_mul, abs_mul, h1, one_mul, abs_of_pos (hshift p).1]
    exact (mul_le_of_le_one_left (hshift p).1.le ha.le).trans (hshift p).2
  -- off the tops the core misses the trace
  have hoff : ∀ u, (∀ p : Fin Q.pieces, Q.coreLevel u ≠ 2 * (p : ℝ)) →
      (f u : EuclideanSpace ℝ (Fin 4)) ∉ Subtype.val '' D.surfaceTrace := by
    intro u hu hmem
    rw [hfQ, ← Prod.mk.eta (p := Q.point (u, 0))] at hmem
    have hcos := abs_le.1 (abs_cos_le_one (π * Q.coreLevel u))
    rcases le_or_gt (levelTime (Q.coreLevel u)) (1 / 2) with hc | hc
    · have hR := Q.point_zero_snd_of_le (u := u) hc
      have hs := Q.slope_pos
      have h1 : -Q.slope ≤ Q.slope * levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) := by
        have := mul_le_mul_of_nonneg_left hcos.1 hs.le
        simpa [levelTime, MovieChain.coreLevel] using this
      obtain ⟨hF, hle⟩ := mem_surface_of_depthPoint_mem_surfaceTrace (by linarith) hmem
      have := C.floor_le_one_sub_depth hF
      have h2 : Q.slope * levelTime (Q.level ((u : EuclideanSpace ℝ (Fin 3)) 2)) ≤ Q.slope := by
        simpa [levelTime, MovieChain.coreLevel] using mul_le_mul_of_nonneg_left hcos.2 hs.le
      linarith
    · obtain ⟨p, hp⟩ := Q.exists_near (MovieChain.abs_coord_le u)
        (le_of_lt (lt_trans (by norm_num) hc))
      have hR := Q.lt_point_zero_snd (u := u) hc
      obtain ⟨hF, -⟩ := mem_surface_of_depthPoint_mem_surfaceTrace
        (by linarith [Q.slope_pos]) hmem
      obtain ⟨t, ht⟩ := hnear u p hp (le_of_lt (lt_trans (by norm_num) hc))
      rw [ht] at hF
      refine C.offset_notMem _ t _ ((habs p _ hp).trans (min_le_right _ _))
        (mul_ne_zero (sub_ne_zero.2 (hu p)) ?_) hF
      exact mul_ne_zero (by rcases he p with h | h <;> simp [h]) (hshift p).1.ne'
  let n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℤ := fun u =>
    if h : ∃ p : Fin Q.pieces, Q.coreLevel u = 2 * (p : ℝ) then
      -min (L h.choose.castSucc) (L h.choose.succ) else -L (Q.topsBelow u)
  have hn : ∀ u, (∀ p : Fin Q.pieces, Q.coreLevel u ≠ 2 * (p : ℝ)) →
      n u = -L (Q.topsBelow u) := fun u hu => dif_neg fun ⟨p, hp⟩ => hu p hp
  refine ⟨n, hn, hoff, hpot hτ hf fun u₀ => ?_⟩
  by_cases hu₀ : ∀ p : Fin Q.pieces, Q.coreLevel u₀ ≠ 2 * (p : ℝ)
  · refine ⟨_, Q.eventually_topsBelow_eq hu₀, Or.inl fun u hu => ⟨hoff u hu.1, ?_⟩⟩
    rw [hn u hu.1, hn u₀ hu₀, hu.2]
  -- at a top
  simp only [ne_eq, not_forall, not_not] at hu₀
  obtain ⟨p, hp⟩ := hu₀
  have hp1 : levelTime (Q.coreLevel u₀) = 1 := by
    rw [hp, levelTime, show π * (2 * (p : ℝ)) = ((p : ℕ) : ℝ) * (2 * π) by ring]
    exact cos_nat_mul_two_pi _
  have hRev : ∀ᶠ u in 𝓝 u₀, 1 - D.level < (Q.point (u, 0)).2 ∧
      |Q.coreLevel u - 2 * (p : ℝ)| < 1 ∧ -1 / 8 ≤ levelTime (Q.coreLevel u) := by
    have h0 : |Q.coreLevel u₀ - 2 * (p : ℝ)| < 1 := by rw [hp, sub_self, abs_zero]; exact one_pos
    have h1 : 1 - D.level < (Q.point (u₀, 0)).2 := by
      obtain ⟨t, ht⟩ := hnear u₀ p h0 (by rw [hp1]; norm_num)
      rw [ht, hp1, height_one]
      exact htop p
    have hc : Continuous fun u => (Q.point (u, 0)).2 :=
      continuous_snd.comp
        (Q.contMDiff_point.continuous.comp (continuous_id.prodMk continuous_const))
    refine (hc.continuousAt.eventually (lt_mem_nhds h1)).and
      (((Q.continuous_coreLevel.sub continuous_const).abs.continuousAt.eventually
        (gt_mem_nhds h0)).and ?_)
    filter_upwards [(Chain.contDiff_levelTime.continuous.comp
      Q.continuous_coreLevel).continuousAt.eventually (lt_mem_nhds
        (show (-1 / 8 : ℝ) < levelTime (Q.coreLevel u₀) by rw [hp1]; norm_num))] with u hu
    exact hu.le
  refine ⟨_, hRev, Or.inr ⟨if e p = 1 then -L p.castSucc else -L p.castSucc + 1, fun u hu => ?_⟩⟩
  obtain ⟨hR, hup, hc⟩ := hu
  obtain ⟨t, ht⟩ := hnear u p hup hc
  refine ⟨C.curve (label p) t, mem_iUnion.2 ⟨_, mem_range_self t⟩, _, _,
    (habs p _ hup).trans (min_le_left _ _), ?_, (hfQ u).trans (congrArg depthPoint ht), ?_⟩
  · rw [C.depth_eq]
    rwa [ht] at hR
  have hs := (hshift p).1
  have htop' : (∃ q : Fin Q.pieces, Q.coreLevel u = 2 * (q : ℝ)) → Q.coreLevel u = 2 * (p : ℝ) :=
    fun ⟨q, hq⟩ => by
      rw [hq, Q.eq_of_near (p := q) (p' := p) (by rw [hq, sub_self, abs_zero]; exact one_pos) hup]
  rcases lt_trichotomy (Q.coreLevel u) (2 * (p : ℝ)) with hlt | heq | hgt
  · rw [hn u fun q hq => hlt.ne (htop' ⟨q, hq⟩), Q.topsBelow_eq_of_near hup, if_neg hlt.not_gt]
    have ha : Q.coreLevel u - 2 * (p : ℝ) < 0 := sub_neg.2 hlt
    rcases he p with h | h <;> simp only [h]
    · rw [collarSide_of_nonpos (mul_nonpos_of_nonpos_of_nonneg ha.le (by simp [hs.le]))]
      simp
    · rw [collarSide_of_pos (mul_pos_of_neg_of_neg ha (by simp [hs]))]
      norm_num
  · have hd : ∃ q : Fin Q.pieces, Q.coreLevel u = 2 * (q : ℝ) := ⟨p, heq⟩
    have hq : hd.choose = p := Q.eq_of_near (h := Q.coreLevel u)
      (by rw [← hd.choose_spec, sub_self, abs_zero]; exact one_pos) hup
    show n u = _
    rw [show n u = -min (L hd.choose.castSucc) (L hd.choose.succ) from dif_pos hd, hq, heq,
      sub_self, zero_mul, collarSide_of_nonpos le_rfl, sub_zero, hL p]
    rcases he p with h | h <;> rw [h] <;> simp
    ring
  · rw [hn u fun q hq => hgt.ne' (htop' ⟨q, hq⟩), Q.topsBelow_eq_of_near hup, if_pos hgt, hL p]
    have ha : 0 < Q.coreLevel u - 2 * (p : ℝ) := sub_pos.2 hgt
    rcases he p with h | h <;> simp only [h]
    · rw [collarSide_of_pos (mul_pos ha (by simp [hs]))]
      simp
      ring
    · rw [collarSide_of_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le (by simp [hs.le]))]
      norm_num
      ring

end OffsetData

end FurtherProofs.UpsilonSplit.Knot.AlexanderOne.CutData
