/-
Components of the surfaces of saddles and deaths reach the time zero.
-/
import Canon.Bridge.Proofs.Knot.Movie.SaddleStepShape

/-!
# Saddles and deaths have no component above the time zero

A point of a saddle runs, inside its level, along the curve over the square to the lower or to the
upper side of the square, where the surface stands still.  A point of a dying circle runs back in
time along the circles.

## Main results

* `FurtherProofs.HaydenSundberg.exists_snd_eq_zero_of_isSaddleStep`;
* `FurtherProofs.HaydenSundberg.exists_snd_eq_zero_of_isDeathStep`.
-/

noncomputable section

open Filter Set Topology Knot Canon Canon.LinkCobordism

namespace FurtherProofs.HaydenSundberg

/-- A connected set of points of a surface that reaches the time zero. -/
theorem exists_snd_eq_zero_of_isPreconnected {S C : Set SpaceTime} (hC : IsPreconnected C)
    (hS : C ⊆ S) (p : S) (hp : p.1 ∈ C) {q : SpaceTime} (hq : q ∈ C) (h0 : q.2 = 0) :
    ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  have hC' : IsPreconnected (Subtype.val ⁻¹' C : Set S) := by
    rwa [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 hS]
  exact ⟨⟨q, hS hq⟩, hC'.subset_connectedComponent hp hq, h0⟩

/-- A point at which the surface stands still reaches the time zero. -/
theorem exists_snd_eq_zero_of_rests {S : Set SpaceTime} (p : S) (hp : p.1.2 ∈ Icc (0 : ℝ) 1)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (p.1.1, t) ∈ S) : ∃ q ∈ connectedComponent p, q.1.2 = 0 :=
  exists_snd_eq_zero_of_isPreconnected
    (isPreconnected_Icc.image (fun t => (p.1.1, t)) (by fun_prop)) (image_subset_iff.2 h) p
    ⟨_, hp, rfl⟩ ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩ rfl

section Saddle

variable {L₀ L₁ : Canon.Link} {S : Canon.LinkCobordism L₀ L₁} {e : (ℝ × ℝ) ≃ᴬ[ℝ] ℝ × ℝ}
  {h τ σ : ℝ} {γ : ℝ → ℝ → ℝ}

/-- Along its level a point over the square runs to one of the two sides that stand still. -/
theorem exists_side (hS : S.IsSaddleShape e h τ σ γ) {t q : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (-1 : ℝ) 1) (h0 : 0 ≤ γ q t) :
    ∃ l r, -1 ≤ l ∧ r ≤ 1 ∧ q ∈ Icc l r ∧ (l = -1 ∨ r = 1) ∧ ∀ u ∈ Icc l r, 0 ≤ γ u t := by
  rcases lt_trichotomy (σ * (t - τ)) 0 with hs | hs | hs
  · exact ⟨-1, 1, le_rfl, le_rfl, hq, .inl rfl, fun u hu => (hS.through t ht hs u hu).le⟩
  · refine ⟨-1, 1, le_rfl, le_rfl, hq, .inl rfl, fun u hu => ?_⟩
    have hσ : σ ≠ 0 := by rcases hS.sign with rfl | rfl <;> norm_num
    obtain rfl : t = τ := sub_eq_zero.1 ((mul_eq_zero_iff_left hσ).1 hs)
    have hlim : Tendsto (fun δ : ℝ => (u, t - σ * δ)) (𝓝[>] 0) (𝓝 (u, t)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    have hI : ∀ᶠ δ in 𝓝[>] (0 : ℝ), t - σ * δ ∈ Icc (0 : ℝ) 1 :=
      (continuous_snd.continuousAt.tendsto.comp hlim).eventually
        (Icc_mem_nhds hS.time_mem.1 hS.time_mem.2)
    refine (hS.continuousOn_profile.1.mem_of_tendsto hlim ?_).2.2
    filter_upwards [hI, self_mem_nhdsWithin] with δ hδ hδ0
    refine ⟨hu, hδ, (hS.through _ hδ ?_ u hu).le⟩
    have hδ0' : (0 : ℝ) < δ := hδ0
    rcases hS.sign with rfl | rfl <;> linarith
  · obtain ⟨q₁, q₂, hq₁, h12, hq₂, hiff⟩ := hS.cut t ht hs
    rcases le_or_gt q₂ q with hle | hlt
    · exact ⟨q₂, 1, by linarith, le_rfl, ⟨hle, hq.2⟩, .inr rfl, fun u hu => not_lt.1 fun hneg => by
        linarith [((hiff u ⟨by linarith [hu.1], hu.2⟩).1.1 hneg).2, hu.1]⟩
    · refine ⟨-1, q₁, le_rfl, by linarith, ⟨hq.1, not_lt.1 fun hl => ?_⟩, .inl rfl,
        fun u hu => not_lt.1 fun hneg => ?_⟩
      · exact absurd ((hiff q hq).1.2 ⟨hl, hlt⟩) (not_lt.2 h0)
      · linarith [((hiff u ⟨hu.1, by linarith [hu.2]⟩).1.1 hneg).1, hu.2]

/-- Every component of a surface with the shape of a saddle reaches the time zero. -/
theorem exists_snd_eq_zero_of_isSaddleShape (hS : S.IsSaddleShape e h τ σ γ) (p : S.carrier) :
    ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  have hp := S.mem_slab p.1 p.2
  by_cases hc : squareCoords e p.1 ∈ interior profileSquare
  swap
  · exact exists_snd_eq_zero_of_rests p hp fun t ht => hS.rests p.2 hc ht
  obtain ⟨hh, hsq⟩ := hS.height_and_sq p.2 (interior_subset hc)
  set t := p.1.2
  set q := (squareCoords e p.1).2
  have hnn : 0 ≤ γ q t := hsq ▸ sq_nonneg _
  obtain ⟨l, r, hl, hr, hq, hlr, hg⟩ := exists_side hS hp (interior_subset hc).2 hnn
  obtain ⟨ε, hε, hpe⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      p.1 = squarePoint e h (ε * Real.sqrt (γ q t), q) t := by
    have e0 := eq_squarePoint (e := e) hh
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq.trans (Real.sq_sqrt hnn).symm) with hp' | hp'
    · exact ⟨1, .inl rfl, e0.trans (congrArg (fun z => squarePoint e h z t)
        (Prod.ext (by rw [hp', one_mul]) rfl))⟩
    · exact ⟨-1, .inr rfl, e0.trans (congrArg (fun z => squarePoint e h z t)
        (Prod.ext (by rw [hp', neg_one_mul]) rfl))⟩
  have hmem : ∀ {u s : ℝ}, u ∈ Icc (-1 : ℝ) 1 → s ∈ Icc (0 : ℝ) 1 → 0 ≤ γ u s →
      squarePoint e h (ε * Real.sqrt (γ u s), u) s ∈ S.carrier := by
    intro u s hu hs h0
    have h2 : Real.sqrt (γ u s) ≤ 1 := Real.sqrt_le_one.2 (hS.lt_one s hs u hu).le
    have h3 := Real.sqrt_nonneg (γ u s)
    refine (hS.squarePoint_mem_iff ⟨?_, hu⟩ hs).2 ?_
    · rcases hε with rfl | rfl <;> constructor <;> linarith
    · rcases hε with rfl | rfl <;> simp [Real.sq_sqrt h0]
  have hI : ∀ u ∈ Icc l r, u ∈ Icc (-1 : ℝ) 1 := fun u hu => ⟨hl.trans hu.1, hu.2.trans hr⟩
  -- the arc in the level
  set A := (fun u => squarePoint e h (ε * Real.sqrt (γ u t), u) t) '' Icc l r
  have hA : IsPreconnected A := by
    refine isPreconnected_Icc.image _ ((continuous_squarePoint e h).comp_continuousOn
      (((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn ?_)).prodMk
        continuousOn_id).prodMk continuousOn_const))
    exact hS.continuousOn_profile.2.comp (f := fun u => (u, t))
      (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hI u hu, hp, hg u hu⟩
  have hAS : A ⊆ S.carrier := image_subset_iff.2 fun u hu => hmem (hI u hu) hp (hg u hu)
  -- the side at its end
  obtain ⟨δ, hδ, hδI⟩ : ∃ δ : ℝ, (δ = 1 ∨ δ = -1) ∧ δ ∈ Icc l r := by
    rcases hlr with rfl | rfl
    · exact ⟨-1, .inr rfl, le_rfl, hq.1.trans hq.2⟩
    · exact ⟨1, .inl rfl, hq.1.trans hq.2, le_rfl⟩
  set B := (fun s => squarePoint e h (ε * Real.sqrt (γ δ t), δ) s) '' Icc (0 : ℝ) 1
  have hB : IsPreconnected B := isPreconnected_Icc.image _ ((continuous_squarePoint e h).comp
    (continuous_const.prodMk continuous_id)).continuousOn
  have hBS : B ⊆ S.carrier := image_subset_iff.2 fun s hs => by
    have he : γ δ t = γ δ s := (hS.profile_edge hδ hp).trans (hS.profile_edge hδ hs).symm
    show squarePoint e h (ε * Real.sqrt (γ δ t), δ) s ∈ S.carrier
    rw [he]
    exact hmem (hI δ hδI) hs (he ▸ hg δ hδI)
  exact exists_snd_eq_zero_of_isPreconnected (C := A ∪ B)
    (IsPreconnected.union (squarePoint e h (ε * Real.sqrt (γ δ t), δ) t) ⟨δ, hδI, rfl⟩
      ⟨t, hp, rfl⟩ hA hB) (union_subset hAS hBS) p
    (.inl ⟨q, hq, hpe.symm⟩) (.inr ⟨0, left_mem_Icc.2 zero_le_one, rfl⟩) rfl

end Saddle

section Death

variable {L₀ L₁ : Canon.Link} {S : Canon.LinkCobordism L₀ L₁} {K : Set (EuclideanSpace ℝ (Fin 3))}
  {c : ℝ × ℝ} {r h τ : ℝ} {ρ : ℝ → ℝ}

/-- Every component of a surface with one dying circle over a disc reaches the time zero. -/
theorem exists_snd_eq_zero_of_isCircleShape (hS : S.IsCircleShape K c r h τ (-1) ρ)
    (p : S.carrier) : ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  have hp := S.mem_slab p.1 p.2
  by_cases hd : shadowPoint p.1 ∈ roundDisc c r
  swap
  · exact exists_snd_eq_zero_of_rests p hp fun t ht =>
      (hS.outside t ht _ hd).2 ((hS.outside _ hp _ hd).1 p.2)
  obtain ⟨hh, hsq⟩ := hS.height_and_sqDistTo p.2 hd
  have hside := hS.side_nonneg p.2 hd
  set t := p.1.2
  obtain ⟨v, hv, hpv⟩ : ∃ v : ℝ × ℝ, sqDistTo c (c + v) = 1 ∧
      shadowPoint p.1 = c + Real.sqrt (ρ t) • v := by
    rcases (sqDistTo_nonneg c (shadowPoint p.1)).eq_or_lt with h0 | h0
    · refine ⟨(1, 0), by simp [sqDistTo], ?_⟩
      rw [← hsq, ← h0, Real.sqrt_zero, zero_smul, add_zero, sqDistTo_eq_zero.1 h0.symm]
    · have hρ : 0 < Real.sqrt (ρ t) := Real.sqrt_pos.2 (hsq ▸ h0)
      refine ⟨(Real.sqrt (ρ t))⁻¹ • (shadowPoint p.1 - c), ?_, ?_⟩
      · rw [sqDistTo_add_smul, add_sub_cancel, hsq, inv_pow, Real.sq_sqrt (hsq ▸ h0.le),
          inv_mul_cancel₀ (hsq ▸ h0.ne')]
      · rw [smul_inv_smul₀ hρ.ne', add_sub_cancel]
  have hI : ∀ s ∈ Icc 0 t, s ∈ IsCircleShape.times τ (-1) := fun s hs =>
    ⟨⟨hs.1, hs.2.trans hp.2⟩, by linarith [hs.2]⟩
  refine exists_snd_eq_zero_of_isPreconnected
    (C := (fun s => (flatPoint h (c + Real.sqrt (ρ s) • v), s)) '' Icc 0 t)
    (isPreconnected_Icc.image _ ?_) (image_subset_iff.2 fun s hs => ?_) p
    ⟨t, ⟨hp.1, le_rfl⟩, ?_⟩ ⟨0, ⟨le_rfl, hp.1⟩, rfl⟩ rfl
  · exact ((contDiff_flatPoint h).continuous.comp_continuousOn (continuousOn_const.add
      ((Real.continuous_sqrt.comp_continuousOn (hS.continuousOn_rho.mono hI)).smul
        continuousOn_const))).prodMk continuousOn_id
  · obtain ⟨h0, hr⟩ := hS.rho_mem (hI s hs)
    have he : sqDistTo c (c + Real.sqrt (ρ s) • v) = ρ s := by
      rw [sqDistTo_add_smul, hv, mul_one, Real.sq_sqrt h0]
    exact (hS.inside s (hI s hs).1 (flatPoint h (c + Real.sqrt (ρ s) • v))
      (mem_roundDisc_iff.2 (he.le.trans hr.le))).2 ⟨rfl, he⟩
  · refine Prod.ext ?_ rfl
    show flatPoint h (c + Real.sqrt (ρ t) • v) = p.1.1
    rw [← hpv]
    exact (eq_flatPoint hh).symm

end Death

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : Knot.LinkCobordism F.link G.link} {s : Knot.MovieStep X Y}

/-- Every component of the surface of a saddle reaches the time zero. -/
theorem exists_snd_eq_zero_of_isSaddleStep (hs : IsSaddleStep F G E s) (p : E.surface) :
    ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  obtain ⟨e, h, τ, σ, γ, hS⟩ := hs.exists_isSaddleShape
  exact exists_snd_eq_zero_of_isSaddleShape hS p

/-- A death has the shape of a dying circle in the slab. -/
theorem exists_isCircleShape_of_isDeathStep (hs : IsDeathStep F G E s) :
    ∃ (c : ℝ × ℝ) (r h τ : ℝ) (ρ : ℝ → ℝ),
      E.toSlab.IsCircleShape G.link.toPeriodOne.image c r h τ (-1) ρ := by
  obtain ⟨c, r, h, τ, ρ, hr, hτ0, hτ1, hout, hin, hρ, -⟩ := hs
  have hcyl := mem_vertCylinder_closedBall_iff (c := c) hr.le
  have h1 := right_mem_Icc.2 (zero_le_one : (0 : ℝ) ≤ 1)
  refine ⟨Diagram.coordPairL c, r, h, τ, ρ,
    ⟨hr, ⟨hτ0, hτ1⟩, .inr rfl, G.link.toPeriodOne.isClosed_image, fun x hx hd => ?_,
      fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht ht' => (hρ t ht).1 (by linarith),
      fun t ht ht' => (hρ t ht).2 (by linarith)⟩⟩
  · have h0 := ((hin 1 h1 x ((hcyl x).2 hd)).1 ((mem_image_one_iff E x).1 hx)).2
    linarith [sq_nonneg ‖Diagram.vertProj x - c‖, (hρ 1 h1).2 hτ1]
  · have hx' : x ∉ vertCylinder (Metric.closedBall c r) := fun hm => hx ((hcyl x).1 hm)
    rw [mem_toSlab_iff E ht, mem_image_one_iff E, hout t ht x hx', hout 1 h1 x hx']
  · rw [mem_toSlab_iff E ht, hin t ht x ((hcyl x).2 hx), norm_vertProj_sub_sq]

/-- Every component of the surface of a death reaches the time zero. -/
theorem exists_snd_eq_zero_of_isDeathStep (hs : IsDeathStep F G E s) (p : E.surface) :
    ∃ q ∈ connectedComponent p, q.1.2 = 0 := by
  obtain ⟨c, r, h, τ, ρ, hS⟩ := exists_isCircleShape_of_isDeathStep hs
  exact exists_snd_eq_zero_of_isCircleShape hS p

end FurtherProofs.HaydenSundberg

end
