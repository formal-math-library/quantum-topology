/-
Balls with one suture are removed from the side outside which a map to the circle turns.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.BallFunction
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.BallLevel
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.SmallerSide

/-!
# Balls are removed from the side

A map to the circle that turns outside a side can be continued over the components of the side that
are copies of a ball with one suture: it turns there as well, and the side loses them.  Outside the
old side the map stays the same, and its level `-1` stays connected.

## Main results

* `FurtherProofs.PropertyP.TurnsOutside.exists_remove_balls`
* `FurtherProofs.PropertyP.IsOddFibre.congr`
* `FurtherProofs.PropertyP.IsContext.congr`
* `FurtherProofs.PropertyP.IsContext.exists_remove_balls`
-/

noncomputable section

open Set Metric Filter Function Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {h : N → ℝ} {E : N → ℂ} {P : Piece SphereThree}

/-- A set stays connected when connected sets that meet its closure are added. -/
private theorem isPreconnected_of_closure {X : Type*} [TopologicalSpace X] {A L : Set X}
    (hA : IsPreconnected A) (hAL : A ⊆ L)
    (h : ∀ x ∈ L, x ∉ A → ∃ Z ⊆ L, IsPreconnected Z ∧ x ∈ Z ∧ (closure A ∩ Z).Nonempty) :
    IsPreconnected L := by
  rcases L.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact isPreconnected_empty
  obtain ⟨a, ha⟩ : A.Nonempty := by
    by_cases h1 : x₀ ∈ A
    · exact ⟨x₀, h1⟩
    · obtain ⟨Z, -, -, -, z, hz, -⟩ := h x₀ hx₀ h1
      exact closure_nonempty_iff.1 ⟨z, hz⟩
  refine isPreconnected_of_forall a fun x hx => ?_
  by_cases h1 : x ∈ A
  · exact ⟨A, hAL, ha, h1, hA⟩
  obtain ⟨Z, hZL, hZ, hxZ, z, hzA, hz⟩ := h x hx h1
  refine ⟨insert z A ∪ Z, union_subset (insert_subset (hZL hz) hAL) hZL, .inl (.inr ha),
    .inr hxZ, ?_⟩
  exact (hA.subset_closure (subset_insert z A) (insert_subset hzA subset_closure)).union z
    (mem_insert z A) hz hZ

/-- **Balls are removed from the side.**  A map to the circle that turns outside a side is changed
in the components of the side that are copies of a ball with one suture, so that it turns there as
well, and the side loses them. -/
theorem TurnsOutside.exists_remove_balls [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    (H : TurnsOutside h E) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) {S : Set PlacedPiece}
    (hc : HasCopiesOf (insert ⟨SphereThree, P⟩ S) h E) :
    ∃ (h' : N → ℝ) (E' : N → ℂ), TurnsOutside h' E' ∧ HasCopiesOf S h' E' ∧ (∀ x, h' x ≤ h x) ∧
      (∀ x, h x ≤ 0 → E' =ᶠ[𝓝 x] E) ∧ (∀ x, 0 ≤ h x → (E' x).re < 0) ∧
      (IsPreconnected {x | h x < 0 ∧ E x = -1} → IsPreconnected {x | h' x < 0 ∧ E' x = -1}) := by
  have hh := H.isCompactSide.contMDiff
  obtain ⟨hB, hR⟩ := hc.isClosed_copies hh.continuous P
  -- the copies in a smaller side
  obtain ⟨d, hd, hsub⟩ := H.exists_diffeomorph_sub
  obtain ⟨Hd, e, heh, hes, hej⟩ := hsub d ⟨hd, le_rfl⟩
  have hhd := Hd.isCompactSide.contMDiff
  have hcd : HasCopiesOf (insert ⟨SphereThree, P⟩ S) (fun x => h x - d) E := fun y hy => by
    obtain ⟨P', hP', W, j, a, Hj, z, hz⟩ := hc (e.symm y) ((heh _).1 (by rwa [e.apply_symm_apply]))
    exact ⟨P', hP', W, e ∘ j, a, Hj.comp_diffeomorph hh.continuous e heh hes, z, by simp [hz]⟩
  have hBd : ∀ y ∈ copies P h E, d ≤ h y → y ∈ copies P (fun x => h x - d) E := fun y hy hyd => by
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : 0 ≤ h x := (heh x).1 (sub_nonneg.2 hyd)
    have h1 : range (hej x hx).somePath ⊆ copies P h E := by
      refine (isPreconnected_iff_subset_of_disjoint_closed.1
        (isPreconnected_range (map_continuous _)) _ _ hB hR (range_subset_iff.2 fun t => ?_)
        ?_).resolve_right fun h2 => ?_
      · exact (em _).imp id fun h3 => ⟨(hej x hx).somePath_mem t, h3⟩
      · rw [inter_sdiff_self, inter_empty]
      · exact (h2 ⟨1, (hej x hx).somePath.target⟩).2 hy
    obtain ⟨-, W, j, a, Hj, z, hz⟩ := h1 ⟨0, (hej x hx).somePath.source⟩
    exact ⟨sub_nonneg.2 hyd, W, e ∘ j, a, Hj.comp_diffeomorph hh.continuous e heh hes, z, by
      simp [hz]⟩
  obtain ⟨ψ, hψ, hinc⟩ := Hd.exists_increases ht he hs hcd
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun x => ofHalfAngle (ψ x) :=
    contDiff_ofHalfAngle.contMDiff.comp hψ
  have hrate : ∀ (V : N → EuclideanSpace ℝ (Fin 3)) (x : N),
      0 < turnRate V (fun y => ofHalfAngle (ψ y)) x ↔ 0 < rateAlong V ψ x := fun V x => by
    rw [turnRate_ofHalfAngle (hψ.mdifferentiableAt (by simp)), div_pos_iff_of_pos_right
      (by positivity), mul_pos_iff_of_pos_left two_pos]
  -- the field of the copies
  obtain ⟨V, dV, hdV, hV, hVA, hVh⟩ := exists_field_of_vectors hhd hψ.neg hF
    ((hcd.isClosed_copies hhd.continuous P).1.union (isClosed_eq hhd.continuous continuous_const) :
      IsClosed (copies P (fun x => h x - d) E ∪ {x | h x - d = 0})) Hd.isCompactSide.regular
    fun x hx => by
      obtain ⟨v, hv, hvh⟩ := (hinc x hx).1
      exact ⟨v, (hrate _ x).2 hv, hvh⟩
  have hVψ : ∀ x, x ∈ copies P (fun x => h x - d) E ∨ h x - d = 0 → 0 < rateAlong V ψ x :=
    fun x hx => (hrate V x).1 (hVA x hx)
  obtain ⟨E₁, W, κ, η, δ, hκ, hη, hδ, hE₁, hn₁, hW, hold, hO, hre, hturn, hin, -⟩ :=
    Hd.exists_exchange hψ hV (fun x hx => hVh x (by rw [hx, abs_zero]; exact hdV.le))
      (fun x hx => hVψ x (.inr hx)) (fun x hx => (hinc x (.inr hx)).2 hx) (O := {x | 0 < h x})
      ((isOpen_lt continuous_const hh.continuous).mem_nhdsSet.2 fun x hx => by
        show 0 < h x
        linarith [show h x - d = 0 from hx])
  have hnear₁ : ∀ x, h x ≤ 0 → E₁ =ᶠ[𝓝 x] E := fun x hx => by
    have h1 : h x - d < -η := not_le.1 fun h1 => (hO x h1 (by linarith)).not_ge hx
    filter_upwards [hhd.continuous.continuousAt.eventually_lt_const h1] with y hy
    exact hold y hy.le
  -- the new height
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hh.continuous.continuousOn
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 3) (n := ⊤)
    hR hB (disjoint_left.2 fun x hx hx' => hx.2 hx')
  set h' : N → ℝ := fun x => h x - χ x * (|M| + 1)
  have hh' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h' := hh.sub (χ.contMDiff.mul contMDiff_const)
  have hneg : ∀ x ∈ copies P h E, h' x < 0 := fun x hx => by
    have h1 : h' x = h x - 1 * (|M| + 1) := by
      simp only [h', (eventually_nhdsSet_iff_forall.1 hχ1 x hx).self_of_nhds]
    linarith [(le_abs_self _).trans ((hM x (mem_univ x)).trans (le_abs_self M))]
  have hle : ∀ x, h' x ≤ h x := fun x =>
    sub_le_self _ (mul_nonneg (hχ x).1 (by positivity))
  have hrest : ∀ x, 0 ≤ h' x → x ∈ {y | 0 ≤ h y} \ copies P h E := fun x hx =>
    ⟨hx.trans (hle x), fun h1 => (hneg x h1).not_ge hx⟩
  have hnear : ∀ x ∈ {y | 0 ≤ h y} \ copies P h E, h' =ᶠ[𝓝 x] h := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x hx] with y hy
    simp [h', hy]
  -- the new map
  classical
  set E' : N → ℂ := fun x => if χ x = 1 then E₁ x else E x
  have hEB : ∀ x ∈ copies P h E, E' =ᶠ[𝓝 x] E₁ := fun x hx => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hχ1 x hx] with y hy
    simp [E', hy]
  have hEO : ∀ x, h x ≤ 0 → E' =ᶠ[𝓝 x] E := fun x hx => by
    filter_upwards [hnear₁ x hx] with y hy
    simp [E', hy]
  have hER : ∀ x ∉ copies P h E, E' =ᶠ[𝓝 x] E := fun x hx => by
    rcases lt_or_ge (h x) 0 with h1 | h1
    · exact hEO x h1.le
    · filter_upwards [eventually_nhdsSet_iff_forall.1 hχ0 x ⟨h1, hx⟩] with y hy
      simp [E', hy]
  have hE' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E' := fun x => by
    by_cases hx : x ∈ copies P h E
    · exact (hE₁ x).congr_of_eventuallyEq (hEB x hx)
    · exact (H.contMDiff x).congr_of_eventuallyEq (hER x hx)
  have hn' : ∀ x, ‖E' x‖ = 1 := fun x => by
    by_cases hx : χ x = 1
    · simp [E', hx, hn₁]
    · simp [E', hx, H.norm_eq_one]
  have hre' : ∀ x, 0 ≤ h x → (E' x).re < 0 := fun x hx => by
    by_cases h1 : χ x = 1
    · simp only [E', h1, if_true]
      rcases le_total (-η) (h x - d) with h2 | h2
      · exact (hre x h2).2
      · exact hold x h2 ▸ H.re_neg x hx
    · simpa [E', h1] using H.re_neg x hx
  have hturnB : ∀ x ∈ copies P h E, ∃ v : EuclideanSpace ℝ (Fin 3),
    0 < turnRate (fun _ => v) E' x := fun x hx => by
    rcases le_total (h x - d) 0 with h1 | h1
    · exact ⟨W x, by rw [turnRate_congr (hEB x hx)]; exact hturn x h1⟩
    · have h2 : E₁ =ᶠ[𝓝 x] fun y => ofHalfAngle (κ * ψ y) := by
        filter_upwards [hhd.continuous.continuousAt.eventually_const_lt
          (show -δ < h x - d by linarith)] with y hy using (hin y hy.le).1
      have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => κ * ψ y := contMDiff_const.mul hψ
      have h4 : 0 < rateAlong (fun _ => V x) ψ x := hVψ x (.inl (hBd x hx (sub_nonneg.1 h1)))
      refine ⟨V x, ?_⟩
      rw [turnRate_congr ((hEB x hx).trans h2), turnRate_ofHalfAngle (h3.mdifferentiableAt
        (by simp)), rateAlong_mul _ (u := fun _ => κ) mdifferentiableAt_const
          (hψ.mdifferentiableAt (by simp)), rateAlong_const, mul_zero, add_zero]
      positivity
  refine ⟨h', E', ⟨⟨hh', fun x hx => ?_, (isClosed_le continuous_const hh'.continuous).isCompact⟩,
    hE', hn', fun x hx => hre' x (hx.trans (hle x)), fun x hx => ?_⟩, fun y hy => ?_, hle, hEO,
    hre', fun hp => ?_⟩
  · have hxR := hrest x hx.ge
    rw [(hnear x hxR).mfderiv_eq]
    exact H.isCompactSide.regular x ((hnear x hxR).self_of_nhds ▸ hx)
  · by_cases hxB : x ∈ copies P h E
    · obtain ⟨v, hv⟩ := hturnB x hxB
      exact ⟨v, hv, fun h0 => absurd h0 (hneg x hxB).ne⟩
    have hx0 : h x ≤ 0 := not_lt.1 fun h1 =>
      h1.not_ge ((hnear x ⟨h1.le, hxB⟩).self_of_nhds ▸ hx)
    obtain ⟨v, hv, hvh⟩ := H.exists_turn x hx0
    refine ⟨v, by rwa [turnRate_congr (hER x hxB)], fun h0 => ?_⟩
    have h1 := hnear x (hrest x h0.ge)
    rw [rateAlong, h1.mfderiv_eq, (hER x hxB).self_of_nhds]
    exact hvh (h1.self_of_nhds ▸ h0)
  · obtain ⟨P', hP', W', j', a', Hj, hyj⟩ := hc y (hrest y hy).1
    rcases hP' with rfl | hP'
    · exact absurd ⟨(hrest y hy).1, W', j', a', Hj, hyj⟩ (hrest y hy).2
    obtain ⟨W₁, j₁, H₁, hr⟩ := Hj.exists_congr hh.continuous (O := {z | h' =ᶠ[𝓝 z] h})
      isOpen_setOfPred_eventually_nhds (fun z hz hz0 => hnear z ⟨hz0, fun hzP =>
        (hrest y hy).2 (Hj.mem_copies hzP hz (hrest y hy).1 hyj)⟩) (h₁ := h') (E₁ := E')
      (fun z hz => by rw [hz.self_of_nhds]) fun z _ hz0 =>
        ⟨1, one_pos, by rw [(hEO z hz0.le).self_of_nhds, one_mul]⟩
    exact ⟨P', hP', W₁, j₁, a', H₁, hr ▸ ⟨hyj, hnear y (hrest y hy)⟩⟩
  · refine isPreconnected_of_closure hp (fun x hx => ⟨(hle x).trans_lt hx.1,
      (hEO x hx.1.le).self_of_nhds.trans hx.2⟩) fun x hx hxA => ?_
    have hxB : x ∈ copies P h E := by
      by_contra hxB
      refine hxA ⟨not_le.1 fun h1 => hx.1.not_ge ?_, (hER x hxB).self_of_nhds ▸ hx.2⟩
      rwa [(hnear x ⟨h1, hxB⟩).self_of_nhds]
    obtain ⟨hx0, W', j', a', Hj, hxj⟩ := hxB
    refine ⟨{x | 0 ≤ h x ∧ E' x = -1} ∩ range j', fun y hy =>
      ⟨hneg y ⟨hy.1.1, W', j', a', Hj, hy.2⟩, hy.1.2⟩, Hj.isPreconnected_level hh.continuous ht he
      hs hE' hn' hre' (fun y hy => (hEO y hy.le).self_of_nhds)
      (fun y hyj hy => hturnB y ⟨hy, W', j', a', Hj, hyj⟩), ⟨⟨hx0, hx.2⟩, hxj⟩, ?_⟩
    obtain ⟨z, hz, hz0⟩ := hs.nonempty
    have hzW : z ∈ W' := Hj.side_subset (show 0 ≤ P.height z from (show P.height z = 0 from hz).ge)
    have hy0 := Hj.height_eq_zero hh.continuous (x := ⟨z, hzW⟩) hz
    have hy1 : E (j' ⟨z, hzW⟩) = -1 := (eq_neg_one_iff (H.norm_eq_one _) (H.re_neg _ hy0.ge)).2
      ((Hj.sign_iff ⟨z, hzW⟩ hz).2.1 hz0)
    exact ⟨_, H.mem_closure_level hy0 hy1,
      ⟨hy0.ge, (hEO _ hy0.le).self_of_nhds.trans hy1⟩, mem_range_self _⟩

/-- The fibre and the degree only depend on the map next to the fibre. -/
theorem IsOddFibre.congr {a b E E' : N → ℂ} (H : IsOddFibre a b E)
    (hE : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ E') (hn : ∀ x, ‖E' x‖ = 1) (h1 : ∀ x, E' x = 1 → E x = 1)
    (h : ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E) : IsOddFibre a b E' := by
  have h2 : ∀ x, E' x = 1 ↔ E x = 1 := fun x =>
    ⟨h1 x, fun hx => (h x hx).self_of_nhds.trans hx⟩
  exact {
    H with
    contMDiff := hE
    norm_eq_one := hn
    mfderiv_ne_zero := fun x hx => by
      rw [(h x (h1 x hx)).mfderiv_eq]
      exact H.mfderiv_ne_zero x (h1 x hx)
    isConnected := by simpa only [h2] using H.isConnected
    hasDualCurves := by simpa only [h2] using H.hasDualCurves
    surjective_mfderiv := fun x hx ha hb => by
      have h3 : (fun y => ((a y).im, (b y).im, (E' y).im)) =ᶠ[𝓝 x]
          fun y => ((a y).im, (b y).im, (E y).im) := by
        filter_upwards [h x (h1 x hx)] with y hy
        rw [hy]
      rw [h3.mfderiv_eq]
      exact H.surjective_mfderiv x (h1 x hx) ha hb
    odd_ncard := by simpa only [h2] using H.odd_ncard }

/-- **A context only depends on the map outside its side.**  In the old side the map may be changed
as long as it turns outside the new one. -/
theorem IsContext.congr {a b E' : N → ℂ} {h' : N → ℝ} (H : IsContext h a b E)
    (H' : TurnsOutside h' E') (hle : ∀ x, 0 ≤ h' x → 0 ≤ h x) (hE : ∀ x, h x ≤ 0 → E' =ᶠ[𝓝 x] E)
    (hre : ∀ x, 0 ≤ h x → (E' x).re < 0) (hp : IsPreconnected {x | h' x < 0 ∧ E' x = -1}) :
    IsContext h' a b E' := by
  have hout : ∀ x, E x = 1 → h x ≤ 0 := fun x hx => by
    by_contra! h1
    have h2 := H.re_neg x h1.le
    norm_num [hx] at h2
  have hout' : ∀ x, E' x = 1 → h x ≤ 0 := fun x hx => by
    by_contra! h1
    have h2 := hre x h1.le
    norm_num [hx] at h2
  have hne : ∀ {c : N → ℂ} {x : N}, (∀ x, 0 ≤ h x → ∀ᶠ y in 𝓝 x, c y = 1) → c x = -1 → h x ≤ 0 :=
    fun {c x} hc hx => by
      by_contra! h3
      have h4 := (hc x h3.le).self_of_nhds
      norm_num [hx] at h4
  obtain ⟨c, β, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩ := H.exists_dual
  have hset : {x | E' x = -1 ∧ c x = -1} = {x | E x = -1 ∧ c x = -1} := by
    ext x
    refine and_congr_left fun hx => ?_
    rw [(hE x (hne hc3 hx)).self_of_nhds]
  exact {
    H', H.toIsOddFibre.congr H'.contMDiff H'.norm_eq_one
      (fun x hx => (hE x (hout' x hx)).self_of_nhds ▸ hx) fun x hx => hE x (hout x hx) with
    isPreconnected_level := hp
    eventually_eq_one := fun x hx => H.eventually_eq_one x (hle x hx)
    surjective_turn := fun x ha hb => by
      simp only [turnRate_congr (hE x (hne (fun x hx => (H.eventually_eq_one x hx).mono
        fun y hy => hy.1) ha))]
      exact H.surjective_turn x ha hb
    exists_dual := ⟨c, β, hc1, hc2, fun x hx => hc3 x (hle x hx), fun x hx hx' => by
        have h3 := hE x (hne hc3 hx')
        rw [h3.self_of_nhds] at hx
        have h4 : (fun y => ((E' y).im, (c y).im)) =ᶠ[𝓝 x] fun y => ((E y).im, (c y).im) := by
          filter_upwards [h3] with y hy
          rw [hy]
        rw [h4.mfderiv_eq]
        exact hc4 x hx hx', hset ▸ hc5, hc6, hset ▸ hc7, hc8⟩ }

/-- **Balls are removed from a context.**  The map only changes in the old side. -/
theorem IsContext.exists_remove_balls [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]
    {a b : N → ℂ} (H : IsContext h a b E) (ht : P.IsTaut)
    (he : Nonempty (P.edge ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hs : IsConnected P.sutures) {S : Set PlacedPiece}
    (hc : HasCopiesOf (insert ⟨SphereThree, P⟩ S) h E) :
    ∃ (h' : N → ℝ) (E' : N → ℂ), IsContext h' a b E' ∧ HasCopiesOf S h' E' ∧
      (∀ x, E' x = 1 → E x = 1) ∧ ∀ x, E x = 1 → E' =ᶠ[𝓝 x] E := by
  obtain ⟨h', E', H', hc', hle, hEO, hre, hp⟩ := H.toTurnsOutside.exists_remove_balls ht he hs hc
  refine ⟨h', E', H.congr H' (fun x hx => hx.trans (hle x)) hEO hre (hp H.isPreconnected_level),
    hc', fun x hx => ?_, fun x hx => hEO x (not_lt.1 fun h1 => ?_)⟩
  · rw [← (hEO x (not_lt.1 fun h1 => ?_)).self_of_nhds, hx]
    have h2 := hre x h1.le
    norm_num [hx] at h2
  · have h2 := H.re_neg x h1.le
    norm_num [hx] at h2

end FurtherProofs.PropertyP

end
