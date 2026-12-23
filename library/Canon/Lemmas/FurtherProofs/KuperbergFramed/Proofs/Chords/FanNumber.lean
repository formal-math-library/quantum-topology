/-
The framing number of two framings with fans over the same discs.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.BentFields
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.BaseSector
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.DiscSides
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.OffDiscs
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.PinnedFields
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.PinnedReduction
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.RimNormals
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanCharts
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Discs.FanChords
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.VectorNumber

/-!
# Framings with fans over the same discs

Two framings of a closed oriented three-manifold are loosely presented on one side of a Heegaard
surface by fans which are cut along discs with the same boundary. Their first vectors are homotopic
through vector fields without zeros which stay fixed on the other side, and the number which
compares the two framings there is the one of the whole manifold.

## Main results

* `FurtherProofs.KuperbergFramed.exists_homotopy_of_isFan`: the homotopy of the first vectors.
* `FurtherProofs.KuperbergFramed.HasLooseFan.framingNumber_eq`: the framing numbers.
-/

open Set Metric Filter Function Topology Kuperberg Manifold Canon.Chartwise Manifold3.KKT
open IsPresentedFraming (IsFan fanVelocity)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {h : M → ℝ}
  {σ : ℝ} {g : ℕ} {γ : Fin g → Circle → M} {χ Θ Θ' : EuclideanSpace ℝ (Fin 3) → M}
  {E F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The first vector of a framing with a fan nowhere points against the fan. -/
theorem ne_smul_of_isFan {B S : Set M} {e : EuclideanSpace ℝ (Fin 3) → M} (hσ : σ = 1 ∨ σ = -1)
    (hΘ : IsFan G B S γ σ e Θ) {W : M → VecThree}
    (hW : ∀ v, 0 < σ * v 2 → ∃ c : ℝ, 0 < c ∧ W (Θ v) = (c * σ) • fanVelocity E Θ v) {q : M}
    (hq : q ∈ Θ '' {v | 0 < σ * v 2}) {c : ℝ} (hc : 0 ≤ c) :
    (E q).symm (G q (EuclideanSpace.single 0 1)) ≠ c • W q := by
  obtain ⟨v, hv, rfl⟩ := hq
  obtain ⟨d, hd, hdW⟩ := hW v hv
  intro h
  have h1 : G (Θ v) (EuclideanSpace.single 0 1) =
      (c * (d * σ)) • mfderiv (𝓡 3) (𝓡 3) Θ v (EuclideanSpace.single 2 1) := by
    have h2 := congrArg (E (Θ v)) h
    rw [LinearEquiv.apply_symm_apply, hdW, smul_smul, map_smul] at h2
    exact h2.trans (congrArg _ ((E (Θ v)).apply_symm_apply _))
  have h3 : EuclideanSpace.single 0 1 = (c * (d * σ)) • fanVelocity G Θ v := by
    have h4 := congrArg (G (Θ v)).symm h1
    rwa [LinearEquiv.symm_apply_apply, map_smul] at h4
  have h5 := hΘ.2.2.2.2.2.2.1 v hv
  have h6 : (1 : ℝ) = c * d * (σ * fanVelocity G Θ v 0) := by
    have h7 := congrArg (fun w : VecThree => w 0) h3
    simp only [PiLp.single_apply, if_true, PiLp.smul_apply, smul_eq_mul] at h7
    linarith
  have h8 : (1 : ℝ) = c * d * ‖fanVelocity G Θ v‖ := by
    have h9 := congrArg norm h3
    rw [PiLp.norm_single, norm_one, norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg hc, abs_of_pos hd] at h9
    rcases hσ with rfl | rfl <;> simpa [mul_assoc] using h9
  have h10 : 0 < c * d := by
    rcases hc.eq_or_lt with rfl | hc
    · simp at h8
    · positivity
  have h11 := mul_lt_mul_of_pos_left h5 h10
  linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- The side without the discs abuts on the inner points of the discs from both sides. -/
theorem neBot_discSide [T2Space M] {k : M → ℝ} {e : Fin g → OpenPartialHomeomorph (ℂ × ℝ) M}
    (he : ∀ j, IsMeridianChart k (e j))
    (hd : Pairwise fun i j => Disjoint (meridianDisc (e i)) (meridianDisc (e j))) {U : Set M}
    (hU : U = ({p | 0 ≤ k p} \ {p | k p ≤ 0}) \ ⋃ j, meridianDisc (e j)) (j : Fin g) {z : ℂ}
    (hz : ‖z‖ < 1) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) :
    (𝓝[{q | q ∈ U ∧ 0 < ε * ((e j).symm q).2}] (e j (z, 0))).NeBot := by
  have hzD : (z, (0 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) :=
    ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
  have hzs := (he j).disc_subset hzD
  have h1 : Tendsto (fun s : ℝ => (z, ε * s)) (𝓝[>] 0) (𝓝 (z, 0)) := by
    have h2 : Continuous fun s : ℝ => (z, ε * s) := by fun_prop
    simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
    (((e j).continuousAt hzs).tendsto.comp h1) ?_)
  filter_upwards [h1.eventually ((e j).open_source.mem_nhds hzs),
    (((e j).continuousAt hzs).tendsto.comp h1).eventually
      (eventually_mem_iff_of_mem_meridianDisc he hd hU (mem_image_of_mem (e j) hzD)),
    self_mem_nhdsWithin] with s hs hsU (hs0 : 0 < s)
  have h3 : 0 < ε * (ε * s) := by rcases hε with rfl | rfl <;> simpa using hs0
  have h4 : (e j).symm (e j (z, ε * s)) = (z, ε * s) := (e j).left_inv hs
  refine ⟨hsU.2 ⟨((he j).pos_iff _ hs).2 hz, ?_⟩, ?_⟩
  · rw [comp_apply, h4]
    exact fun h => h3.ne' (by rw [show ε * s = 0 from h, mul_zero])
  · rw [comp_apply, h4]
    exact h3

/-- **A homotopy between the first vectors of two framings with fans over the same discs**, if they
are joined on the surface by a path of pinned framings. -/
theorem exists_homotopy_of_isFan [T2Space M] [CompactSpace M] (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z) {δ : ℝ} (hδ : 0 < δ)
    {L : unitInterval → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
    (hL : Continuous fun q : (unitInterval × M) × EuclideanSpace ℝ (Fin 3) =>
      (⟨q.1.2, L q.1.1 q.1.2 q.2⟩ : TangentBundle (𝓡 3) M))
    (hLp : ∀ t, IsFraming o (L t) ∧ IsSidePinned h σ γ χ δ (L t)) (hG : IsFraming o G)
    (hLG : ∀ p, σ * h p ≤ 0 ∨ p ∈ χ '' startBall σ → L 1 p = G p)
    (hΘ : IsFan (L 0) {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ
      (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ)
    (hΘ' : IsFan G {p | 0 ≤ σ * h p} {p | σ * h p ≤ 0} γ σ (fun q => χ (!₂[0, σ / 2, 0] + q)) Θ')
    (hΘΘ : Θ '' {v | 0 < σ * v 2} = Θ' '' {v | 0 < σ * v 2}) :
    ∃ b : unitInterval × M → VecThree, Continuous b ∧ (∀ z, b z ≠ 0) ∧
      (∀ p, L 0 p (EuclideanSpace.single 0 1) = L 0 p (b (0, p))) ∧
      ∀ p, G p (EuclideanSpace.single 0 1) = L 0 p (b (1, p)) := by
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hE := (hLp 0).1
  obtain ⟨e, he, hrim, hd, hA, hU⟩ := exists_fanCharts hσ hE hh hreg hχ hoff hΘ
  have hU' := hΘΘ ▸ hU
  let U : Set M := Θ '' {v | 0 < σ * v 2}
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p => σ * h p := contMDiff_const.mul hh
  -- the circles
  have hγ : ∀ j, IsEmbedding (γ j) := fun j => by
    obtain ⟨-, -, -, -, ⟨d, hd, -⟩, -⟩ := id hΘ
    obtain ⟨hdj, -, -, hdγ, -⟩ := hd j
    let ι : Circle → closedBall (0 : ℂ) 1 := fun z => ⟨z, mem_closedBall_zero_iff.2 z.norm_coe.le⟩
    have h1 : γ j = d j ∘ ι := funext fun z => (hdγ (ι z) z rfl).symm
    have h2 : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
    have h3 : Injective ι := fun z w h => Subtype.ext (congrArg (fun y : closedBall (0 : ℂ) 1 =>
      (y : ℂ)) h)
    exact h1 ▸ hdj.comp (h2.isClosedEmbedding h3).isEmbedding
  have hγ0 : ∀ j z, h (γ j z) = 0 := fun j z => by
    obtain ⟨p, hp, hpz⟩ := (hrim j).superset (mem_range_self z)
    have h1 := ((he j).eq_zero_iff p ((he j).disc_subset ⟨sphere_subset_closedBall hp.1, hp.2⟩)).2
      (mem_sphere_zero_iff_norm.1 hp.1)
    exact hpz ▸ (mul_eq_zero.1 h1).resolve_left hσ0
  have hu : ∀ j, ∃ u : Circle, e j (u, 0) = γ j 1 := fun j => by
    obtain ⟨p, hp, hp1⟩ := (hrim j).superset (mem_range_self 1)
    have h1 : p = (p.1, 0) := Prod.ext rfl hp.2
    exact ⟨⟨p.1, hp.1⟩, (congrArg (e j) h1).symm.trans hp1⟩
  choose u hu using hu
  -- the chords between the fans
  obtain ⟨V, hV, hV0, hVΘ, hVΘ', hVfar, hVS, hVD, hVu⟩ := exists_fanChords hσ hE hE hG hh hreg hχ
    hoff hΘ hΘ' hΘΘ.symm he hrim hd hU
  -- the first vector at the end of the path
  let x : M → VecThree := fun p => (L 1 p).symm (G p (EuclideanSpace.single 0 1))
  have hx : Continuous x :=
    (hLp 1).1.continuous_symm.comp (hG.1.comp (Continuous.prodMk_left (EuclideanSpace.single 0 1)))
  have hx1 : ∀ p, σ * h p ≤ 0 ∨ p ∈ χ '' startBall σ → x p = EuclideanSpace.single 0 1 :=
    fun p hp => by
      simp only [x, hLG p hp, LinearEquiv.symm_apply_apply]
  have hLGS : ∀ p, h p = 0 → L 1 p = G p := fun p hp => hLG p (.inl (by rw [hp, mul_zero]))
  have hn1 : ∀ p, h p = 0 → normalSeen (L 0) (L 1) (fun p => σ * h p) p =
      normalSeen (L 0) G (fun p => σ * h p) p := fun p hp => by
    have h1 : gradVec (L 1) (fun p => σ * h p) p = gradVec G (fun p => σ * h p) p := by
      ext i
      rw [gradVec_apply, gradVec_apply, frameGradient, frameGradient, hLGS p hp]
    rw [normalSeen, normalSeen, h1, hLGS p hp]
  have hez : ∀ j z, ‖z‖ = 1 → h (e j (z, 0)) = 0 := fun j z hz => by
    obtain ⟨w, hw⟩ := (hrim j).subset (mem_image_of_mem (e j)
      (⟨mem_sphere_zero_iff_norm.2 hz, rfl⟩ : (z, (0 : ℝ)) ∈ sphere (0 : ℂ) 1 ×ˢ ({0} : Set ℝ)))
    exact hw ▸ hγ0 j w
  -- the fields near the base points
  choose a₁ ha₁ ha₁γ using exists_fan_sector hσ hE hE hh hreg hχ hoff hΘ he hrim hd hU
    (W := fun q => V (0, q)) hVΘ
  choose a₂ ha₂ ha₂γ using exists_fan_sector hσ hE hG hh hreg hχ hoff hΘ' he hrim hd hU'
    (W := fun q => V (1, q)) hVΘ'
  let a₀ : unitInterval → Fin g → M → VecThree := fun t => if t = 0 then a₁ else a₂
  have ha00 : a₀ 0 = a₁ := if_pos rfl
  have ha01 : a₀ 1 = a₂ := if_neg one_ne_zero
  -- the path of the first vectors and the normals
  obtain ⟨b, N, a, hb, hN, ha, hb0, hb1, hbne, hNn, hN01, hND, hbS, hbu, hp₀, hau⟩ :=
    exists_pinned_fields hσ hE hh hreg hχ hγ he hrim hd hA hδ hL hLp hx hx1
      (by
        rintro t (rfl | rfl) j z hz
        · exact inner_normalSeen_rim hσ hE hh hreg hχ hoff hΘ he hrim hd hU j hz
        · rw [hn1 _ (hez j z hz)]
          exact inner_normalSeen_rim hσ hG hh hreg hχ hoff hΘ' he hrim hd hU' j hz)
      (a₀ := a₀) (by
        rintro t (rfl | rfl) j
        · rw [ha00]
          exact ⟨(ha₁ j).mono fun q hq => ⟨hq.1, hq.2.1⟩, ha₁γ j⟩
        · rw [ha01]
          refine ⟨(ha₂ j).mono fun q hq => ⟨hq.1, hq.2.1⟩, (ha₂γ j).mono fun τ hτ => ⟨hτ.1, ?_⟩⟩
          rw [frameVelocity_congr .rfl (hLGS _ (hγ0 j _)), hLGS _ (hγ0 j _)]
          exact hτ.2)
  have hp₀0 : h (χ !₂[0, σ / 2, 0]) = 0 := by
    rw [← sign_eq_zero_iff, hχ.2.2.2]
    simp
  let S : Set M := {p | h p = 0}
  let P : Set M := insert (χ !₂[0, σ / 2, 0]) (range fun j => γ j 1)
  have hSP : ∀ p ∈ S \ P, h p = 0 ∧ p ≠ χ !₂[0, σ / 2, 0] ∧ ∀ j, p ≠ γ j 1 := fun p hp =>
    ⟨hp.1, fun h => hp.2 (.inl h), fun j h => hp.2 (.inr ⟨j, h.symm⟩)⟩
  have hUS : Disjoint U S := by
    refine disjoint_left.2 fun q hq (hq0 : h q = 0) => ?_
    exact (hU.subset hq).1.2 (by simp [hq0])
  have hmet := Manifold.metrizableSpace (𝓡 3) M
  have hst : ∀ j, ∀ q ∈ (e j).target, ContinuousAt (gradVec (L 0) fun q => ((e j).symm q).2) q :=
    fun j q hq => continuousAt_gradVec hE ((contMDiffAt_symm_snd (he j) hq).of_le (by simp))
  have het : ∀ j z, ‖z‖ ≤ 1 → e j (z, 0) ∈ (e j).target := fun j z hz =>
    (e j).map_source ((he j).disc_subset ⟨mem_closedBall_zero_iff.2 hz, rfl⟩)
  have key := exists_bent_fields (E := VecThree) (e := e)
    (U := U) (S := S) (P := P) (u := fun j => (u j : ℂ)) (V := V) (N := N)
    (η := fun q => σ • innerSL ℝ (gradVec (L 0) h q))
    (ξ := fun j q => innerSL ℝ (gradVec (L 0) (fun q => ((e j).symm q).2) q))
    (fun j => (he j).disc_subset) hd (isClosed_eq hh.continuous continuous_const) hUS ?_ ?_
    (fun j => (u j).norm_coe) ((finite_range _).insert _) ?_ ?_ ?_ ?_ hV hV0 ?_ ?_ ?_ hN ?_ hND
    ?_ ?_ ?_
  · obtain ⟨V', hV', hV'1, hV'01, hV'S, hV'D, hV'u, hV'p⟩ := key
    -- the first vectors do not point against the fans
    have hbV : ∀ t, t = 0 ∨ t = 1 → ∀ q ∈ U, ∀ c : ℝ, 0 ≤ c → b (t, q) ≠ c • V (t, q) := by
      rintro t (rfl | rfl) q hq c hc
      · rw [hb0]
        exact ne_smul_of_isFan hσ hΘ (W := fun q => V (0, q)) hVΘ hq hc
      · rw [hb1, LinearEquiv.apply_symm_apply]
        exact ne_smul_of_isFan hσ hΘ' (W := fun q => V (1, q)) hVΘ' (hΘΘ ▸ hq) hc
    have hsm : ∀ p, σ * h p = 0 → h p = 0 := fun p hp => (mul_eq_zero.1 hp).resolve_left hσ0
    have key2 := exists_homotopy_off_discs (u := u) (a := a) (V := V')
      (p₀ := χ !₂[0, σ / 2, 0]) hk hE he hd hU ?_ hb hN ha hbne ?_ hND ?_ ?_ ?_ hV' hV'1 ?_ ?_ ?_ ?_
      ?_ ?_
    · obtain ⟨b', hb', hb'0, hb'1⟩ := key2
      refine ⟨b', hb', hb'0, fun p => ?_, fun p => ?_⟩
      · rw [hb'1 0 (.inl rfl), hb0, LinearEquiv.apply_symm_apply]
      · rw [hb'1 1 (.inr rfl), hb1, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    · exact fun j => disjoint_left.1 (hA j) (mem_image_of_mem χ (mem_closedBall_self (by norm_num)))
    · intro t p hp
      rw [gradVec_const_mul _ (hh.mdifferentiableAt (by simp)), real_inner_smul_left]
      exact (hNn t p (hsm p hp)).2
    · intro t p hp hpu hpp
      exact hbS t p (hsm p hp) (fun j => hu j ▸ hpu j) hpp
    · exact fun t j => hu j ▸ hbu t j
    · intro j
      rw [hu, hrim]
      exact (hau j).mono fun p hp t => ⟨(hp t).1, (hp t).2.2⟩
    · intro t p hp hpu hpp
      refine hV'S t p ⟨hsm p hp, ?_⟩
      rintro (h1 | ⟨j, h1⟩)
      exacts [hpp h1, hpu j (h1.symm.trans (hu j).symm)]
    · -- the limits at the discs
      intro t j z hz ε hε
      obtain ⟨v, hv, hv1⟩ := hV'D t j z hz ε hε
      refine ⟨v, hv, hv1, fun ht => ?_⟩
      have hne := neBot_discSide he hd hU j hz hε
      have h1 : Tendsto (fun q => ‖V (t, q)‖⁻¹ • V (t, q))
          (𝓝[{q | q ∈ U ∧ 0 < ε * ((e j).symm q).2}] (e j (z, 0))) (𝓝 v) := by
        have h2 : Tendsto (fun q : M => (t, q)) (𝓝[{q | q ∈ U ∧ 0 < ε * ((e j).symm q).2}]
            (e j (z, 0))) (𝓝[{q | q.2 ∈ U ∧ 0 < ε * ((e j).symm q.2).2}] (t, e j (z, 0))) :=
          tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_right t).continuousWithinAt,
            self_mem_nhdsWithin⟩
        refine (hv.comp h2).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with q hq using hV'01 t ht q hq.1
      rcases ht with rfl | rfl
      · obtain ⟨v', hv', hv'1⟩ := exists_tendsto_fan_disc hσ hE hE hh hχ hΘ he hd hU
          (W := fun q => V (0, q)) hVΘ j hz hε
        rw [tendsto_nhds_unique h1 hv', hb0]
        exact hv'1
      · obtain ⟨v', hv', hv'1⟩ := exists_tendsto_fan_disc hσ hE hG hh hχ hΘ' he hd hU'
          (W := fun q => V (1, q)) hVΘ' j hz hε
        rw [← hΘΘ] at hv'
        rw [tendsto_nhds_unique h1 hv', hb1, LinearEquiv.apply_symm_apply]
        exact hv'1
    · exact hV'u
    · intro t ht q hq c hc
      rw [hV'01 t ht q hq, smul_smul]
      exact hbV t ht q hq _ (by positivity)
    · -- the ends, near the base points
      intro j
      rw [hu]
      filter_upwards [hau j, ha₁ j, ha₂ j] with q hq hq1 hq2 hqU t ht c d hc hd
      obtain ⟨c', hc', haq⟩ := (hq t).2.1 ht
      rw [hV'01 t ht q hqU, smul_smul, haq, smul_smul]
      have h1 : 0 ≤ c * ‖V (t, q)‖⁻¹ := by positivity
      have h2 : 0 ≤ d * c' * ((e j).symm q).2 := by nlinarith
      rcases ht with rfl | rfl
      · rw [hb0, ha00]
        exact hq1.2.2 hqU _ _ h1 h2
      · rw [hb1, LinearEquiv.apply_symm_apply, ha01]
        exact hq2.2.2 (hΘΘ ▸ hqU) _ _ h1 h2
    · -- near the point where the fans start
      have h0 : ∀ j, χ !₂[0, σ / 2, 0] ≠ e j (u j, 0) := fun j hj => hoff _
        (norm_le_one_of_mem_startBall hσ (mem_closedBall_self (by norm_num))) j 1 (hj.trans (hu j))
      filter_upwards [hp₀, hV'p _ (.inl rfl) h0] with q hq hqV hqU t c hc hbc
      obtain ⟨c₁, hc₁, h1⟩ := (hq t).2
      obtain ⟨c₂, hc₂, h2⟩ := hqV hqU t
      refine hbV 0 (.inl rfl) q hqU (c₁⁻¹ * (c * c₂)) (by positivity) ?_
      rw [mul_smul, mul_smul, ← h2, ← hbc, h1, smul_smul, inv_mul_cancel₀ hc₁.ne', one_smul]
  · -- the equations of the discs
    intro j
    refine eventually_nhdsSet_iff_forall.2 fun q hq => ?_
    filter_upwards [eventually_mem_iff_of_mem_meridianDisc he hd hU hq] with p hp hpU
    exact (hp.1 hpU).2
  · intro j z hz
    have h1 := (he j).eq_zero_iff (z, 0) ((he j).disc_subset ⟨mem_closedBall_zero_iff.2 hz, rfl⟩)
    rw [← h1]
    exact ⟨fun h1 => by rw [show h (e j (z, 0)) = 0 from h1, mul_zero],
      fun h1 => (mul_eq_zero.1 h1).resolve_left hσ0⟩
  · rintro p (rfl | ⟨j, rfl⟩)
    exacts [hp₀0, hγ0 j 1]
  · exact ((innerSL ℝ).continuous.comp (continuous_gradVec hE hh)).const_smul σ
  · exact fun j q hq => ((innerSL ℝ).continuous.continuousAt.comp (hst j q hq)).continuousWithinAt
  · intro j z hz h
    refine gradVec_ne_zero (F := L 0) (mfderiv_symm_snd_ne_zero (he j) (het j z hz)) ?_
    exact inner_self_eq_zero.1 (congrArg (fun l : VecThree →L[ℝ] ℝ => l _) h)
  · -- near the surface
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hSP p hp
    exact hVS p h1 h2 h3
  · -- near the inner points of the discs
    intro j z hz
    have hz1 : (z, (0 : ℝ)) ∈ closedBall (0 : ℂ) 1 ×ˢ ({0} : Set ℝ) :=
      ⟨mem_closedBall_zero_iff.2 hz.le, rfl⟩
    exact hVD j _ (mem_image_of_mem _ hz1) (((he j).pos_iff _ ((he j).disc_subset hz1)).2 hz)
  · -- near the base points
    intro j c hc
    obtain ⟨C, hC⟩ := hVu j
    rw [hu]
    have h1 : Tendsto (fun q => C * |((e j).symm q).2|) (𝓝 (γ j 1)) (𝓝 0) := by
      have h2 : ContinuousAt (fun q => C * |((e j).symm q).2|) (γ j 1) :=
        continuousAt_const.mul (continuous_snd.continuousAt.comp
          ((e j).symm.continuousAt (hu j ▸ het j (u j) (u j).norm_coe.le))).abs
      have h3 : (e j).symm (γ j 1) = ((u j : ℂ), 0) := by
        rw [← hu]
        exact (e j).left_inv ((he j).disc_subset ⟨mem_closedBall_zero_iff.2 (u j).norm_coe.le, rfl⟩)
      simpa [ContinuousAt, h3] using h2
    filter_upwards [hC, h1.eventually (gt_mem_nhds hc)] with q hq hqc hqU t
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hq hqU t)
    have h4 := mul_le_mul_of_nonneg_right hqc.le (abs_nonneg ((e j).symm q).2)
    rw [← sq_abs]
    linarith
  · exact fun t p hp => hNn t p hp
  · -- the ends, at the surface
    rintro t (rfl | rfl) p hp
    · obtain ⟨h1, h2, h3⟩ := hSP p hp
      rw [hN01 0 (.inl rfl) p h1]
      exact tendsto_fan_surface hσ hE hE hh hreg hχ hΘ (W := fun q => V (0, q)) hVΘ h1 h2 h3
    · obtain ⟨h1, h2, h3⟩ := hSP p hp
      rw [hN01 1 (.inr rfl) p h1, hn1 p h1, show U = Θ' '' {v | 0 < σ * v 2} from hΘΘ]
      exact tendsto_fan_surface hσ hE hG hh hreg hχ hΘ' (W := fun q => V (1, q)) hVΘ' h1 h2 h3
  · -- the ends, at the discs
    rintro t (rfl | rfl) j z hz ε hε
    · obtain ⟨v, hv, -⟩ := exists_tendsto_fan_disc hσ hE hE hh hχ hΘ he hd hU
        (W := fun q => V (0, q)) hVΘ j hz hε
      exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := exists_tendsto_fan_disc hσ hE hG hh hχ hΘ' he hd hU'
        (W := fun q => V (1, q)) hVΘ' j hz hε
      rw [← hΘΘ] at hv
      exact ⟨v, hv⟩
  · -- near the point where the fans start
    intro p hp hpu
    have hpp : p = χ !₂[0, σ / 2, 0] := hp.resolve_right fun ⟨j, hj⟩ => hpu j (hj ▸ (hu j).symm)
    subst hpp
    have h1 : χ '' startBall σ ∈ 𝓝 (χ !₂[0, σ / 2, 0]) :=
      (hχ.2.2.1.isLocalDiffeomorph hχ.1).isLocalHomeomorph.isOpenMap.image_mem_nhds
        (closedBall_mem_nhds _ (by norm_num))
    filter_upwards [hp₀, h1] with q hq hqA t
    refine ⟨(hq t).1, fun hqU => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hqA
    obtain ⟨v, hv, hv2, hvw⟩ := exists_apply_eq_of_mem_startBall hσ hχ.2.2.2 hΘ.2.2.2.2.2.1 hw
      (not_le.1 (hU.subset hqU).1.2)
    obtain ⟨c, hc, hcV⟩ := hVfar t v hv hv2
    obtain ⟨c', hc', hcV'⟩ := hVfar 0 v hv hv2
    refine ⟨c / c', div_pos hc hc', ?_⟩
    rw [← hvw, hcV, hcV', smul_smul, ← mul_assoc, div_mul_cancel₀ _ hc'.ne']

/-- **The number of a framing with a fan up to homotopy** on one side of a surface depends on the
framing on the other side only. -/
theorem HasLooseFan.framingNumber_eq [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    (hF : HasLooseFan o h σ γ χ F) (hG : HasLooseFan o h σ γ χ G) (hσ : σ = 1 ∨ σ = -1)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0)
    (hχ : IsSurfaceChart o h χ) (hoff : ∀ v, ‖v‖ ≤ 1 → ∀ j z, χ v ≠ γ j z)
    (hFG : ∀ p, σ * h p ≤ 0 → G p = F p) (hball : ∀ v ∈ startBall σ, G (χ v) = F (χ v)) {p q : ℝ}
    (hp : HasFramingNumber o F p) (hq : HasFramingNumber o G q) : p = q := by
  have : Nonempty M := ⟨χ 0⟩
  obtain ⟨G', Θ, Θ', δ, L, hFL, hGG', hδ, hL, hLp, hG', hLG, hΘ, hΘ', hΘΘ⟩ :=
    hF.exists_pinned_path hG hσ hh hreg hχ hoff hFG hball
  obtain ⟨b, hb, hb0, hb1, hb2⟩ := exists_homotopy_of_isFan hσ hh hreg hχ hoff hδ hL hLp hG' hLG hΘ
    hΘ' hΘΘ
  exact (hFL p hp).eq_of_homotopic_vector (hGG' q hq) (hLp 0).1 hb hb0 hb1 hb2

end FurtherProofs.KuperbergFramed
