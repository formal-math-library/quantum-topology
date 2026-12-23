/-
Nested spheres off a family.
-/
import Canon.Bridge.Proofs.KneserMilnor.Bound
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.BallMoves
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Systems.Split
import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart

/-!
# Nested spheres

Two spheres off a family with a ball picture: the inner one has any given faces on one side, the
outer one these and one more.

## Main results

* `HandleCalculus.Calculus.exists_nested`: the two spheres.
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff
open Canon (SphereThree)

noncomputable section

namespace HandleCalculus.Calculus

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- A collared round sphere of radius `r`, thin, with the outside upwards. -/
private theorem exists_roundChart {r : ℝ} (hr : 0 < r) :
    ∃ d : S2 × ℝ → E3, IsSphereChart d ∧ (∀ v t, 9 / 10 * r < ‖d (v, t)‖ ∧ ‖d (v, t)‖ < 6 / 5 * r) ∧
      (∀ v, d (v, 0) = r • (v : E3)) ∧
      ∀ v t, (t < 0 → ‖d (v, t)‖ < r) ∧ (0 < t → r < ‖d (v, t)‖) := by
  have hP : IsSphereChart fun q : S2 × ℝ => Real.exp q.2 • (q.1 : E3) :=
    ⟨KneserMilnor.isLocalDiffeomorph_radial, fun q q' h => by
      have hn : q.2 = q'.2 := by
        have := congrArg norm h
        simpa [norm_smul] using this
      exact Prod.ext (Subtype.ext (smul_right_injective E3 (Real.exp_pos q.2).ne'
        (h.trans (by rw [hn])))) hn⟩
  obtain ⟨d, hd, hd0, hdr, hds⟩ := hP.exists_squeeze (Real.log r) (show (0 : ℝ) < 1 / 20 by norm_num)
  refine ⟨d, hd, fun v t => ?_, fun v => ?_, fun v t => ?_⟩
  · obtain ⟨⟨w, s⟩, ⟨-, hs⟩, hse⟩ := hdr (mem_range_self (v, t))
    have hnorm : ‖d (v, t)‖ = r * Real.exp (s - Real.log r) := by
      rw [← hse, Real.exp_sub, Real.exp_log hr]
      simp only [norm_smul, mem_sphere_zero_iff_norm.1 w.2, mul_one,
        Real.norm_of_nonneg (Real.exp_pos s).le]
      field_simp
    have h1 : Real.exp (s - Real.log r) < 6 / 5 := by
      have := Real.add_one_le_exp (-(1 / 20 : ℝ))
      have h20 : Real.exp (1 / 20 : ℝ) * Real.exp (-(1 / 20)) = 1 := by
        rw [← Real.exp_add]; simp
      have hlt : Real.exp (s - Real.log r) < Real.exp (1 / 20) :=
        Real.exp_lt_exp.2 (by linarith [hs.2])
      nlinarith [Real.exp_pos (1 / 20 : ℝ)]
    have h2 : 9 / 10 < Real.exp (s - Real.log r) := by
      linarith [Real.add_one_le_exp (s - Real.log r), hs.1]
    rw [hnorm]
    constructor <;> nlinarith
  · rw [hd0]
    simp [Real.exp_log hr]
  · obtain ⟨s, hs, hsp, hsn⟩ := hds v t
    rw [hs]
    simp only [norm_smul, mem_sphere_zero_iff_norm.1 v.2, mul_one,
      Real.norm_of_nonneg (Real.exp_pos s).le]
    exact ⟨fun h => (Real.exp_lt_exp.2 (hsn h)).trans_eq (Real.exp_log hr),
      fun h => (Real.exp_log hr).symm.trans_lt (Real.exp_lt_exp.2 (hsp h))⟩

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {k : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) N} {c : Fin k → S2 × ℝ → N} {ι : N → SphereThree}
  {e : Fin k × Bool → E3 → SphereThree}

/-- A round sphere of a copy of space in the picture, off the balls, pulled back to the
manifold. -/
private theorem exists_pulledSphere [Nonempty N] (hc : IsSphereFamily c)
    (hι : IsBallPicture o c ι e) {F : E3 → SphereThree}
    (hF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F) (hFi : Injective F) {a : Fin k × Bool → ℝ} {ε : ℝ}
    (hball : ∀ q, e q '' closedBall 0 (1 / 2) ⊆ F '' {w | |‖w‖ - a q| < ε}) {r : ℝ} (hr : 0 < r)
    {J : Set (Fin k × Bool)} (hJ : ∀ q ∈ J, a q + ε ≤ 9 / 10 * r)
    (hJ' : ∀ q ∉ J, 6 / 5 * r ≤ a q - ε) :
    ∃ cY : S2 × ℝ → N, IsSphereChart cY ∧ (∀ l, Disjoint (core cY) (core (c l))) ∧
      ι '' core cY = F '' sphere 0 r ∧
      IsCut c (core cY) J ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' (F '' ball 0 r))
        ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' (F '' closedBall 0 r)ᶜ) ∧
      core cY ⊆ closure ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' (F '' ball 0 r)) ∧
      core cY ⊆ closure ((⋃ l, core (c l))ᶜ ∩ ι ⁻¹' (F '' closedBall 0 r)ᶜ) := by
  set C := (⋃ l, core (c l))ᶜ
  obtain ⟨d, hd, hdn, hd0, hds⟩ := exists_roundChart hr
  have himg : ∀ v t, F (d (v, t)) ∈ ι '' C := fun v t => by
    rw [hι.image_eq]
    intro hmem
    obtain ⟨q, hq⟩ := mem_iUnion.1 hmem
    obtain ⟨w, (hw : |‖w‖ - a q| < ε), hwe⟩ := hball q hq
    obtain rfl : w = d (v, t) := hFi hwe
    obtain ⟨h1, h2⟩ := abs_lt.1 hw
    obtain ⟨h3, h4⟩ := hdn v t
    by_cases hqJ : q ∈ J
    · linarith [hJ q hqJ]
    · linarith [hJ' q hqJ]
  set cY : S2 × ℝ → N := fun q => invFunOn ι C (F (d q))
  have hY : ∀ q, cY q ∈ C ∧ ι (cY q) = F (d q) := fun q =>
    ⟨invFunOn_mem (himg q.1 q.2), invFunOn_eq (himg q.1 q.2)⟩
  have hcY : IsSphereChart cY :=
    hd.comp (f := invFunOn ι C ∘ F) (U := F ⁻¹' (ι '' C))
      (fun x hx y hy h => hFi ((invFunOn_eq hx).symm.trans ((congrArg ι h).trans (invFunOn_eq hy))))
      (fun w hw => by obtain ⟨⟨v, t⟩, rfl⟩ := hw; exact himg v t) (fun w hw => by
        obtain ⟨x, hx, hxw⟩ := hw
        refine IsLocalDiffeomorphAt.comp _ _ (hF w) ?_
        rw [← hxw]
        exact isLocalDiffeomorphAt_invFunOn hc.isOpen_compl hι.injOn hx
          (hι.isLocalDiffeomorphAt x hx))
  have hcore : ι '' core cY = F '' sphere 0 r := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      rw [(hY (v, 0)).2, hd0]
      exact mem_image_of_mem _ (by simp [norm_smul, abs_of_pos hr])
    · rintro _ ⟨w, hw, rfl⟩
      have hw' : r⁻¹ • w ∈ sphere (0 : E3) 1 := by
        simp [norm_smul, mem_sphere_zero_iff_norm.1 hw, abs_of_pos hr, hr.ne']
      refine ⟨_, mem_core cY ⟨r⁻¹ • w, hw'⟩, ?_⟩
      rw [(hY _).2, hd0, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hdisj : ∀ l, Disjoint (core cY) (core (c l)) := fun l => disjoint_left.2 fun x hx hx' => by
    obtain ⟨v, rfl⟩ := hx
    exact (hY (v, 0)).1 (mem_iUnion.2 ⟨l, hx'⟩)
  have hFo : IsOpenEmbedding F :=
    .of_continuous_injective_isOpenMap hF.contMDiff.continuous hFi hF.isLocalHomeomorph.isOpenMap
  have hsides : AreSides (ι '' core cY) (F '' ball 0 r) (F '' closedBall 0 r)ᶜ :=
    hcore ▸ areSides_of_ball hFo r
  refine ⟨cY, hcY, hdisj, hcore, isCut_of_areSides hc hι (fun x hx => ?_) hsides ?_ ?_, ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := hx
    exact (hY (v, 0)).1
  · intro q hq y hy
    obtain ⟨w, (hw : |‖w‖ - a q| < ε), rfl⟩ := hball q hy
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 (by linarith [(abs_lt.1 hw).2, hJ q hq]))
  · rintro q hq y hy ⟨w', hw', hwe'⟩
    obtain ⟨w, (hw : |‖w‖ - a q| < ε), rfl⟩ := hball q hy
    rw [hFi hwe', mem_closedBall_zero_iff] at hw'
    linarith [(abs_lt.1 hw).1, hJ' q hq]
  · rintro _ ⟨v, rfl⟩
    refine mem_closure_of_tendsto (b := 𝓝[<] (0 : ℝ)) (f := fun t => cY (v, t))
      (((hcY.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)).tendsto' 0 _
        rfl).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨(hY _).1, ?_⟩
    rw [mem_preimage]
    rw [(hY _).2]
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 ((hds v t).1 ht))
  · rintro _ ⟨v, rfl⟩
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun t => cY (v, t))
      (((hcY.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)).tendsto' 0 _
        rfl).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    refine ⟨(hY _).1, ?_⟩
    rw [mem_preimage]
    rw [(hY _).2]
    rintro ⟨w, hw, hwe⟩
    rw [hFi hwe, mem_closedBall_zero_iff] at hw
    linarith [(hds v t).2 ht]

/-- **Nested spheres.** An inner sphere with the faces in `J` inside, and an outer one with one
more face. -/
theorem exists_nested (hc : IsSphereFamily c) (hι : IsBallPicture o c ι e)
    {J : Set (Fin k × Bool)} {p : Fin k × Bool} (hp : p ∉ J) :
    ∃ (cY cX : S2 × ℝ → N) (U' V' U V : Set N), IsSphereChart cY ∧ IsSphereChart cX ∧
      (∀ l, Disjoint (core cY) (core (c l))) ∧ (∀ l, Disjoint (core cX) (core (c l))) ∧
      IsCut c (core cY) J U' V' ∧ IsCut c (core cX) (insert p J) U V ∧ U' ⊆ U ∧ core cY ⊆ U ∧
      core cY ⊆ closure U' ∧ core cY ⊆ closure V' := by
  classical
  have : Nonempty N := ⟨c p.1 (⟨EuclideanSpace.single 0 1, by simp⟩, 0)⟩
  have : IsManifold (𝓡 3) 1 SphereThree := IsManifold.of_le (n := ∞) (by simp)
  have : PreconnectedSpace SphereThree := Subtype.preconnectedSpace
    (isPreconnected_sphere (by rw [← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 1)
  obtain ⟨ι₀, hι₀, hι₀i, -⟩ := exists_puncture (e p 0)
  -- the places of the balls
  set n : Fin k × Bool → ℝ := fun q => ((Fintype.equivFin (Fin k × Bool) q : ℕ) : ℝ)
  have hn : ∀ q, 0 ≤ n q := fun q => Nat.cast_nonneg _
  have hni : ∀ q q', n q = n q' → q = q' := fun q q' h =>
    (Fintype.equivFin (Fin k × Bool)).injective (Fin.ext (Nat.cast_injective h))
  set a : Fin k × Bool → ℝ := fun q =>
    if q ∈ J then 1 / (8 + n q) else if q = p then 1 else 3 + 1 / (2 + n q)
  have hain : ∀ q ∈ J, 0 < a q ∧ a q ≤ 1 / 8 := fun q hq => by
    simp only [a, if_pos hq]
    have := hn q
    exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
  have hap : a p = 1 := by simp [a, hp]
  have haout : ∀ q ∉ J, q ≠ p → 3 < a q := fun q hq hqp => by
    simp only [a, if_neg hq, if_neg hqp]
    have := hn q
    linarith [show 0 < 1 / (2 + n q) by positivity]
  have hapos : ∀ q, 0 < a q := fun q => by
    by_cases hq : q ∈ J
    · exact (hain q hq).1
    · by_cases hqp : q = p
      · rw [hqp, hap]; norm_num
      · linarith [haout q hq hqp]
  have hai : Injective a := fun q q' h => by
    by_cases hq : q ∈ J <;> by_cases hq' : q' ∈ J
    · simp only [a, if_pos hq, if_pos hq', one_div, inv_inj] at h
      exact hni q q' (by linarith)
    · exfalso
      by_cases hqp : q' = p
      · rw [hqp, hap] at h; linarith [(hain q hq).2]
      · linarith [(hain q hq).2, haout q' hq' hqp]
    · exfalso
      by_cases hqp : q = p
      · rw [hqp, hap] at h; linarith [(hain q' hq').2]
      · linarith [(hain q' hq').2, haout q hq hqp]
    · by_cases hqp : q = p <;> by_cases hqp' : q' = p
      · rw [hqp, hqp']
      · rw [hqp, hap] at h; linarith [haout q' hq' hqp']
      · rw [hqp', hap] at h; linarith [haout q hq hqp]
      · simp only [a, if_neg hq, if_neg hq', if_neg hqp, if_neg hqp', add_right_inj, one_div,
          inv_inj] at h
        exact hni q q' h
  obtain ⟨ε, ⟨hεa, hε8⟩, hε⟩ :
      ∃ ε : ℝ, ((∀ q q', q ≠ q' → 2 * ε < |a q - a q'|) ∧ ε < 1 / 8) ∧ 0 < ε :=
    ((((eventually_all.2 fun q => eventually_all.2 fun q' =>
      eventually_imp_distrib_left.2 fun hqq => ((continuous_const.mul continuous_id).tendsto' 0 0
        (mul_zero (2 : ℝ))).eventually
          (eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 (hai.ne hqq))))).and
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 8))).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
  set z : Fin k × Bool → E3 := fun q => a q • EuclideanSpace.single 0 1
  have hz : ∀ q, ‖z q‖ = a q := fun q => by simp [z, norm_smul, abs_of_pos (hapos q)]
  set K : Fin k × Bool → E3 → SphereThree := fun q u =>
    ι₀ (OpenPartialHomeomorph.univBall (0 : E3) ε u + z q)
  have hK : ∀ q, IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (K q) := fun q u => by
    let τ : E3 ≃ₘ⟮𝓡 3, 𝓡 3⟯ E3 :=
      { toEquiv := Equiv.addRight (z q)
        contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
        contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
    show IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞
      ((ι₀ ∘ τ) ∘ OpenPartialHomeomorph.univBall (0 : E3) ε) u
    exact IsLocalDiffeomorphAt.comp _ _ (Canon.isLocalDiffeomorphAt_univBall hε u)
      (IsLocalDiffeomorphAt.comp _ _ (τ.isLocalDiffeomorph _) (hι₀ _))
  have hKi : ∀ q, Injective (K q) := fun q u v h =>
    (OpenPartialHomeomorph.univBall (0 : E3) ε).injOn
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      (add_right_cancel (hι₀i h))
  have hKr : ∀ q, range (K q) ⊆ ι₀ '' {w | |‖w‖ - a q| < ε} := by
    rintro q _ ⟨u, rfl⟩
    refine ⟨_, ?_, rfl⟩
    have hu : ‖OpenPartialHomeomorph.univBall (0 : E3) ε u‖ < ε := by
      have := (OpenPartialHomeomorph.univBall (0 : E3) ε).map_source
        (x := u) (by rw [OpenPartialHomeomorph.univBall_source]; trivial)
      rwa [OpenPartialHomeomorph.univBall_target _ hε, mem_ball_zero_iff] at this
    show |‖_ + z q‖ - a q| < ε
    rw [← hz q]
    exact (abs_norm_sub_norm_le _ _).trans_lt (by rwa [add_sub_cancel_right])
  have hKd : Pairwise fun q q' => Disjoint (range (K q)) (range (K q')) := fun q q' hqq =>
    disjoint_left.2 fun y hy hy' => by
      obtain ⟨w, hw, rfl⟩ := hKr q hy
      obtain ⟨w', hw', hwe⟩ := hKr q' hy'
      rw [hι₀i hwe] at hw'
      have h1 := hεa q q' hqq
      have h2 : |a q - a q'| ≤ |‖w‖ - a q'| + |‖w‖ - a q| := by
        rw [show a q - a q' = (‖w‖ - a q') - (‖w‖ - a q) by ring]
        exact abs_sub _ _
      linarith [show |‖w‖ - a q| < ε from hw, show |‖w‖ - a q'| < ε from hw']
  -- their orientations
  let or : Orientation ℝ E3 (Fin (finrank ℝ E3)) := (Module.finBasis ℝ _).orientation
  set P := Canon.ManifoldOrientation.ofVectorSpace or
  have hturn : ∀ q, ∃ (A : E3 ≃ₗᵢ[ℝ] E3) (o' : Canon.ManifoldOrientation (𝓡 3) SphereThree),
      Canon.PreservesOrientationAt P o' (e q) 0 ∧
      Canon.PreservesOrientationAt P o' (K q ∘ A) 0 := fun q => by
    obtain ⟨o', ho'⟩ : ∃ o' : Canon.ManifoldOrientation (𝓡 3) SphereThree,
        Canon.PreservesOrientationAt P o' (e q) 0 := by
      rcases Canon.preservesOrientationAt_or_neg (o := P)
        (o' := Canon.ManifoldOrientation.sphere 3)
        (Canon.bijective_differential (hι.isLocalDiffeomorph_ball q 0) (by simp)) with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨A, -, hA⟩ := exists_oriented_reparam o' or (hK q 0)
    exact ⟨A, o', ho', hA⟩
  choose A o' hA₁ hA₂ using hturn
  obtain ⟨g, hg, hge⟩ := exists_isIsotopicToIdIn_balls (p := or) isOpen_univ isPreconnected_univ
    hι.isLocalDiffeomorph_ball hι.injective_ball (fun _ => subset_univ _) hι.disjoint_ball
    (e' := fun q => K q ∘ A q)
    (fun q u => IsLocalDiffeomorphAt.comp _ _
      ((A q).toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph u) (hK q _))
    (fun q => (hKi q).comp (A q).injective) (fun _ => subset_univ _)
    (fun q q' hqq => (hKd hqq).mono (range_comp_subset_range _ _) (range_comp_subset_range _ _))
    (fun q => ⟨o' q, hA₁ q, hA₂ q⟩) (1 / 2)
  obtain ⟨H, rfl⟩ := hg.exists_diffeomorph
  set F : E3 → SphereThree := H.symm ∘ ι₀
  have hF : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ F := fun u =>
    IsLocalDiffeomorphAt.comp _ _ (hι₀ u) (H.symm.isLocalDiffeomorph _)
  have hball : ∀ q, e q '' closedBall 0 (1 / 2) ⊆ F '' {w | |‖w‖ - a q| < ε} := by
    rintro q _ ⟨u, hu, rfl⟩
    obtain ⟨w, hw, hwe⟩ := hKr q (mem_range_self (A q u))
    refine ⟨w, hw, ?_⟩
    show H.symm (ι₀ w) = e q u
    rw [hwe, show K q (A q u) = H (e q u) from (hge q u hu).symm, H.symm_apply_apply]
  have hFi : Injective F := H.symm.injective.comp hι₀i
  have hJin : ∀ q ∈ J, a q + ε ≤ 9 / 10 * (1 / 2) := fun q hq => by linarith [(hain q hq).2]
  have hJin' : ∀ q ∈ insert p J, a q + ε ≤ 9 / 10 * 2 := by
    rintro q (rfl | hq)
    · linarith
    · linarith [(hain q hq).2]
  have hJout : ∀ q ∉ J, 6 / 5 * (1 / 2) ≤ a q - ε := fun q hq => by
    by_cases hqp : q = p
    · rw [hqp, hap]; linarith
    · linarith [haout q hq hqp]
  have hJout' : ∀ q ∉ insert p J, 6 / 5 * 2 ≤ a q - ε := fun q hq => by
    obtain ⟨hqp, hqJ⟩ := not_or.1 hq
    linarith [haout q hqJ hqp]
  obtain ⟨cY, hcY, hdY, hY, hcutY, hclY, hclY'⟩ :=
    exists_pulledSphere hc hι hF hFi hball (by norm_num : (0 : ℝ) < 1 / 2) hJin hJout
  obtain ⟨cX, hcX, hdX, -, hcutX, -, -⟩ :=
    exists_pulledSphere hc hι hF hFi hball (by norm_num : (0 : ℝ) < 2) hJin' hJout'
  refine ⟨cY, cX, _, _, _, _, hcY, hcX, hdY, hdX, hcutY, hcutX,
    inter_subset_inter_right _ (preimage_mono (image_mono (ball_subset_ball (by norm_num)))),
    fun x hx => ⟨fun h => ?_, ?_⟩, hclY, hclY'⟩
  · obtain ⟨l, hl⟩ := mem_iUnion.1 h
    exact disjoint_left.1 (hdY l) hx hl
  · obtain ⟨w, hw, hwe⟩ := hY.subset (mem_image_of_mem ι hx)
    exact ⟨w, mem_ball_zero_iff.2 (by rw [mem_sphere_zero_iff_norm.1 hw]; norm_num), hwe⟩

end HandleCalculus.Calculus

end
