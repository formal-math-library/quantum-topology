import Canon.Lemmas.Analysis.ProductDrift
import Canon.Lemmas.Analysis.TrajectoryExtension
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Field
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FlowField
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Invariance

/-!
# The flow of a family over the cube towards a vertex

A family of manifolds with walls over the cube that is a product over the stratum has a smooth field
whose trajectories stay in the manifolds and in their walls and lead towards the vertex where all
coordinates are one.  They exist for all times, and backwards as long as they lie over the stratum.

## Main results

* `HigherFusion.FramedFamily.exists_isFlowField`: they exist.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion

open ParameterSpace (cube)
open SmoothFlow (IsTrajectory)

namespace FramedFamily

variable {P : ParameterSpace} {j : ℕ} {W : FramedFamily (P.prod (cube j))}
  {O : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ))}
  {X : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)}
  {E : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) → ℝ}
  {τ σ : (P.prod (cube j)).Points W.dim → Fin W.dim → ℝ}

variable (W) in
/-- The part of the family over a parameter, as a part of the vector space. -/
def overParam (p : P.Point) : Set ((Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)) :=
  (P.prod (cube j)).toVec '' {w ∈ W.space | w.2.1 = p}

/-- The points of the family over a parameter. -/
theorem mem_overParam_iff {p : P.Point} {z : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ)} :
    z ∈ W.overParam p ↔ z ∈ (P.prod (cube j)).toVec '' W.space ∧ z.2.1 = P.vec p := by
  constructor
  · rintro ⟨w, ⟨hw, rfl⟩, rfl⟩
    exact ⟨⟨w, hw, rfl⟩, rfl⟩
  · rintro ⟨⟨w, hw, rfl⟩, hp⟩
    exact ⟨w, ⟨hw, (P.retract_vec _).symm.trans ((congrArg P.retract hp).trans (P.retract_vec p))⟩,
      rfl⟩

/-- A field that follows the product structure over the stratum where a proper function is large has
its solutions in a compact set. -/
theorem exists_isCompact_overParam (h : W.IsProduct τ σ)
    (hX : ContinuousOn X ((P.prod (cube j)).toVec '' W.space))
    (hE : ContinuousOn E ((P.prod (cube j)).toVec '' W.space))
    (hEc : ∀ c, IsCompact {z ∈ (P.prod (cube j)).toVec '' W.space | E z ≤ c})
    (hτ : ∀ w ∈ W.space, w.2 ∈ overStratum P j →
      1 ≤ (∏ k, w.2.2 k) * (1 + E ((P.prod (cube j)).toVec w)) →
        ∃ L : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) →L[ℝ] (Fin W.dim → ℝ),
          HasFDerivWithinAt (fun z => τ ((P.prod (cube j)).ofVec z)) L
            ((P.prod (cube j)).toVec '' W.space) ((P.prod (cube j)).toVec w) ∧
              L (X ((P.prod (cube j)).toVec w)) = 0)
    {q : ℝ → Fin j → ℝ} {T : ℝ} (hq : Continuous q) (hqB : ∀ t ∈ Ioc 0 T, ∀ k, q t k ∈ Ioc 0 1)
    {w : (P.prod (cube j)).Points W.dim} (hw : w ∈ W.space) :
    ∃ K ⊆ W.overParam w.2.1, IsCompact K ∧ ∀ s ≤ T, ∀ γ : ℝ → _, γ 0 = (P.prod (cube j)).toVec w →
      ContinuousOn γ (Ico 0 s) → (∀ t ∈ Ico 0 s, γ t ∈ W.overParam w.2.1 ∧ (γ t).2.2 = q t ∧
        HasDerivWithinAt γ (X (γ t)) (Ici t) t) → ∀ t ∈ Ico 0 s, γ t ∈ K := by
  have hsub : W.overParam w.2.1 ⊆ (P.prod (cube j)).toVec '' W.space :=
    image_mono (sep_subset _ _)
  have hofVec : Continuous ((P.prod (cube j)).ofVec : (Fin W.dim → ℝ) × _ → _) :=
    continuous_fst.prodMk ((P.prod (cube j)).continuous_retract.comp' continuous_snd)
  have hθ : ContinuousOn (fun z => τ ((P.prod (cube j)).ofVec z))
      {z ∈ W.overParam w.2.1 | z.2.2 ∈ {u | ∀ k, u k ∈ Ioc 0 1}} := by
    refine h.smooth_fst.continuousOn.comp hofVec.continuousOn ?_
    rintro _ ⟨⟨w', ⟨hw', -⟩, rfl⟩, hu⟩
    rw [ParameterSpace.ofVec_toVec]
    exact ⟨hw', hu⟩
  refine ProductDrift.exists_isCompact (M := W.overParam w.2.1) (B := {u | ∀ k, u k ∈ Ioc 0 1})
    (b := fun u => ∏ k, u k) (θ := fun z => τ ((P.prod (cube j)).ofVec z))
      (σ := fun d u => (P.prod (cube j)).toVec (σ (d, w.2.1, u), w.2.1, u)) (β := fun z => z.2.2)
        (mem_image_of_mem _ ⟨hw, rfl⟩) (hX.mono hsub)
          (continuous_snd.comp' continuous_snd).continuousOn (by fun_prop)
            (fun u hu => Finset.prod_pos fun k _ => (hu k).1) (hE.mono hsub) (fun c => ?_) hq hqB hθ
              ?_ ?_ ?_ ?_
  · refine (congrArg IsCompact (Set.ext fun z => ?_)).mp ((hEc c).inter_right
      (isClosed_eq (continuous_fst.comp' continuous_snd) (continuous_const (y := P.vec w.2.1))))
    simp only [mem_inter_iff, mem_ofPred_eq, mem_overParam_iff]
    tauto
  · refine ParameterSpace.continuous_toVec.comp_continuousOn
      ((h.smooth_snd.continuousOn.comp (f := fun z : (Fin W.dim → ℝ) × (Fin j → ℝ) =>
        (z.1, w.2.1, z.2)) (by fun_prop) ?_).prodMk (by fun_prop))
    rintro ⟨_, u⟩ ⟨⟨_, ⟨⟨w', ⟨hw', hp⟩, rfl⟩, hu'⟩, rfl⟩, hu⟩
    simp only [ParameterSpace.ofVec_toVec]
    exact ⟨hp ▸ (h.fst w' hw' hu').1, hu⟩
  · rintro _ ⟨w', ⟨hw', hp⟩, rfl⟩ hu' u hu
    rw [ParameterSpace.ofVec_toVec]
    exact mem_image_of_mem _ ⟨(h.snd (τ w', w.2.1, u) (hp ▸ (h.fst w' hw' hu').1) hu).1, rfl⟩
  · rintro _ ⟨w', ⟨hw', hp⟩, rfl⟩ hu'
    rw [ParameterSpace.ofVec_toVec]
    refine congrArg (P.prod (cube j)).toVec (Prod.ext ?_ (Prod.ext hp.symm rfl))
    rw [← hp]
    exact (h.fst w' hw' hu').2.1
  · rintro _ ⟨w', ⟨hw', hp⟩, rfl⟩ hu' h1
    obtain ⟨L, hL, h0⟩ := hτ w' hw' hu' h1
    exact ⟨L, hL.mono hsub, h0⟩

/-- A field on a family of manifolds over the cube has trajectories over a part of the cube if it
follows the product structure over the stratum where a proper function is large. -/
theorem exists_isTrajectory [FiniteDimensional ℝ P.Vec] (h : W.IsProduct τ σ)
    (hO : IsOpen O) (hX : ContDiffOn ℝ ∞ X O) (hsub : ∀ w ∈ W.space, (P.prod (cube j)).toVec w ∈ O)
    (hbase : ∀ x ∈ O, (X x).2 = (0, 1 - x.2.2))
    (hmem : ∀ w ∈ W.space, ∀ R γ, γ 0 = (P.prod (cube j)).toVec w → IsTrajectory O X R γ →
      (∀ t ∈ uIcc 0 R, ∀ k, (γ t).2.2 k ∈ Icc 0 1) → ∀ t ∈ uIcc 0 R, ∃ w' ∈ W.space,
        (P.prod (cube j)).toVec w' = γ t ∧ (w' ∈ W.wall ↔ w ∈ W.wall))
    (hE : ContinuousOn E ((P.prod (cube j)).toVec '' W.space))
    (hEc : ∀ c, IsCompact {z ∈ (P.prod (cube j)).toVec '' W.space | E z ≤ c})
    (hτ : ∀ w ∈ W.space, w.2 ∈ overStratum P j →
      1 ≤ (∏ k, w.2.2 k) * (1 + E ((P.prod (cube j)).toVec w)) →
        ∃ L : (Fin W.dim → ℝ) × P.Vec × (Fin j → ℝ) →L[ℝ] (Fin W.dim → ℝ),
          HasFDerivWithinAt (fun z => τ ((P.prod (cube j)).ofVec z)) L
            ((P.prod (cube j)).toVec '' W.space) ((P.prod (cube j)).toVec w) ∧
              L (X ((P.prod (cube j)).toVec w)) = 0)
    {c T : ℝ} (hc : c * c = 1) (hT : 0 ≤ T) {U : Set (Fin j → ℝ)}
    (hU : ∀ u ∈ U, (∀ k, u k ∈ Icc 0 1) ∧
      ∀ᶠ t in 𝓝[≥] 0, 1 - Real.exp (-(c * t)) • (1 - u) ∈ U)
    {w : (P.prod (cube j)).Points W.dim} (hw : w ∈ W.space)
    (hwU : ∀ t ∈ Icc 0 T, 1 - Real.exp (-(c * t)) • (1 - w.2.2) ∈ U)
    (hwB : ∀ t ∈ Ioc 0 T, ∀ k, (1 - Real.exp (-(c * t)) • (1 - w.2.2)) k ∈ Ioc 0 1) :
    ∃ γ, γ 0 = (P.prod (cube j)).toVec w ∧ IsTrajectory O X (c * T) γ := by
  have hshort : ∀ w ∈ W.space, ∀ᶠ t in 𝓝 (0 : ℝ),
      ∃ γ, γ 0 = (P.prod (cube j)).toVec w ∧ IsTrajectory O X (c * t) γ := fun w hw => by
    obtain ⟨γ, h0, hγ⟩ := SmoothFlow.exists_isTrajectory hO hX (hsub w hw)
    have h := hγ.eventually_exists hO hX
    rw [h0] at h
    exact ((by fun_prop : Continuous fun t : ℝ => (c * t, (P.prod (cube j)).toVec w)).tendsto' 0
      (0, _) (by rw [mul_zero])).eventually h
  rcases hT.eq_or_lt with rfl | hT
  · exact (hshort w hw).self_of_nhds
  have hXM := hX.continuousOn.mono (image_subset_iff.2 hsub)
  have hMO : W.overParam w.2.1 ⊆ O := by
    rintro _ ⟨w, hw, rfl⟩
    exact hsub w hw.1
  obtain ⟨K, hKM, hK, hKw⟩ := exists_isCompact_overParam h (hXM.const_smul c) hE hEc
    (fun w hw hu h1 => by
      obtain ⟨L, hL, h0⟩ := hτ w hw hu h1
      exact ⟨L, hL, (map_smul L c _).trans ((congrArg (c • ·) h0).trans (smul_zero c))⟩)
    (q := fun t => 1 - Real.exp (-(c * t)) • (1 - w.2.2)) (by fun_prop) hwB hw
  have hstay : ∀ y ∈ {z ∈ W.overParam w.2.1 | z.2.2 ∈ U}, ∃ ε > 0, ∃ γ : ℝ → _, γ 0 = y ∧
      IsTrajectory O (fun x => c • X x) ε γ ∧
        ∀ t ∈ Icc 0 ε, γ t ∈ {z ∈ W.overParam w.2.1 | z.2.2 ∈ U} := by
    rintro _ ⟨⟨w', ⟨hw', hp⟩, rfl⟩, hu⟩
    obtain ⟨ε, hε, hεU⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (hU _ hu).2
    obtain ⟨r, ⟨γ, h0, hγ⟩, hr⟩ :=
      (((hshort w' hw').filter_mono nhdsWithin_le_nhds).and (Ioc_mem_nhdsGT hε)).exists
    have h0' : γ (c * 0) = (P.prod (cube j)).toVec w' := (congrArg γ (mul_zero c)).trans h0
    have hb : ∀ t ∈ Icc 0 r, (γ (c * t)).2.1 = P.vec w.2.1 ∧ (γ (c * t)).2.2 ∈ U := by
      intro t ht
      have hb := snd_eq_of_hasDerivAt hbase (convex_uIcc 0 r) left_mem_uIcc hγ.comp_mul
        (Icc_subset_uIcc ht)
      rw [h0'] at hb
      rw [hb]
      exact ⟨congrArg P.vec hp, hεU ⟨ht.1, ht.2.trans hr.2⟩⟩
    refine ⟨r, hr.1, fun t => γ (c * t), h0', hγ.comp_mul, fun t ht => ?_⟩
    have hr' := uIcc_of_le hr.1.le
    obtain ⟨w'', hw'', h'', -⟩ := hmem w' hw' (c * r) γ h0 hγ (fun s hs => by
      obtain ⟨d, hd, rfl⟩ := SmoothFlow.mem_uIcc_zero_iff.1 hs
      rw [mul_left_comm]
      exact (hU _ (hb _ (hr' ▸ SmoothFlow.mem_uIcc_zero_iff.2 ⟨d, hd, rfl⟩)).2).1) (c * t) (by
        obtain ⟨d, hd, rfl⟩ := SmoothFlow.mem_uIcc_zero_iff.1 (hr' ▸ ht)
        exact SmoothFlow.mem_uIcc_zero_iff.2 ⟨d, hd, mul_left_comm d c r⟩)
    exact ⟨mem_overParam_iff.2 ⟨⟨w'', hw'', h''⟩, (hb t ht).1⟩, (hb t ht).2⟩
  have hw0 : w.2.2 ∈ U := by simpa using hwU 0 ⟨le_rfl, hT.le⟩
  obtain ⟨γ, h0, hγ, -⟩ := SmoothFlow.exists_isTrajectory_of_isCompact hO (hX.const_smul c)
    ((sep_subset _ _).trans hMO) hstay (x := (P.prod (cube j)).toVec w)
    ⟨mem_image_of_mem _ ⟨hw, rfl⟩, hw0⟩ hT
    (hK.inter_right (((isCompact_Icc (a := 0) (b := T)).image (f := fun t : ℝ =>
      1 - Real.exp (-(c * t)) • (1 - w.2.2)) (by fun_prop)).isClosed.preimage
        (continuous_snd.comp' continuous_snd)))
    (by
      rintro z ⟨hz, t, ht, hzt⟩
      exact ⟨hKM hz, (congrArg (· ∈ U) hzt).mp (hwU t ht)⟩)
    fun s hs γ h0 hγ => by
      have hb : ∀ t ∈ Ico 0 s, (γ t).2.2 = 1 - Real.exp (-(c * t)) • (1 - w.2.2) := by
        intro t ht
        rw [snd_eq_of_hasDerivAt hbase (convex_Ico 0 s) ⟨le_rfl, ht.1.trans_lt ht.2⟩
          (fun t ht => ⟨hMO (hγ t ht).1.1, (hγ t ht).2⟩) ht, h0]
        rfl
      exact fun t ht => ⟨hKw s hs γ h0 (fun t ht => (hγ t ht).2.continuousAt.continuousWithinAt)
        (fun t ht => ⟨(hγ t ht).1.1, hb t ht, (hγ t ht).2.hasDerivWithinAt⟩) t ht,
          t, ⟨ht.1, ht.2.le.trans hs⟩, (hb t ht).symm⟩
  refine ⟨fun t => γ (c * t), (congrArg γ (mul_zero c)).trans h0, ?_⟩
  rw [← one_mul T, ← hc, mul_assoc] at hγ
  simpa only [smul_smul, hc, one_smul] using hγ.comp_mul

/-- **The flow exists.**  A family of manifolds with walls over the cube that is a product over the
stratum has a field that leads it towards the vertex. -/
theorem exists_isFlowField [FiniteDimensional ℝ P.Vec]
    (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt (overCube P j) w m φ κ) (hwall : W.wall ⊆ W.space)
    (h : W.IsProduct τ σ) : ∃ O X, W.IsFlowField O X := by
  have hcube : ∀ w ∈ W.space, w.2 ∈ overCube P j := fun w hw =>
    have ⟨_, _, _, hw'⟩ := hW w hw
    (hw'.mem_space.self_of_nhds.1 hw).1
  obtain ⟨O, Z, Z', hO, hZ, hZ', hs, hs'⟩ := W.exists_isOpen hW hwall (isClosed_overCube P j)
  obtain ⟨X, E, hX, hbase, hXs, hXw, hE, -, hEc, hτ⟩ := exists_field hW hwall h hO hZ hs
  have hsub : ∀ w ∈ W.space, (P.prod (cube j)).toVec w ∈ O := fun w hw =>
    (hs.le (mem_image_of_mem _ hw)).1
  have hmem : ∀ w ∈ W.space, ∀ R γ, γ 0 = (P.prod (cube j)).toVec w → IsTrajectory O X R γ →
      (∀ t ∈ uIcc 0 R, ∀ k, (γ t).2.2 k ∈ Icc 0 1) → ∀ t ∈ uIcc 0 R, ∃ w' ∈ W.space,
        (P.prod (cube j)).toVec w' = γ t ∧ (w' ∈ W.wall ↔ w ∈ W.wall) := by
    intro w hw R γ h0 hγ hu t ht
    have hB : ∀ t ∈ uIcc 0 R, (γ t).2 ∈ (P.prod (cube j)).vec '' overCube P j := fun t ht => by
      have hb := snd_eq_of_hasDerivAt hbase (convex_uIcc 0 R) left_mem_uIcc (c := 1)
        (fun t ht => ⟨(hγ t ht).1, (hγ t ht).2.congr_deriv (one_smul ℝ _).symm⟩) ht
      rw [h0] at hb
      exact ⟨(w.2.1, (γ t).2.2), hu t ht, Prod.ext (congrArg Prod.fst hb).symm rfl⟩
    obtain ⟨⟨w', hw', h1⟩, h2⟩ := mem_of_isTrajectory hW hwall hO hZ hZ' hs hs' hX hXs hXw hγ hB
      (h0 ▸ mem_image_of_mem _ hw) t ht
    have hinj : Function.Injective ((P.prod (cube j)).toVec (N := W.dim)) :=
      Function.LeftInverse.injective (P.prod (cube j)).ofVec_toVec
    rw [← h1, h0, hinj.mem_set_image, hinj.mem_set_image] at h2
    exact ⟨w', hw', h1, h2⟩
  have hE := hE.mono (image_subset_iff.2 hsub)
  refine ⟨O, X, hO, hX, hbase, hmem, fun w hw T hT => ?_, fun w hw T hT hu => ?_⟩
  · have hu1 := hcube w hw
    have key : ∀ u : Fin j → ℝ, (∀ k, u k ∈ Icc 0 1) → ∀ t ≥ 0, ∀ k,
        (1 - Real.exp (-(1 * t)) • (1 - u)) k ∈ Icc 0 1 := by
      intro u hu t ht k
      have h := Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg zero_le_one ht))
      have h' := Real.exp_pos (-(1 * t))
      constructor
      · change 0 ≤ 1 - Real.exp (-(1 * t)) * (1 - u k)
        nlinarith [(hu k).1, (hu k).2]
      · exact sub_le_self _ (mul_nonneg h'.le (sub_nonneg.2 (hu k).2))
    have h := exists_isTrajectory h hO hX hsub hbase hmem hE hEc hτ (one_mul 1) hT
      (U := {u | ∀ k, u k ∈ Icc 0 1})
      (fun u hu => ⟨hu, eventually_nhdsWithin_of_forall fun t ht => key u hu t ht⟩) hw
      (fun t ht => key _ hu1 t ht.1) fun t ht k => ⟨?_, (key _ hu1 t ht.1.le k).2⟩
    · rwa [one_mul] at h
    · have h := Real.exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos zero_lt_one ht.1))
      have h' := Real.exp_pos (-(1 * t))
      change 0 < 1 - Real.exp (-(1 * t)) * (1 - w.2.2 k)
      nlinarith [(hu1 k).1, (hu1 k).2]
  · have hu1 := hcube w hw
    have key : ∀ t ∈ Icc 0 T, ∀ k, (1 - Real.exp (-(-1 * t)) • (1 - w.2.2)) k ∈ Ioc 0 1 := by
      intro t ht k
      have h := Real.exp_le_exp.2 ht.2
      have hw := sub_nonneg.2 (hu1 k).2
      rw [neg_one_mul, neg_neg]
      exact ⟨(hu k).trans_le (sub_le_sub_left (mul_le_mul_of_nonneg_right h hw) 1),
        sub_le_self _ (mul_nonneg (Real.exp_pos t).le hw)⟩
    have h := exists_isTrajectory h hO hX hsub hbase hmem hE hEc hτ (c := -1) (by norm_num) hT
      (U := {u | ∀ k, u k ∈ Ioc 0 1}) (fun u hu => ⟨fun k => Ioc_subset_Icc_self (hu k), ?_⟩) hw key
      fun t ht => key t (Ioc_subset_Icc_self ht)
    · rwa [neg_one_mul] at h
    · refine (eventually_all.2 fun k => ?_).filter_mono nhdsWithin_le_nhds
      have hc : Continuous fun t : ℝ => 1 - Real.exp (-(-1 * t)) * (1 - u k) := by fun_prop
      filter_upwards [(hc.tendsto' 0 (u k) (by simp)).eventually_const_lt (hu k).1] with t ht
      exact ⟨ht, sub_le_self _ (mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 (hu k).2))⟩

end FramedFamily

end HigherFusion

end
