import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Convergence of functions with all their derivatives

Functions `f q`, for parameters `q` that run along a filter, tend near a point to a function `g`
with all derivatives up to a given order. This convergence is kept by composition and by passing to
the local inverses.
-/

open Set Filter Metric
open scoped ContDiff NNReal Topology

namespace Published2.ManifoldSpace

variable {P E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {n : ℕ∞} {l : Filter P}

/-- The functions `f q` and `g` are smooth near `x`, and the derivatives of `f q` up to the order
`n` at points near `x` tend to those of `g` at `x` when `q` runs along the filter `l`. -/
structure TendstoJets (n : ℕ∞) (l : Filter P) (f : P → E → F) (g : E → F) (x : E) : Prop where
  contDiffAt : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y
  eventually_contDiffAt : ∀ᶠ z : P × E in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f z.1) z.2
  tendsto (k : ℕ) (hk : k ≤ n) : Tendsto (fun z : P × E => iteratedFDeriv ℝ k (f z.1) z.2)
    (l ×ˢ 𝓝 x) (𝓝 (iteratedFDeriv ℝ k g x))

omit [NormedSpace ℝ E] in
/-- A property of pairs that holds near a point holds on a whole neighbourhood of the second
entry. -/
theorem eventually_nhds_snd {p : P × E → Prop} {x : E} (h : ∀ᶠ z : P × E in l ×ˢ 𝓝 x, p z) :
    ∀ᶠ z : P × E in l ×ˢ 𝓝 x, ∀ᶠ y in 𝓝 z.2, p (z.1, y) := by
  obtain ⟨pa, ha, pb, hb, hp⟩ := eventually_prod_iff.1 h
  exact (ha.prod_mk hb.eventually_nhds).mono fun z hz => hz.2.mono fun y hy => hp hz.1 hy

/-- A function that is smooth near the point is the limit of the constant family. -/
theorem TendstoJets.of_eventually {g : E → F} {x : E} (hg : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g y) :
    TendstoJets n l (fun _ => g) g x where
  contDiffAt := hg
  eventually_contDiffAt := tendsto_snd.eventually hg
  tendsto _ _ := (hg.self_of_nhds.continuousAt_iteratedFDeriv (mod_cast le_top)).tendsto.comp
    tendsto_snd

/-- The limit as a constant family. -/
theorem TendstoJets.limit {f : P → E → F} {g : E → F} {x : E} (h : TendstoJets n l f g x) :
    TendstoJets n l (fun _ => g) g x :=
  .of_eventually h.contDiffAt

theorem TendstoJets.const {g : E → F} (hg : ContDiff ℝ ∞ g) (x : E) :
    TendstoJets n l (fun _ => g) g x :=
  .of_eventually (.of_forall fun _ => hg.contDiffAt)

/-- The values of the functions tend to the value of the limit. -/
theorem TendstoJets.tendsto_apply {f : P → E → F} {g : E → F} {x : E} (h : TendstoJets n l f g x) :
    Tendsto (fun z : P × E => f z.1 z.2) (l ×ˢ 𝓝 x) (𝓝 (g x)) := by
  have h0 := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp
    (h.tendsto 0 zero_le)
  simpa [Function.comp_def] using h0

theorem TendstoJets.congr {f f' : P → E → F} {g g' : E → F} {x : E} (h : TendstoJets n l f g x)
    (hf : ∀ᶠ z : P × E in l ×ˢ 𝓝 x, f z.1 z.2 = f' z.1 z.2) (hg : g =ᶠ[𝓝 x] g') :
    TendstoJets n l f' g' x where
  contDiffAt := by
    filter_upwards [h.contDiffAt, hg.eventually_nhds] with y hy hy'
      using hy.congr_of_eventuallyEq (EventuallyEq.symm hy')
  eventually_contDiffAt := by
    filter_upwards [h.eventually_contDiffAt, eventually_nhds_snd hf] with z hz hz'
      using hz.congr_of_eventuallyEq (EventuallyEq.symm hz')
  tendsto k hk := by
    rw [← (hg.iteratedFDeriv ℝ k).eq_of_nhds]
    refine (h.tendsto k hk).congr' ?_
    filter_upwards [eventually_nhds_snd hf] with z hz
      using (EventuallyEq.iteratedFDeriv ℝ hz k).eq_of_nhds

/-- The pairs of the parameter and the value tend to the limit of the parameter and the value of
the limit. -/
theorem TendstoJets.tendsto_mk {f : P → E → F} {g : E → F} {x : E} (h : TendstoJets n l f g x) :
    Tendsto (fun z : P × E => (z.1, f z.1 z.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (g x)) :=
  tendsto_fst.prodMk h.tendsto_apply

/-- The Taylor series of a composite depends continuously on those of the two functions. -/
private theorem tendsto_taylorComp {α : Type*} {l : Filter α}
    {q : α → FormalMultilinearSeries ℝ F G} {p : α → FormalMultilinearSeries ℝ E F}
    {q₀ : FormalMultilinearSeries ℝ F G} {p₀ : FormalMultilinearSeries ℝ E F} {k : ℕ}
    (hq : ∀ j ≤ k, Tendsto (fun a => q a j) l (𝓝 (q₀ j)))
    (hp : ∀ j ≤ k, Tendsto (fun a => p a j) l (𝓝 (p₀ j))) :
    Tendsto (fun a => (q a).taylorComp (p a) k) l (𝓝 (q₀.taylorComp p₀ k)) := by
  simp only [FormalMultilinearSeries.taylorComp]
  refine tendsto_finsetSum _ fun c _ => ?_
  have hB := (c.compAlongOrderedFinpartitionL ℝ E F G).continuous_uncurry_of_multilinear
  exact (hB.tendsto (q₀ c.length, fun i => p₀ (c.partSize i))).comp
    ((hq _ c.length_le).prodMk_nhds (tendsto_pi_nhds.2 fun i => hp _ (c.partSize_le i)))

theorem TendstoJets.comp {f' : P → F → G} {g' : F → G} {f : P → E → F} {g : E → F} {x : E}
    (h' : TendstoJets n l f' g' (g x)) (h : TendstoJets n l f g x) :
    TendstoJets n l (fun q => f' q ∘ f q) (g' ∘ g) x where
  contDiffAt := by
    filter_upwards [h.contDiffAt,
      h.contDiffAt.self_of_nhds.continuousAt.eventually h'.contDiffAt] with y hy hy'
      using hy'.comp y hy
  eventually_contDiffAt := by
    filter_upwards [h.eventually_contDiffAt, h.tendsto_mk.eventually h'.eventually_contDiffAt]
      with z hz hz' using hz'.comp z.2 hz
  tendsto k hk := by
    rw [iteratedFDeriv_comp h'.contDiffAt.self_of_nhds h.contDiffAt.self_of_nhds (mod_cast le_top)]
    refine (tendsto_taylorComp (q := fun z : P × E => ftaylorSeries ℝ (f' z.1) (f z.1 z.2))
      (p := fun z : P × E => ftaylorSeries ℝ (f z.1) z.2)
      (fun j hj => (h'.tendsto j (le_trans (mod_cast hj) hk)).comp h.tendsto_mk)
      fun j hj => h.tendsto j (le_trans (mod_cast hj) hk)).congr' ?_
    filter_upwards [h.eventually_contDiffAt, h.tendsto_mk.eventually h'.eventually_contDiffAt]
      with z hz hz' using (iteratedFDeriv_comp hz' hz (mod_cast le_top)).symm

theorem TendstoJets.prodMk {f : P → E → F} {g : E → F} {f' : P → E → G} {g' : E → G} {x : E}
    (h : TendstoJets n l f g x) (h' : TendstoJets n l f' g' x) :
    TendstoJets n l (fun q y => (f q y, f' q y)) (fun y => (g y, g' y)) x where
  contDiffAt := by
    filter_upwards [h.contDiffAt, h'.contDiffAt] with y hy hy' using hy.prodMk hy'
  eventually_contDiffAt := by
    filter_upwards [h.eventually_contDiffAt, h'.eventually_contDiffAt] with z hz hz'
      using hz.prodMk hz'
  tendsto k hk := by
    rw [iteratedFDeriv_prodMk h.contDiffAt.self_of_nhds h'.contDiffAt.self_of_nhds
      (mod_cast le_top)]
    refine (((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin k => E) F G).continuous.tendsto
      _).comp ((h.tendsto k hk).prodMk_nhds (h'.tendsto k hk))).congr' ?_
    filter_upwards [h.eventually_contDiffAt, h'.eventually_contDiffAt] with z hz hz'
      using (iteratedFDeriv_prodMk hz hz' (mod_cast le_top)).symm

/-- The derivatives tend to the derivative of the limit. -/
theorem TendstoJets.fderiv_right {f : P → E → F} {g : E → F} {x : E} {m : ℕ}
    (h : TendstoJets n l f g x) (hm : (m + 1 : ℕ) ≤ n) :
    TendstoJets m l (fun q => fderiv ℝ (f q)) (fderiv ℝ g) x where
  contDiffAt := h.contDiffAt.mono fun y hy => hy.fderiv_right (m := ∞) le_rfl
  eventually_contDiffAt := h.eventually_contDiffAt.mono fun z hz => hz.fderiv_right (m := ∞) le_rfl
  tendsto k hk := by
    have key (φ : E → F) (y : E) : iteratedFDeriv ℝ k (fderiv ℝ φ) y =
        continuousMultilinearCurryRightEquiv' ℝ k E F (iteratedFDeriv ℝ (k + 1) φ y) := by
      rw [iteratedFDeriv_succ_eq_comp_right]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).apply_symm_apply _).symm
    simp only [key]
    exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).continuous.tendsto _).comp
      (h.tendsto (k + 1) (le_trans (mod_cast Nat.succ_le_succ (mod_cast hk)) hm))

/-- Functions tend to a limit with one derivative more than their derivatives do. -/
theorem TendstoJets.of_fderiv {f : P → E → F} {g : E → F} {x : E} {m : ℕ}
    (h : TendstoJets m l f g x)
    (h' : TendstoJets m l (fun q => fderiv ℝ (f q)) (fderiv ℝ g) x) :
    TendstoJets (m + 1 : ℕ) l f g x where
  contDiffAt := h.contDiffAt
  eventually_contDiffAt := h.eventually_contDiffAt
  tendsto k hk := by
    cases k with
    | zero => exact h.tendsto 0 zero_le
    | succ k =>
      simp only [iteratedFDeriv_succ_eq_comp_right]
      exact ((continuousMultilinearCurryRightEquiv' ℝ k E F).symm.continuous.tendsto _).comp
        (h'.tendsto k (mod_cast Nat.le_of_succ_le_succ (mod_cast hk)))

/-- A function whose derivative on a ball is close to a linear map approximates this map there. -/
theorem approximatesLinearOn_ball {f : E → F} {A : E →L[ℝ] F} {x : E} {r : ℝ} {c : ℝ≥0}
    (h : ∀ y ∈ ball x r, ContDiffAt ℝ ∞ f y ∧ ‖fderiv ℝ f y - A‖ ≤ c) :
    ApproximatesLinearOn f A (ball x r) c := fun _ hy _ hz =>
  (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
    (fun w hw => (h w hw).1.differentiableAt (by simp)) (fun w hw => (h w hw).2) hz hy

/-- The functions of the family have local inverses on one neighbourhood. -/
theorem TendstoJets.exists_localInverse [CompleteSpace E] {f : P → E → F} {g : E → F} {x : E}
    (h : TendstoJets n l f g x) (hn : 1 ≤ n) (hg : (fderiv ℝ g x).IsInvertible) :
    ∃ s : P → F → E, Tendsto (fun z : P × F => s z.1 z.2) (l ×ˢ 𝓝 (g x)) (𝓝 x) ∧
      (∀ᶠ z : P × E in l ×ˢ 𝓝 x, s z.1 (f z.1 z.2) = z.2) ∧
      ∀ᶠ z : P × F in l ×ˢ 𝓝 (g x), f z.1 (s z.1 z.2) = z.2 ∧ ContDiffAt ℝ ∞ (s z.1) z.2 ∧
        fderiv ℝ (s z.1) z.2 = (fderiv ℝ (f z.1) (s z.1 z.2)).inverse := by
  classical
  obtain ⟨A, hA⟩ := hg
  obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ≥0, (Subsingleton E ∨ c < ‖(A.symm : F →L[ℝ] E)‖₊⁻¹) ∧
      (Subsingleton E ∨ 0 < c) :=
    ⟨‖(A.symm : F →L[ℝ] E)‖₊⁻¹ / 2, A.subsingleton_or_nnnorm_symm_pos.imp id fun h =>
      NNReal.half_lt_self (inv_pos.2 h).ne', A.subsingleton_or_nnnorm_symm_pos.imp id fun h =>
      half_pos (inv_pos.2 h)⟩
  have hd : Tendsto (fun z : P × E => fderiv ℝ (f z.1) z.2) (l ×ˢ 𝓝 x) (𝓝 (A : E →L[ℝ] F)) := by
    rw [hA]
    exact (h.fderiv_right (m := 0) hn).tendsto_apply
  have hp : ∀ᶠ z : P × E in l ×ˢ 𝓝 x, ContDiffAt ℝ ∞ (f z.1) z.2 ∧
      ‖fderiv ℝ (f z.1) z.2 - A‖ ≤ c ∧ (fderiv ℝ (f z.1) z.2).IsInvertible := by
    refine h.eventually_contDiffAt.and (Eventually.and ?_ (hd A.nhds))
    rcases hc0 with h0 | h0
    · refine .of_forall fun z => ?_
      rw [Subsingleton.elim (fderiv ℝ (f z.1) z.2 - A) 0, norm_zero]
      exact c.2
    · filter_upwards [hd (closedBall_mem_nhds (A : E →L[ℝ] F) (NNReal.coe_pos.2 h0))] with z hz
      rwa [mem_preimage, mem_closedBall_iff_norm] at hz
  obtain ⟨pa, ha, pb, hb, hp⟩ := eventually_prod_iff.1 hp
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hb
  have happ (q : P) (hq : pa q) : ApproximatesLinearOn (f q) (A : E →L[ℝ] F) (ball x r) c :=
    approximatesLinearOn_ball fun y hy => ⟨(hp hq (hb y hy)).1, (hp hq (hb y hy)).2.1⟩
  let e (q : P) (hq : pa q) : OpenPartialHomeomorph E F :=
    (happ q hq).toOpenPartialHomeomorph (f q) (ball x r) hc isOpen_ball
  let s : P → F → E := fun q => if hq : pa q then (e q hq).symm else fun _ => x
  have hs (q : P) (hq : pa q) : s q = (e q hq).symm := dif_pos hq
  have hdist : Tendsto (fun z : P × F => dist z.2 (f z.1 x)) (l ×ˢ 𝓝 (g x)) (𝓝 0) := by
    have h1 : Tendsto (fun q => f q x) l (𝓝 (g x)) :=
      h.tendsto_apply.comp (tendsto_id.prodMk (tendsto_const_nhds (x := x)))
    rw [← dist_self (g x)]
    exact tendsto_snd.dist (h1.comp tendsto_fst)
  have ht : ∀ᶠ z : P × F in l ×ˢ 𝓝 (g x), ∃ hq : pa z.1, z.2 ∈ (e z.1 hq).target := by
    rcases hc with h0 | h0
    · have : Subsingleton F := (Equiv.subsingleton_congr A.toEquiv).1 h0
      exact (tendsto_fst.eventually ha).mono fun z hz =>
        ⟨hz, x, mem_ball_self hr, Subsingleton.elim _ _⟩
    · have h1 : 0 < ((‖(A.symm : F →L[ℝ] E)‖₊⁻¹ : ℝ≥0) - c : ℝ) * (r / 2) :=
        mul_pos (sub_pos.2 h0) (half_pos hr)
      filter_upwards [tendsto_fst.eventually ha, hdist.eventually_le_const h1] with z hz hz'
      refine ⟨hz, (happ z.1 hz).closedBall_subset_target _ isOpen_ball (half_pos hr).le
        (closedBall_subset_ball (half_lt_self hr)) ?_⟩
      exact hz'
  refine ⟨s, ?_, ?_, ?_⟩
  · have h0 := hdist.const_mul (NNReal.toReal (‖(A.symm : F →L[ℝ] E)‖₊⁻¹ - c)⁻¹)
    rw [mul_zero] at h0
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (ht.mono fun z ⟨hq, hz⟩ => ?_) h0)
    have h1 := ((happ z.1 hq).antilipschitz hc).le_mul_dist
      ⟨s z.1 z.2, hs z.1 hq ▸ (e z.1 hq).map_target hz⟩ ⟨x, mem_ball_self hr⟩
    have h2 : f z.1 (s z.1 z.2) = z.2 := hs z.1 hq ▸ (e z.1 hq).right_inv hz
    rwa [Set.domRestrict_apply, Set.domRestrict_apply, h2] at h1
  · filter_upwards [ha.prod_mk (ball_mem_nhds x hr)] with z hz
    rw [hs z.1 hz.1]
    exact (e z.1 hz.1).left_inv hz.2
  · filter_upwards [ht] with z ⟨hq, hz⟩
    have hy := (e z.1 hq).map_target hz
    have h2 : f z.1 ((e z.1 hq).symm z.2) = z.2 := (e z.1 hq).right_inv hz
    obtain ⟨h3, -, B, hB⟩ := hp hq (hb _ hy)
    have h4 : HasFDerivAt (e z.1 hq) (B : E →L[ℝ] F) ((e z.1 hq).symm z.2) :=
      hB ▸ (h3.differentiableAt (by simp)).hasFDerivAt
    rw [hs z.1 hq]
    refine ⟨h2, (e z.1 hq).contDiffAt_symm hz h4 h3, ?_⟩
    rw [((e z.1 hq).hasFDerivAt_symm hz h4).fderiv, ← hB, ContinuousLinearMap.inverse_equiv]

/-- The local inverses tend to the local inverse of the limit. -/
theorem TendstoJets.exists_inverse [CompleteSpace E] {f : P → E → F} {g : E → F} {x : E}
    (h : TendstoJets n l f g x) (hn : 1 ≤ n) (hg : (fderiv ℝ g x).IsInvertible) :
    ∃ (s : P → F → E) (t : F → E), TendstoJets n l s t (g x) ∧ t (g x) = x ∧
      (∀ᶠ y in 𝓝 x, t (g y) = y) ∧ (∀ᶠ w in 𝓝 (g x), g (t w) = w) ∧
      (∀ᶠ z : P × E in l ×ˢ 𝓝 x, s z.1 (f z.1 z.2) = z.2) ∧
        ∀ᶠ z : P × F in l ×ˢ 𝓝 (g x), f z.1 (s z.1 z.2) = z.2 := by
  obtain ⟨s, hs, hsf, hfs⟩ := h.exists_localInverse hn hg
  obtain ⟨t, -, htg, hgt⟩ := (TendstoJets.of_eventually (n := n) (l := (pure () : Filter Unit))
    h.contDiffAt).exists_localInverse hn hg
  rw [pure_prod, eventually_map] at htg hgt
  have hx : t () (g x) = x := htg.self_of_nhds
  have key (m : ℕ) (hm : m ≤ n) : TendstoJets m l s (t ()) (g x) := by
    induction m with
    | zero =>
      refine ⟨hgt.mono fun w hw => hw.2.1, hfs.mono fun z hz => hz.2.1, fun k hk => ?_⟩
      obtain rfl : k = 0 := by simpa using hk
      simp only [iteratedFDeriv_zero_eq_comp, hx, Function.comp_apply]
      exact ((continuousMultilinearCurryFin0 ℝ F E).symm.continuous.tendsto x).comp hs
    | succ m ih =>
      have h0 := ih (le_trans (mod_cast m.le_succ) hm)
      have h1 : TendstoJets m l (fun q => fderiv ℝ (f q)) (fderiv ℝ g) (t () (g x)) :=
        hx.symm ▸ h.fderiv_right hm
      have h2 : TendstoJets m l (fun _ => ContinuousLinearMap.inverse)
          ContinuousLinearMap.inverse (fderiv ℝ g (t () (g x))) := by
        obtain ⟨A, hA⟩ := hg
        rw [hx, ← hA]
        refine .of_eventually ?_
        filter_upwards [A.nhds]
        rintro _ ⟨B, rfl⟩
        exact contDiffAt_map_inverse B
      have h3 := TendstoJets.comp (g := fderiv ℝ g ∘ t ()) h2 (h1.comp h0)
      exact h0.of_fderiv (h3.congr (hfs.mono fun z hz => hz.2.2.symm)
        (hgt.mono fun w hw => hw.2.2.symm))
  refine ⟨s, t (), ⟨hgt.mono fun w hw => hw.2.1, hfs.mono fun z hz => hz.2.1, fun k hk =>
    (key k hk).tendsto k le_rfl⟩, hx, htg, hgt.mono fun w hw => hw.1, hsf,
    hfs.mono fun z hz => hz.1⟩

end Published2.ManifoldSpace
