/-
The plane model in which an exchanged circle is round and encloses punctures on the axis.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlaneExchange
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.PlaneModel

/-!
# The plane model of an exchange

In the plane model of a surface cut along a system let a further circle `J`, whose union with the
circles other than `γ j` does not cut the surface, be drawn.  With one side of `γ j` at infinity
the other is inside the loop.  The loop is made the round circle of radius `3 · 12 ^ m`, the
`m + 1` punctures inside the points `0, 12, …, 12 ^ m` with the germs translations, so the ends
stay ends.  Of the two choices of the side at infinity one leaves a given connected set off all
these circles outside.

## Main definitions

* `FloerAnalysis.MOV.ExchangeModel γ j J`: such a model.

## Main results

* `FloerAnalysis.MOV.exists_exchangeModel`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open FurtherProofs.RationalSurgery

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {n : ℕ}

/-- A plane model of the surface cut along `γ` in which `J` is the round circle of radius
`3 · 12 ^ m` and the punctures inside are the axis points, the end `0` at `γ j`. -/
structure ExchangeModel (γ : Fin n → Circle → X) (j : Fin n) (J : Set X) where
  /-- The chart. -/
  f : ℂ → X
  /-- The punctures. -/
  P : Set ℂ
  /-- The number of punctures inside besides the origin. -/
  m : ℕ
  /-- The circles at the punctures inside. -/
  idx : ℕ → Fin n
  /-- The ends at the punctures inside. -/
  A : ℕ → ℂ → X
  /-- The widths of the ends. -/
  ε : ℕ → ℝ
  finite_P : P.Finite
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ
  injective_mfderiv : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
  injOn : InjOn f Pᶜ
  image_compl : f '' Pᶜ = (⋃ i, range (γ i))ᶜ
  isSmoothEnd : ∀ k ≤ m, IsSmoothEnd 𝓘(ℝ, ℂ) f (axisPoint k) 0 (A k) (ε k)
  image_end_zero : A 0 '' sphere 0 1 = range (γ j)
  image_end : ∀ k, 1 ≤ k → k ≤ m → idx k ≠ j ∧ A k '' sphere 0 1 = range (γ (idx k))
  eq_axisPoint : ∀ z ∈ P, ‖z‖ ≤ nestedRadius m → ∃ k ≤ m, z = axisPoint k
  image_sphere : f '' sphere 0 (nestedRadius m) = J
  subset_closure_outside : ∀ R, range (γ j) ⊆ closure (f '' ({z | R < ‖z‖} \ P))

/-- The part of the surface inside the round circle. -/
def ExchangeModel.inner {γ : Fin n → Circle → X} {j : Fin n} {J : Set X}
    (M : ExchangeModel γ j J) : Set X :=
  M.f '' (ball 0 (nestedRadius M.m) \ M.P)

/-- The part of the surface outside the round circle. -/
def ExchangeModel.outer {γ : Fin n → Circle → X} {j : Fin n} {J : Set X}
    (M : ExchangeModel γ j J) : Set X :=
  M.f '' ((closedBall 0 (nestedRadius M.m))ᶜ \ M.P)

/-- Different axis points are different. -/
theorem axisPoint_injective : Injective axisPoint := by
  intro k l h
  have hn := congrArg norm h
  rcases k with _ | k <;> rcases l with _ | l
  · rfl
  · rw [norm_axisPoint_succ, axisPoint, if_pos rfl, norm_zero] at hn
    exact absurd hn.symm (pow_ne_zero _ (by norm_num))
  · rw [norm_axisPoint_succ, axisPoint, if_pos rfl, norm_zero] at hn
    exact absurd hn (pow_ne_zero _ (by norm_num))
  · rw [norm_axisPoint_succ, norm_axisPoint_succ] at hn
    exact pow_right_injective₀ (by norm_num) (by norm_num) hn

/-- An axis point up to the `m`th lies in the disc of the `m`th circle. -/
theorem norm_axisPoint_lt {k m : ℕ} (hk : k ≤ m) : ‖axisPoint k‖ < nestedRadius m := by
  have hle := nestedRadius_mono hk
  have h0 := nestedRadius_pos k
  rcases k with _ | k
  · rw [axisPoint, if_pos rfl, norm_zero]; exact nestedRadius_pos m
  · rw [norm_axisPoint_succ]
    unfold nestedRadius at hle h0 ⊢
    linarith

/-- The plane outside a disc less a finite set is connected. -/
theorem isPreconnected_compl_closedBall_diff {r : ℝ} (hr : 0 < r) {P : Set ℂ} (hP : P.Finite) :
    IsPreconnected ((closedBall (0 : ℂ) r)ᶜ \ P) := by
  refine Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
      Complex.finrank_real_complex.symm)) isClosed_closedBall.isOpen_compl ?_
    (fun x _ => BoundarylessManifold.isInteriorPoint) hP
  have h : (closedBall (0 : ℂ) r)ᶜ =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Circle.exp p.2) '' (Ioi r ×ˢ univ) := by
    ext z
    simp only [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_image, mem_prod, mem_Ioi,
      mem_univ, and_true, Prod.exists]
    refine ⟨fun h => ⟨‖z‖, Complex.arg z, h, ?_⟩, ?_⟩
    · rw [Circle.coe_exp]; exact Complex.norm_mul_exp_arg_mul_I z
    · rintro ⟨a, b, ha, rfl⟩
      rwa [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg (hr.trans ha).le]
  rw [h]
  exact (isPreconnected_Ioi.prod isPreconnected_univ).image _
    ((Complex.continuous_ofReal.comp continuous_fst).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))).continuousOn

/-- A map with a smooth left inverse near a point has injective differential there. -/
private theorem injective_mfderiv_of_leftInverse {E E' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E'] {Y Z : Type*} [TopologicalSpace Y]
    [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E' Z] {u : Y → Z} {v : Z → Y} {y : Y}
    (hu : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E') u y)
    (hv : MDifferentiableAt 𝓘(ℝ, E') 𝓘(ℝ, E) v (u y)) (h : v ∘ u =ᶠ[𝓝 y] id) :
    Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') u y) := by
  have h1 := h.mfderiv_eq (I := 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
  rw [mfderiv_comp y hv hu, mfderiv_id] at h1
  intro a b hab
  exact (DFunLike.congr_fun h1 a).symm.trans
    ((congrArg (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) v (u y)) hab).trans (DFunLike.congr_fun h1 b))

/-- A motion of the plane with compact support makes a loop off a finite set the unit circle. -/
private theorem exists_rounding {P : Set ℂ} (hP : P.Finite) {L : ℝ → ℂ}
    (hL : Canon.PlaneCurves.IsLoop L) :
    ∃ τ τ' : ℂ → ℂ, ContDiff ℝ ∞ τ ∧ ContDiff ℝ ∞ τ' ∧ (∀ x, τ' (τ x) = x) ∧
      (∀ x, τ (τ' x) = x) ∧ (∀ x, 0 < (fderiv ℝ τ x).det) ∧
      (∀ z, ‖τ z‖ = 1 ↔ z ∈ range L) ∧
      ∃ ρ : ℝ, ∀ x, ρ < ‖x‖ → τ x = x ∧ x ∉ P ∧ 1 < ‖x‖ := by
  obtain ⟨T, ⟨K, hK, hTK⟩, hTs⟩ := hL.exists_motion_image_sphere
  have hT' : ContDiff ℝ ∞ (uncurry T.invFun) :=
    contMDiff_iff_contDiff.1 (by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]; exact T.contMDiff_invFun)
  have hT : ContDiff ℝ ∞ (uncurry T.toFun) :=
    contMDiff_iff_contDiff.1 (by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]; exact T.contMDiff_toFun)
  have hfam : Manifold.IsSupportedFamily (E := ℂ) univ T.toFun :=
    ⟨hT, T.zero, ⟨T.invFun, hT', fun s x => ⟨T.left_inv s x, T.right_inv s x⟩⟩,
      K, hK, subset_univ _, hTK⟩
  obtain ⟨Θ, hΘ, hΘi⟩ := hfam.exists_inverse
  refine ⟨Θ 1, T.toFun 1, hΘ.contDiff 1, hfam.contDiff 1, fun x => (hΘi 1 x).2,
    fun x => (hΘi 1 x).1, hΘ.det_fderiv_pos 1, fun z => ?_, ?_⟩
  · rw [← mem_sphere_zero_iff_norm, ← hTs]
    exact ⟨fun h => ⟨_, h, (hΘi 1 z).2⟩, fun ⟨w, hw, he⟩ => by rwa [← he, (hΘi 1 w).1]⟩
  · obtain ⟨ρ₁, h₁⟩ := (hK.union hP.isCompact).isBounded.subset_closedBall (0 : ℂ)
    refine ⟨max ρ₁ 1, fun x hx => ?_⟩
    have hx' : x ∉ K ∪ P := fun h => absurd (mem_closedBall_zero_iff.1 (h₁ h))
      (not_le.2 ((le_max_left _ _).trans_lt hx))
    refine ⟨?_, fun h => hx' (Or.inr h), (le_max_right _ _).trans_lt hx⟩
    calc Θ 1 x = Θ 1 (T.toFun 1 x) := by rw [hTK 1 x fun h => hx' (Or.inl h)]
      _ = x := (hΘi 1 x).1

/-- A diffeomorphism of the plane which makes the circle `‖τ z‖ = 1` the round circle of radius
`3 · 12 ^ m` and carries `m + 1` points inside to the axis points by translation germs. -/
private theorem exists_normalising {τ τ' : ℂ → ℂ} (hτ : ContDiff ℝ ∞ τ) (hτ' : ContDiff ℝ ∞ τ')
    (h₁ : ∀ x, τ' (τ x) = x) (h₂ : ∀ x, τ (τ' x) = x) (hdet : ∀ x, 0 < (fderiv ℝ τ x).det)
    {m : ℕ} {p : Fin (m + 1) → ℂ} (hp : Injective p) (hin : ∀ k, ‖τ (p k)‖ < 1) :
    ∃ Φ Ψ : ℂ → ℂ, ContDiff ℝ ∞ Ψ ∧ (∀ w, Injective (fderiv ℝ Ψ w)) ∧ (∀ z, Ψ (Φ z) = z) ∧
      (∀ w, Φ (Ψ w) = w) ∧ (∀ z, ‖Φ z‖ < nestedRadius m ↔ ‖τ z‖ < 1) ∧
      (∀ z, 1 ≤ ‖τ z‖ → ‖Φ z‖ = nestedRadius m * ‖τ z‖) ∧
      ∀ k : Fin (m + 1), ∀ᶠ v in 𝓝 (0 : ℂ), Ψ (axisPoint k + v) = p k + v := by
  set s := nestedRadius m with hsdef
  have hs : 0 < s := nestedRadius_pos m
  set Φ₀ : ℂ → ℂ := fun z => s • τ z with hΦ₀
  have hnorm : ∀ z, ‖Φ₀ z‖ = s * ‖τ z‖ := fun z => by
    rw [hΦ₀, norm_smul, Real.norm_of_nonneg hs.le]
  set ψ : Fin (m + 1) → ℂ → ℂ := fun k v => Φ₀ (p k + v) with hψ
  have hψd : ∀ k, ContDiff ℝ ∞ (ψ k) := fun k =>
    (hτ.comp (contDiff_const.add contDiff_id)).const_smul s
  have hψdet : ∀ k, 0 < (fderiv ℝ (ψ k) 0).det := fun k => by
    have h0 : HasFDerivAt (fun v : ℂ => p k + v) (ContinuousLinearMap.id ℝ ℂ) 0 :=
      (hasFDerivAt_id (0 : ℂ)).const_add _
    have hd : HasFDerivAt (ψ k)
        (s • ((fderiv ℝ τ (p k + 0)).comp (ContinuousLinearMap.id ℝ ℂ))) 0 :=
      ((hτ.differentiable (by simp) _).hasFDerivAt.comp (0 : ℂ) h0).const_smul s
    rw [hd.fderiv, add_zero, ContinuousLinearMap.comp_id]
    show 0 < LinearMap.det (s • (fderiv ℝ τ (p k) : ℂ →ₗ[ℝ] ℂ))
    rw [LinearMap.det_smul]
    exact mul_pos (by positivity) (hdet _)
  obtain ⟨R, hR, hRe⟩ := exists_supportedFamily_translationGerms (O := ball (0 : ℂ) s) isOpen_ball
    (convex_ball 0 s).isPreconnected (ψ := ψ) (a := fun k => axisPoint k)
    (fun k => Eventually.of_forall fun v => (hψd k).contDiffAt) hψdet
    (fun k l h => hp (LeftInverse.injective h₁ (smul_right_injective ℂ hs.ne'
      (by simpa only [hψ, hΦ₀, add_zero] using h))))
    (axisPoint_injective.comp Fin.val_injective)
    (fun k => mem_ball_zero_iff.2 (by
      simp only [hψ, add_zero, hnorm]
      nlinarith [hin k]))
    (fun k => mem_ball_zero_iff.2 (norm_axisPoint_lt (Nat.lt_succ_iff.1 k.2)))
  obtain ⟨R', hR', hRi⟩ := hR.exists_inverse
  set Φ : ℂ → ℂ := fun z => R 1 (Φ₀ z) with hΦ
  set Ψ : ℂ → ℂ := fun w => τ' (s⁻¹ • R' 1 w) with hΨ
  have hΨΦ : ∀ z, Ψ (Φ z) = z := fun z => by
    simp only [hΨ, hΦ, (hRi 1 (Φ₀ z)).1]
    rw [hΦ₀, inv_smul_smul₀ hs.ne', h₁]
  have hΦΨ : ∀ w, Φ (Ψ w) = w := fun w => by
    simp only [hΨ, hΦ, hΦ₀, h₂, smul_inv_smul₀ hs.ne', (hRi 1 w).2]
  have hΨd : ContDiff ℝ ∞ Ψ := hτ'.comp ((hR'.contDiff 1).const_smul _)
  refine ⟨Φ, Ψ, hΨd, fun w => ?_, hΨΦ, hΦΨ, fun z => ?_, fun z hz => ?_, fun k => ?_⟩
  · have h := injective_mfderiv_of_leftInverse (E := ℂ) (E' := ℂ) (u := Ψ) (v := Φ) (y := w)
      (hΨd.contMDiff.mdifferentiableAt (by simp))
      (((hR.contDiff 1).comp (hτ.const_smul s)).contMDiff.mdifferentiableAt (by simp))
      (Eventually.of_forall hΦΨ)
    rwa [mfderiv_eq_fderiv] at h
  · rw [← mem_ball_zero_iff, hR.mem_iff 1, mem_ball_zero_iff, hnorm]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · simp only [hΦ]
    rw [hR.eq_of_notMem 1 fun h => by rw [mem_ball_zero_iff, hnorm] at h; nlinarith, hnorm]
  · filter_upwards [hRe k] with v hv
    rw [← hv]
    exact hΨΦ _

/-- The plane, less a finite set, is mapped openly by an immersion into a surface. -/
private theorem isOpen_image_diff {f : ℂ → X} {P : Set ℂ} (hP : P.Finite)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ)
    (hf' : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) {V : Set ℂ} (hV : IsOpen V) :
    IsOpen (f '' (V \ P)) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  have hat := hf.contMDiffAt (hP.isClosed.isOpen_compl.mem_nhds hz.2)
  set A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z with hA
  have hb : Bijective A :=
    ⟨hf' z hz.2, LinearMap.surjective_of_injective (f := A.toLinearMap) (hf' z hz.2)⟩
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv (hat.of_le (by simp)) hb]
  exact image_mem_map ((hV.sdiff hP.isClosed).mem_nhds hz)

/-- A puncture with the side of the band about `γ j` whose other side is at infinity is inside
every loop whose union with the circles other than `γ j` does not cut the surface. -/
private theorem norm_lt_one_of_isPreconnected {γ : Fin n → Circle → X} {j : Fin n} {J : Set X}
    (hγd : Pairwise fun i l => Disjoint (range (γ i)) (range (γ l)))
    (hJ : ∀ l, Disjoint J (range (γ l)))
    (hconn : IsPreconnected ((⋃ l ∈ ({j}ᶜ : Set (Fin n)), range (γ l)) ∪ J)ᶜ)
    {f : ℂ → X} {P : Set ℂ} (hP : P.Finite) (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ)
    (hf' : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) (hfi : InjOn f Pᶜ)
    (himg : f '' Pᶜ = (⋃ i, range (γ i))ᶜ) {τ τ' : ℂ → ℂ} (hτ : Continuous τ)
    (hτ' : ∀ x, τ (τ' x) = x) (hJτ : ∀ z ∈ Pᶜ, f z ∈ J ↔ ‖τ z‖ = 1)
    {e : ℝ × ℝ → X} (heo : IsOpenMap e) (hecore : range (fun t => e (t, 0)) = range (γ j))
    {l : ℂ} (hl : ‖τ l‖ ≠ 1) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsides : ∀ t r, r ≠ 0 → |r| < r₀ →
      ∃ z ∈ Pᶜ, f z = e (t, r) ∧ (1 < ‖τ l‖ → 1 < ‖τ z‖)) :
    ‖τ l‖ < 1 := by
  rcases lt_or_gt_of_ne hl with h | h
  · exact h
  exfalso
  set Uin : Set X := f '' ({z | ‖τ z‖ < 1} \ P)
  set W : Set X := f '' ({z | 1 < ‖τ z‖} \ P) ∪ e '' (univ ×ˢ Ioo (-r₀) r₀)
  set Mset : Set X := ((⋃ l ∈ ({j}ᶜ : Set (Fin n)), range (γ l)) ∪ J)ᶜ with hM
  have hW : IsOpen W := (isOpen_image_diff hP hf hf' (isOpen_lt continuous_const hτ.norm)).union
    (heo _ (isOpen_univ.prod isOpen_Ioo))
  have hUin : IsOpen Uin := isOpen_image_diff hP hf hf' (isOpen_lt hτ.norm continuous_const)
  have hcover : Mset ⊆ Uin ∪ W := by
    intro x hx
    simp only [hM, mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists, mem_singleton_iff,
      exists_prop, not_and] at hx
    by_cases hxU : x ∈ f '' Pᶜ
    · obtain ⟨z, hz, rfl⟩ := hxU
      rcases lt_or_gt_of_ne fun h' : ‖τ z‖ = 1 => hx.2 ((hJτ z hz).2 h') with h' | h'
      · exact Or.inl ⟨z, ⟨h', hz⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨z, ⟨h', hz⟩, rfl⟩)
    · rw [himg, notMem_compl_iff, mem_iUnion] at hxU
      obtain ⟨i, hi⟩ := hxU
      obtain rfl : i = j := by_contra fun hne => hx.1 i hne hi
      rw [← hecore] at hi
      obtain ⟨t, rfl⟩ := hi
      exact Or.inr (Or.inr ⟨(t, 0), ⟨mem_univ _, by simp [hr₀]⟩, rfl⟩)
  have hcore : e (0, 0) ∈ Mset := by
    have ht : e (0, 0) ∈ range (γ j) := hecore ▸ mem_range_self 0
    simp only [hM, mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists, mem_singleton_iff]
    exact ⟨fun i hne hi => Set.disjoint_left.1 (hγd hne) hi ht,
      fun hc' => Set.disjoint_left.1 (hJ j) hc' ht⟩
  obtain ⟨z, hz, hzP⟩ : ∃ z, ‖τ z‖ < 1 ∧ z ∈ Pᶜ := by
    have ho : IsOpen {z | ‖τ z‖ < 1} := isOpen_lt hτ.norm continuous_const
    have hne : τ' 0 ∈ {z | ‖τ z‖ < 1} := by simp [hτ']
    exact ((infinite_of_mem_nhds _ (ho.mem_nhds hne)).sdiff hP).nonempty
  have hzM : f z ∈ Mset := by
    have hzU : f z ∈ (⋃ i, range (γ i))ᶜ := himg ▸ mem_image_of_mem f hzP
    simp only [hM, mem_compl_iff, mem_union, not_or, mem_iUnion, not_exists, mem_singleton_iff]
    exact ⟨fun i _ hi => hzU (mem_iUnion.2 ⟨i, hi⟩), fun h' => hz.ne ((hJτ z hzP).1 h')⟩
  obtain ⟨-, -, ⟨w, hw, rfl⟩, hx2⟩ := hconn Uin W hUin hW hcover
    ⟨f z, hzM, z, ⟨hz, hzP⟩, rfl⟩
    ⟨_, hcore, Or.inr ⟨(0, 0), ⟨mem_univ _, by simp [hr₀]⟩, rfl⟩⟩
  have hw1 : ‖τ w‖ < 1 := hw.1
  rcases hx2 with ⟨w', hw', he⟩ | ⟨⟨t, r⟩, ⟨-, hr⟩, he⟩
  · rw [hfi hw'.2 hw.2 he] at hw'
    exact lt_asymm hw1 hw'.1
  · rcases eq_or_ne r 0 with rfl | hr'
    · have h1 : f w ∈ (⋃ i, range (γ i))ᶜ := himg ▸ mem_image_of_mem f hw.2
      rw [← he] at h1
      exact h1 (mem_iUnion.2 ⟨j, hecore ▸ mem_range_self t⟩)
    · obtain ⟨z', hz', he', ho⟩ := hsides t r hr' (abs_lt.2 hr)
      rw [hfi hz' hw.2 (he'.trans he)] at ho
      exact lt_asymm hw1 (ho h)

/-- Round coordinates with the puncture of `γ j` inside give an exchange model. -/
private theorem exists_exchangeModel_of_rounding {γ : Fin n → Circle → X} {j : Fin n} {J : Set X}
    {f : ℂ → X} {N : ℕ} {P : Set ℂ} (hP : P = range fun l : Fin N => ((l : ℕ) : ℂ))
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ)
    (hfd : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)) (hinjf : InjOn f Pᶜ)
    (himg : f '' Pᶜ = (⋃ i, range (γ i))ᶜ) (hJ : J ⊆ (⋃ i, range (γ i))ᶜ) {δ : ℝ}
    {i : Fin N → Fin n} {l₀ : Fin N} (hi₀ : i l₀ = j) (hi : ∀ l, l ≠ l₀ → i l ≠ j)
    (hA : ∀ l : Fin N, ∃ A, IsSmoothEnd 𝓘(ℝ, ℂ) f ((l : ℕ) : ℂ) 0 A δ ∧
      A '' sphere 0 1 = range (γ (i l)))
    {τ τ' : ℂ → ℂ} (hτd : ContDiff ℝ ∞ τ) (hτ'd : ContDiff ℝ ∞ τ') (hτ₁ : ∀ x, τ' (τ x) = x)
    (hτ₂ : ∀ x, τ (τ' x) = x) (hτdet : ∀ x, 0 < (fderiv ℝ τ x).det)
    (hL : ∀ z ∈ Pᶜ, f z ∈ J ↔ ‖τ z‖ = 1) (hP1 : ∀ z ∈ P, ‖τ z‖ ≠ 1)
    (hl₀ : ‖τ ((l₀ : ℕ) : ℂ)‖ < 1) {e : ℝ × ℝ → X} (hec : Continuous e)
    (hecore : range (fun t => e (t, 0)) = range (γ j)) {b : Bool} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hnear : ∀ t r, 0 < r → r < r₀ →
      ∃ z ∈ Pᶜ, f z = e (t, bif b then r else -r) ∧ ‖τ z‖ < 1)
    (hfar : ∀ t r, 0 < r → r < r₀ →
      ∃ z, z ∉ P ∧ τ z = z ∧ 1 < ‖z‖ ∧ ‖z‖ = r⁻¹ ∧ f z = e (t, bif (!b) then r else -r)) :
    ∃ M : ExchangeModel γ j J, ∃ r₀ > 0, ∀ t r, 0 < r → r < r₀ →
      e (t, bif b then r else -r) ∈ M.inner ∧ e (t, bif (!b) then r else -r) ∈ M.outer := by
  classical
  subst hP
  set P : Set ℂ := range fun l : Fin N => ((l : ℕ) : ℂ)
  have hPfin : P.Finite := finite_range _
  have hPo : IsOpen Pᶜ := hPfin.isClosed.isOpen_compl
  -- the punctures inside
  set S : Finset (Fin N) := Finset.univ.filter fun l => ‖τ ((l : ℕ) : ℂ)‖ < 1 with hS
  have hl₀S : l₀ ∈ S := by simp [hS, hl₀]
  obtain ⟨m, hm⟩ : ∃ m, S.card = m + 1 :=
    ⟨S.card - 1, (Nat.succ_pred_eq_of_pos (Finset.card_pos.2 ⟨l₀, hl₀S⟩)).symm⟩
  obtain ⟨p, hp, hp0, hpS⟩ : ∃ p : Fin (m + 1) → Fin N, Injective p ∧ p 0 = l₀ ∧
      ∀ l, l ∈ S ↔ ∃ k, p k = l := by
    let u : Fin (m + 1) ≃ S := (S.equivFinOfCardEq hm).symm
    let u' := (Equiv.swap 0 (u.symm ⟨l₀, hl₀S⟩)).trans u
    refine ⟨fun k => u' k, Subtype.val_injective.comp u'.injective, by simp [u'],
      fun l => ⟨fun h => ⟨u'.symm ⟨l, h⟩, by simp⟩, ?_⟩⟩
    rintro ⟨k, rfl⟩
    exact (u' k).2
  have hcast : Injective fun l : Fin N => ((l : ℕ) : ℂ) :=
    Nat.cast_injective.comp Fin.val_injective
  obtain ⟨Φ, Ψ, hΨd, hΨi, hΨΦ, hΦΨ, hball, hout, hgerm⟩ := exists_normalising hτd hτ'd hτ₁ hτ₂
    hτdet (p := fun k => ((p k : ℕ) : ℂ)) (hcast.comp hp)
    (fun k => (Finset.mem_filter.1 ((hpS _).2 ⟨k, rfl⟩)).2)
  set s := nestedRadius m with hsdef
  have hs : 0 < s := nestedRadius_pos m
  have hΨP : ∀ w ∈ (Φ '' P)ᶜ, Ψ w ∈ Pᶜ := fun w hw hwP => hw ⟨Ψ w, hwP, hΦΨ w⟩
  have hnP : ∀ z, z ∉ P → Φ z ∉ Φ '' P := fun z hz ⟨z', hz', h⟩ => hz (by
    rw [← hΨΦ z, ← h, hΨΦ]; exact hz')
  choose A' hA' hA'r using hA
  choose ε hε hεe using fun k => Metric.eventually_nhds_iff.1 (hgerm k)
  let k' : ℕ → Fin (m + 1) := fun k => if h : k < m + 1 then ⟨k, h⟩ else 0
  have hk' : ∀ k, k ≤ m → ((k' k : Fin (m + 1)) : ℕ) = k := fun k hk => by
    simp only [k', dif_pos (Nat.lt_succ_iff.2 hk)]
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (f ∘ Ψ) (Φ '' P)ᶜ := fun w hw =>
    ((hf.contMDiffAt (hPo.mem_nhds (hΨP w hw))).comp w
      hΨd.contDiffAt.contMDiffAt).contMDiffWithinAt
  have hends : ∀ k ≤ m, IsSmoothEnd 𝓘(ℝ, ℂ) (f ∘ Ψ) (axisPoint k) 0 (A' (p (k' k)))
      (min δ (ε (k' k))) := fun k hk => by
    have h := hA' (p (k' k))
    have hsub : unitAnnulus (min δ (ε (k' k))) ⊆ unitAnnulus δ := fun ζ hζ =>
      lt_of_lt_of_le (show |‖ζ‖ - 1| < _ from hζ) (min_le_left _ _)
    refine ⟨lt_min h.pos (hε _), (min_le_left _ _).trans h.le_one, h.contMDiffOn.mono hsub,
      fun ζ hζ => h.injective_mfderiv ζ (hsub hζ), h.injOn, fun ζ hζ h1 => ?_⟩
    have hζ' : |‖ζ‖ - 1| < min δ (ε (k' k)) := hζ
    have hv : dist (radialMap (fun r => (r - 1 + 0) / r) ζ) 0 < ε (k' k) := by
      rw [dist_zero_right, norm_radialMap_div (h := fun r => r - 1 + 0)
        (norm_pos_iff.1 (by linarith)) (by linarith), add_zero]
      exact lt_of_le_of_lt (le_abs_self _) (hζ'.trans_le (min_le_right _ _))
    rw [h.eq ζ (hsub hζ) h1, Function.comp_apply]
    conv_rhs => rw [show axisPoint k = axisPoint (k' k) by rw [hk' k hk]]
    rw [hεe (k' k) hv]
  have hidx : ∀ k, 1 ≤ k → k ≤ m → i (p (k' k)) ≠ j := fun k h1 hk => hi _ fun h => by
    have := congrArg Fin.val (hp (h.trans hp0.symm))
    rw [hk' k hk, Fin.val_zero] at this
    omega
  have heq : ∀ z ∈ Φ '' P, ‖z‖ ≤ s → ∃ k ≤ m, z = axisPoint k := by
    rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩ hle
    have hin : ‖τ ((l : ℕ) : ℂ)‖ < 1 := by
      rcases lt_or_gt_of_ne (hP1 _ ⟨l, rfl⟩) with h | h
      · exact h
      · rw [hout _ h.le] at hle; nlinarith
    obtain ⟨k, rfl⟩ := (hpS l).1 (by simp [hS, hin])
    refine ⟨k, Nat.lt_succ_iff.1 k.2, ?_⟩
    have := congrArg Φ (hgerm k).self_of_nhds
    rw [hΦΨ, add_zero, add_zero] at this
    exact this.symm
  have hsph : (f ∘ Ψ) '' sphere 0 s = J := by
    apply Subset.antisymm
    · rintro _ ⟨w, hw, rfl⟩
      rw [mem_sphere_zero_iff_norm] at hw
      have h1 : 1 ≤ ‖τ (Ψ w)‖ := not_lt.1 fun h => by
        have := (hball _).2 h
        rw [hΦΨ, hw] at this; exact lt_irrefl _ this
      have h2 : ‖τ (Ψ w)‖ = 1 := by
        have := hout _ h1
        rw [hΦΨ, hw] at this
        exact mul_left_cancel₀ hs.ne' ((mul_one s).trans this).symm
      exact (hL _ fun hP => hP1 _ hP h2).2 h2
    · intro y hy
      obtain ⟨z, hz, rfl⟩ : y ∈ f '' Pᶜ := himg ▸ hJ hy
      have hu := (hL _ hz).1 hy
      refine ⟨Φ z, ?_, by simp [hΨΦ]⟩
      rw [mem_sphere_zero_iff_norm, hout _ hu.ge, hu, mul_one]
  have hclos : ∀ C : ℝ, range (γ j) ⊆ closure ((f ∘ Ψ) '' ({z | C < ‖z‖} \ Φ '' P)) := fun C => by
    rw [← hecore]
    rintro _ ⟨t, rfl⟩
    have hcont : Tendsto (fun r : ℝ => e (t, bif (!b) then r else -r)) (𝓝[>] 0)
        (𝓝 (e (t, 0))) := by
      have h : Continuous fun r : ℝ => e (t, bif (!b) then r else -r) :=
        hec.comp (continuous_const.prodMk (by
          cases b <;> simp only [Bool.not_false, Bool.not_true, cond_true, cond_false] <;>
            fun_prop))
      have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      have h0 : (bif (!b) then (0 : ℝ) else -0) = 0 := by cases b <;> simp
      rwa [h0] at this
    refine mem_closure_of_tendsto hcont ?_
    have hpos : (0 : ℝ) < min r₀ (s / (|C| + 1)) := lt_min hr₀ (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hpos] with r hr
    obtain ⟨z, hzP, hτz, h1z, hzr, he⟩ := hfar t r hr.1 (hr.2.trans_le (min_le_left _ _))
    refine ⟨Φ z, ⟨?_, hnP z hzP⟩, by simp [hΨΦ, he]⟩
    show C < ‖Φ z‖
    rw [hout z (by rw [hτz]; exact h1z.le), hτz, hzr, ← div_eq_mul_inv, lt_div_iff₀ hr.1]
    have h2 := (lt_div_iff₀ (by positivity)).1 (hr.2.trans_le (min_le_right _ _))
    nlinarith [le_abs_self C, hr.1]
  have himg' : (f ∘ Ψ) '' (Φ '' P)ᶜ = (⋃ i, range (γ i))ᶜ := by
    rw [image_comp, show Ψ '' (Φ '' P)ᶜ = Pᶜ from Subset.antisymm (image_subset_iff.2 hΨP)
      fun z hz => ⟨Φ z, hnP z hz, hΨΦ z⟩, himg]
  refine ⟨⟨f ∘ Ψ, Φ '' P, m, fun k => i (p (k' k)), fun k => A' (p (k' k)),
    fun k => min δ (ε (k' k)), hPfin.image _, hsmooth, fun w hw => ?_, fun w hw w' hw' h => ?_,
    himg', hends, ?_, fun k h1 hk => ⟨hidx k h1 hk, hA'r _⟩, heq, hsph, hclos⟩, r₀, hr₀,
    fun t r hr hr' => ⟨?_, ?_⟩⟩
  · exact injective_mfderiv_comp_plane hΨd.contDiffAt (hΨi w)
      (hf.contMDiffAt (hPo.mem_nhds (hΨP w hw))) (hfd _ (hΨP w hw))
  · rw [← hΦΨ w, ← hΦΨ w', hinjf (hΨP w hw) (hΨP w' hw') h]
  · have : k' 0 = 0 := Fin.ext (hk' 0 (Nat.zero_le m))
    rw [this, hA'r, hp0, hi₀]
  · obtain ⟨z, hz, he, hin⟩ := hnear t r hr hr'
    exact ⟨Φ z, ⟨mem_ball_zero_iff.2 ((hball z).2 hin), hnP z hz⟩, by simp [hΨΦ, he]⟩
  · obtain ⟨z, hzP, hτz, h1z, -, he⟩ := hfar t r hr hr'
    refine ⟨Φ z, ⟨?_, hnP z hzP⟩, by simp [hΨΦ, he]⟩
    show Φ z ∉ closedBall 0 s
    rw [mem_closedBall_zero_iff, not_le, hout z (by rw [hτz]; exact h1z.le), hτz]
    exact lt_mul_of_one_lt_right hs h1z

variable [T2Space X] [IsManifold 𝓘(ℂ) ω X]

/-- With the side `!b` of the band about `γ j` at infinity and the side `b` at a puncture, there
is an exchange model with the first side outside and the second inside. -/
private theorem exists_exchangeModel_side {avoid : Set X} {γ : Fin n → Circle → X} {j : Fin n}
    {c : Circle → X} (hγ : IsSystem avoid γ)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcd : ∀ l, Disjoint (range c) (range (γ l)))
    (hconn : IsPreconnected ((⋃ l ∈ ({j}ᶜ : Set (Fin n)), range (γ l)) ∪ range c)ᶜ)
    {e : Fin n → ℝ × ℝ → X} (hec : Continuous (e j)) (heo : IsOpenMap (e j))
    (hecore : range (fun t => e j (t, 0)) = range (γ j)) {N : ℕ}
    {E : Fin n × Bool ≃ Option (Fin N)} {f : ℂ → X} {g : X → ℂ} {δ : ℝ}
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ)
    (hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g (⋃ i, range (γ i))ᶜ)
    (hinv : InvOn g f (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ (⋃ i, range (γ i))ᶜ)
    (hmf : MapsTo f (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ (⋃ i, range (γ i))ᶜ)
    (hmg : MapsTo g (⋃ i, range (γ i))ᶜ (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ)
    (hδ : 0 < δ)
    (hend : ∀ i b (l : Fin N), E (i, b) = some l →
      (∀ t r, 0 < r → r < δ →
        e i (t, bif b then r else -r) ∈ f '' {z | ‖z - ((l : ℕ) : ℂ)‖ = r}) ∧
      ∃ A, IsSmoothEnd 𝓘(ℝ, ℂ) f ((l : ℕ) : ℂ) 0 A δ ∧ A '' sphere 0 1 = range (γ i))
    (hinf : ∀ i b, E (i, b) = none → ∀ t r, 0 < r → r < δ →
      e i (t, bif b then r else -r) ∈ f '' {z | ‖z‖ = r⁻¹})
    {b : Bool} {l₀ : Fin N} (hE₀ : E (j, b) = some l₀) (hE₁ : E (j, !b) = none) :
    ∃ M : ExchangeModel γ j (range c), ∃ r₀ > 0, ∀ t r, 0 < r → r < r₀ →
      e j (t, bif b then r else -r) ∈ M.inner ∧ e j (t, bif (!b) then r else -r) ∈ M.outer := by
  classical
  set P : Set ℂ := range fun l : Fin N => ((l : ℕ) : ℂ) with hPdef
  have hPfin : P.Finite := finite_range _
  have hPo : IsOpen Pᶜ := hPfin.isClosed.isOpen_compl
  set U : Set X := (⋃ i, range (γ i))ᶜ with hU
  have hUo : IsOpen U := (isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hγ.isSmoothEmbedding i).contMDiff.continuous).isClosed).isOpen_compl
  have hcU : ∀ u, c u ∈ U := fun u => by
    rw [hU, mem_compl_iff, mem_iUnion, not_exists]
    exact fun i hi => Set.disjoint_left.1 (hcd i) (mem_range_self u) hi
  have hinjf : InjOn f Pᶜ := hinv.1.injOn
  have himg : f '' Pᶜ = U := Subset.antisymm (image_subset_iff.2 hmf) fun y hy =>
    ⟨g y, hmg hy, hinv.2 hy⟩
  have hfd : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) := fun z hz =>
    injective_mfderiv_of_leftInverse
      ((hf.contMDiffAt (hPo.mem_nhds hz)).mdifferentiableAt (by simp))
      ((hg.contMDiffAt (hUo.mem_nhds (hmf hz))).mdifferentiableAt (by simp))
      (eventually_of_mem (hPo.mem_nhds hz) fun y hy => hinv.1 hy)
  have hgd : ∀ y ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g y) := fun y hy =>
    injective_mfderiv_of_leftInverse
      ((hg.contMDiffAt (hUo.mem_nhds hy)).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hPo.mem_nhds (hmg hy))).mdifferentiableAt (by simp))
      (eventually_of_mem (hUo.mem_nhds hy) fun x hx => hinv.2 hx)
  -- the loop and a motion making it round
  set q : ℝ → Circle := fun t => Circle.exp (2 * π * t)
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  have hqr : range q = univ := by
    refine range_eq_univ.2 fun u => ?_
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact ⟨s / (2 * π), congrArg Circle.exp (mul_div_cancel₀ _ h2π)⟩
  have hloop : Canon.PlaneCurves.IsLoop fun t => g (c (q t)) := by
    have hgc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (g ∘ c) := fun u =>
      (hg.contMDiffAt (hUo.mem_nhds (hcU u))).comp u hc.contMDiff.contMDiffAt
    have hq : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ q :=
      contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
    refine ⟨contMDiff_iff_contDiff.1 (hgc.comp hq), fun t => by simp [q, mul_add, Circle.exp_add],
      fun s t h => ?_, fun t => ?_⟩
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hc.isEmbedding.injective
        (hinv.2.injOn (hcU _) (hcU _) h))
      exact ⟨-m, mul_left_cancel₀ h2π (by push_cast; linarith)⟩
    · have hqd := Manifold.isLocalDiffeomorph_circleExp_mul (n := ∞) h2π t
      have hgcd : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (g ∘ c) (q t)) := by
        rw [mfderiv_comp _ ((hg.contMDiffAt (hUo.mem_nhds (hcU _))).mdifferentiableAt (by simp))
          (hc.contMDiff.mdifferentiableAt (by simp))]
        exact (hgd _ (hcU _)).comp (hc.isImmersion.injective_mfderiv (by simp) _)
      intro h0
      have hinj : Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ((g ∘ c) ∘ q) t) := by
        rw [mfderiv_comp t (hgc.mdifferentiableAt (by simp)) (hqd.mdifferentiableAt (by simp))]
        exact hgcd.comp (hqd.bijective_mfderiv (by simp)).1
      rw [mfderiv_eq_fderiv] at hinj
      refine one_ne_zero (α := ℝ) (hinj ?_)
      exact (fderiv_apply_one_eq_deriv.trans h0).trans (map_zero _).symm
  obtain ⟨τ, τ', hτd, hτ'd, hτ₁, hτ₂, hτdet, hτL, ρ, hρ⟩ := exists_rounding hPfin hloop
  have hL : ∀ z ∈ Pᶜ, f z ∈ range c ↔ ‖τ z‖ = 1 := fun z hz => by
    rw [hτL]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨t, rfl⟩ : u ∈ range q := hqr ▸ mem_univ u
      exact ⟨t, by show g (c (q t)) = z; rw [hu, hinv.1 hz]⟩
    · rintro ⟨t, rfl⟩
      show f (g (c (q t))) ∈ range c
      rw [hinv.2 (hcU _)]
      exact mem_range_self _
  have hP1 : ∀ z ∈ P, ‖τ z‖ ≠ 1 := fun z hz h => by
    obtain ⟨t, rfl⟩ := (hτL z).1 h
    exact hmg (hcU (q t)) hz
  -- where the sides of `γ j` are
  have hτc : Continuous τ := hτd.continuous
  obtain ⟨r₁, hr₁, hfar⟩ : ∃ r₁ > 0, ∀ t r, 0 < r → r < r₁ →
      ∃ z, ρ < ‖z‖ ∧ ‖z‖ = r⁻¹ ∧ f z = e j (t, bif (!b) then r else -r) := by
    refine ⟨min δ (|ρ| + 1)⁻¹, lt_min hδ (by positivity), fun t r hr hr1 => ?_⟩
    obtain ⟨z, hz, he⟩ := hinf j (!b) hE₁ t r hr (hr1.trans_le (min_le_left _ _))
    refine ⟨z, ?_, hz, he⟩
    rw [show ‖z‖ = r⁻¹ from hz]
    have h1 := (inv_lt_inv₀ (by positivity) hr).2 (hr1.trans_le (min_le_right _ _))
    rw [inv_inv] at h1
    linarith [le_abs_self ρ]
  obtain ⟨η, hη, hηP⟩ : ∃ η > 0, ∀ z, ‖z - ((l₀ : ℕ) : ℂ)‖ < η → z ≠ ((l₀ : ℕ) : ℂ) →
      z ∉ P ∧ (‖τ ((l₀ : ℕ) : ℂ)‖ < 1 → ‖τ z‖ < 1) ∧
        (1 < ‖τ ((l₀ : ℕ) : ℂ)‖ → 1 < ‖τ z‖) := by
    have h1 : ∀ᶠ z in 𝓝 ((l₀ : ℕ) : ℂ), z ∉ P \ {((l₀ : ℕ) : ℂ)} :=
      (hPfin.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    have h2 : ∀ᶠ z in 𝓝 ((l₀ : ℕ) : ℂ), (‖τ ((l₀ : ℕ) : ℂ)‖ < 1 → ‖τ z‖ < 1) := by
      by_cases h : ‖τ ((l₀ : ℕ) : ℂ)‖ < 1
      · filter_upwards [hτc.norm.continuousAt.eventually (gt_mem_nhds h)] with z hz _ using hz
      · exact Eventually.of_forall fun z h' => absurd h' h
    have h3 : ∀ᶠ z in 𝓝 ((l₀ : ℕ) : ℂ), (1 < ‖τ ((l₀ : ℕ) : ℂ)‖ → 1 < ‖τ z‖) := by
      by_cases h : 1 < ‖τ ((l₀ : ℕ) : ℂ)‖
      · filter_upwards [hτc.norm.continuousAt.eventually (lt_mem_nhds h)] with z hz _ using hz
      · exact Eventually.of_forall fun z h' => absurd h' h
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
    refine ⟨η, hη, fun z hz hne => ?_⟩
    obtain ⟨a1, a2, a3⟩ := hball (show dist z _ < η by rwa [dist_eq_norm])
    exact ⟨fun h => a1 ⟨h, hne⟩, a2, a3⟩
  set r₀ := min (min δ η) r₁
  have hr₀ : 0 < r₀ := lt_min (lt_min hδ hη) hr₁
  have hnear : ∀ t r, 0 < r → r < r₀ → ∃ z ∈ Pᶜ, f z = e j (t, bif b then r else -r) ∧
      (‖τ ((l₀ : ℕ) : ℂ)‖ < 1 → ‖τ z‖ < 1) ∧ (1 < ‖τ ((l₀ : ℕ) : ℂ)‖ → 1 < ‖τ z‖) := by
    intro t r hr hr'
    obtain ⟨h1, h2⟩ := lt_min_iff.1 (lt_min_iff.1 hr').1
    obtain ⟨z, hz, he⟩ := (hend j b l₀ hE₀).1 t r hr h1
    have hz' : ‖z - ((l₀ : ℕ) : ℂ)‖ = r := hz
    obtain ⟨a1, a2⟩ := hηP z (by rw [hz']; exact h2)
      (fun h => hr.ne' (by rw [← hz', h, sub_self, norm_zero]))
    exact ⟨z, a1, he, a2⟩
  have hl₀ : ‖τ ((l₀ : ℕ) : ℂ)‖ < 1 := by
    refine norm_lt_one_of_isPreconnected hγ.disjoint hcd hconn hPfin hf hfd hinjf himg hτc hτ₂ hL
      heo hecore (hP1 _ ⟨l₀, rfl⟩) hr₀ fun t r hr hr' => ?_
    have key : ∀ s, 0 < s → s < r₀ → ∀ b', ∃ z ∈ Pᶜ, f z = e j (t, bif b' then s else -s) ∧
        (1 < ‖τ ((l₀ : ℕ) : ℂ)‖ → 1 < ‖τ z‖) := by
      intro s hs hs' b'
      by_cases hb : b' = b
      · obtain ⟨z, hz, he, -, ho⟩ := hnear t s hs hs'
        exact ⟨z, hz, hb ▸ he, ho⟩
      · obtain ⟨z, hz, -, he⟩ := hfar t s hs (hs'.trans_le (min_le_right _ _))
        obtain ⟨ht, hP, h1⟩ := hρ z hz
        obtain rfl : b' = !b := Bool.eq_not.2 hb
        exact ⟨z, hP, he, fun _ => by rwa [ht]⟩
    rcases lt_or_gt_of_ne hr with h | h
    · simpa using key (-r) (neg_pos.2 h) (by linarith [(abs_lt.1 hr').1]) false
    · simpa using key r h (abs_lt.1 hr').2 true
  -- assemble
  refine exists_exchangeModel_of_rounding (τ := τ) (P := P) rfl hf hfd hinjf himg
    (range_subset_iff.2 hcU) (i := fun l => (E.symm (some l)).1) (l₀ := l₀)
    (by rw [← hE₀, E.symm_apply_apply]) (fun l hl hj => hl ?_)
    (fun l => (hend (E.symm (some l)).1 (E.symm (some l)).2 l (E.apply_symm_apply _)).2)
    hτd hτ'd hτ₁ hτ₂ hτdet hL hP1 hl₀ hec hecore hr₀
    (fun t r hr hr' => ?_) fun t r hr hr' => ?_
  · obtain ⟨i, b', hib⟩ : ∃ i b', E.symm (some l) = (i, b') := ⟨_, _, rfl⟩
    simp only [hib] at hj
    have hEp : E (j, b') = some l := by rw [← hj, ← hib, E.apply_symm_apply]
    by_cases hb : b' = b
    · rw [hb, hE₀, Option.some.injEq] at hEp
      exact hEp.symm
    · rw [show b' = !b from Bool.eq_not.2 hb, hE₁] at hEp
      exact absurd hEp (by simp)
  · obtain ⟨z, hz, he, hin, -⟩ := hnear t r hr hr'
    exact ⟨z, hz, he, hin hl₀⟩
  · obtain ⟨z, hz, hzr, he⟩ := hfar t r hr (hr'.trans_le (min_le_right _ _))
    obtain ⟨hτz, hzP, h1z⟩ := hρ z hz
    exact ⟨z, hzP, hτz, h1z, hzr, he⟩

/-- A surface cut along a system `γ` has, for a further circle `c` disjoint from it which with
the circles other than `γ j` does not cut it, an exchange model in which a given connected set
off all these circles is not inside. -/
theorem exists_exchangeModel [CompactSpace X] {avoid : Set X} {γ : Fin n → Circle → X} {j : Fin n}
    {c : Circle → X} (hX : Surface.IsOfType X n 0 0) (hγ : IsSystem avoid γ)
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcd : ∀ l, Disjoint (range c) (range (γ l)))
    (hconn : IsPreconnected ((⋃ l ∈ ({j}ᶜ : Set (Fin n)), range (γ l)) ∪ range c)ᶜ)
    {C : Set X} (hC : IsPreconnected C) (hCd : Disjoint C ((⋃ i, range (γ i)) ∪ range c)) :
    ∃ M : ExchangeModel γ j (range c), ∀ z ∉ M.P, ‖z‖ ≤ nestedRadius M.m → M.f z ∉ C := by
  classical
  obtain ⟨e, he, -, hmodel⟩ := exists_planeModel hX hγ
  have hn : 0 < n := j.pos
  have hN : Nonempty (Fin n × Bool ≃ Option (Fin (2 * n - 1))) :=
    ⟨Fintype.equivOfCardEq (by simp; omega)⟩
  have hside : ∀ b : Bool, ∃ M : ExchangeModel γ j (range c), ∃ r₀ > 0, ∀ t r, 0 < r → r < r₀ →
      e j (t, bif b then r else -r) ∈ M.inner ∧
        e j (t, bif (!b) then r else -r) ∈ M.outer := by
    intro b
    obtain ⟨E₀⟩ := hN
    let l₀ : Fin (2 * n - 1) := ⟨0, by omega⟩
    let E₁ := E₀.trans (Equiv.swap (E₀ (j, b)) (some l₀))
    let E := E₁.trans (Equiv.swap (E₁ (j, !b)) none)
    have h1 : E₁ (j, b) = some l₀ := by simp [E₁]
    have hne : E₁ (j, !b) ≠ some l₀ := fun h => by
      have := congrArg Prod.snd (E₁.injective (h.trans h1.symm))
      simp at this
    have hE₀ : E (j, b) = some l₀ := by
      simp only [E, Equiv.trans_apply, h1]
      exact Equiv.swap_apply_of_ne_of_ne hne.symm (by simp)
    have hE₁ : E (j, !b) = none := by simp [E]
    obtain ⟨f, g, δ, hf, hg, hinv, hmf, hmg, hδ, -, hend, hinf⟩ := hmodel E
    exact exists_exchangeModel_side hγ hc hcd hconn (he j).1 (he j).2.1 (he j).2.2 hf hg hinv hmf
      hmg hδ hend hinf hE₀ hE₁
  have hsplit : ∀ M : ExchangeModel γ j (range c), IsPreconnected M.inner ∧
      Disjoint M.inner M.outer ∧ IsOpen M.inner ∧ IsOpen M.outer ∧
      M.inner ∪ M.outer = ((⋃ i, range (γ i)) ∪ range c)ᶜ := by
    intro M
    have hopen : ∀ V : Set ℂ, IsOpen V → IsOpen (M.f '' (V \ M.P)) := fun V hV =>
      isOpen_image_diff M.finite_P M.contMDiffOn M.injective_mfderiv hV
    refine ⟨(Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
      (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
        Complex.finrank_real_complex.symm)) isOpen_ball (convex_ball _ _).isPreconnected
      (fun x _ => BoundarylessManifold.isInteriorPoint) M.finite_P).image _
        (M.contMDiffOn.continuousOn.mono fun z hz => hz.2), ?_, hopen _ isOpen_ball,
      hopen _ isClosed_closedBall.isOpen_compl, ?_⟩
    · rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', h⟩
      rw [M.injOn hz'.2 hz.2 h] at hz'
      exact hz'.1 (ball_subset_closedBall hz.1)
    · rw [compl_union, ← M.image_compl]
      apply Subset.antisymm
      · rintro x (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩) <;>
          refine ⟨⟨z, hz.2, rfl⟩, fun hzc => ?_⟩ <;>
          obtain ⟨w, hw, hwe⟩ := M.image_sphere.superset hzc
        all_goals
          have hwP : w ∉ M.P := fun h => by
            obtain ⟨k, hk, rfl⟩ := M.eq_axisPoint w h (mem_sphere_zero_iff_norm.1 hw).le
            exact (norm_axisPoint_lt hk).ne (mem_sphere_zero_iff_norm.1 hw)
          rw [M.injOn hwP hz.2 hwe, mem_sphere_zero_iff_norm] at hw
        · have := mem_ball_zero_iff.1 hz.1
          linarith
        · exact hz.1 (mem_closedBall_zero_iff.2 hw.le)
      · rintro _ ⟨⟨z, hz, rfl⟩, hzc⟩
        rcases lt_trichotomy ‖z‖ (nestedRadius M.m) with h | h | h
        · exact Or.inl ⟨z, ⟨mem_ball_zero_iff.2 h, hz⟩, rfl⟩
        · exact absurd (M.image_sphere.subset ⟨z, mem_sphere_zero_iff_norm.2 h, rfl⟩) hzc
        · exact Or.inr ⟨z, ⟨fun h' => by rw [mem_closedBall_zero_iff] at h'; linarith, hz⟩, rfl⟩
  obtain ⟨M, r, hr, hM⟩ := hside true
  obtain ⟨M', r', hr', hM'⟩ := hside false
  obtain ⟨-, hdis, hoi, hoo, hun⟩ := hsplit M
  obtain ⟨-, hdis', hoi', hoo', hun'⟩ := hsplit M'
  have hout : ∀ N : ExchangeModel γ j (range c), C ⊆ N.outer →
      ∀ z ∉ N.P, ‖z‖ ≤ nestedRadius N.m → N.f z ∉ C := by
    intro N hN z hz hle hzC
    obtain ⟨w, hw, hwe⟩ := hN hzC
    rw [N.injOn hw.2 hz hwe] at hw
    exact hw.1 (mem_closedBall_zero_iff.2 hle)
  have hCsub : C ⊆ ((⋃ i, range (γ i)) ∪ range c)ᶜ := hCd.subset_compl_right
  rcases hC.subset_or_subset hoi hoo hdis (hun.symm ▸ hCsub) with h | h
  swap
  · exact ⟨M, hout M h⟩
  rcases hC.subset_or_subset hoi' hoo' hdis' (hun'.symm ▸ hCsub) with h' | h'
  swap
  · exact ⟨M', hout M' h'⟩
  rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨M, fun _ _ _ => notMem_empty _⟩
  exfalso
  obtain ⟨t, ht, ht'⟩ : ∃ t, 0 < t ∧ t < min r r' :=
    ⟨min r r' / 2, half_pos (lt_min hr hr'), half_lt_self (lt_min hr hr')⟩
  have h1 : e j (0, t) ∈ M.inner := by
    simpa using (hM 0 t ht (ht'.trans_le (min_le_left _ _))).1
  have h2 : e j (0, t) ∈ M'.outer := by
    simpa using (hM' 0 t ht (ht'.trans_le (min_le_right _ _))).2
  have hsub : M.inner ⊆ M'.inner ∪ M'.outer := by rw [hun', ← hun]; exact subset_union_left
  rcases (hsplit M).1.subset_or_subset hoi' hoo' hdis' hsub with hh | hh
  · exact Set.disjoint_left.1 hdis' (hh h1) h2
  · exact Set.disjoint_left.1 hdis' (h' hx) (hh (h hx))

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV
