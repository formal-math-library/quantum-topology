import Canon.Lemmas.Links2.Morse.BirthDeathPoint
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.GenericPath
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Birth–death points by jets

`Canon.IsBirthPoint` reads a family of functions in a chart around the point, as a function `G` of
the time and of a vector, and asks for `Canon.BirthJet.IsBirthJet`: the member of the family has a
critical point at which the second derivative has a kernel, and on no vector of this kernel the
third derivative or the time derivative of the differential vanishes. Where the family is smooth
this is the notion `Published2.BirthDeath.IsBirthDeathPoint`, which reads the family in the
preferred chart and asks that the kernel is a line.

## Main results

* `Published2.Links.BirthDeath.isBirthDeathPoint_iff_isBirthJet`: on a vector space.
* `Published2.Links.BirthDeath.isBirthDeathPoint_iff_isBirthPoint`: on a manifold.
-/

open Filter Topology Canon.BirthJet Published2.BirthDeath
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BirthDeath

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × E → ℝ} {t : ℝ} {y : E}

/-- The differential in space is the differential of the member of the family. -/
private theorem spaceD_eq (h : DifferentiableAt ℝ G (t, y)) :
    spaceD G (t, y) = fderiv ℝ (fun x => G (t, x)) y :=
  (HasFDerivAt.comp y h.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) t y)).fderiv.symm

/-- Near a point of smoothness the derivative in space is smooth. -/
private theorem contDiffAt_dir {m n : ℕ∞} (hmn : m + 1 ≤ n) {z : ℝ × E} (h : ContDiffAt ℝ n G z)
    (v : E) : ContDiffAt ℝ m (dir v G) z := by
  have h1 : ContDiffAt ℝ m (fderiv ℝ G) z := h.fderiv_right (by exact_mod_cast hmn)
  exact h1.clm_apply contDiffAt_const

/-- Near a point of smoothness the derivative in space is the derivative of the members. -/
private theorem eventually_dir_eq (h : ContDiffAt ℝ 1 G (t, y)) (v : E) :
    ∀ᶠ q : ℝ × E in 𝓝 (t, y), dir v G q = fderiv ℝ (fun x => G (q.1, x)) q.2 v := by
  filter_upwards [h.eventually (by simp)] with q hq
  exact DFunLike.congr_fun (spaceD_eq (hq.differentiableAt (by simp))) v

private theorem spaceD_dir_eq (h : ContDiffAt ℝ 2 G (t, y)) (u v : E) :
    spaceD (dir v G) (t, y) u = fderiv ℝ (fderiv ℝ fun x => G (t, x)) y u v := by
  have h1 : ContDiffAt ℝ 1 (dir v G) (t, y) := contDiffAt_dir (m := 1) (n := 2) le_rfl h v
  have h2 : ContDiffAt ℝ 2 (fun x => G (t, x)) y :=
    h.comp y (f := fun x => (t, x)) (contDiffAt_const.prodMk contDiffAt_id)
  have h3 : DifferentiableAt ℝ (fderiv ℝ fun x => G (t, x)) y :=
    (h2.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h4 : (fun x => dir v G (t, x)) =ᶠ[𝓝 y] fun x => fderiv ℝ (fun x => G (t, x)) x v :=
    (Continuous.prodMk_right t).continuousAt.eventually
      (eventually_dir_eq (h.of_le one_le_two) v)
  rw [spaceD_eq (h1.differentiableAt (by simp)), h4.fderiv_eq,
    fderiv_clm_apply h3 (differentiableAt_const v)]
  simp

private theorem timeD_dir_eq (h : ContDiffAt ℝ 2 G (t, y)) (v : E) :
    timeD (dir v G) (t, y) = deriv (fun s => fderiv ℝ (fun x => G (s, x)) y v) t := by
  have h1 : ContDiffAt ℝ 1 (dir v G) (t, y) := contDiffAt_dir (m := 1) (n := 2) le_rfl h v
  have h2 : (fun s => dir v G (s, y)) =ᶠ[𝓝 t] fun s => fderiv ℝ (fun x => G (s, x)) y v :=
    (Continuous.prodMk_left y).continuousAt.eventually
      (eventually_dir_eq (h.of_le one_le_two) v)
  rw [← h2.deriv_eq]
  exact ((h1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).prodMk (hasDerivAt_const t y))).deriv.symm

private theorem dir_dir_dir_eq (h : ContDiffAt ℝ 3 G (t, y)) (v : E) :
    dir v (dir v (dir v G)) (t, y) = iteratedDeriv 3 (fun r : ℝ => G (t, y + r • v)) 0 := by
  have h1 : Tendsto (fun r : ℝ => (t, y + r • v)) (𝓝 0) (𝓝 (t, y)) := by
    have : Continuous fun r : ℝ => (t, y + r • v) := by fun_prop
    simpa using this.tendsto 0
  have h2 {K : ℝ × E → ℝ} (hK : ContDiffAt ℝ 1 K (t, y)) :
      deriv (fun r : ℝ => K (t, y + r • v)) =ᶠ[𝓝 0] fun r => dir v K (t, y + r • v) := by
    filter_upwards [h1.eventually (hK.eventually (by simp))] with r hr
    have h3 : HasDerivAt (fun r : ℝ => (t, y + r • v)) ((0 : ℝ), v) r := by
      simpa using (hasDerivAt_const r t).prodMk (((hasDerivAt_id' r).smul_const v).const_add y)
    exact ((hr.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r h3).deriv
  have h4 : ContDiffAt ℝ 2 (dir v G) (t, y) := contDiffAt_dir (m := 2) (n := 3) le_rfl h v
  have h5 : ContDiffAt ℝ 1 (dir v (dir v G)) (t, y) :=
    contDiffAt_dir (m := 1) (n := 2) le_rfl h4 v
  have h6 := (h2 (h.of_le (by norm_cast))).deriv.trans (h2 (h4.of_le one_le_two))
  have h7 := (h6.deriv.trans (h2 h5)).self_of_nhds
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h7]
  simp

/-- The derivatives in space along a multiple of a vector. -/
private theorem dir_smul (c : ℝ) (v : E) (K : ℝ × E → ℝ) : dir (c • v) K = c • dir v K := by
  funext q
  simp [dir]

private theorem dir_const_smul (c : ℝ) (v : E) (K : ℝ × E → ℝ) : dir v (c • K) = c • dir v K := by
  funext q
  simp [dir, spaceD, fderiv_const_smul_field]

/-- The speed of the differential is linear in the vector. -/
private theorem timeD_dir_linear (h : ContDiffAt ℝ 2 G (t, y)) (a b : ℝ) (v w : E) :
    timeD (dir (a • v + b • w) G) (t, y) =
      a * timeD (dir v G) (t, y) + b * timeD (dir w G) (t, y) := by
  have h1 (u : E) : DifferentiableAt ℝ (dir u G) (t, y) :=
    (contDiffAt_dir (m := 1) (n := 2) le_rfl h u).differentiableAt (by simp)
  have h2 : dir (a • v + b • w) G = a • dir v G + b • dir w G := by
    funext q
    simp [dir]
  rw [h2, timeD, fderiv_add ((h1 v).const_smul a) ((h1 w).const_smul b), fderiv_const_smul_field,
    fderiv_const_smul_field]
  rfl

variable [FiniteDimensional ℝ E]

/-- **On a vector space the birth–death points are the births by jets.** -/
theorem isBirthDeathPoint_iff_isBirthJet :
    IsBirthDeathPoint 𝓘(ℝ, E) (fun s x => G (s, x)) t y ↔
      ContDiffAt ℝ ∞ G (t, y) ∧ IsBirthJet G (t, y) := by
  rw [isBirthDeathPoint_iff_fderiv]
  refine and_congr_right fun h => ?_
  have h3 : ContDiffAt ℝ 3 G (t, y) := h.of_le (by norm_cast)
  have h2 : ContDiffAt ℝ 2 G (t, y) := h.of_le (by norm_cast)
  have hm : ContDiffAt ℝ 2 (fun x => G (t, x)) y :=
    h2.comp y (f := fun x => (t, x)) (contDiffAt_const.prodMk contDiffAt_id)
  have hs := hm.isSymmSndFDerivAt (by simp)
  have hk (v : E) : spaceD (dir v G) (t, y) = 0 ↔ v ∈ LinearMap.ker
      (fderiv ℝ (fderiv ℝ fun x => G (t, x)) y : E →ₗ[ℝ] E →L[ℝ] ℝ) := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.ext_iff, ContinuousLinearMap.ext_iff]
    refine forall_congr' fun u => ?_
    rw [spaceD_dir_eq h2, hs.eq]
    rfl
  simp only [← dir_dir_dir_eq h3, ← timeD_dir_eq h2,
    ← spaceD_eq (h2.differentiableAt (by simp))]
  constructor
  · rintro ⟨h0, v, hv, h4, h5, h6⟩
    refine ⟨⟨v, hv, h0, (hk v).2 (h4 ▸ Submodule.mem_span_singleton_self v)⟩, ?_⟩
    rintro ⟨w, ⟨hw, -, h7⟩, h8⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 (h4 ▸ (hk w).1 h7)
    have hc : c ≠ 0 := fun hc => hw (by simp [hc])
    refine h8.elim (fun h8 => h5 ?_) fun h8 => h6 ?_
    · simpa [dir_smul, dir_const_smul, hc] using h8
    · simpa [dir_smul, timeD, fderiv_const_smul_field, hc] using h8
  · rintro ⟨⟨v, hv, h0, h4⟩, h5⟩
    have h6 : timeD (dir v G) (t, y) ≠ 0 := fun h6 => h5 ⟨v, ⟨hv, h0, h4⟩, .inr h6⟩
    refine ⟨h0, v, hv, le_antisymm (fun w hw => ?_) ?_,
      fun h6 => h5 ⟨v, ⟨hv, h0, h4⟩, .inl h6⟩, h6⟩
    · set a := timeD (dir v G) (t, y)
      set b := timeD (dir w G) (t, y) with hb
      have h7 : a • w + (-b) • v = 0 := by
        by_contra h7
        refine h5 ⟨a • w + (-b) • v, ⟨h7, h0, (hk _).2 ?_⟩, .inr ?_⟩
        · exact Submodule.add_mem _ (Submodule.smul_mem _ _ hw)
            (Submodule.smul_mem _ _ ((hk v).1 h4))
        · rw [timeD_dir_linear h2]
          ring
      refine Submodule.mem_span_singleton.2 ⟨a⁻¹ * b, ?_⟩
      have h8 : a • w = b • v := by simpa [add_neg_eq_zero] using h7
      rw [mul_smul, ← h8, smul_smul, inv_mul_cancel₀ h6, one_smul]
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (hk v).1 h4

end VectorSpace

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {F : ℝ → M → ℝ} {t : ℝ} {x : M}

/-- Birth–death points of a smooth family are found in any chart. -/
private theorem isBirthDeathPoint_chart_iff {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ M) (hx : x ∈ e.source)
    (hF : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (t, x)) :
    IsBirthDeathPoint (𝓡 n) F t x ↔
      IsBirthJet (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F q.1 (e.symm q.2)) (t, e x) := by
  let φ : PartialDiffeomorph (𝓡 n) (𝓡 n) M (EuclideanSpace ℝ (Fin n)) ∞ :=
    { e with
      contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas he
      contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas he }
  have h1 : IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ e x := φ.isLocalDiffeomorphAt _ _ _ hx
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ e.symm (e x) :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have h3 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F q.1 (e.symm q.2)) (t, e x) :=
    ContMDiffAt.comp_of_eq (g := fun q : ℝ × M => F q.1 q.2) hF
      (contMDiffAt_fst.prodMk (h2.comp (t, e x) contMDiffAt_snd)) (Prod.ext rfl (e.left_inv hx))
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin n) => F q.1 (e.symm q.2))
      (t, e x) := by
    rwa [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  refine (isBirthDeathPoint_comp_iff (G := fun s y => F s (e.symm y))
    BoundarylessManifold.isInteriorPoint h1.contMDiffAt
    (h1.mfderivToContinuousLinearEquiv (by simp)).bijective h4 ?_).trans
    (isBirthDeathPoint_iff_isBirthJet.trans (and_iff_right h4))
  filter_upwards [continuousAt_snd.eventually (e.open_source.mem_nhds hx)] with q hq
  exact congrArg (F q.1) (e.left_inv hq).symm

/-- **The birth–death points of a family of functions on a manifold are its births by jets, where
the family is smooth.** -/
theorem isBirthDeathPoint_iff_isBirthPoint :
    IsBirthDeathPoint (𝓡 n) F t x ↔
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 n)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (t, x) ∧
        Canon.IsBirthPoint n F t x := by
  refine ⟨fun h => ⟨h.1, chartAt _ x, IsManifold.chart_mem_maximalAtlas x, mem_chart_source _ x,
    (isBirthDeathPoint_chart_iff (IsManifold.chart_mem_maximalAtlas x) (mem_chart_source _ x)
      h.1).1 h⟩, ?_⟩
  rintro ⟨h, e, he, hx, h1⟩
  exact (isBirthDeathPoint_chart_iff he hx h).2 h1

end Published2.Links.BirthDeath
