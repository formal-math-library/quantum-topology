/-
Morse functions on a based surface with one minimum near the basepoint.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.PageFunction.Proofs.Existence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Export.Manifold.MorseSplitting
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.EmbeddedPushforward
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.Lens
import Canon.Lemmas.Surface.ComplementConnected
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.FinitePoints

/-!
# Heights for lenses

Near the basepoint and near another point a height is given by squares. On the rest of the surface
it is extended with saddles only. So the minimum is the only critical point below the basepoint.

## Main definitions

* `FurtherProofs.FloerNaturality.IsRoundHole`: heights with a round disc below a level.

## Main results

* `FurtherProofs.FloerNaturality.exists_isLensHeight_disc`: heights for lenses.
-/

noncomputable section

open Set Filter Function Metric Topology Canon
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

section Squares

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] {f : M → ℝ}
  {c : E2 → M} {y v : E2} {a b : ℝ}

/-- A function which is a square in coordinates is critical at the centre only, where it is not
degenerate. -/
private theorem eq_of_isCriticalPoint_square (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f)
    (hc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c) (hb : b ≠ 0)
    (h : ∀ᶠ z in 𝓝 y, f (c z) = a + b * ‖z - v‖ ^ 2)
    (hcr : IsCriticalPoint (𝓡 2) f (c y)) :
    y = v ∧ IsNondegenerateCriticalPoint (𝓡 2) f (c y) := by
  have hd : ∀ z, HasFDerivAt (fun z : E2 => a + b * ‖z - v‖ ^ 2) ((2 * b) • innerSL ℝ (z - v)) z :=
    fun z => by
      have h1 := (((hasFDerivAt_id z).sub_const v).norm_sq.const_mul b).const_add a
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
      simp
      ring
  have he : f ∘ c =ᶠ[𝓝 y] fun z => a + b * ‖z - v‖ ^ 2 := h
  have h1 := (_root_.Manifold.isCriticalPoint_iff_comp_of_isLocalDiffeomorphAt (hc y)
    (hf.mdifferentiableAt (by simp))).1 hcr
  have h2 : (2 * b) • innerSL ℝ (y - v) = 0 := by rw [← (hd y).fderiv, ← he.fderiv_eq, h1.2]
  have hb2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hb
  have h3 : fderiv ℝ (f ∘ c) =ᶠ[𝓝 y] fun z => (2 * b) • innerSL ℝ (z - v) :=
    he.fderiv.trans (.of_forall fun z => (hd z).fderiv)
  have h4 : HasFDerivAt (fun z : E2 => (2 * b) • innerSL ℝ (z - v)) ((2 * b) • innerSL ℝ) y :=
    ((innerSL ℝ).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const v)).const_smul (2 * b)
  have h5 := (_root_.Manifold.isNondegenerateCriticalPoint_iff_comp_of_isLocalDiffeomorphAt (hc y)
    (.of_forall hf)).2 ⟨h1, fun u hu => ⟨u, by
      rw [h3.fderiv_eq, h4.fderiv]
      exact mul_ne_zero hb2 (inner_self_ne_zero.2 hu)⟩⟩
  refine ⟨sub_eq_zero.1 (inner_self_eq_zero.1 (DFunLike.congr_fun
    ((smul_eq_zero_iff_right hb2).1 h2) (y - v))), BoundarylessManifold.isInteriorPoint,
    (hf (c y)).of_le (by norm_cast), hcr, fun u hu => by_contra fun hne => ?_⟩
  obtain ⟨w, hw⟩ := h5.2.2 u hne
  rw [Export.Manifold3.chartHessianB_eq_chartHessian] at hw
  exact hw (hu w)

omit [IsManifold (𝓡 2) ∞ M] in
/-- A smooth function which is a square in a disc and small outside. -/
private theorem exists_square [T2Space M] (hc : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ c)
    (hi : Injective c) (v : E2) (ha : a ∈ Ioo 1 4) :
    ∃ g : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g ∧ (∀ y ∈ ball v 2, g (c y) = a - ‖y - v‖ ^ 2) ∧
      ∀ x ∉ c '' closedBall v 1, g x < a - 1 := by
  let β : ContDiffBump v := ⟨2, 3, by norm_num, by norm_num⟩
  refine ⟨extend c (fun y => β y * (a - ‖y - v‖ ^ 2)) 0,
    DInvariant.Manifold.contMDiff_extend_zero hc hi
      (β.contDiff.mul (contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contMDiff
      (isCompact_closedBall v 3) fun y hy => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · rw [β.zero_of_le_dist (not_le.1 hy).le, zero_mul]
  · rw [hi.extend_apply, β.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  · by_cases h : x ∈ range c
    · obtain ⟨y, rfl⟩ := h
      have h1 : 1 < ‖y - v‖ := not_le.1 fun h => hx ⟨y, mem_closedBall_iff_norm.2 h, rfl⟩
      rw [hi.extend_apply]
      by_cases h2 : y ∈ closedBall v 2
      · rw [β.one_of_mem_closedBall h2]
        nlinarith
      · have h3 : 2 < ‖y - v‖ := not_le.1 fun h => h2 (mem_closedBall_iff_norm.2 h)
        have h4 : a - ‖y - v‖ ^ 2 ≤ 0 := by nlinarith [ha.2]
        linarith [mul_nonpos_of_nonneg_of_nonpos (β.nonneg (x := y)) h4, ha.1]
    · rw [extend_apply' _ _ _ h]
      exact sub_pos.2 ha.1

variable {D : Fin 2 → E2 → M}

omit [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M] in
/-- Off two closed discs a connected surface is connected. -/
private theorem isPreconnected_compl_closedBall [T2Space M] [ConnectedSpace M]
    (hD : ∀ j, IsOpenEmbedding (D j))
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) (v : Fin 2 → E2) :
    IsPreconnected (⋃ j, D j '' closedBall (v j) 1)ᶜ := by
  have h : ∀ x ∉ ⋃ j, D j '' closedBall (v j) 1,
      ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ j y, D j y = x → s ≤ ‖y - v j‖ := fun x hx =>
    eventually_all.2 fun j => by
      by_cases h : x ∈ range (D j)
      · obtain ⟨y, rfl⟩ := h
        have h1 : 1 < ‖y - v j‖ := not_le.1 fun h =>
          hx (mem_iUnion.2 ⟨j, y, mem_closedBall_iff_norm.2 h, rfl⟩)
        filter_upwards [Ioc_mem_nhdsGT h1] with s hs z hz
        exact (hD j).injective hz ▸ hs.2
      · exact .of_forall fun s y hy => (h ⟨y, hy⟩).elim
  refine isPreconnected_of_forall_pair fun x hx y hy => ?_
  obtain ⟨s, ⟨hsx, hsy⟩, hs⟩ := (((h x hx).and (h y hy)).and self_mem_nhdsWithin).exists
  have hs : 1 < s := hs
  have hs0 : 0 < s := one_pos.trans hs
  have hn : ∀ j u, ‖v j + s • u - v j‖ = s * ‖u‖ := fun j u => by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs0.le]
  have key : ∀ z, (∀ j y, D j y = z → s ≤ ‖y - v j‖) →
      z ∈ (⋃ j, (fun u => D j (v j + s • u)) '' ball 0 1)ᶜ := fun z hz hz' => by
    obtain ⟨j, u, hu, rfl⟩ := mem_iUnion.1 hz'
    have h1 := hz j _ rfl
    rw [hn] at h1
    nlinarith [mem_ball_zero_iff.1 hu]
  refine ⟨_, compl_subset_compl.2 (iUnion_mono fun j => ?_), key x hsx, key y hsy,
    (Surface.isConnected_compl_discs _ (fun j => (hD j).comp ((Homeomorph.smulOfNeZero s
      hs0.ne').trans (Homeomorph.addLeft (v j))).isOpenEmbedding) fun i j hij =>
        (hd hij).mono ?_ ?_).isPreconnected⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨s⁻¹ • (z - v j), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs0.le,
        inv_mul_lt_one₀ hs0]
      exact (mem_closedBall_iff_norm.1 hz).trans_lt hs
    · simp [smul_inv_smul₀ hs0.ne']
  all_goals exact image_subset_iff.2 fun u _ => ⟨_, rfl⟩

/-- **Few extremes.** A function given by squares near two discs is extended with saddles only. -/
private theorem exists_squares [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hD : ∀ j, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (D j)) (hi : ∀ j, IsOpenEmbedding (D j))
    (hd : Pairwise fun i j => Disjoint (range (D i)) (range (D j))) (v : Fin 2 → E2) :
    ∃ e : M → ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ e ∧
      (∀ y ∈ closedBall (v 0) 1, ∀ᶠ z in 𝓝 y, e (D 0 z) = -361 / 320 + 5 / 4 * ‖z - v 0‖ ^ 2) ∧
      (∀ y ∈ closedBall (v 1) 1, ∀ᶠ z in 𝓝 y, e (D 1 z) = 79 / 320 + -1 / 16 * ‖z - v 1‖ ^ 2) ∧
      ∀ x ∉ D 0 '' closedBall (v 0) 1, x ∉ D 1 '' closedBall (v 1) 1 →
        e x ∈ Ioo (39 / 320) (1 / 4) ∧
          (IsCriticalPoint (𝓡 2) e x → HasMorseIndex 2 e x 1) := by
  obtain ⟨g, hg, hg1, hg2⟩ := exists_square (hD 0) (hi 0).injective (v 0) (a := 21 / 20)
    (by norm_num)
  obtain ⟨m, hm, hm1, hm2⟩ := exists_square (hD 1) (hi 1).injective (v 1) (a := 2) (by norm_num)
  have hsub : ∀ j, closedBall (v j) 1 ⊆ ball (v j) 2 := fun j =>
    closedBall_subset_ball (by norm_num)
  set R : M → ℝ := fun x => 1 - 20 * g x with hRdef
  have hR1 : ∀ z ∈ ball (v 0) 2, R (D 0 z) = -20 + 20 * ‖z - v 0‖ ^ 2 := fun z hz => by
    rw [hRdef]
    dsimp only
    rw [hg1 z hz]
    ring
  have hm1' : ∀ z ∈ ball (v 1) 2, m (D 1 z) = 2 + -1 * ‖z - v 1‖ ^ 2 := fun z hz => by
    rw [hm1 z hz]
    ring
  have hRs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ R := contMDiff_const.sub (contMDiff_const.mul hg)
  have hRpos : ∀ x, 0 < R x ↔ x ∉ D 0 '' closedBall (v 0) 1 := fun x => by
    refine ⟨?_, fun h => by linarith [hg2 x h]⟩
    rintro h ⟨y, hy, rfl⟩
    rw [hR1 y (hsub 0 hy)] at h
    nlinarith [mem_closedBall_iff_norm.1 hy, norm_nonneg (y - v 0)]
  have hmC : ∀ x, x ∈ D 1 '' closedBall (v 1) 1 ↔ 1 ≤ m x := fun x => by
    refine ⟨?_, fun h => by_contra fun hx => by linarith [hm2 x hx]⟩
    rintro ⟨y, hy, rfl⟩
    rw [hm1' y (hsub 1 hy)]
    nlinarith [mem_closedBall_iff_norm.1 hy, norm_nonneg (y - v 1)]
  have hW : {x | 0 < R x} \ D 1 '' closedBall (v 1) 1 = (⋃ j, D j '' closedBall (v j) 1)ᶜ := by
    ext x
    simp [hRpos]
  have hWc := isPreconnected_compl_closedBall hi hd v
  -- points of the two circles near the rest
  have hcl : ∀ j, ∃ y ∈ sphere (v j) 1, D j y ∈ closure (⋃ j, D j '' closedBall (v j) 1)ᶜ :=
    fun j => by
      obtain ⟨u, hu⟩ := (NormedSpace.sphere_nonempty (x := v j) (r := 1)).2 zero_le_one
      refine ⟨u, hu, closure_mono ?_ (image_closure_subset_closure_image (hi j).continuous
        ⟨u, (?_ : u ∈ closure (closedBall (v j) 1)ᶜ), rfl⟩)⟩
      · rintro _ ⟨y, hy, rfl⟩ h
        obtain ⟨i, z, hz, hzy⟩ := mem_iUnion.1 h
        obtain rfl | hij := eq_or_ne i j
        · exact hy ((hi i).injective hzy ▸ hz)
        · exact disjoint_left.1 (hd hij) ⟨z, hzy⟩ ⟨y, rfl⟩
      · rw [closure_compl, interior_closedBall _ one_ne_zero]
        exact fun h => (mem_ball.1 h).ne hu
  have hcc : ∀ x, 0 < R x → x ∉ D 1 '' closedBall (v 1) 1 → connectedComponentIn
      ({x | 0 < R x} \ D 1 '' closedBall (v 1) 1) x = (⋃ j, D j '' closedBall (v j) 1)ᶜ :=
    fun x hx hxC => by
      rw [hW]
      exact hWc.connectedComponentIn (hW.subset ⟨hx, hxC⟩)
  have hR0 : ∀ x, R x = 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) R x ≠ 0 := fun x hx h => by
    obtain ⟨y, hy, rfl⟩ := not_not.1 fun h => ((hRpos x).2 h).ne' hx
    have hyb := hsub 0 hy
    obtain ⟨rfl, -⟩ := eq_of_isCriticalPoint_square hRs (hD 0) (by norm_num : (20 : ℝ) ≠ 0)
      ((isOpen_ball.eventually_mem hyb).mono hR1) ⟨hRs.mdifferentiableAt (by simp), h⟩
    rw [hR1 _ hyb] at hx
    norm_num at hx
  have hm0 : ∀ x ∈ D 1 '' closedBall (v 1) 1, m x = 1 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) m x ≠ 0 := by
    rintro _ ⟨y, hy, rfl⟩ hx h
    have hyb := hsub 1 hy
    obtain ⟨rfl, -⟩ := eq_of_isCriticalPoint_square hm (hD 1) (by norm_num : (-1 : ℝ) ≠ 0)
      ((isOpen_ball.eventually_mem hyb).mono hm1') ⟨hm.mdifferentiableAt (by simp), h⟩
    rw [hm1' _ hyb] at hx
    norm_num at hx
  obtain ⟨y₀, hy₀, hc₀⟩ := hcl 0
  obtain ⟨y₁, hy₁, hc₁⟩ := hcl 1
  obtain ⟨μ, hμ, hμm, hμR, hμI, hμs⟩ := ContactClass.exists_saddleFunction (U := univ) hRs hR0
    ((isCompact_closedBall (v 1) 1).image (hi 1).continuous).isClosed
    (fun x ⟨y, _, hyx⟩ => (hRpos x).2 fun ⟨z, _, hzx⟩ =>
      disjoint_left.1 (hd zero_ne_one) ⟨z, hzx⟩ ⟨y, hyx⟩)
    isOpen_univ (subset_univ _) hm.contMDiffOn (fun x _ => hmC x) hm0
    (fun x hx hxC => ⟨D 0 y₀, (hcc x hx hxC).symm ▸ hc₀, by
      rw [hR1 y₀ (hsub 0 (sphere_subset_closedBall hy₀)), mem_sphere_iff_norm.1 hy₀]
      norm_num⟩)
    fun x hx hxC => ⟨D 1 y₁, (hcc x hx hxC).symm ▸ hc₁, y₁, sphere_subset_closedBall hy₁, rfl⟩
  refine ⟨fun x => 39 / 320 + 1 / 16 * μ x, contMDiff_const.add (contMDiff_const.mul hμ),
    fun y hy => ?_, fun y hy => ?_, fun x hx hxC => ⟨?_, fun h => ?_⟩⟩
  · filter_upwards [(hi 0).continuous.continuousAt.eventually (hμR (D 0 y) (not_lt.1 fun h =>
      (hRpos _).1 h ⟨y, hy, rfl⟩)), isOpen_ball.eventually_mem (hsub 0 hy)] with z hz hzb
    rw [hz, hR1 z hzb]
    ring
  · filter_upwards [(hi 1).continuous.continuousAt.eventually (hμm (D 1 y) ⟨y, hy, rfl⟩),
      isOpen_ball.eventually_mem (hsub 1 hy)] with z hz hzb
    rw [hz, hm1' z hzb]
    ring
  · obtain ⟨h1, h2⟩ := hμI x ((hRpos x).2 hx) hxC
    constructor <;> linarith
  · exact (hμs x ((hRpos x).2 hx) hxC ((isCriticalPoint_affine_iff (hμ.mdifferentiableAt (by simp))
      _ (by norm_num)).1 h).2).affine _ (by norm_num)

omit [IsManifold (𝓡 2) ∞ M] in
/-- At a critical point of index zero there is a local minimum. -/
private theorem isLocalMin_of_hasMorseIndex {p : M} (h : HasMorseIndex 2 f p 0) :
    IsLocalMin f p := by
  obtain ⟨-, φ, -, hp, -, hf⟩ := h
  filter_upwards [φ.open_source.mem_nhds hp] with x hx
  rw [hf x hx]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun l _ => by simp [morseSign, sq_nonneg])

end Squares

/-- Up to the positive level `c` the surface is the unit disc of the smooth plane `d`, and the
height is a square there. -/
structure IsRoundHole {F : BasedSurface} (e : F → ℝ) (d : EuclideanSpace ℝ (Fin 2) → F) (c : ℝ) :
    Prop where
  mem_Ioo : c ∈ Ioo (0 : ℝ) (1 / 4)
  isLocalDiffeomorph : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d
  injective : Injective d
  le_iff : ∀ x, e x ≤ c ↔ x ∈ d '' closedBall 0 1
  apply_eq : ∀ y ∈ closedBall 0 1, e (d y) = c - 5 / 4 * (1 - ‖y‖ ^ 2)

/-- **Heights.** The minimum may be as near to the basepoint as one likes, and below a positive
level there is a round disc. -/
theorem exists_isLensHeight_disc (F : BasedSurface) {K : Set F} (hK : IsClosed K)
    (hw : F.point ∉ K) :
    ∃ e m d c, IsLensHeight F e m ∧ IsRoundHole e d c ∧ ∀ x ∈ K, c < e x := by
  obtain ⟨c, -, hc, -, hc0⟩ :=
    exists_modelSpace_embedding_subset (E := E2) isOpen_univ (mem_univ F.point)
  obtain ⟨u, hu⟩ := exists_ne (0 : E2)
  obtain ⟨A, B, hA, hB, hwA, hpB, hAB⟩ := t2_separation (show F.point ≠ c u from fun h =>
    hu (hc.injective (h.symm.trans hc0.symm)))
  obtain ⟨d₀, hd₀, he₀, hr₀, hd0⟩ :=
    exists_modelSpace_embedding_subset (E := E2) (hA.inter hK.isOpen_compl) ⟨hwA, hw⟩
  obtain ⟨d₁, hd₁, he₁, hr₁, -⟩ := exists_modelSpace_embedding_subset (E := E2) hB hpB
  have hd : Disjoint (range d₀) (range d₁) := hAB.mono (hr₀.trans inter_subset_left) hr₁
  obtain ⟨v, hv⟩ := exists_norm_eq E2 (show (0 : ℝ) ≤ 19 / 20 by norm_num)
  obtain ⟨e, he, h0, h1, hes⟩ := exists_squares (D := ![d₀, d₁])
    (Fin.forall_fin_two.2 ⟨hd₀, hd₁⟩) (Fin.forall_fin_two.2 ⟨he₀, he₁⟩) (fun i j hij => by
      fin_cases i <;> fin_cases j <;> simp_all [disjoint_comm]) ![v, 0]
  have hcr : ∀ p, IsCriticalPoint (𝓡 2) e p → IsNondegenerateCriticalPoint (𝓡 2) e p ∧
      (p = d₀ v ∨ p = d₁ 0 ∨ 0 < e p ∧ HasMorseIndex 2 e p 1) := fun p hp => by
    by_cases hp0 : p ∈ d₀ '' closedBall v 1
    · obtain ⟨y, hy, rfl⟩ := hp0
      obtain ⟨rfl, h⟩ := eq_of_isCriticalPoint_square he hd₀ (by norm_num) (h0 y hy) hp
      exact ⟨h, .inl rfl⟩
    by_cases hp1 : p ∈ d₁ '' closedBall 0 1
    · obtain ⟨y, hy, rfl⟩ := hp1
      obtain ⟨rfl, h⟩ := eq_of_isCriticalPoint_square he hd₁ (by norm_num) (h1 y hy) hp
      exact ⟨h, .inr (.inl rfl)⟩
    · obtain ⟨h2, h3⟩ := hes p hp0 hp1
      obtain ⟨φ, hφ⟩ := (h3 hp).2
      exact ⟨hφ.isNondegenerateCriticalPoint ((he p).of_le (by norm_cast)),
        .inr (.inr ⟨by linarith [h2.1], h3 hp⟩)⟩
  have hd₀v : ∀ y ∈ closedBall v 1, e (d₀ y) = -361 / 320 + 5 / 4 * ‖y - v‖ ^ 2 := fun y hy =>
    (h0 y hy).self_of_nhds
  have hpos : ∀ x ∉ d₀ '' closedBall v 1, e x ∈ Ioo (39 / 320) (1 / 4) := fun x hx0 => by
    by_cases hx1 : x ∈ d₁ '' closedBall 0 1
    · obtain ⟨y, hy, rfl⟩ := hx1
      have h2 : e (d₁ y) = 79 / 320 + -1 / 16 * ‖y - 0‖ ^ 2 := (h1 y hy).self_of_nhds
      have h3 := mem_closedBall_iff_norm.1 hy
      rw [h2]
      constructor <;> nlinarith [norm_nonneg (y - 0)]
    · exact (hes x hx0 hx1).1
  have hball : ∀ y, v + y ∈ closedBall v 1 ↔ y ∈ closedBall 0 1 := fun y => by
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, mem_closedBall_zero_iff]
  have heq : ∀ y ∈ closedBall (0 : E2) 1, e (d₀ (v + y)) = 39 / 320 - 5 / 4 * (1 - ‖y‖ ^ 2) :=
    fun y hy => by
      rw [hd₀v _ ((hball y).2 hy), add_sub_cancel_left]
      ring
  refine ⟨e, d₀ v, fun y => d₀ (v + y), 39 / 320, ⟨⟨he, fun p hp => (hcr p hp).1⟩, fun x => ?_, ?_,
    ?_, fun p hp hpm => ?_⟩, ⟨by norm_num, fun y => ?_, he₀.injective.comp (add_right_injective v),
      fun x => ⟨fun hx => ?_, ?_⟩, heq⟩, fun x hx => (hpos x fun ⟨y, _, h⟩ => (hr₀ ⟨y, h⟩).2 hx).1⟩
  · by_cases hx0 : x ∈ d₀ '' closedBall v 1
    · obtain ⟨y, hy, rfl⟩ := hx0
      have h2 := mem_closedBall_iff_norm.1 hy
      rw [hd₀v y hy]
      constructor <;> nlinarith [norm_nonneg (y - v)]
    · exact Ioo_subset_Icc_self (Ioo_subset_Ioo_left (by norm_num) (hpos x hx0))
  · rw [hd₀v v (mem_closedBall_self zero_le_one), sub_self, norm_zero]
    norm_num
  · have h2 : ‖0 - v‖ = 19 / 20 := by rw [zero_sub, norm_neg, hv]
    rw [← hd0, hd₀v 0 (mem_closedBall_iff_norm.2 (h2.trans_le (by norm_num))), h2]
    norm_num
  · rcases (hcr p hp).2 with h | rfl | ⟨h2, h3⟩
    · exact (hpm h).elim
    · have h2 : ∀ᶠ z in 𝓝 0, e (d₁ z) = 79 / 320 + -1 / 16 * ‖z - 0‖ ^ 2 :=
        h1 0 (mem_closedBall_self zero_le_one)
      refine ⟨by norm_num [h2.self_of_nhds], fun h => ?_⟩
      obtain ⟨z, ⟨hz, hz1⟩, hz0⟩ := (((h2.and (he₁.continuous.continuousAt.eventually
        (isLocalMin_of_hasMorseIndex h))).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : _ ∈ 𝓝[≠] (0 : E2))).exists
      norm_num [hz, h2.self_of_nhds] at hz1
      nlinarith [norm_pos_iff.2 (show z ≠ 0 from hz0)]
    · exact ⟨h2, fun h => zero_ne_one (h.unique h3)⟩
  · exact ((Diffeomorph.isLocalDiffeomorph (I := 𝓡 2) (J := 𝓡 2) ⟨Equiv.addLeft v,
      (contDiff_const.add contDiff_id).contMDiff,
      (contDiff_const.add contDiff_id).contMDiff⟩ y).comp _ _ (hd₀ _))
  · obtain ⟨y, hy, rfl⟩ := not_not.1 fun hx0 => hx.not_gt (hpos x hx0).1
    exact ⟨y - v, (hball _).1 (by rwa [add_sub_cancel]), by simp⟩
  · rintro ⟨y, hy, rfl⟩
    show e (d₀ (v + y)) ≤ _
    rw [heq y hy]
    nlinarith [mem_closedBall_zero_iff.1 hy, norm_nonneg y]

end FurtherProofs.FloerNaturality

end
