/-
One-handles on splittings of three-manifolds.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Raise
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.SplittingCriterion
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.HandleCalculus.GoodSide.Surgery
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.FurtherProofs.InvolutiveCobordism.Handles.Proofs.NeckHeight
import Canon.Lemmas.FurtherProofs.RibbonDiagrams.Neck

/-!
# One-handles on splittings

A one-handle replaces two balls in a three-manifold by a neck.  If a splitting set of a Morse
function is a half space in both balls, it is completed by one half of the neck to a splitting set
of a Morse function on the manifold with the neck, of the next genus.  On the neck that function is
the height, which has two critical points, one on each side.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_isSplittingSet_of_isNeck`: a one-handle on a
  splitting.
-/

noncomputable section

open Set Metric Function Filter
open scoped Manifold ContDiff Topology

namespace FurtherProofs.InvolutiveCobordism

open RibbonDiagrams Canon HandleCalculus Manifold.SphereCone

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The distance from the unit sphere and the direction. -/
private def polar (y : E3) : ℝ × sphere (0 : E3) 1 :=
  (‖y‖ - 1, radial ⟨EuclideanSpace.single 0 1, by simp⟩ y)

/-- The open shell which is a neck in polar coordinates. -/
private def shell : Set E3 := {y | y ≠ 0 ∧ ‖y‖ < 2}

private theorem isOpen_shell : IsOpen shell :=
  isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)

private theorem polar_mem {y : E3} (hy : y ∈ shell) : polar y ∈ Ioo (-1 : ℝ) 1 ×ˢ univ := by
  have h0 := norm_pos_iff.2 hy.1
  have h2 := hy.2
  exact ⟨⟨by rw [polar]; linarith, by rw [polar]; linarith⟩, mem_univ _⟩

private theorem smul_polar {y : E3} (hy : y ≠ 0) : ((polar y).1 + 1) • ((polar y).2 : E3) = y := by
  rw [polar, sub_add_cancel, norm_smul_radial _ hy]

/-- The points of the neck are those of the shell in polar coordinates. -/
private theorem polar_smul {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1) (v : sphere (0 : E3) 1) :
    (s + 1) • (v : E3) ∈ shell ∧ polar ((s + 1) • (v : E3)) = (s, v) := by
  have h : 0 < s + 1 := by linarith [hs.1]
  have hn : ‖(s + 1) • (v : E3)‖ = s + 1 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg h.le]
  refine ⟨⟨smul_ne_zero h.ne' (ne_zero_of_mem_unit_sphere v), ?_⟩, ?_⟩
  · rw [hn]
    linarith [hs.2]
  · rw [polar, radial_smul _ h, hn, add_sub_cancel_right]

private theorem contMDiffOn_polar : ContMDiffOn (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ polar shell := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact ContMDiffOn.prodMk (fun y hy =>
    ((contDiffAt_norm ℝ hy.1).sub contDiffAt_const).contMDiffAt.contMDiffWithinAt)
    ((contMDiffOn_radial (n := 2) _).mono fun y hy => hy.1)

private theorem injective_mfderiv_polar {y : E3} (hy : y ∈ shell) :
    Injective (mfderiv (𝓡 3) (𝓘(ℝ, ℝ).prod (𝓡 2)) polar y) := by
  have : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set q : ℝ × sphere (0 : E3) 1 → E3 := fun x => (x.1 + 1) • (x.2 : E3)
  have hq : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ q :=
    (contMDiff_fst.add contMDiff_const).smul
      ((contMDiff_coe_sphere (E := E3) (n := 2)).comp contMDiff_snd)
  have hid : q ∘ polar =ᶠ[𝓝 y] id := by
    filter_upwards [isOpen_ne.mem_nhds hy.1] with z hz using smul_polar hz
  have := mfderiv_comp y (hq.mdifferentiableAt (by simp) (x := polar y))
    ((contMDiffOn_polar.contMDiffAt (isOpen_shell.mem_nhds hy)).mdifferentiableAt (by simp))
  rw [hid.mfderiv_eq, mfderiv_id] at this
  exact LeftInverse.injective (g := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) q (polar y)) fun v =>
    (DFunLike.congr_fun this v).symm

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {i : N → M} {G : ℝ × sphere (0 : E3) 1 → N} {b : Bool → E3 → M}

/-- A neck in polar coordinates is a diffeomorphism of the shell with its image. -/
private theorem isNeck_polar (h : IsNeck i G b) : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (G ∘ polar) shell ∧
    InjOn (G ∘ polar) shell ∧
      ∀ y ∈ shell, Bijective (mfderiv (𝓡 3) (𝓡 3) (G ∘ polar) y) := by
  refine ⟨h.contMDiffOn_neck.comp contMDiffOn_polar fun _ hy => polar_mem hy,
    fun y hy z hz e => ?_, fun y hy => ?_⟩
  · rw [← smul_polar hy.1, h.injOn_neck (polar_mem hy) (polar_mem hz) e, smul_polar hz.1]
  · have hG := (h.bijective_mfderiv_neck (polar y) (polar_mem hy)).1.comp
      (injective_mfderiv_polar hy)
    have he := mfderiv_comp y ((h.contMDiffOn_neck.contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds (polar_mem hy))).mdifferentiableAt (by simp))
      ((contMDiffOn_polar.contMDiffAt (isOpen_shell.mem_nhds hy)).mdifferentiableAt (by simp))
    rw [he]
    exact ⟨hG, (LinearMap.injective_iff_surjective (K := ℝ) (V := E3)).1 hG⟩

private theorem isLocalDiffeomorphAt_of_notMem (h : IsNeck i G b) {x : N}
    (hx : x ∉ G '' (Ioo (-1) 1 ×ˢ univ)) : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ i x :=
  h.isLocalDiffeomorphOn ⟨x, fun hx' => hx (image_mono (prod_mono
    (singleton_subset_iff.2 (by norm_num)) le_rfl) hx')⟩

/-- A function which is a multiple of the first coordinate in the balls of a neck, up to a constant,
on the neck off the middle sphere. -/
private theorem apply_neck (h : IsNeck i G b) {u : M → ℝ} {a c : ℝ}
    (hb : ∀ j, ∀ y ∈ ball 0 1, u (b j y) = a * y 0 + c) {s : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (hs0 : s ≠ 0) (v : sphere (0 : E3) 1) : u (i (G (s, v))) = a * (|s| * v.1 0) + c := by
  have key : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ j, u (b j (t • (v : E3))) = a * (t * v.1 0) + c :=
    fun t ht j => hb j _ (by
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg ht.1.le]
      exact ht.2)
  rcases hs0.lt_or_gt with h0 | h0
  · have ht : -s ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.2 h0, by linarith [hs.1]⟩
    rw [abs_of_neg h0, ← key _ ht false, ← (h.apply_neck _ ht v).2, neg_neg]
  · rw [abs_of_pos h0, ← key _ ⟨h0, hs.2⟩ true, ← (h.apply_neck _ ⟨h0, hs.2⟩ v).1]

/-- The negative side of a function on the manifold with the neck. -/
private theorem setOf_neg_eq (h : IsNeck i G b) {k : M → ℝ} {k' : N → ℝ}
    (hin : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ v : sphere (0 : E3) 1, (k' (G (s, v)) < 0 ↔ v.1 0 < 0) ∧
      (s ≠ 0 → (k (i (G (s, v))) < 0 ↔ v.1 0 < 0)))
    (hout : ∀ x ∉ G '' (Ioo (-1) 1 ×ˢ univ), k' x = k (i x)) :
    {x | k' x < 0} = {x | (x ∉ G '' ({0} ×ˢ univ) ∧ k (i x) < 0) ∨
      ∃ v : sphere (0 : E3) 1, x = G (0, v) ∧ v.1 0 < 0} := by
  have hmid : ∀ x, x ∈ G '' ({0} ×ˢ univ) ↔ ∃ v, x = G (0, v) := fun x =>
    ⟨fun ⟨⟨_, v⟩, ⟨hs, _⟩, e⟩ => ⟨v, by rw [← e, ← show _ = (0 : ℝ) from hs]⟩,
      fun ⟨v, e⟩ => ⟨(0, v), ⟨rfl, mem_univ _⟩, e.symm⟩⟩
  ext x
  simp only [mem_ofPred_eq, hmid]
  by_cases hx : x ∈ G '' (Ioo (-1) 1 ×ˢ univ)
  · obtain ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩ := hx
    have hinj : ∀ v', G (s, v) = G (0, v') ↔ s = 0 ∧ v = v' := fun v' =>
      (h.injOn_neck.eq_iff ⟨hs, mem_univ _⟩ ⟨by norm_num, mem_univ _⟩).trans Prod.mk_inj
    rw [(hin s hs v).1]
    rcases eq_or_ne s 0 with rfl | hs0
    · simp [hinj]
    · simp [hinj, hs0, (hin s hs v).2 hs0]
  · have hn : ∀ v, x ≠ G (0, v) := fun v e =>
      hx (e ▸ mem_image_of_mem G ⟨by norm_num, mem_univ _⟩)
    simp [hn, hout x hx]

/-- The critical points off the neck of a function on the manifold with the neck are those of the
function that it extends, with the same second derivatives. -/
private theorem ncard_critical_off_neck (h : IsNeck i G b) {f : M → ℝ} {f' : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hout : ∀ x ∉ G '' (Ioo (-1) 1 ×ˢ univ), f' =ᶠ[𝓝 x] f ∘ i)
    (hball : ∀ j, ∀ y ∈ ball 0 1, ¬IsCriticalPoint (𝓡 3) f (b j y))
    {P : (E3 →L[ℝ] E3 →L[ℝ] ℝ) → Prop}
    (hP : ∀ (H H' : E3 →L[ℝ] E3 →L[ℝ] ℝ) (e : E3 ≃L[ℝ] E3), (∀ u v, H' u v = H (e u) (e v)) →
      P H → P H') :
    {x | x ∉ G '' (Ioo (-1) 1 ×ˢ univ) ∧ IsCriticalPoint (𝓡 3) f' x ∧
      P (chartHessian (𝓡 3) f' x)}.ncard =
        {x | IsCriticalPoint (𝓡 3) f x ∧ P (chartHessian (𝓡 3) f x)}.ncard := by
  have hP' : ∀ (H H' : E3 →L[ℝ] E3 →L[ℝ] ℝ) (e : E3 ≃L[ℝ] E3), (∀ u v, H' u v = H (e u) (e v)) →
      (P H' ↔ P H) := fun H H' e he =>
    ⟨hP H' H e.symm fun u v => by simp [he], hP H H' e he⟩
  have key : ∀ x ∉ G '' (Ioo (-1) 1 ×ˢ univ), (IsCriticalPoint (𝓡 3) f' x ∧
      P (chartHessian (𝓡 3) f' x) ↔ IsCriticalPoint (𝓡 3) f (i x) ∧
        P (chartHessian (𝓡 3) f (i x))) := fun x hx => by
    have hl := isLocalDiffeomorphAt_of_notMem h hx
    set e := hl.mfderivToContinuousLinearEquiv (by simp)
    have he : ∀ v, e v = mfderiv (𝓡 3) (𝓡 3) i x v := fun v =>
      DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hl (by simp)) v
    rw [isCriticalPoint_iff_of_eventuallyEq (hout x hx),
      isCriticalPoint_comp_isLocalDiffeomorphAt_iff hl (hf.mdifferentiableAt (by simp)),
      chartHessian_congr (hout x hx)]
    refine and_congr_right fun hc => hP' _ _ e fun u v => ?_
    rw [chartHessian_comp_isLocalDiffeomorphAt hl BoundarylessManifold.isInteriorPoint
      ((hf (i x)).of_le (WithTop.coe_le_coe.2 le_top)) hc]
    exact (congrArg₂ (fun a b : E3 => chartHessian (𝓡 3) f (i x) a b) (he u) (he v)).symm
  have hsub : ∀ x ∉ G '' (Ioo (-1) 1 ×ˢ univ), x ∈ (G '' ({0} ×ˢ univ))ᶜ := fun x hx hx' =>
    hx (image_mono (prod_mono (singleton_subset_iff.2 (by norm_num)) le_rfl) hx')
  rw [← (h.injOn_compl.mono fun x hx => hsub x hx.1).ncard_image]
  congr 1
  ext x
  constructor
  · rintro ⟨y, ⟨hy, hy'⟩, rfl⟩
    exact (key y hy).1 hy'
  · intro hx
    have hb : ∀ j, ∀ y ∈ ball 0 1, b j y ≠ x := fun j y hy e => hball j y hy (e ▸ hx.1)
    obtain ⟨y, hy, rfl⟩ : x ∈ i '' (G '' ({0} ×ˢ univ))ᶜ := by
      rw [h.image_compl]
      rintro ⟨j, rfl⟩
      exact hb j 0 (by simp) rfl
    have hy' : y ∉ G '' (Ioo (-1) 1 ×ˢ univ) := by
      rintro ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩
      have hv : ∀ t ∈ Ioo (0 : ℝ) 1, t • (v : E3) ∈ ball 0 1 := fun t ht => by
        rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
          Real.norm_of_nonneg ht.1.le]
        exact ht.2
      rcases lt_trichotomy s 0 with h0 | rfl | h0
      · have ht : -s ∈ Ioo (0 : ℝ) 1 := ⟨neg_pos.2 h0, by linarith [hs.1]⟩
        exact hb false _ (hv _ ht) (by rw [← (h.apply_neck _ ht v).2, neg_neg])
      · exact hy ⟨(0, v), ⟨rfl, trivial⟩, rfl⟩
      · exact hb true _ (hv s ⟨h0, hs.2⟩) (h.apply_neck s ⟨h0, hs.2⟩ v).1.symm
    exact ⟨y, ⟨hy', (key y hy').2 hx⟩, rfl⟩

variable [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A function which is a multiple of the first coordinate in the balls of a neck, up to a constant,
is carried over to the manifold with the neck, with the height on the neck. -/
private theorem exists_extension (h : IsNeck i G b) {F : E3 → ℝ} (hF : ContDiffOn ℝ ∞ F {0}ᶜ)
    (hF' : ∀ s > -1, 1 / 2 ≤ |s| → ∀ v : sphere (0 : E3) 1, F ((s + 1) • (v : E3)) = |s| * v.1 0)
    {u : M → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {a c : ℝ}
    (hb : ∀ j, ∀ y ∈ ball 0 1, u (b j y) = a * y 0 + c) :
    ∃ u' : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u' ∧
      (∀ y ∈ shell, u' (G (polar y)) = a * F y + c) ∧
        ∀ x ∉ G '' (Ioo (-1) 1 ×ˢ univ), u' =ᶠ[𝓝 x] u ∘ i := by
  obtain ⟨ψ, hψ, hsrc, htgt, hval, -⟩ := exists_chart_of_injOn isOpen_shell (isNeck_polar h).1
    (isNeck_polar h).2.1 (isNeck_polar h).2.2
  have hsrc' : ψ.source = G '' (Ioo (-1) 1 ×ˢ univ) := by
    rw [hsrc]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      exact mem_image_of_mem G (polar_mem hy)
    · rintro _ ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩
      exact ⟨_, (polar_smul hs v).1, congrArg G (polar_smul hs v).2⟩
  classical
  set u' : N → ℝ := fun x => if x ∈ ψ.source then a * F (ψ x) + c else u (i x)
  have hin : ∀ y ∈ shell, u' (G (polar y)) = a * F y + c := fun y hy =>
    (if_pos (hsrc ▸ mem_image_of_mem (G ∘ polar) hy)).trans
      (by rw [show ψ (G (polar y)) = y from hval y hy])
  have hout : ∀ x ∉ G '' (Ioo (-1) 1 ×ˢ univ), u' =ᶠ[𝓝 x] u ∘ i := fun x hx => by
    have hsub : Icc (-(1 / 2) : ℝ) (1 / 2) ×ˢ (univ : Set (sphere (0 : E3) 1)) ⊆
        Ioo (-1) 1 ×ˢ univ := prod_mono (Icc_subset_Ioo (by norm_num) (by norm_num)) le_rfl
    have hK : IsClosed (G '' (Icc (-(1 / 2)) (1 / 2) ×ˢ univ)) :=
      ((isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (h.contMDiffOn_neck.continuousOn.mono hsub)).isClosed
    filter_upwards [hK.isOpen_compl.mem_nhds fun hxK => hx (image_mono hsub hxK)] with z hz
    by_cases hzs : z ∈ ψ.source
    · rw [hsrc'] at hzs
      obtain ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩ := hzs
      have hs2 : 1 / 2 ≤ |s| := by
        by_contra! h2
        exact hz (mem_image_of_mem G ⟨⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩, mem_univ _⟩)
      rw [comp_apply, apply_neck h hb hs (by rintro rfl; norm_num at hs2), ← hF' s hs.1 hs2 v,
        ← hin _ (polar_smul hs v).1, (polar_smul hs v).2]
    · exact if_neg hzs
  refine ⟨u', fun x => ?_, hin, hout⟩
  by_cases hx : x ∈ ψ.source
  · have hψx : ψ x ≠ 0 := (htgt ▸ ψ.map_source hx : ψ x ∈ shell).1
    refine ((contMDiffAt_const.mul ((hF.contDiffAt (isOpen_ne.mem_nhds hψx)).contMDiffAt.comp x
      (contMDiffAt_of_mem_maximalAtlas hψ hx))).add contMDiffAt_const).congr_of_eventuallyEq
        (f := fun x => a * F (ψ x) + c) ?_
    filter_upwards [ψ.open_source.mem_nhds hx] with z hz using if_pos hz
  · rw [hsrc'] at hx
    exact ((hu _).comp x (isLocalDiffeomorphAt_of_notMem h hx).contMDiffAt).congr_of_eventuallyEq
      (hout x hx)

omit [T2Space N] in
/-- The second derivative at a critical point is negative in some direction if its diagonal form in
a parametrisation has a negative entry. -/
private theorem exists_chartHessian_neg {Φ : E3 → N} {W : Set E3} (hW : IsOpen W)
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ W) (hinj : InjOn Φ W)
    (hbij : ∀ y ∈ W, Bijective (mfderiv (𝓡 3) (𝓡 3) Φ y)) {f : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) {y : E3} (hy : y ∈ W)
    (hc : IsCriticalPoint (𝓡 3) f (Φ y)) {d : Fin 3 → ℝ} {l : Fin 3} (hd : d l < 0)
    (h2 : ∀ u v, fderiv ℝ (fderiv ℝ (f ∘ Φ)) y u v = ∑ l, d l * u l * v l) :
    ∃ v ≠ 0, chartHessian (𝓡 3) f (Φ y) v v < 0 := by
  obtain ⟨ψ, hψ, hsrc, -, hval, hsymm⟩ := exists_chart_of_injOn hW hΦ hinj hbij
  obtain ⟨T, hT⟩ := exists_chartHessian_eq_of_mem_maximalAtlas hψ (hsrc ▸ mem_image_of_mem Φ hy)
    (hf.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) hc
  refine ⟨T.symm (EuclideanSpace.single l 1), by simp, ?_⟩
  rw [hT, hval y hy, hsymm, h2, Finset.sum_eq_single l (fun j _ hj => by simp [hj]) (by simp)]
  simpa using hd

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace N]

omit [T2Space N] in
/-- One low critical point on the neck, which is no minimum, raises the genus by one. -/
private theorem splittingGenus_eq_add_one (h : IsNeck i G b) {f : M → ℝ}
    {f' : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (hf' : IsMorseFunction (𝓡 3) f')
    (hout : ∀ x ∉ G '' (Ioo (-1) 1 ×ˢ univ), f' =ᶠ[𝓝 x] f ∘ i)
    (hball : ∀ j, ∀ y ∈ ball 0 1, ¬IsCriticalPoint (𝓡 3) f (b j y)) {p : N}
    (hp : p ∈ G '' (Ioo (-1) 1 ×ˢ univ))
    (hlow : ∀ x ∈ G '' (Ioo (-1) 1 ×ˢ univ), IsLowCritical f' x ↔ x = p)
    (hpos : ∃ v ≠ 0, chartHessian (𝓡 3) f' p v v < 0) :
    splittingGenus f' = splittingGenus f + 1 := by
  have h1 := ncard_critical_off_neck h hf hout hball
    (P := fun H => ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3, ∀ v, v ≠ 0 → 0 < H (L v) (L v))
    fun H H' e he ⟨L, hL⟩ => ⟨e.symm.toContinuousLinearMap.comp L, fun v hv => by
      simpa [he] using hL v hv⟩
  have h2 := ncard_critical_off_neck h hf hout hball (P := fun H => ∀ v, v ≠ 0 → 0 < H v v)
    fun H H' e he hH v hv => by simpa [he] using hH (e v) (by simpa using hv)
  have h3 : {x | IsLowCritical f' x} = insert p {x | x ∉ G '' (Ioo (-1) 1 ×ˢ univ) ∧
      IsCriticalPoint (𝓡 3) f' x ∧ ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3, ∀ v, v ≠ 0 →
        0 < chartHessian (𝓡 3) f' x (L v) (L v)} := by
    ext x
    by_cases hx : x ∈ G '' (Ioo (-1) 1 ×ˢ univ)
    · simp only [mem_insert_iff, mem_ofPred_eq, hx, not_true_eq_false, false_and, or_false,
        hlow x hx]
    · have hxp : x ≠ p := fun e => hx (e ▸ hp)
      simp only [mem_insert_iff, hxp, false_or, mem_ofPred_eq, hx, not_false_eq_true, true_and]
      rfl
  have h4 : {x | IsCriticalPoint (𝓡 3) f' x ∧ ∀ v : E3, v ≠ 0 → 0 < chartHessian (𝓡 3) f' x v v} =
      {x | x ∉ G '' (Ioo (-1) 1 ×ˢ univ) ∧ IsCriticalPoint (𝓡 3) f' x ∧
        ∀ v : E3, v ≠ 0 → 0 < chartHessian (𝓡 3) f' x v v} := by
    ext x
    refine ⟨fun hx => ⟨fun hxn => ?_, hx⟩, fun hx => hx.2⟩
    have hl : IsLowCritical f' x := ⟨hx.1, (EuclideanSpace.proj (0 : Fin 2)).smulRight
        (EuclideanSpace.single 0 (1 : ℝ)) + (EuclideanSpace.proj (1 : Fin 2)).smulRight
          (EuclideanSpace.single 1 (1 : ℝ)), fun v hv => hx.2 _ fun h0 => hv ?_⟩
    obtain ⟨v, hv, hv'⟩ := hpos
    rw [← (hlow x hxn).1 hl] at hv'
    exact hv'.not_gt (hx.2 v hv)
    ext l
    fin_cases l
    · simpa using congrArg (fun w : E3 => w 0) h0
    · simpa using congrArg (fun w : E3 => w 1) h0
  simp only [splittingGenus]
  rw [h3, h4, ncard_insert_of_notMem (fun hx => hx.1 hp)
    (hf'.finite_setOf_isCriticalPoint.subset fun x hx => hx.2.1), h1, h2]
  simp only [IsLowCritical]
  push_cast
  ring

/-- **A one-handle on a splitting.**  Let a splitting set of a Morse function be a half space in the
two balls of a neck, both the function and its cut being the first coordinate there up to constants.
Then the set with one half of the neck is a splitting set of a Morse function of the next genus on
the manifold with the neck: on the neck the first coordinate has two more critical points, one on
each side. -/
theorem exists_isSplittingSet_of_isNeck {i : N → M}
    {G : ℝ × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → N} {b : Bool → EuclideanSpace ℝ (Fin 3) → M}
    (h : IsNeck i G b) {f k : M → ℝ} {X : M → EuclideanSpace ℝ (Fin 3)} {a c : ℝ} (ha : 0 < a)
    (hf : IsMorseFunction (𝓡 3) f) (hs : IsSplitting f X k)
    (hb : ∀ j, ∀ y ∈ ball 0 1, f (b j y) = a * y 0 + c ∧ k (b j y) = a * y 0) :
    ∃ f' : N → ℝ, IsMorseFunction (𝓡 3) f' ∧ splittingGenus f' = splittingGenus f + 1 ∧
      IsSplittingSet f' {x | (x ∉ G '' ({0} ×ˢ univ) ∧ k (i x) < 0) ∨
        ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, x = G (0, v) ∧ v.1 0 < 0} := by
  obtain ⟨F, hF, hF', hF0, hFc⟩ := exists_neckHeight
  have hbk : ∀ j, ∀ y ∈ ball 0 1, k (b j y) = a * y 0 + 0 := fun j y hy =>
    (hb j y hy).2.trans (add_zero _).symm
  obtain ⟨f', hf', hfin, hfout⟩ := exists_extension h hF hF' hf.1 fun j y hy => (hb j y hy).1
  obtain ⟨k', hk', hkin, hkout⟩ := exists_extension h hF hF' hs.cut.contMDiff hbk
  obtain ⟨hΦ, hinj, hbij⟩ := isNeck_polar h
  have hloc := fun x => isLocalDiffeomorphAt_of_notMem h (x := x)
  have hmem : ∀ x ∈ G '' (Ioo (-1) 1 ×ˢ univ), ∃ y ∈ shell, G (polar y) = x := by
    rintro _ ⟨⟨s, v⟩, ⟨hs, -⟩, rfl⟩
    exact ⟨_, (polar_smul hs v).1, congrArg G (polar_smul hs v).2⟩
  have hneg : ∀ {t : ℝ}, a * t + 0 < 0 ↔ t < 0 := fun {t} => by
    rw [add_zero, ← not_le, mul_nonneg_iff_of_pos_left ha, not_le]
  have hFd : ∀ y ∈ shell, ∀ c, fderiv ℝ (fun z => a * F z + c) y = a • fderiv ℝ F y :=
    fun y hy c => by
      rw [fderiv_add_const, fderiv_const_mul]
      exact (hF.contDiffAt (isOpen_ne.mem_nhds hy.1)).differentiableAt (by simp)
  have hev : ∀ {u : N → ℝ} {c : ℝ}, (∀ y ∈ shell, u (G (polar y)) = a * F y + c) →
      ∀ y ∈ shell, u ∘ G ∘ polar =ᶠ[𝓝 y] fun z => a * F z + c := fun hu y hy => by
    filter_upwards [isOpen_shell.mem_nhds hy] with z hz using hu z hz
  have hFdd : ∀ y ∈ shell, ∀ {d : Fin 3 → ℝ},
      (∀ u v, fderiv ℝ (fderiv ℝ F) y u v = ∑ l, d l * u l * v l) → ∀ u v,
        fderiv ℝ (fderiv ℝ fun z => a * F z + c) y u v = ∑ l, a * d l * u l * v l :=
    fun y hy d hd u v => by
      have he : fderiv ℝ (fun z => a * F z + c) =ᶠ[𝓝 y] a • fderiv ℝ F := by
        filter_upwards [isOpen_shell.mem_nhds hy] with z hz using hFd z hz c
      have he' : fderiv ℝ (a • fderiv ℝ F) y = a • fderiv ℝ (fderiv ℝ F) y :=
        congrFun (fderiv_const_smul_field (f := fderiv ℝ F) a) y
      rw [he.fderiv_eq, he', smul_apply, smul_apply, hd, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
  -- the critical points
  have hcrit : ∀ x, IsCriticalPoint (𝓡 3) f' x →
      IsNondegenerateCriticalPoint (𝓡 3) f' x ∧ (k' x < 0 ↔ IsLowCritical f' x) := fun x hx => by
    by_cases hxn : x ∈ G '' (Ioo (-1) 1 ×ˢ univ)
    · obtain ⟨y, hy, rfl⟩ := hmem x hxn
      have h0 := (isCriticalPoint_iff_of_param isOpen_shell hΦ hinj hbij hf' hy).1 hx
      rw [(hev hfin y hy).fderiv_eq] at h0
      obtain ⟨-, d, hd, -, hd2, hlow⟩ := (hFc y hy.1).2.2
        ((smul_eq_zero.1 ((hFd y hy c).symm.trans h0)).resolve_left ha.ne')
      have key := isNondegenerate_isLow_iff_of_param isOpen_shell hΦ hinj hbij hf' hy
        (hev hfin y hy) h0 (d := fun l => a * d l) (fun l => mul_ne_zero ha.ne' (hd l))
        (hFdd y hy hd2)
      refine ⟨key.1, ?_⟩
      rw [show IsLowCritical f' (G (polar y)) ↔ _ from key.2, hkin y hy, hneg, hlow]
      simp only [mul_pos_iff_of_pos_left ha]
    · have hc := (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hloc x hxn)
        (hf.1.mdifferentiableAt (by simp))).1
          ((isCriticalPoint_iff_of_eventuallyEq (hfout x hxn)).1 hx)
      refine ⟨((hf.2 _ hc).comp_isLocalDiffeomorphAt (hloc x hxn)).congr_of_eventuallyEq
        (hfout x hxn), ?_⟩
      rw [(hkout x hxn).eq_of_nhds, comp_apply, hs.neg_iff _ hc,
        isLowCritical_iff_of_eventuallyEq (hfout x hxn), HandleCalculus.isLowCritical_comp_iff'
          (hloc x hxn) hf.1]
  -- the directions in which both functions rise
  have hrise : ∀ x, k' x = 0 → ∃ w : TangentSpace (𝓡 3) x,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' x w ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k' x w :=
    fun x hx => by
    by_cases hxn : x ∈ G '' (Ioo (-1) 1 ×ˢ univ)
    · obtain ⟨y, hy, rfl⟩ := hmem x hxn
      have hpos := mul_pos ha ((hFc y hy.1).2.1 (by simpa [hkin y hy, ha.ne'] using hx))
      have key : ∀ {u : N → ℝ} {c : ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
          (∀ y ∈ shell, u (G (polar y)) = a * F y + c) →
          0 < differential (𝓡 3) 𝓘(ℝ, ℝ) u (G (polar y))
            (mfderiv (𝓡 3) (𝓡 3) (G ∘ polar) y (EuclideanSpace.single 0 1)) := fun hu huin => by
        have he := mfderiv_comp y (hu.mdifferentiableAt (by simp) (x := (G ∘ polar) y))
          ((hΦ.contMDiffAt (isOpen_shell.mem_nhds hy)).mdifferentiableAt (by simp))
        rw [mfderiv_eq_fderiv, (hev huin y hy).fderiv_eq, hFd y hy] at he
        exact hpos.trans_eq (DFunLike.congr_fun he (EuclideanSpace.single 0 1))
      exact ⟨_, key hf' hfin, key hk' hkin⟩
    · obtain ⟨w, hwf, hwk⟩ := IsSplitting.exists_rise hs (x := i x)
        ((hkout x hxn).eq_of_nhds.symm.trans hx)
      set e := (hloc x hxn).mfderivToContinuousLinearEquiv (by simp)
      have key : ∀ {u' : N → ℝ} {u : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u → u' =ᶠ[𝓝 x] u ∘ i →
          differential (𝓡 3) 𝓘(ℝ, ℝ) u' x (e.symm w) = differential (𝓡 3) 𝓘(ℝ, ℝ) u (i x) w :=
        fun hu hu' => by
          have h1 := hu'.mfderiv_eq.trans (mfderiv_comp x (hu.mdifferentiableAt (by simp))
            ((hloc x hxn).mdifferentiableAt (by simp)))
          exact (DFunLike.congr_fun h1 (e.symm w)).trans
            (congrArg _ (show mfderiv (𝓡 3) (𝓡 3) i x (e.symm w) = w from e.apply_symm_apply w))
      exact ⟨e.symm w, hwf.trans_eq (key hf.1 (hfout x hxn)).symm,
        hwk.trans_eq (key hs.cut.contMDiff (hkout x hxn)).symm⟩
  have hM : IsMorseFunction (𝓡 3) f' := ⟨hf', fun x hx => (hcrit x hx).1⟩
  -- the genus
  have hball : ∀ j, ∀ y ∈ ball 0 1, ¬IsCriticalPoint (𝓡 3) f (b j y) := fun j y hy hx => by
    have h0 := (isCriticalPoint_iff_of_param isOpen_ball (h.contMDiffOn_ball j) (h.injOn_ball j)
      (h.bijective_mfderiv_ball j) hf.1 hy).1 hx
    have he : f ∘ b j =ᶠ[𝓝 y] fun z => a * z 0 + c := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz using (hb j z hz).1
    have hd : HasFDerivAt (fun z : E3 => a * z 0 + c)
        (a • (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ)) y :=
      ((EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ).hasFDerivAt.const_mul a).add_const c
    rw [he.fderiv_eq, hd.fderiv] at h0
    exact ha.ne' (by simpa using DFunLike.congr_fun h0 (EuclideanSpace.single 0 1))
  have hy₀ : (EuclideanSpace.single 0 (-1) : E3) ∈ shell := ⟨by simp, by simp⟩
  have hc₀ := (isCriticalPoint_iff_of_param isOpen_shell hΦ hinj hbij hf' hy₀).2
    (by rw [(hev hfin _ hy₀).fderiv_eq, hFd _ hy₀, hF0, smul_zero])
  have hgenus : splittingGenus f' = splittingGenus f + 1 := by
    refine splittingGenus_eq_add_one h hf.1 hM hfout hball (mem_image_of_mem G (polar_mem hy₀))
      (fun x hx => ⟨fun hl => ?_, ?_⟩) ?_
    · obtain ⟨y, hy, rfl⟩ := hmem x hx
      have h0 := (isCriticalPoint_iff_of_param isOpen_shell hΦ hinj hbij hf' hy).1 hl.1
      rw [(hev hfin y hy).fderiv_eq, hFd y hy] at h0
      have hk0 := (hcrit _ hl.1).2.2 hl
      rw [hkin y hy, hneg] at hk0
      rw [((hFc y hy.1).2.2 ((smul_eq_zero.1 h0).resolve_left ha.ne')).1 hk0]
    · rintro rfl
      refine (hcrit _ hc₀).2.1 ?_
      rw [comp_apply, hkin _ hy₀, hneg, (hFc _ hy₀.1).1]
      simp
    · obtain ⟨-, d, -, ⟨l, hl⟩, hd2, -⟩ := (hFc _ hy₀.1).2.2 hF0
      refine exists_chartHessian_neg isOpen_shell hΦ hinj hbij hf' hy₀ hc₀ (d := fun l => a * d l)
        (mul_neg_of_pos_of_neg ha hl) fun u v => ?_
      rw [(hev hfin _ hy₀).fderiv.fderiv_eq]
      exact hFdd _ hy₀ hd2 u v
  refine ⟨f', hM, hgenus, setOf_neg_eq h (fun s hs v => ⟨?_, fun hs0 => ?_⟩)
    (fun x hx => (hkout x hx).eq_of_nhds) ▸
      isSplittingSet_of_forall hM hk' hrise fun x hx => (hcrit x hx).2⟩
  · have hy := polar_smul hs v
    rw [← hy.2, hkin _ hy.1, hneg, (hFc _ hy.1.1).1, PiLp.smul_apply, smul_eq_mul, ← not_le,
      mul_nonneg_iff_of_pos_left (by linarith [hs.1]), not_le]
  · rw [apply_neck h hbk hs hs0, hneg, ← not_le, mul_nonneg_iff_of_pos_left (abs_pos.2 hs0), not_le]

end FurtherProofs.InvolutiveCobordism

end
