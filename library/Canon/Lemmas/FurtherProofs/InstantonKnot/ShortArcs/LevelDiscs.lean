/-
Discs about the vertices of the projective plane in a sum along a circle of latitude.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.LatitudePath
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.PlaneDiscs
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Speed
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.TubeBox
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.LevelSum

/-!
# Discs about a vertex

The closed four-manifold of a triangle of surgeries, cut along a level, is the projective plane and
a cylinder joined along a circle.  The line in the plane which meets the level contains a disc about
each of its two vertices.  These discs run to the ends of the manifold.

## Main result

* `FurtherProofs.InstantonKnot.LatitudeSum.hasDiscsOff`: these discs, off a given set.
* `FurtherProofs.InstantonKnot.LatitudeSum.hasDiscs`
-/

open scoped Manifold ContDiff Topology
open Set Metric Manifold Kirby

noncomputable section

namespace FurtherProofs.InstantonKnot

open Circuit

variable {Y Y' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [T2Space Y]
  [IsManifold (𝓡 3) ∞ Y] [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  {τ : Circle × ℂ → Y} {hτ : IsTube τ} {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞} {k : Fin 3}
  {c : ℝ → Circle} {M : Type*} [TopologicalSpace M] {a : M → Circuit hτ}
  {S : CircleSum Y' ProjectivePlane M (latitudeMap (1 / 2)) Real.pi}

/-- The core of the tube in the plane does not come close to the part of the cylinder off the
tube. -/
private theorem tube_ne_zero_of_mem_closure (ha : IsLevelSum hτ χ k c a S) {x : M}
    (hx : x ∈ closure (S.outer '' {q | q ∉ tubeBox S.tube (S.size 2) ∧
      ∀ p, S.tube p = q.2 → S.size 2 ≤ ‖p.2‖})) {p : planePart} (hp : a x = plane hτ p) :
    (tube k (p : ProjectivePlane)).2 ≠ 0 := by
  have hsub {i j : Fin 3} (hij : i < j) : tubeBox S.tube (S.size i) ⊆ tubeBox S.tube (S.size j) :=
    (S.isTube.tubeBox_subset_interior (S.strictMono_size hij)).trans interior_subset
  obtain ⟨q, hq, rfl⟩ | ⟨p', hp', rfl⟩ := S.exists_eq x
  swap
  · have h1 : p' ∈ S.inner.source := by
      rw [S.source_inner]
      rintro ⟨v, hv, rfl⟩
      exact hp' ⟨v, hv.trans (S.strictMono_radius (by decide)).le, rfl⟩
    obtain ⟨_, hy, q, hq, rfl⟩ := mem_closure_iff.1 hx _ S.inner.open_target (S.inner.map_source h1)
    exact absurd hy (S.outer_notMem hq.1)
  have hqs : q ∈ S.outer.source := by
    rw [S.source_outer]
    exact fun h => hq (hsub (by decide) h)
  have hqt (p : Circle × ℂ) (hp : S.tube p = q.2) : S.size 2 ≤ ‖p.2‖ := by
    by_contra! h1
    have h2 : IsOpen (Prod.snd ⁻¹' (S.tube '' {p | ‖p.2‖ < S.size 2}) : Set (ℝ × Y')) :=
      (S.isTube.isLocalDiffeomorph.isOpenMap _
        (isOpen_lt continuous_snd.norm continuous_const)).preimage continuous_snd
    obtain ⟨_, ⟨q', hq', rfl⟩, q'', hq'', h3⟩ := mem_closure_iff.1 hx _
      (S.outer.isOpen_image_source_inter h2) ⟨q, ⟨hqs, p, h1, hp⟩, rfl⟩
    obtain ⟨p', hp', h4⟩ := hq'.2
    have h5 : q'' = q' := S.outer.injOn (by
      rw [S.source_outer]
      exact fun h => hq''.1 (hsub (by decide) h)) hq'.1 h3
    exact (hq''.2 p' (h4.trans (congrArg Prod.snd h5.symm))).not_gt hp'
  have h0 : 0 < S.size 2 := S.size_pos.trans (S.strictMono_size (by decide))
  by_cases hq2 : q.2 ∈ range S.tube
  · obtain ⟨⟨z, w⟩, hzw⟩ := hq2
    obtain ⟨l, hl, h1⟩ := ha.exists_apply_outer
    have h2 := h1 q.1 z w (by rwa [hzw])
    rw [hzw, hp, levelMap_plane, Prod.mk.injEq] at h2
    rw [S.isTube.injective h2.2]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 (hl _).ne')
      (norm_pos_iff.1 (h0.trans_le (hqt _ hzw)))
  · obtain ⟨m, hm⟩ := ha.exists_apply_outer_eq
    have h1 := hm q hqs (.inl hq2)
    rw [hp, levelMap_plane, Prod.mk.injEq] at h1
    exact absurd ⟨_, h1.2⟩ hq2

/-- Near its boundary a disc leaves every compact set. -/
private theorem exists_forall_notMem {P : ℂ × ℂ → ProjectivePlane} (hP : Continuous P)
    (hP0 : ∀ u, ‖u‖ = 1 → imbalance (P (u, 0)) ≠ 0 ∧ angle (P (u, 0)) = -root k)
    {C : Set (Circuit hτ)} (hC : IsClosed C) (hC' : ∀ x ∈ C, height hτ x ≠ -root k) :
    ∃ δ > 0, ∀ u w : ℂ, 1 - δ < ‖u‖ → ‖u‖ < 1 → ‖w‖ < δ → ∀ p : planePart, p = P (u, w) →
      plane hτ p ∉ C ∧ angle (p : ProjectivePlane) ∈ arc k := by
  have h0 : -root k ∈ arc k := by
    show ((-root k : Circle) * starRingEnd ℂ (root k : ℂ) : ℂ).re < -1 / 2
    rw [Circle.coe_neg, neg_mul, Complex.mul_conj, Circle.normSq_coe]
    norm_num
  have h1 : IsOpen (Subtype.val '' {p : planePart | plane hτ p ∉ C ∧
      angle (p : ProjectivePlane) ∈ arc k}) :=
    planePart.isOpen.isOpenMap_subtype_val _ ((hC.preimage
      (isLocalDiffeomorph_plane hτ).contMDiff.continuous).isOpen_compl.inter
        ((isOpen_arc k).preimage contMDiff_angle.continuous))
  obtain ⟨δ, hδ, h2⟩ := ((isCompact_sphere (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open (h1.preimage hP) (by
      rintro ⟨u, w⟩ ⟨hu, rfl⟩
      obtain ⟨h3, h4⟩ := hP0 u (mem_sphere_zero_iff_norm.1 hu)
      exact ⟨⟨P (u, 0), h3⟩, ⟨fun h => hC' _ h h4, h4 ▸ h0⟩, rfl⟩)
  refine ⟨min δ 1, lt_min hδ one_pos, fun u w h3 h4 h5 p hp => ?_⟩
  have h6 : 0 < ‖u‖ := by linarith [min_le_right δ 1]
  have h7 : (u, w) ∈ thickening δ (sphere (0 : ℂ) 1 ×ˢ {0}) := by
    refine mem_thickening_iff.2 ⟨(‖u‖⁻¹ • u, 0), ⟨?_, rfl⟩, max_lt ?_ ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h6.ne']
    · have h8 : u - ‖u‖⁻¹ • u = (1 - ‖u‖⁻¹) • u := by rw [sub_smul, one_smul]
      rw [dist_eq_norm, h8, norm_smul, Real.norm_of_nonpos
        (sub_nonpos.2 (one_le_inv_iff₀.2 ⟨h6, h4.le⟩)), neg_sub, sub_mul, inv_mul_cancel₀ h6.ne']
      linarith [min_le_left δ 1]
    · rw [dist_zero_right]
      exact h5.trans_le (min_le_left _ _)
  obtain ⟨p', hp', h8⟩ := h2 h7
  exact Subtype.ext (h8.trans hp.symm) ▸ hp'

/-- The plane is shrunk to the unit disc. -/
private theorem exists_shrink {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : ∃ f : ℂ → ℂ, ContDiff ℝ ∞ f ∧
    Function.Injective f ∧ (∀ u, Function.Injective (fderiv ℝ f u)) ∧ (∀ u, ‖f u‖ < 1) ∧
      ∀ u, ‖u‖ = 1 → f u = ρ • u := by
  let e : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univUnitBall
  have h2 : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith)
  let r : ℝ := (√(1 - ρ ^ 2))⁻¹ * ρ
  have hr : r ≠ 0 := by positivity
  have he : ContDiff ℝ ∞ fun u => e (r • u) :=
    OpenPartialHomeomorph.contDiff_univUnitBall.comp (contDiff_const_smul r)
  have ht (u : ℂ) : e (r • u) ∈ ball (0 : ℂ) 1 := e.map_source (mem_univ _)
  refine ⟨fun u => e (r • u), he, fun u v h => ?_, fun u => ?_, fun u => ?_, fun u hu => ?_⟩
  · exact smul_right_injective ℂ hr (e.injOn (mem_univ _) (mem_univ _) h)
  · have h3 := (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
      (isOpen_ball.mem_nhds (ht u))).differentiableAt (by simp)).hasFDerivAt.comp u
        (he.differentiable (by simp) u).hasFDerivAt
    have h4 : r • id = e.symm ∘ fun u => e (r • u) := funext fun u => (e.left_inv (mem_univ _)).symm
    have h5 := h3.unique (h4 ▸ (hasFDerivAt_id u).const_smul r)
    refine Function.Injective.of_comp (f := fderiv ℝ e.symm (e (r • u))) fun v w h => ?_
    exact smul_right_injective ℂ hr ((congrArg (· v) h5).symm.trans (h.trans (congrArg (· w) h5)))
  · exact mem_ball_zero_iff.1 (ht u)
  · have h3 : ‖ρ • u‖ = ρ := by rw [norm_smul, hu, mul_one, Real.norm_of_nonneg h0.le]
    have h4 : e.symm (ρ • u) = r • u := by
      rw [OpenPartialHomeomorph.univUnitBall_symm_apply, h3, smul_smul]
    exact (congrArg e h4.symm).trans (e.right_inv (mem_ball_zero_iff.2 (h3.trans_lt h1)))

namespace LatitudeSum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {N : SliceDatum (𝓡 3)}
  {W : F.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N} (D : LatitudeSum W)

/-- **Discs about the vertices** of the plane run to the ends.  They can be chosen off a closed set,
if it does not meet the line through two vertices on the side of this one. -/
theorem hasDiscsOff {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y N.Slice ∞}
    (h : IsFilling k τ χ D.sum.tube) {a : OpenPartialHomeomorph M (Circuit hτ)}
    (ha : IsLevelSum hτ χ k c a D.sum) (has : a.source = univ)
    (hat : a.target = {x | height hτ x ≠ -root k}) (hac : ContMDiffOn I (𝓡 4) ∞ a a.source)
    (hac' : ContMDiffOn (𝓡 4) I ∞ a.symm a.target) {j : Fin 3} (hj : j ≠ 2) {L : Set M}
    (hL : IsClosed L) (hLa : ∀ x ∈ L, ∀ p : planePart, a x = plane hτ p →
      share k (p : ProjectivePlane) = 0 → share (k + 2 - j) (p : ProjectivePlane) ≤ 1 / 2) :
    D.HasDiscsOff (D.line j ∪ L) := by
  obtain ⟨P, hP, hPi, hPj, hP1, hP0, hPc, hP2, ν, μ, hν, hPt⟩ := exists_planeDiscs k hj
  obtain ⟨J, hJ, hJ'⟩ := exists_planeMap hτ k
  obtain ⟨m, hm⟩ := ha.exists_apply_outer_eq
  have hb0 : 0 < D.sum.size 2 := D.sum.size_pos.trans (D.sum.strictMono_size (by decide))
  -- the loops about the core
  let g (p : ℝ × ℂ) : N.Slice := D.sum.tube (Circle.exp (ν * (2 * Real.pi * p.1)),
    p.2 * Circle.exp (μ * (2 * Real.pi * p.1)))
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g := by
    have h1 (n : ℤ) : ContDiff ℝ ∞ fun p : ℝ × ℂ => n * (2 * Real.pi * p.1) :=
      contDiff_const.mul (contDiff_const.mul contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2 * Circle.exp (μ * (2 * Real.pi * p.1)) := by
      simp only [Circle.coe_exp]
      exact contDiff_snd.mul ((Complex.ofRealCLM.contDiff.comp (h1 μ)).mul contDiff_const).cexp
    exact D.sum.isTube.isLocalDiffeomorph.contMDiff.comp
      ((contMDiff_circleExp.comp (h1 ν).contMDiff).prodMk h2.contMDiff)
  have hg1 (v : ℂ) : Function.Periodic (fun s => g (s, v)) 1 := fun s => by
    have h1 (n : ℤ) : Circle.exp (n * (2 * Real.pi * (s + 1))) =
        Circle.exp (n * (2 * Real.pi * s)) := Circle.exp_eq_exp.2 ⟨n, by ring⟩
    simp only [g, h1]
  obtain ⟨b, hb⟩ := N.frame.exists_sum_coeff_sq_le hg hg1 (isCompact_closedBall (0 : ℂ)
    (D.sum.size 2))
  refine ⟨b, fun t => ?_⟩
  -- the disc
  let Φ (x : ℂ × ℂ) : M := a.symm (J (P x))
  have hJP {x : ℂ × ℂ} (hx : ‖x.1‖ < 1) : J (P x) = plane hτ ⟨P x, (hP1 x hx).1⟩ :=
    hJ' ⟨P x, (hP1 x hx).1⟩
  have hJa {x : ℂ × ℂ} (hx : ‖x.1‖ < 1) : J (P x) ∈ a.target := by
    rw [hJP hx, hat]
    exact (hP1 x hx).2
  have haΦ {x : ℂ × ℂ} (hx : ‖x.1‖ < 1) : a (Φ x) = plane hτ ⟨P x, (hP1 x hx).1⟩ :=
    (a.right_inv (hJa hx)).trans (hJP hx)
  have hΦ {x : ℂ × ℂ} (hx : ‖x.1‖ < 1) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℂ) I ∞ Φ x :=
    ((hP x).comp _ _ (J.isLocalDiffeomorphAt _ _ _ (hJ ▸ hP1 x hx))).comp _ _
      (isLocalDiffeomorphAt_of_symm_contMDiffOn a.symm hac' (by simpa using hac) (hJa hx))
  have hΦi {x y : ℂ × ℂ} (hx : ‖x.1‖ < 1) (hy : ‖y.1‖ < 1) (hxy : Φ x = Φ y) : x = y := by
    have h1 := congrArg a hxy
    rw [haΦ hx, haΦ hy] at h1
    exact hPi (congrArg Subtype.val (injective_plane hτ h1))
  -- its boundary is far out
  let R : ℝ := max t (max m 0)
  have hR : 0 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hC : IsCompact (a '' {x | W.time x ≤ R}) :=
    (W.isEndSystem.isCompact_le R).image_of_continuousOn (a.continuousOn.mono (has ▸ subset_univ _))
  obtain ⟨δ, hδ, hfar⟩ := exists_forall_notMem hP.contMDiff.continuous hP0 hC.isClosed (by
    rintro _ ⟨x, -, rfl⟩
    exact hat.le (a.map_source (has ▸ mem_univ x)))
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (max_lt one_pos (sub_lt_self 1 hδ))
  obtain ⟨hρ0, hρδ⟩ := max_lt_iff.1 hρ
  obtain ⟨f, hf, hfi, hfd, hf1, hfρ⟩ := exists_shrink hρ0 hρ1
  -- it is thin
  let K : Set M := L ∪ closure (D.sum.outer '' {q | q ∉ tubeBox D.sum.tube (D.sum.size 2) ∧
    ∀ p, D.sum.tube p = q.2 → D.sum.size 2 ≤ ‖p.2‖})
  have hΦf : Continuous fun x : ℂ × ℂ => Φ (f x.1, x.2) := continuous_iff_continuousAt.2 fun x =>
    (hΦ (x := (f x.1, x.2)) (hf1 x.1)).contMDiffAt.continuousAt.comp
      (f := fun x : ℂ × ℂ => (f x.1, x.2))
      ((hf.continuous.comp continuous_fst).prodMk continuous_snd).continuousAt
  obtain ⟨δ', hδ', hthin⟩ := ((isCompact_closedBall (0 : ℂ) 1).prod
    (isCompact_singleton (x := (0 : ℂ)))).exists_thickening_subset_open
      ((hL.union isClosed_closure).isOpen_compl.preimage hΦf :
        IsOpen {x : ℂ × ℂ | Φ (f x.1, x.2) ∉ K}) (by
        rintro ⟨u, w⟩ ⟨-, rfl⟩ (h1 | h1)
        · obtain ⟨h2, h3⟩ := hP2 (f u) (hf1 u)
          exact (hLa _ h1 _ (haΦ (x := (f u, 0)) (hf1 u)) h2).not_gt h3
        · exact tube_ne_zero_of_mem_closure ha h1 (haΦ (x := (f u, 0)) (hf1 u)) (hPc _))
  obtain ⟨ε, hε, hεδ⟩ := exists_between (lt_min hδ hδ')
  obtain ⟨hε1, hε2⟩ := lt_min_iff.1 hεδ
  let G (x : ℂ × ℂ) : ℂ × ℂ := (f x.1, ε • x.2)
  have hG : ContDiff ℝ ∞ G := (hf.comp contDiff_fst).prodMk (contDiff_snd.const_smul ε)
  have hG1 (x : ℂ × ℂ) : ‖(G x).1‖ < 1 := hf1 x.1
  have hGK {x : ℂ × ℂ} (hx : x ∈ closedBall (0 : ℂ × ℂ) 1) : Φ (G x) ∉ K := by
    obtain ⟨h1, h2⟩ := max_le_iff.1 (mem_closedBall_zero_iff.1 hx)
    suffices h3 : (x.1, ε • x.2) ∈ thickening δ' (closedBall (0 : ℂ) 1 ×ˢ {0}) from hthin h3
    refine mem_thickening_iff.2 ⟨(x.1, 0), ⟨mem_closedBall_zero_iff.2 h1, rfl⟩, max_lt ?_ ?_⟩
    · rwa [dist_self]
    · rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hε.le]
      exact (mul_le_of_le_one_right hε.le h2).trans_lt hε2
  have hthick {x : ℂ × ℂ} (hx : x ∈ closedBall (0 : ℂ × ℂ) 1) (s : ℝ) (y : N.Slice)
      (hs : (s, y) ∉ tubeBox D.sum.tube (D.sum.size 2)) (hsy : D.sum.outer (s, y) = Φ (G x)) :
      ∃ z v, ‖v‖ < D.sum.size 2 ∧ D.sum.tube (z, v) = y := by
    by_contra! h3
    exact hGK hx (.inr (subset_closure ⟨(s, y), ⟨hs, fun p hp => not_lt.1 fun h5 =>
      h3 p.1 p.2 h5 hp⟩, hsy⟩))
  refine ⟨Φ ∘ G, fun x => (hΦ (hG1 x)).contMDiffAt.comp x hG.contMDiff.contMDiffAt,
    ⟨univ, isOpen_univ, subset_univ _, fun x _ y _ hxy => ?_, fun x _ => ?_⟩,
    fun x hx => ⟨?_, hthick hx⟩, fun w hw => ?_⟩
  · have h1 := hΦi (hG1 x) (hG1 y) hxy
    exact Prod.ext (hfi (congrArg Prod.fst h1))
      (smul_right_injective ℂ hε.ne' (congrArg Prod.snd h1))
  · have h1 : HasFDerivAt G (((fderiv ℝ f x.1).comp (.fst ℝ ℂ ℂ)).prod (ε • .snd ℝ ℂ ℂ)) x :=
      ((hf.differentiable (by simp) x.1).hasFDerivAt.comp x hasFDerivAt_fst).prodMk
        (hasFDerivAt_snd.const_smul ε)
    rw [((hΦ (hG1 x)).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      h1.hasMFDerivAt |>.mfderiv]
    refine ((hΦ (hG1 x)).mfderivToContinuousLinearEquiv (by simp)).injective.comp fun v w h2 => ?_
    exact Prod.ext (hfd x.1 (congrArg Prod.fst h2))
      (smul_right_injective ℂ hε.ne' (congrArg Prod.snd h2))
  · rintro (⟨p, ⟨hp, hpj⟩, hpx⟩ | h1)
    swap
    · exact hGK hx (.inl h1)
    obtain ⟨s, h0⟩ := ha.exists_apply_inner
    obtain ⟨p', h1, h2⟩ := h0 p hp
    rw [hpx, Function.comp_apply, haΦ (hG1 x)] at h1
    have h3 : P (G x) = monomial (Equiv.subLeft (k + 2)) (s fun j => share j p) p :=
      (congrArg Subtype.val (injective_plane hτ h1)).trans h2
    have h4 : (Equiv.subLeft (k + 2)) (k + 2 - j) = j := by
      simp
    exact hPj (G x) (by rw [h3, share_monomial, h4, hpj]; simp)
  · obtain ⟨α, v, hv⟩ := hPt ρ hρ0 (ε • w)
    have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
    -- the points of the boundary
    have hx (s : ℝ) : (circleMap 0 1 (2 * Real.pi * s), w) ∈ closedBall (0 : ℂ × ℂ) 1 := by
      rw [mem_closedBall_zero_iff]
      exact max_le (by simp) hw1
    have hGx (s : ℝ) : G (circleMap 0 1 (2 * Real.pi * s), w) =
        (circleMap 0 ρ (2 * Real.pi * s), ε • w) := by
      refine Prod.ext ((hfρ _ (by simp)).trans ?_) rfl
      simp [circleMap_zero]
    have hρn (s : ℝ) : ‖circleMap 0 ρ (2 * Real.pi * s)‖ = ρ := by simp [abs_of_pos hρ0]
    have hx1 (s : ℝ) : ‖((circleMap 0 ρ (2 * Real.pi * s), ε • w) : ℂ × ℂ).1‖ < 1 :=
      (hρn s).trans_lt hρ1
    have hax (s : ℝ) := haΦ (hx1 s)
    have hfar' (s : ℝ) := hfar (circleMap 0 ρ (2 * Real.pi * s)) (ε • w) (hρδ.trans_eq (hρn s).symm)
      (hx1 s) (by
        rw [norm_smul, Real.norm_of_nonneg hε.le]
        exact (mul_le_of_le_one_right hε.le hw1).trans_lt hε1) ⟨_, (hP1 _ (hx1 s)).1⟩ rfl
    obtain ⟨t', ht', y, hy⟩ : ∃ t', R + D.sum.size 2 < |t'| ∧ ∃ y, D.sum.outer (t', y) =
        Φ (circleMap 0 ρ (2 * Real.pi * 0), ε • w) := by
      have h1 : R < W.time (Φ (circleMap 0 ρ (2 * Real.pi * 0), ε • w)) := by
        by_contra! h1
        exact (hfar' 0).1 ⟨_, h1, hax 0⟩
      obtain ⟨r, hr, h2, h3⟩ := (D.isSplit_fixedTerm 0).exists_endAt_eq
      obtain ⟨i, ⟨t', y⟩, hp, h4⟩ := W.isEndSystem.exists_map_eq (hR.trans_lt h1)
      rw [← h4, W.isEndSystem.apply_map i _ hp] at h1
      rcases i with i | i <;> obtain rfl := Subsingleton.elim i 0
      · have h5 : R < -1 * t' := h1
        exact ⟨t' - r, lt_abs.2 (.inr (by linarith)), y, (h2 t' (by linarith) y).symm.trans h4⟩
      · have h5 : R < 1 * t' := h1
        exact ⟨t' + r, lt_abs.2 (.inl (by linarith)), y, (h3 t' (by linarith) y).symm.trans h4⟩
    have ht'0 : D.sum.size 2 < |t'| := by linarith
    have htb {i : Fin 3} (y : N.Slice) : (t', y) ∉ tubeBox D.sum.tube (D.sum.size i) := fun h1 =>
      ((D.sum.strictMono_size.monotone (Fin.le_last i)).trans_lt ht'0).not_ge h1.1
    have hlev (y : N.Slice) : levelMap hτ χ D.sum.tube k (a (D.sum.outer (t', y))) = (c t', y) :=
      hm (t', y) (D.sum.source_outer ▸ htb y) (.inr (.inl (by
        have h1 : m ≤ R := (le_max_left _ _).trans (le_max_right _ _)
        show m ≤ |t'|
        linarith)))
    have hlev' (s : ℝ) : levelMap hτ χ D.sum.tube k
        (a (Φ (circleMap 0 ρ (2 * Real.pi * s), ε • w))) = (α, g (s, v)) := by
      rw [hax s, levelMap_plane]
      exact Prod.ext (hv _).1 (congrArg D.sum.tube (hv _).2)
    have hc' : c t' = α := by
      have h1 := hlev y
      rw [hy, hlev'] at h1
      exact (congrArg Prod.fst h1).symm
    have hα : α ∈ arc k := (hv _).1 ▸ (hfar' 0).2
    -- the boundary is a loop about the core
    have hrim (s : ℝ) : rim (Φ ∘ G) w s = D.sum.outer (t', g (s, v)) := by
      obtain ⟨L, hL, hLs, -⟩ := exists_level hτ h
      have h1 (x : M) (hx : levelMap hτ χ D.sum.tube k (a x) = (α, g (s, v))) : a x ∈ L.source := by
        rw [hLs, mem_preimage, ← levelMap_fst hτ h, hx]
        exact hα
      have h2 := (hlev (g (s, v))).trans (congrArg (·, g (s, v)) hc')
      have h3 : rim (Φ ∘ G) w s = Φ (circleMap 0 ρ (2 * Real.pi * s), ε • w) := congrArg Φ (hGx s)
      refine h3.trans (a.injOn (has ▸ mem_univ _) (has ▸ mem_univ _) (L.injOn (h1 _ (hlev' s))
        (h1 _ h2) ?_))
      exact (hL _).trans (((hlev' s).trans h2.symm).trans (hL _).symm)
    have hvs (s : ℝ) : ‖v * Circle.exp (μ * (2 * Real.pi * s))‖ < D.sum.size 2 := by
      obtain ⟨z, v', h1, h2⟩ := hthick (hx s) t' (g (s, v)) (htb _) (hrim s).symm
      exact (congrArg (fun p : Circle × ℂ => ‖p.2‖) (D.sum.isTube.injective h2)).symm.trans_lt h1
    refine ⟨fun s => ?_, t', ν, 1, fun s => v * Circle.exp (μ * (2 * Real.pi * s)), ?_, ?_,
      fun s => ⟨hvs s, ?_⟩⟩
    · have h1 : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun s => g (s, v) :=
        hg.comp (contDiff_id.prodMk contDiff_const).contMDiff
      have h2 := (D.isSplit_fixedTerm 0).isIdentification_outer.toIsIdentification
      rw [funext hrim, h2.sum_coeff_sq_eq (h1.mdifferentiableAt (by simp))
        (D.sum.source_outer ▸ htb _)]
      exact hb v (mem_closedBall_zero_iff.2 (by simpa using (hvs 0).le)) s
    · exact ((le_max_left _ _).trans_lt (lt_add_of_pos_right R hb0)).trans ht'
    · exact_mod_cast hν
    · rw [hrim, one_mul, mul_right_comm, mul_comm]

/-- **Discs about the vertices** of the plane run to the ends. -/
theorem hasDiscs {χ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y N.Slice ∞} (h : IsFilling k τ χ D.sum.tube)
    {a : OpenPartialHomeomorph M (Circuit hτ)} (ha : IsLevelSum hτ χ k c a D.sum)
    (has : a.source = univ) (hat : a.target = {x | height hτ x ≠ -root k})
    (hac : ContMDiffOn I (𝓡 4) ∞ a a.source) (hac' : ContMDiffOn (𝓡 4) I ∞ a.symm a.target)
    {j : Fin 3} (hj : j ≠ 2) : D.HasDiscs j := by
  have h1 := D.hasDiscsOff h ha has hat hac hac' hj isClosed_empty fun _ h => h.elim
  rwa [union_empty] at h1

end LatitudeSum

end FurtherProofs.InstantonKnot
