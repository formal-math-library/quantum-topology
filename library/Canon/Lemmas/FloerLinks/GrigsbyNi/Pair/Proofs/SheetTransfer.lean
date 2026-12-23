/-
Lemmas only: a sheet in the exterior of one tube of a link as an angle map about another.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExterior
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.ParallelDegree
import Canon.Lemmas.Knot.TubeAmbientSphere
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.Knot.TubeScaleOrientation
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.GeneralPosition

/-!
# Transferring a sheet to a given tube

A sheet of the exterior of one oriented tube of a link of the sphere, the angle of the discs near
the edge, is carried by the diffeomorphism that matches the tubes up to twists to the exterior of
any other oriented tube whose parallels some map to the circle of the exterior does not wind.
That map shows that there is no twist, and inside the tubes the sheet continues as the angle.

## Main results

* `FloerLinks.GrigsbyNi.exists_angleSheet`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Canon.Sutured Manifold3.DoubleSum
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- Near a point of value one, where the map has norm one, a regular imaginary part makes the
near turn regular. -/
theorem mfderiv_nearTurn_ne_zero {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {f : N → ℂ} {p : N}
    (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f p) (hn : ∀ᶠ y in 𝓝 p, ‖f y‖ = 1) (hp : f p = 1)
    (him : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (f y).im) p ≠ 0) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (f y)) p ≠ 0 := fun h0 => by
  refine him (ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
  have hθ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (f y)) p :=
    ((contDiff_nearTurn.contDiffAt.contMDiffAt).comp p hf).mdifferentiableAt (by simp)
  have hre : ∀ᶠ y in 𝓝 p, 3 / 4 < (f y).re :=
    ((Complex.continuous_re.continuousAt.comp hf.continuousAt).eventually
      (lt_mem_nhds (by simp [hp]; norm_num)))
  have e := mfderiv_im_of_angle (f := f) (θ := fun y => nearTurn (f y)) (n := 0) hθ
    ((hn.and hre).mono fun y hy => by
      rw [nearTurn_eq (by linarith [hy.2]), exp_signedTurn hy.1 (by linarith [hy.2])])
    (by simp [hp, (eq_one_iff_nearTurn (z := 1) (by simp) (by norm_num)).1 rfl]) v
  rw [h0] at e
  exact e.trans (mul_zero _)

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The sheet transferred to a tube.**  If some map to the circle of the exterior of the tube
`T` winds once about every component and not along the parallels of `T`, a sheet of the exterior
of any oriented tube gives a smooth map to the circle of the complement, the angle of the discs of
`T` within radius two, with regular level one in the exterior of `T` of the same Euler bound. -/
theorem exists_angleSheet (T : Tube L) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    {χ : SphereThree → Circle} (hχ : ContinuousOn χ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ)
    (hmer : ∀ i (f : C(Circle, Circle)),
      (∀ u : Circle, f u = χ (T.circleTube i (1, (u : ℂ)))) → Circle.degree f = 1)
    (hpar : ∀ i (f : C(Circle, Circle)),
      (∀ z : Circle, f z = χ (T.circleTube i (z, 1))) → Circle.degree f = 0)
    {T' : Tube L} (hT' : T'.PreservesOrientation (Manifold.sphereOrientation 3))
    {P : Sutured.Piece SphereThree} {φ' : SphereThree → ℂ}
    (hX : Detection.IsLinkExterior L T'.circleTube P φ') {m : ℕ}
    (hm : EulerBound (sheet P.height φ') m) :
    ∃ φ : SphereThree → ℂ,
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ (L.complement : Set SphereThree) ∧
      (∀ x ∈ (L.complement : Set SphereThree), ‖φ x‖ = 1) ∧
      (∀ i θ, ∀ w : ℂ, w ≠ 0 → ‖w‖ < 2 → φ (T i (θ, w)) = w / (‖w‖ : ℂ)) ∧
      (∀ x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ, φ x = 1 →
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => nearTurn (φ y)) x ≠ 0) ∧
      EulerBound {x | x ∈ (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ ∧ φ x = 1} m := by
  classical
  -- the diffeomorphism of the doubled tubes
  set A := T'.scale 2 two_ne_zero
  set B := T.scale 2 two_ne_zero
  set k : Fin n → ℤ := fun i =>
    (B.corePair i).sphereLinkingNumber 0 1 - (A.corePair i).sphereLinkingNumber 0 1
  obtain ⟨Ξ, -, hΞ'⟩ := A.exists_diffeomorph_twist_sphere B
    (Tube.scale_preservesOrientation hT' two_pos) (Tube.scale_preservesOrientation hT two_pos)
  let e : Fin n → ℝ → ℂ := fun i t => Complex.exp (k i * (t : ℂ) * Complex.I)
  have he : ∀ i t, ‖e i t‖ = 1 := fun i t => by
    rw [show e i t = Complex.exp (((k i * t : ℝ) : ℂ) * Complex.I) by simp [e],
      Complex.norm_exp_ofReal_mul_I]
  have hback : ∀ i t, ∀ v : ℂ, ‖v‖ ≤ 2 → Ξ.symm (T i (t, v)) = T' i (t, e i t * v) := by
    intro i t v hv
    have h := hΞ' i t (v / 2) (by rw [norm_div]; norm_num; linarith)
    rw [Tube.twist_apply, Tube.scale_apply, Tube.scale_apply] at h
    rw [Complex.ofReal_ofNat] at h
    change Ξ (T' i (t, 2 * (e i t * (v / 2)))) = _ at h
    rw [show 2 * (e i t * (v / 2)) = e i t * v by ring,
      show (2 : ℂ) * (v / 2) = v by ring] at h
    rw [← h, Ξ.symm_apply_apply]
  set X := (⋃ i, T.circleTube i '' (univ ×ˢ ball 0 1))ᶜ with hXdef
  have hside : ∀ x, x ∈ X ↔ Ξ.symm x ∈ P.side := by
    intro x
    rw [hX.side_eq, hXdef, mem_compl_iff, mem_compl_iff, not_iff_not, mem_iUnion, mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
      rw [mem_ball_zero_iff] at hw
      refine ⟨(Circle.exp (z : ℂ).arg, e i (z : ℂ).arg * w), ⟨trivial, ?_⟩, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, he, one_mul]
        exact hw
      · rw [T'.circleTube_exp]
        exact (hback i _ w (by linarith)).symm
    · rintro ⟨⟨z, w⟩, ⟨-, hw⟩, hxw⟩
      rw [mem_ball_zero_iff] at hw
      have he0 : e i (z : ℂ).arg ≠ 0 := Complex.exp_ne_zero _
      have hn : ‖(e i (z : ℂ).arg)⁻¹ * w‖ < 1 := by rwa [norm_mul, norm_inv, he, inv_one, one_mul]
      refine ⟨(Circle.exp (z : ℂ).arg, (e i (z : ℂ).arg)⁻¹ * w),
        ⟨trivial, mem_ball_zero_iff.2 hn⟩, Ξ.symm.injective ?_⟩
      refine ((congrArg Ξ.symm (T.circleTube_exp i _ _)).trans
        (hback i _ _ (by linarith))).trans ?_
      rw [mul_inv_cancel_left₀ he0]
      exact hxw
  have hmem : ∀ i z, ∀ w : ℂ, 1 ≤ ‖w‖ → T.circleTube i (z, w) ∈ X := by
    intro i z w hw h
    obtain ⟨j, ⟨y, v⟩, ⟨-, hv⟩, hjv⟩ := mem_iUnion.1 h
    rcases eq_or_ne j i with rfl | hji
    · obtain rfl : v = w := congrArg Prod.snd (T.injective_circleTube j hjv)
      exact absurd (mem_ball_zero_iff.1 hv) hw.not_gt
    · exact disjoint_left.1 (T.disjoint_range_circleTube hji) ⟨_, rfl⟩ ⟨_, hjv.symm⟩
  set φ₀ : SphereThree → ℂ := fun x => φ' (Ξ.symm x)
  have hφ₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ₀ := hX.isSheet.contMDiff.comp Ξ.symm.contMDiff
  have hφ₀n : ∀ x ∈ X, ‖φ₀ x‖ = 1 := fun x hx => hX.isSheet.norm_eq_one _ ((hside x).1 hx)
  have hband : ∀ i t, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
      φ₀ (T i (t, w)) = e i t * (w / (‖w‖ : ℂ)) := by
    intro i t w h1 h2
    show φ' (Ξ.symm (T i (t, w))) = _
    have hn : ‖e i t * w‖ = ‖w‖ := by rw [norm_mul, he, one_mul]
    rw [hback i t w h2.le, ← T'.circleTube_exp, hX.angle_tube i _ _ (by rw [hn]; exact h1)
      (by rw [hn]; exact h2), hn, mul_div_assoc]
  -- no twist
  let G : SphereThree → Circle := fun x =>
    if h : ‖φ₀ x‖ = 1 then ⟨φ₀ x, mem_sphere_zero_iff_norm.2 h⟩ else 1
  have hG : ∀ x ∈ X, (G x : ℂ) = φ₀ x := fun x hx => by
    exact congrArg Subtype.val (dif_pos (hφ₀n x hx))
  have hGc : ContinuousOn G X :=
    IsInducing.subtypeVal.continuousOn_iff.2 (hφ₀.continuous.continuousOn.congr hG)
  have hk : ∀ i, k i = 0 := by
    intro i
    have hm1 : ∀ j u, G (T.circleTube j (1, ((u : Circle) : ℂ))) = u := fun j u => Subtype.ext <| by
      rw [hG _ (hmem j 1 _ (Circle.norm_coe u).ge)]
      show φ₀ (T j (((1 : Circle) : ℂ).arg, (u : ℂ))) = _
      rw [hband j _ _ (by rw [Circle.norm_coe]; norm_num) (by rw [Circle.norm_coe]; norm_num),
        Circle.norm_coe]
      simp [e]
    have hp1 : ∀ z : Circle, G (T.circleTube i (z, 1)) = z ^ k i := fun z => Subtype.ext <| by
      rw [hG _ (hmem i z 1 (by simp))]
      show φ₀ (T i ((z : ℂ).arg, 1)) = _
      rw [hband i _ _ (by norm_num) (by norm_num)]
      conv_rhs => rw [← Circle.exp_arg z, ← Circle.exp_intCast_mul, Circle.coe_exp]
      simp [e]
    have hc : ∀ (i : Fin n) (γ : Circle → Circle × ℂ), Continuous γ → (∀ u, 1 ≤ ‖(γ u).2‖) →
        Continuous fun u => χ (T.circleTube i (γ u)) := fun i γ hγ h1 =>
      hχ.comp_continuous ((T.isOpenEmbedding_circleTube i).continuous.comp hγ)
        fun u => hmem i _ _ (h1 u)
    let fm : Fin n → C(Circle, Circle) := fun i => ⟨fun u => χ (T.circleTube i (1, (u : ℂ))),
      hc i _ (by fun_prop) fun u => (Circle.norm_coe u).ge⟩
    let fp : C(Circle, Circle) := ⟨fun z => χ (T.circleTube i (z, 1)),
      hc i _ (by fun_prop) fun _ => by simp⟩
    let F : C(Circle, Circle) := ⟨fun z => z ^ k i * (fp z) ^ (-1 : ℤ), by fun_prop⟩
    have hF : Circle.degree F = 0 := by
      refine degree_parallel_eq_zero T (g := fun x => G x * (χ x) ^ (-1 : ℤ)) ?_ ?_ i F fun z => ?_
      · exact hGc.mul ((continuous_zpow (-1)).comp_continuousOn hχ)
      · intro j f hf
        have : f = ⟨fun u => (ContinuousMap.id Circle) u ^ (1 : ℤ) * fm j u ^ (-1 : ℤ),
            by fun_prop⟩ := ContinuousMap.ext fun u => by
          rw [hf u]
          show _ = u ^ (1 : ℤ) * _
          rw [zpow_one, hm1 j u]
          rfl
        rw [this, Circle.degree_zpow_mul_zpow, Circle.degree_id, hmer j _ fun _ => rfl]
        norm_num
      · show z ^ k i * fp z ^ (-1 : ℤ) = _
        rw [← hp1 z]
        rfl
    have h := Circle.degree_zpow_mul_zpow (ContinuousMap.id Circle) fp (k i) (-1)
    rw [Circle.degree_id, hpar i fp fun _ => rfl] at h
    refine ((h.trans ?_).symm.trans hF : k i = 0)
    ring
  have hang : ∀ i, ∀ z : Circle, ∀ w : ℂ, 1 / 2 < ‖w‖ → ‖w‖ < 2 →
      φ₀ (T.circleTube i (z, w)) = w / (‖w‖ : ℂ) := fun i z w h1 h2 =>
    (hband i _ w h1 h2).trans (by simp [e, hk i])
  -- the angle inside the tubes
  let ι : {q : Fin n × Circle × ℂ // ‖q.2.2‖ < 2} → SphereThree := fun q =>
    T.circleTube q.1.1 q.1.2
  have hι : Injective ι := by
    rintro ⟨⟨i, p⟩, -⟩ ⟨⟨j, q⟩, -⟩ (h : T.circleTube i p = T.circleTube j q)
    rcases eq_or_ne i j with rfl | hij
    · obtain rfl := T.injective_circleTube i h
      rfl
    · exact absurd ⟨q, h.symm⟩ (disjoint_left.1 (T.disjoint_range_circleTube hij) ⟨p, rfl⟩)
  set φ : SphereThree → ℂ := extend ι (fun q => q.1.2.2 / (‖q.1.2.2‖ : ℂ)) φ₀ with hφdef
  have hin : ∀ i p, ‖p.2‖ < 2 → φ (T.circleTube i p) = p.2 / (‖p.2‖ : ℂ) := fun i p hp =>
    hι.extend_apply _ φ₀ ⟨(i, p), hp⟩
  set U := (⋃ i, T.circleTube i '' (univ ×ˢ closedBall 0 (1 / 2)))ᶜ
  have hU : IsOpen U := (isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod
    (isCompact_closedBall (0 : ℂ) _)).image
      (T.isOpenEmbedding_circleTube i).continuous).isClosed).isOpen_compl
  have hXU : X ⊆ U := compl_subset_compl.2 (iUnion_mono fun i => image_mono
    (prod_mono subset_rfl (closedBall_subset_ball (by norm_num))))
  have hout : ∀ x ∈ U, φ x = φ₀ x := fun x hx => by
    by_cases h : x ∈ range ι
    · obtain ⟨⟨⟨i, z, w⟩, hw⟩, rfl⟩ := h
      exact (hin i _ hw).trans (hang i z w (not_le.1 fun hle => hx (mem_iUnion.2
        ⟨i, (z, w), ⟨trivial, mem_closedBall_zero_iff.2 hle⟩, rfl⟩)) hw).symm
    · exact extend_apply' _ _ _ h
  have hcore : ∀ x ∈ (L.complement : Set SphereThree), ∀ i z w,
      T.circleTube i (z, w) = x → w ≠ 0 := fun x hx i z w h hw => by
    subst hw
    exact (L.mem_complement x).1 hx i _ ((T.core i _).symm.trans h)
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · refine fun x hx => ContMDiffAt.contMDiffWithinAt ?_
    by_cases hxU : x ∈ U
    · exact hφ₀.contMDiffAt.congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hxU) hout)
    obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 (not_notMem.1 hxU)
    have hw0 : w ≠ 0 := hcore _ hx i z w rfl
    rw [mem_closedBall_zero_iff] at hw
    have hl := T.isLocalDiffeomorph_circleTube i (z, w)
    have hinv : hl.localInverse (T.circleTube i (z, w)) = (z, w) :=
      hl.localInverse_left_inv hl.localInverse_mem_target
    have hc : ContMDiffAt (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ hl.localInverse
        (T.circleTube i (z, w)) :=
      hl.contmdiffOn_localInverse.contMDiffAt
        (hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
    have hd : ContDiffAt ℝ ∞ (fun v : ℂ => v / (‖v‖ : ℂ)) w := by
      simp only [div_eq_mul_inv]
      exact contDiffAt_id.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp w
        (contDiffAt_norm ℝ hw0)).inv (by simpa using hw0))
    refine ContMDiffAt.congr_of_eventuallyEq
      (f := fun y => (hl.localInverse y).2 / (‖(hl.localInverse y).2‖ : ℂ)) ?_ ?_
    · refine ContMDiffAt.comp (g := fun v : ℂ => v / (‖v‖ : ℂ)) _ ?_
        (contMDiffAt_snd.comp _ hc)
      rw [hinv]
      exact hd.contMDiffAt
    · filter_upwards [hl.localInverse_eventuallyEq_right,
        hc.continuousAt.snd.norm.eventually (gt_mem_nhds
          (show ‖(hl.localInverse (T.circleTube i (z, w))).2‖ < (2 : ℝ) by
            rw [hinv]; linarith))] with y hy hy2
      exact (congrArg φ hy).symm.trans (hin i _ hy2)
  · intro x hx
    by_cases h : x ∈ range ι
    · obtain ⟨⟨⟨i, z, w⟩, hw⟩, rfl⟩ := h
      rw [show φ (ι _) = _ from hin i (z, w) hw, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 (hcore _ hx i z w rfl))]
    · rw [hφdef, extend_apply' _ _ _ h]
      refine hφ₀n x fun hxb => ?_
      obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hxb
      exact h ⟨⟨(i, z, w), (mem_ball_zero_iff.1 hw).trans one_lt_two⟩, rfl⟩
  · intro i θ w _ hw
    rw [← T.circleTube_exp]
    exact hin i (Circle.exp θ, w) hw
  · intro x hx h1
    have hev : φ =ᶠ[𝓝 x] φ₀ := eventually_of_mem (hU.mem_nhds (hXU hx)) hout
    rw [Filter.EventuallyEq.mfderiv_eq
      (hev.mono fun y hy => by simp only [hy] :
        (fun y => nearTurn (φ y)) =ᶠ[𝓝 x] fun y => nearTurn (φ₀ y))]
    have hy1 : φ₀ x = 1 := (hout x (hXU hx)).symm.trans h1
    refine mfderiv_nearTurn_ne_zero hφ₀.contMDiffAt ?_ hy1 fun h0 => ?_
    · by_cases hxt : x ∈ ⋃ i, T.circleTube i '' (univ ×ˢ {w : ℂ | 1 / 2 < ‖w‖ ∧ ‖w‖ < 2})
      · refine eventually_of_mem ((isOpen_iUnion fun i =>
          (T.isOpenEmbedding_circleTube i).isOpenMap _ (isOpen_univ.prod
            ((isOpen_lt continuous_const continuous_norm).inter
              (isOpen_lt continuous_norm continuous_const)))).mem_nhds hxt) fun y hy => ?_
        obtain ⟨i, ⟨z, w⟩, ⟨-, h1, h2⟩, rfl⟩ := mem_iUnion.1 hy
        rw [hang i z w h1 h2, norm_div, Complex.norm_real, norm_norm,
          div_self (ne_of_gt (by linarith [show (1 : ℝ) / 2 < ‖w‖ from h1]))]
      · refine eventually_of_mem ((isClosed_iUnion_of_finite fun i => ((isCompact_univ.prod
          (isCompact_closedBall (0 : ℂ) 1)).image
            (T.isOpenEmbedding_circleTube i).continuous).isClosed).isOpen_compl.mem_nhds ?_)
          fun y hy => hφ₀n y (compl_subset_compl.2 (iUnion_mono fun i => image_mono
            (prod_mono subset_rfl ball_subset_closedBall)) hy)
        refine fun h => ?_
        obtain ⟨i, ⟨z, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
        rw [mem_closedBall_zero_iff] at hw
        have hw1 : 1 ≤ ‖w‖ := not_lt.1 fun hlt => hx
          (mem_iUnion.2 ⟨i, (z, w), ⟨trivial, mem_ball_zero_iff.2 hlt⟩, rfl⟩)
        exact hxt (mem_iUnion.2 ⟨i, (z, w), ⟨trivial, by linarith, by linarith⟩, rfl⟩)
    · refine hX.isSheet.regular _ ((hside x).1 hx) hy1
        (ContinuousLinearMap.ext fun (v : EuclideanSpace ℝ (Fin 3)) => ?_)
      obtain ⟨u, rfl⟩ := (Ξ.symm.mfderivToContinuousLinearEquiv (by simp) x).surjective v
      have h := mfderiv_comp x
        ((Complex.imCLM.contMDiff.comp hX.isSheet.contMDiff).mdifferentiableAt (n := ∞) (by simp))
        (Ξ.symm.contMDiff.mdifferentiableAt (by simp))
      exact (DFunLike.congr_fun h u).symm.trans (DFunLike.congr_fun h0 u)
  · refine hm.of_homeomorph ?_ (Ξ.toHomeomorph.subtype fun y => ?_)
    · exact P.isCompactSide.isCompact.of_isClosed_subset
        ((isClosed_le continuous_const P.isCompactSide.contMDiff.continuous).inter
          (isClosed_eq hX.isSheet.contMDiff.continuous continuous_const)) fun _ hy => hy.1
    · have hy : Ξ y ∈ X ↔ y ∈ P.side := by rw [hside, Ξ.symm_apply_apply]
      show 0 ≤ P.height y ∧ φ' y = 1 ↔ Ξ y ∈ X ∧ φ (Ξ y) = 1
      refine ⟨fun h => ⟨hy.2 h.1, ?_⟩, fun h => ⟨hy.1 h.1, ?_⟩⟩
      · rw [hout _ (hXU (hy.2 h.1))]
        show φ' (Ξ.symm (Ξ y)) = 1
        rw [Ξ.symm_apply_apply, h.2]
      · have := (hout _ (hXU h.1)).symm.trans h.2
        rwa [show φ₀ (Ξ y) = φ' y from congrArg φ' (Ξ.symm_apply_apply y)] at this

end FloerLinks.GrigsbyNi

end
