/-
Powers of the meridians of a tight link span no discs in the complement.
-/
import Canon.Lemmas.FurtherNotions.LoopClass.JordanWinding
import Canon.Lemmas.Port.Manifold.ThreeSurface.LoopBridge.LevelDisc
import Canon.Lemmas.Port.Topology.PolarDisc
import Canon.Lemmas.FurtherProofs.TightWeb.Proofs.Meridian
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Powers of meridians

If a power of a meridian spans a singular disc off the link, the loop theorem gives an embedded disc
whose rim is a simple closed curve round the tube.  It runs round once, so a meridian spans a disc.

## Main results

* `FurtherProofs.TightWeb.degree_of_injective`: simple closed curves on an annulus.
* `FurtherProofs.TightWeb.IsTight.eq_zero_of_disc`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

/-- **A simple closed curve on an annulus** runs round it at most once. -/
theorem degree_of_injective {t : C(Circle, ℝ)} {w : C(Circle, Circle)}
    (h : Injective fun z => (t z, w z)) :
    Circle.degree w = 0 ∨ Circle.degree w = 1 ∨ Circle.degree w = -1 := by
  obtain ⟨F, hF⟩ := Circle.exists_lift w
  have hw : FurtherNotions.LoopClass.HasWinding
      (fun u => Complex.exp (t (Circle.exp u) + F u * Complex.I)) (2 * Real.pi)
      (Circle.degree w) := by
    refine ⟨fun u => t (Circle.exp u) + F u * Complex.I, by fun_prop, fun _ => rfl, fun u => ?_⟩
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.lift_add_two_pi F.continuous hF]
    push_cast
    ring
  have hi (s u : ℝ) (hsu : Complex.exp (t (Circle.exp s) + F s * Complex.I) =
      Complex.exp (t (Circle.exp u) + F u * Complex.I)) :
      FurtherNotions.LoopClass.Congruent (2 * Real.pi) s u := by
    have h1 : t (Circle.exp s) = t (Circle.exp u) := by
      have h2 := congrArg norm hsu
      simpa [Complex.norm_exp] using h2
    have h2 : w (Circle.exp s) = w (Circle.exp u) := by
      rw [Complex.exp_add, Complex.exp_add, h1] at hsu
      rw [← hF, ← hF]
      exact Circle.ext (mul_left_cancel₀ (Complex.exp_ne_zero _) hsu)
    exact Circle.exp_eq_exp.1 (h (Prod.ext h1 h2))
  rcases hw.of_injective Real.two_pi_pos hi with h1 | h1
  · exact .inr h1.2
  · exact .inl h1.2


variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
  [SigmaCompactSpace N] {n : ℕ} {L : Knot.Link (𝓡 3) N n}

/-- **The meridians of a tight link have infinite order** in the complement. -/
theorem IsTight.eq_zero_of_disc (ht : IsTight L.carrier ∅) (T : Knot.Tube L) (i : Fin n) {k : ℤ}
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFL : Disjoint (F '' closedBall 0 1) L.carrier)
    (hFk : ∀ z ∈ sphere (0 : ℂ) 1, F z = T i (0, z ^ k)) : k = 0 := by
  by_contra hk
  obtain ⟨T, G, hG, hGT, hGpos⟩ := exists_thinDisc T i hF hFL hFk
  -- the annulus about the meridian
  obtain ⟨ν, hνs, hνt, hνe, -, -⟩ := Manifold.exists_openPartialHomeomorph_of_injOn
    (isOpen_Ioo.prod isOpen_univ) (T.injOn_Ioo_prod_univ i (a := -1) (b := 1)
      (by linarith [Real.pi_gt_three])) fun p _ => T.isLocalDiffeomorphAt_self i p
  have hνT {y : N} (hy : y ∈ ν.target) : T i (ν.symm y) = y := by
    rw [← hνe]
    exact ν.right_inv hy
  set W : Set N := {y | 0 < level T y} ∪ ν.target
  have hW : IsOpen W :=
    (isOpen_lt continuous_const (contMDiff_level T).continuous).union ν.open_target
  have hP (x : {x // x ∈ W ∧ level T x = 0}) : x.1 ∈ ν.target ∧ ‖(ν.symm x.1).2‖ = 1 := by
    have h1 : x.1 ∈ ν.target := x.2.1.resolve_left fun h => (ne_of_gt h) x.2.2
    refine ⟨h1, ?_⟩
    have h2 := x.2.2
    rw [← hνT h1, level_apply, GaugeAnalysis.KnotExterior.profile_eq_zero_iff] at h2
    nlinarith [norm_nonneg (ν.symm x.1).2]
  have hνc : Continuous fun x : {x // x ∈ W ∧ level T x = 0} => ν.symm x.1 :=
    ν.symm.continuousOn.comp_continuous continuous_subtype_val fun x => (hP x).1
  let ρ : C({x // x ∈ W ∧ level T x = 0}, Circle) :=
    ⟨fun x => ⟨(ν.symm x.1).2, mem_sphere_zero_iff_norm.2 (hP x).2⟩, hνc.snd.subtype_mk _⟩
  let t : C({x // x ∈ W ∧ level T x = 0}, ℝ) := ⟨fun x => (ν.symm x.1).1, hνc.fst⟩
  have htρ (x : {x // x ∈ W ∧ level T x = 0}) : T i (t x, ρ x) = x := hνT (hP x).1
  -- an embedded disc whose rim runs round the annulus
  let ι := Complex.orthonormalBasisOneI.repr
  let σ : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    { toFun := fun z => ⟨ι z, mem_sphere_zero_iff_norm.2 ((ι.norm_map z).trans z.norm_coe)⟩
      invFun := fun p => ⟨ι.symm p, mem_sphere_zero_iff_norm.2
        ((ι.symm.norm_map p).trans (mem_sphere_zero_iff_norm.1 p.2))⟩
      left_inv := fun z => Circle.ext (ι.symm_apply_apply z)
      right_inv := fun p => Subtype.ext (ι.apply_symm_apply p)
      continuous_toFun := (ι.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (ι.symm.continuous.comp continuous_subtype_val).subtype_mk _ }
  have hmem (z : Circle) : T i (0, z) ∈ W ∧ level T (T i (0, z)) = 0 :=
    ⟨.inr (hνt ▸ ⟨_, ⟨by norm_num, trivial⟩, rfl⟩), (level_eq_zero_iff T _).2
      ⟨i, 0, z, z.norm_coe, rfl⟩⟩
  let μ : C(Circle, {x // x ∈ W ∧ level T x = 0}) := ⟨fun z => ⟨T i (0, z), hmem z⟩,
    ((T.continuous i).comp (continuous_const.prodMk continuous_subtype_val)).subtype_mk _⟩
  have hμ : ρ.comp μ = ContinuousMap.id Circle := ContinuousMap.ext fun z =>
    Circle.ext (T.injective (htρ (μ z))).2.1
  let π : C(Circle, Circle) := ⟨fun z => z ^ k, continuous_zpow k⟩
  let γ := μ.comp (π.comp ⟨σ.symm, σ.symm.continuous⟩)
  have hγ (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) : (γ p : N) = (G ∘ ι.symm) p := by
    refine Eq.trans ?_ (hGT _ (σ.symm p).2).symm
    exact congrArg (fun w => T i (0, w)) (Circle.coe_zpow _ _)
  have hγρ : ¬ (ρ.comp γ).Nullhomotopic := fun h => hk (by
    rw [← Circle.degree_zpow k, Circle.degree_eq_zero_iff_nullhomotopic]
    have h1 := h.comp_left ⟨σ, σ.continuous⟩
    have h2 : (ρ.comp γ).comp ⟨σ, σ.continuous⟩ = π := by
      ext z : 1
      change (ρ.comp μ) (π (σ.symm (σ z))) = _
      rw [hμ, σ.symm_apply_apply]
      rfl
    rwa [h2] at h1)
  have hball {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ closedBall 0 1) :
      ι.symm p ∈ closedBall (0 : ℂ) 1 :=
    mem_closedBall_zero_iff.2 ((ι.symm.norm_map p).trans_le (mem_closedBall_zero_iff.1 hp))
  obtain ⟨O, g, φ, δ, -, -, -, hφ, hφi, hφr, -, -, -, hδφ, hδ⟩ :=
    Port.exists_smooth_levelDisc_of_map hW (contMDiff_level T).contMDiffOn
      (fun x _ hx => mfderiv_level_ne_zero T hx) (F := G ∘ ι.symm)
      (hG.comp ι.symm.continuous.continuousOn fun p hp => hball hp) (fun p hp => by
        rcases (mem_closedBall_zero_iff.1 (hball hp)).lt_or_eq with h | h
        · have h1 := hGpos _ (mem_ball_zero_iff.2 h)
          exact ⟨.inl h1, h1.le⟩
        · have h1 := hγ ⟨p, mem_sphere_zero_iff_norm.2 ((ι.symm.norm_map p).symm.trans h)⟩
          change G (ι.symm p) ∈ W ∧ 0 ≤ level T (G (ι.symm p))
          rw [comp_apply] at h1
          rw [← h1]
          exact ⟨(γ _).2.1, (γ _).2.2.ge⟩) γ hγ ρ hγρ
  -- the rim runs round the tube once
  let δ' := δ.comp ⟨σ, σ.continuous⟩
  have hdeg : Circle.degree (ρ.comp δ') = 1 ∨ Circle.degree (ρ.comp δ') = -1 := by
    refine (degree_of_injective (t := t.comp δ') (w := ρ.comp δ') fun z z' h => ?_).resolve_left
      fun h => hδ ?_
    · have h1 := congrArg (fun p : ℝ × Circle => T i (p.1, p.2)) h
      have h2 : (δ' z : N) = δ' z' := (htρ _).symm.trans (h1.trans (htρ _))
      have h3 := hφi ((hδφ _).symm.trans (h2.trans (hδφ _)))
      exact σ.injective (Subtype.ext (congrArg (fun p : closedBall _ _ => p.1) h3))
    · have h1 := (Circle.degree_eq_zero_iff_nullhomotopic.1 h).comp_left
        ⟨σ.symm, σ.symm.continuous⟩
      have h2 : (ρ.comp δ').comp ⟨σ.symm, σ.symm.continuous⟩ = ρ.comp δ :=
        ContinuousMap.ext fun p => congrArg (fun q => ρ (δ q)) (σ.apply_symm_apply p)
      rwa [h2] at h1
  -- so the meridian is null-homotopic off the link
  have hoff {y : N} (hy : 0 ≤ level T y) : y ∉ L.carrier := fun h => by
    rw [Knot.Link.carrier, mem_iUnion] at h
    obtain ⟨j, u, rfl⟩ := h
    rw [← T.core, level_apply, norm_zero, GaugeAnalysis.KnotExterior.profile_of_le (by norm_num)] at hy
    norm_num at hy
  let s : C(ℝ × Circle, {y // y ∉ L.carrier}) := ⟨fun p => ⟨T i (p.1, p.2), hoff
    ((level_eq_zero_iff T _).2 ⟨i, p.1, p.2, p.2.norm_coe, rfl⟩).ge⟩, ((T.continuous i).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hb : (s.comp ((t.comp δ').prodMk (ρ.comp δ'))).Nullhomotopic := by
    let Φ : C(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, {y // y ∉ L.carrier}) :=
      ⟨fun p => ⟨φ p, hoff (hφr.subset (mem_range_self p)).2.2⟩, hφ.subtype_mk _⟩
    have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      (convex_closedBall _ _).contractibleSpace (nonempty_closedBall.2 zero_le_one)
    have h1 : s.comp ((t.comp δ').prodMk (ρ.comp δ')) = Φ.comp ((ContinuousMap.id _).comp
        ⟨fun z => ⟨σ z, sphere_subset_closedBall (σ z).2⟩, (continuous_subtype_val.comp
          σ.continuous).subtype_mk _⟩) :=
      ContinuousMap.ext fun z => Subtype.ext ((htρ _).trans (hδφ _))
    rw [h1]
    exact ((id_nullhomotopic _).comp_left _).comp_right Φ
  let m : C(Circle, {y // y ∉ L.carrier}) :=
    s.comp ((ContinuousMap.const Circle 0).prodMk (ContinuousMap.id Circle))
  have hshift {w : C(Circle, Circle)} (hw : (ρ.comp δ').Homotopic w) :
      (s.comp ((ContinuousMap.const Circle 0).prodMk w)).Nullhomotopic := by
    obtain ⟨K⟩ := hw
    obtain ⟨y, hy⟩ := hb
    let K' : (t.comp δ').Homotopy (ContinuousMap.const Circle 0) :=
      { toFun := fun p => (1 - p.1) * t (δ' p.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun z => by simp
        map_one_left := fun z => by simp }
    exact ⟨y, ((ContinuousMap.Homotopic.refl s).comp ⟨K'.prod K⟩).symm.trans hy⟩
  have hm : m.Nullhomotopic := by
    rcases hdeg with h | h
    · exact hshift (Circle.homotopic_of_degree_eq (h.trans Circle.degree_id.symm))
    · have h1 : Circle.invMap = ⟨fun z : Circle => z ^ (-1 : ℤ), continuous_zpow (-1)⟩ :=
        ContinuousMap.ext fun z => (zpow_neg_one z).symm
      have h2 := (hshift (w := Circle.invMap) (Circle.homotopic_of_degree_eq (by
        rw [h, h1, Circle.degree_zpow]))).comp_left Circle.invMap
      have h3 : (s.comp ((ContinuousMap.const Circle 0).prodMk Circle.invMap)).comp Circle.invMap =
          m := ContinuousMap.ext fun z => congrArg (fun w => s (0, w)) (inv_inv z)
      rwa [h3] at h2
  obtain ⟨E, hE⟩ := Port.exists_disc_extension_of_nullhomotopic hm
  -- and bounds a disc
  classical
  let F' : ℂ → N := fun z => if h : ι z ∈ closedBall 0 1 then E ⟨ι z, h⟩ else G 0
  have hF' (z : closedBall (0 : ℂ) 1) : ∃ h, F' z = E ⟨ι z, h⟩ := by
    have h : ι z ∈ closedBall 0 1 := mem_closedBall_zero_iff.2
      ((ι.norm_map z).trans_le (mem_closedBall_zero_iff.1 z.2))
    exact ⟨h, dif_pos h⟩
  have hFc : ContinuousOn F' (closedBall 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : (closedBall 0 1).domRestrict F' = fun z : closedBall (0 : ℂ) 1 =>
        (E ⟨ι z, (hF' z).1⟩ : N) := funext fun z => (hF' z).2
    rw [h1]
    exact continuous_subtype_val.comp (E.continuous.comp
      ((ι.continuous.comp continuous_subtype_val).subtype_mk _))
  obtain ⟨z, hz, hz'⟩ := ht.exists_ne_meridian T i hFc (disjoint_left.2 (by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h, h1⟩ := hF' ⟨z, hz⟩
    exact h1 ▸ (E _).2))
  obtain ⟨h, h1⟩ := hF' ⟨z, sphere_subset_closedBall hz⟩
  exact hz' (h1.trans (congrArg Subtype.val (hE ⟨z, hz⟩ h)))

end FurtherProofs.TightWeb
