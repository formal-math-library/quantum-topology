/-
Discs in a sphere that end on a transverse surface.
-/
import Canon.Lemmas.Port.Manifold.Chartwise.LevelSphere
import Canon.Lemmas.Port.Manifold.DiscProductRegion
import Canon.Lemmas.Port.Manifold.InvarianceOfDomain
import Canon.Lemmas.FurtherProofs.TightWeb.Basic
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Discs that end on a transverse surface

A disc in a sphere `Z` that ends on a surface `S`, transverse to `Z`, is near its rim the whole part
of `Z` on one side of `S`.

## Main results

* `FurtherProofs.TightWeb.exists_isOpen_disc`: the inside of a disc in a sphere is open.
* `FurtherProofs.TightWeb.AreTransverseAt.exists_subset`: the disc near its rim.
* `FurtherProofs.TightWeb.AreTransverseAt.exists_fderiv_ne_zero`: regular functions of a surface
  that is transverse to a round sphere.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N]

/-- The inside of a disc in a topological sphere is open in the sphere. -/
theorem exists_isOpen_disc {Z : Set N} (hZ : Nonempty (Z ≃ₜ sphere (0 : Space) 1))
    {φ : Port.planeDisc → N} (hφ : IsEmbedding φ) (hφZ : range φ ⊆ Z) :
    ∃ O, IsOpen O ∧ Z ∩ O = φ '' {p | ‖p.1‖ < 1} := by
  classical
  obtain ⟨e⟩ := hZ
  have : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  let g : Port.planeDisc → sphere (0 : Space) 1 := fun p => e ⟨φ p, hφZ (mem_range_self p)⟩
  have hg : Continuous g := e.continuous.comp (hφ.continuous.subtype_mk _)
  have hgi : Injective g := fun p p' h => hφ.injective (congrArg Subtype.val (e.injective h))
  let f : EuclideanSpace ℝ (Fin 2) → sphere (0 : Space) 1 := fun x =>
    if hx : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 then g ⟨x, hx⟩ else g ⟨0, by simp⟩
  have hfg : ∀ p : Port.planeDisc, f p.1 = g p := fun p => dif_pos p.2
  have hf : ContinuousOn f (ball 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hg.comp (continuous_subtype_val.subtype_mk fun x => ball_subset_closedBall x.2)).congr
      fun x => (hfg ⟨x, ball_subset_closedBall x.2⟩).symm
  have hfi : InjOn f (ball 0 1) := fun x hx y hy h => by
    rw [hfg ⟨x, ball_subset_closedBall hx⟩, hfg ⟨y, ball_subset_closedBall hy⟩] at h
    exact congrArg Subtype.val (hgi h)
  have ho := Port.isOpen_image_of_injOn_of_chartedSpace (n := 2)
    (by rw [finrank_euclideanSpace_fin]) isOpen_ball hf hfi
  obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (ho.preimage e.continuous)
  refine ⟨O, hO, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hyO⟩
    have : (⟨y, hy⟩ : Z) ∈ Subtype.val ⁻¹' O := hyO
    rw [hOe] at this
    obtain ⟨x, hx, hxy⟩ := this
    rw [hfg ⟨x, ball_subset_closedBall hx⟩] at hxy
    exact ⟨⟨x, ball_subset_closedBall hx⟩, mem_ball_zero_iff.1 hx,
      congrArg Subtype.val (e.injective hxy)⟩
  · rintro ⟨p, hp, rfl⟩
    have hy := hφZ (mem_range_self p)
    refine ⟨hy, ?_⟩
    change (⟨φ p, hy⟩ : Z) ∈ Subtype.val ⁻¹' O
    rw [hOe]
    exact ⟨p.1, mem_ball_zero_iff.2 hp, hfg p⟩

/-- A closed part `D` of a surface `Z`, on one side of a transverse surface `S` and open in `Z` off
`S`, is all of `Z` on this side near a point of its frontier. -/
theorem AreTransverseAt.exists_subset [ChartedSpace Space N] {S Z : Set N} {x : N}
    (h : AreTransverseAt S Z x) {R : N → ℝ} {W : Set N} (hW : IsOpen W) (hx : x ∈ W)
    (hR : ContinuousOn R W) {ρ : ℝ} (hS : ∀ y ∈ W, y ∈ S ↔ R y = ρ)
    (hlow : x ∈ closure {y | R y < ρ}) {D O : Set N} (hD : IsClosed D) (hO : IsOpen O)
    (hDO : Z ∩ O = D \ S) (hDx : x ∈ closure (D \ S)) (hDR : ∀ y ∈ D ∩ W, ρ ≤ R y) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ Z ∩ U, ρ ≤ R y → y ∈ D := by
  obtain ⟨φ, hxφ, hφ0, -, -, hφ⟩ := h
  have h0 : (0 : Space) ∈ φ.target := hφ0 ▸ φ.map_source hxφ
  have hx0 : φ.symm 0 = x := by rw [← hφ0, φ.left_inv hxφ]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (φ.symm.continuousOn.isOpen_inter_preimage φ.symm.open_source hW) 0 ⟨h0, by
      rwa [mem_preimage, hx0]⟩
  have hbt : ball (0 : Space) ε ⊆ φ.target := fun v hv => (hball hv).1
  set B : Set N := φ.symm '' ball 0 ε
  have hB : IsOpen B := φ.symm.isOpen_image_of_subset_source isOpen_ball hbt
  have hxB : x ∈ B := ⟨0, mem_ball_self hε, hx0⟩
  have hS' : ∀ v ∈ ball (0 : Space) ε, φ.symm v ∈ S ↔ v 0 = 0 := fun v hv => by
    rw [(hφ _ (φ.map_target (hbt hv))).1, φ.right_inv (hbt hv)]
  have hZ' : ∀ v ∈ ball (0 : Space) ε, φ.symm v ∈ Z ↔ v 1 = 0 := fun v hv => by
    rw [(hφ _ (φ.map_target (hbt hv))).2, φ.right_inv (hbt hv)]
  have hR' : ∀ v ∈ ball (0 : Space) ε, R (φ.symm v) = ρ ↔ v 0 = 0 := fun v hv => by
    rw [← hS _ (hball hv).2, hS' v hv]
  have hRc : ContinuousOn (fun v => R (φ.symm v)) (ball 0 ε) :=
    hR.comp (φ.continuousOn_symm.mono hbt) fun v hv => (hball hv).2
  -- on either side the function is above or below its value on the surface
  have hside : ∀ t : ℝ, ∀ v ∈ ball (0 : Space) ε, ∀ w ∈ ball (0 : Space) ε, 0 < t * v 0 →
      0 < t * w 0 → R (φ.symm v) < ρ → R (φ.symm w) < ρ := by
    intro t v hv w hw htv htw hlt
    by_contra hge
    have hconv : Convex ℝ (ball (0 : Space) ε ∩ {u | 0 < t * u 0}) := (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun u : Space => t * u 0)
        ⟨fun u u' => by simp [mul_add], fun a u => by simp; ring⟩ 0)
    obtain ⟨u, hu, hu0⟩ := hconv.isPreconnected.intermediate_value ⟨hv, htv⟩ ⟨hw, htw⟩
      (hRc.mono inter_subset_left) ⟨hlt.le, not_lt.1 hge⟩
    have hu2 : 0 < t * u 0 := hu.2
    rw [(hR' u hu.1).1 hu0, mul_zero] at hu2
    exact lt_irrefl _ hu2
  obtain ⟨_, ⟨v, hv, rfl⟩, hvR⟩ := mem_closure_iff.1 hlow B hB hxB
  obtain ⟨_, ⟨w, hw, rfl⟩, hwD, hwS⟩ := mem_closure_iff.1 hDx B hB hxB
  change R (φ.symm v) < ρ at hvR
  have hv0 : v 0 ≠ 0 := fun h => hvR.ne ((hR' v hv).2 h)
  have hw0 : w 0 ≠ 0 := fun h => hwS ((hS' w hw).2 h)
  have hDZ : ∀ y ∈ D, y ∉ S → y ∈ Z := fun y hy hyS => (hDO.superset ⟨hy, hyS⟩).1
  have hw1 : w 1 = 0 := (hZ' w hw).1 (hDZ _ hwD hwS)
  have hwR := hDR _ ⟨hwD, (hball hw).2⟩
  -- the part of the surface beside the point of the disc lies in the disc
  set P : Set Space := ball 0 ε ∩ {u | 0 < w 0 * u 0 ∧ u 1 = 0}
  have hPD : φ.symm '' P ⊆ D := by
    have hconv : Convex ℝ P := (convex_ball _ _).inter
      ((convex_halfSpace_gt (f := fun u : Space => w 0 * u 0)
        ⟨fun u u' => by simp [mul_add], fun a u => by simp; ring⟩ 0).inter
      (convex_hyperplane (f := fun u : Space => u 1) ⟨fun u u' => by simp, fun a u => by simp⟩ 0))
    have hP : IsPreconnected (φ.symm '' P) := hconv.isPreconnected.image _
      (φ.continuousOn_symm.mono (inter_subset_left.trans hbt))
    have hPS : ∀ u ∈ P, φ.symm u ∉ S := fun u hu h => by
      have := hu.2.1
      rw [(hS' u hu.1).1 h, mul_zero] at this
      exact lt_irrefl _ this
    refine (isPreconnected_iff_subset_of_disjoint.1 hP O Dᶜ hO hD.isOpen_compl ?_ ?_).elim
      (fun h => ?_) fun h => ?_
    · rintro _ ⟨u, hu, rfl⟩
      by_cases huD : φ.symm u ∈ D
      · exact Or.inl (hDO.superset ⟨huD, hPS u hu⟩).2
      · exact Or.inr huD
    · refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨u, hu, rfl⟩, huO, huD⟩
      exact huD (hDO.subset ⟨(hZ' u hu.1).2 hu.2.2, huO⟩).1
    · rintro _ ⟨u, hu, rfl⟩
      exact (hDO.subset ⟨(hZ' u hu.1).2 hu.2.2, h ⟨u, hu, rfl⟩⟩).1
    · exact absurd hwD (h ⟨w, ⟨hw, mul_self_pos.2 hw0, hw1⟩, rfl⟩)
  refine ⟨B, hB, hxB, ?_⟩
  rintro _ ⟨hyZ, u, hu, rfl⟩ hyR
  have hu1 := (hZ' u hu).1 hyZ
  rcases lt_trichotomy (w 0 * u 0) 0 with h | h | h
  · have hwv : w 0 * v 0 < 0 := lt_of_le_of_ne (not_lt.1 fun hwv =>
      (hside (w 0) v hv w hw hwv (mul_self_pos.2 hw0) hvR).not_ge hwR) (mul_ne_zero hw0 hv0)
    exact absurd (hside (-w 0) v hv u hu (by linarith) (by linarith) hvR) (not_lt.2 hyR)
  · have hu0 : u 0 = 0 := (mul_eq_zero.1 h).resolve_left hw0
    obtain ⟨d, hd0, hd1⟩ : ∃ d : Space, d 0 = w 0 ∧ d 1 = 0 :=
      ⟨EuclideanSpace.single 0 (w 0), by simp, by simp⟩
    have hcont : Filter.Tendsto (fun t : ℝ => u + t • d) (𝓝[>] 0) (𝓝 u) :=
      ((by fun_prop : Continuous fun t : ℝ => u + t • d).tendsto' 0 u (by simp)).mono_left
        nhdsWithin_le_nhds
    refine hD.mem_of_tendsto ((φ.continuousAt_symm (hbt hu)).tendsto.comp hcont) ?_
    filter_upwards [self_mem_nhdsWithin, hcont.eventually_mem (isOpen_ball.mem_nhds hu)]
      with t ht ht'
    refine hPD ⟨u + t • d, ⟨ht', ?_, ?_⟩, rfl⟩
    · have : w 0 * (u + t • d) 0 = t * (w 0 * w 0) := by
        simp [hu0, hd0]
        ring
      rw [this]
      exact mul_pos ht (mul_self_pos.2 hw0)
    · simp [hu1, hd1]
  · exact hPD ⟨u, ⟨hu, h, hu1⟩, rfl⟩

/-- A function that is constant along a line near a point has no derivative along it. -/
theorem fderiv_eq_zero_of_eventually {F : Space → ℝ} (hF : DifferentiableAt ℝ F 0) {v : Space}
    {a : ℝ} (h : ∀ᶠ t in 𝓝 (0 : ℝ), F (t • v) = a) : fderiv ℝ F 0 v = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
  have h2 : HasDerivAt (F ∘ fun t : ℝ => t • v) (fderiv ℝ F 0 v) 0 :=
    (show HasFDerivAt F (fderiv ℝ F 0) ((0 : ℝ) • v) by
      rw [zero_smul]; exact hF.hasFDerivAt).comp_hasDerivAt 0 h1
  exact h2.unique ((hasDerivAt_const 0 a).congr_of_eventuallyEq h)

/-- A regular function that cuts out a surface is not critical along a round sphere to which the
surface is transverse. -/
theorem AreTransverseAt.exists_fderiv_ne_zero [ChartedSpace Space N] {S Z : Set N}
    {τ : OpenPartialHomeomorph Space N} (hτ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ τ.source)
    (hτ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ τ.symm τ.target) {ρ : ℝ}
    (hS : ∀ z ∈ τ.source, τ z ∈ S ↔ ‖z‖ = ρ) {z : Space} (hz : z ∈ τ.source)
    (h : AreTransverseAt S Z (τ z)) {U : Set N} (hU : IsOpen U) (hzU : τ z ∈ U) {f : N → ℝ}
    (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ f U) (hfZ : ∀ y ∈ U, y ∈ Z ↔ f y = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f (τ z) ≠ 0) :
    ∃ v, ⟪v, z⟫ = 0 ∧ fderiv ℝ (f ∘ τ) z v ≠ 0 := by
  obtain ⟨φ, hxφ, hφ0, hφ1, hφ2, hφ⟩ := h
  have h0 : (0 : Space) ∈ φ.target := hφ0 ▸ φ.map_source hxφ
  have hx0 : φ.symm 0 = τ z := by rw [← hφ0, φ.left_inv hxφ]
  set F : Space → ℝ := f ∘ φ.symm
  set c : Space → Space := τ.symm ∘ φ.symm
  have hc0 : c 0 = z := by simp only [c, comp_apply, hx0, τ.left_inv hz]
  have hφs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ.symm 0 := hφ2.contMDiffAt (φ.open_target.mem_nhds h0)
  have hcs : ContDiffAt ℝ ∞ c 0 := contMDiffAt_iff_contDiffAt.1
    ((hτ'.contMDiffAt (hx0 ▸ τ.open_target.mem_nhds (τ.map_source hz))).comp 0 hφs)
  have hfz : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (φ.symm 0) := hf.contMDiffAt (hx0 ▸ hU.mem_nhds hzU)
  have hFs : ContDiffAt ℝ ∞ F 0 := contMDiffAt_iff_contDiffAt.1 (hfz.comp 0 hφs)
  have hFr : fderiv ℝ F 0 ≠ 0 := by
    have := Port.mfderiv_comp_ne_zero (e := φ.symm) (p := (0 : Space)) (I := 𝓡 3) (J := 𝓡 3)
      hφ2 hφ1 h0 (Filter.EventuallyEq.refl _ _) (hfz.mdifferentiableAt (by simp)) (hx0 ▸ hreg)
    rwa [mfderiv_eq_fderiv] at this
  have hnear : ∀ᶠ y in 𝓝 (0 : Space), y ∈ φ.target ∧ φ.symm y ∈ U ∧ φ.symm y ∈ τ.target := by
    refine (φ.open_target.eventually_mem h0).and ((hφs.continuousAt.eventually_mem ?_).and
      (hφs.continuousAt.eventually_mem ?_))
    · exact hx0 ▸ hU.mem_nhds hzU
    · exact hx0 ▸ τ.open_target.mem_nhds (τ.map_source hz)
  have hline : ∀ v : Space, ∀ᶠ t in 𝓝 (0 : ℝ), t • v ∈ φ.target ∧ φ.symm (t • v) ∈ U ∧
      φ.symm (t • v) ∈ τ.target := fun v =>
    ((by fun_prop : Continuous fun t : ℝ => t • v).tendsto' 0 0 (zero_smul _ _)).eventually hnear
  have hFv : ∀ v : Space, v 1 = 0 → fderiv ℝ F 0 v = 0 := fun v hv =>
    fderiv_eq_zero_of_eventually (hFs.differentiableAt (by simp)) (a := 0) <| by
      filter_upwards [hline v] with t ht
      refine (hfZ _ ht.2.1).1 ((hφ _ (φ.map_target ht.1)).2.2 ?_)
      rw [φ.right_inv ht.1]
      simp [hv]
  obtain ⟨e, he0, he1⟩ : ∃ e : Space, e 0 = 0 ∧ e 1 = 1 :=
    ⟨EuclideanSpace.single 1 1, by simp, by simp⟩
  have hcd : HasFDerivAt c (fderiv ℝ c 0) 0 := (hcs.differentiableAt (by simp)).hasFDerivAt
  refine ⟨fderiv ℝ c 0 e, ?_, fun hd => hFr (ContinuousLinearMap.ext fun v => ?_)⟩
  · have h1 := fderiv_eq_zero_of_eventually hcd.norm_sq.differentiableAt (v := e) (a := ρ ^ 2) <| by
      filter_upwards [hline e] with t ht
      have hs := τ.map_target ht.2.2
      refine congrArg (· ^ 2) ((hS _ hs).1 ?_)
      rw [τ.right_inv ht.2.2, (hφ _ (φ.map_target ht.1)).1, φ.right_inv ht.1]
      simp [he0]
    rw [hcd.norm_sq.fderiv, hc0] at h1
    rw [real_inner_comm]
    simpa using h1
  · have h1 : F =ᶠ[𝓝 0] (f ∘ τ) ∘ c := by
      filter_upwards [hnear] with y hy
      exact congrArg f (τ.right_inv hy.2.2).symm
    have h2 : DifferentiableAt ℝ (f ∘ τ) (c 0) := by
      rw [hc0]
      exact (contMDiffAt_iff_contDiffAt.1 ((hf.contMDiffAt (hU.mem_nhds hzU)).comp z
        (hτ.contMDiffAt (τ.open_source.mem_nhds hz)))).differentiableAt (by simp)
    have h3 : fderiv ℝ F 0 e = 0 := by
      rw [h1.fderiv_eq, fderiv_comp 0 h2 hcd.differentiableAt, hc0]
      exact hd
    have h4 := hFv (v - v 1 • e) (by simp [he1])
    rwa [map_sub, map_smul, h3, smul_zero, sub_zero] at h4

end FurtherProofs.TightWeb
