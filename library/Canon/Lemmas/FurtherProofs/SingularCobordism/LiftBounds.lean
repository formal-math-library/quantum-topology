/-
The derivatives of locally Lipschitz endomorphisms on double covers of a surface in `ℝ × S³`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.RootBound
import Canon.Lemmas.FurtherProofs.SingularCobordism.LipschitzLift

/-!
# Derivatives of lifted endomorphisms

On a double cover of `ℝ × S³` which is branched along a surface, the images of vector fields under a
locally Lipschitz field of endomorphisms have bounded derivatives off the surface.  The double cover
may belong to another equation of the surface than the one in the Lipschitz condition.

## Main result

* `FurtherProofs.Orbifold.exists_norm_frameDeriv_le`: the bounds.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter Manifold
open SingularInstanton hiding frameDeriv
open Metric (sphere)

noncomputable section

namespace FurtherProofs.Orbifold

attribute [local instance] fact_finrank_four

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {y z : N} {ι : Type*} {X : ι → (z : N) → TangentSpace I z} {i j : ι}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A function which varies less than another one has smaller derivatives. -/
private theorem norm_frameDeriv_le_of_norm_sub_le [I.Boundaryless] {e : N → V} {g : N → W} {K : ℝ}
    (he : MDifferentiableAt I 𝓘(ℝ, V) e z) (hg : MDifferentiableAt I 𝓘(ℝ, W) g z)
    (h : ∀ᶠ z' in 𝓝 z, ‖e z' - e z‖ ≤ K * ‖g z' - g z‖) :
    ‖frameDeriv X i e z‖ ≤ K * ‖frameDeriv X i g z‖ := by
  obtain ⟨c, hc, h1⟩ := exists_tendsto_slope (F := V × W) z (X i z)
  have h2 := h1 (fun z => (e z, g z)) (he.prodMk_space hg)
  have h3 : HasMFDerivAt I 𝓘(ℝ, V × W) (fun z => (e z, g z)) z
      ((mfderiv I 𝓘(ℝ, V) e z).prod (mfderiv I 𝓘(ℝ, W) g z)) :=
    ⟨he.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, he.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have h4 : mvfderiv I (fun z => (e z, g z)) z (X i z) = (frameDeriv X i e z, frameDeriv X i g z) :=
    congrArg (fun L : E →L[ℝ] V × W => L (X i z)) h3.mfderiv
  rw [h4] at h2
  refine le_of_tendsto_of_tendsto h2.fst_nhds.norm (h2.snd_nhds.norm.const_mul K) ?_
  filter_upwards [hc.eventually h] with t ht
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub, norm_smul]
  rw [mul_left_comm]
  gcongr

/-- The derivative of a field of linear maps which is Lipschitz, applied to a function. -/
private theorem norm_frameDeriv_sub_le [I.Boundaryless] {e : N → V} {L : W → W →L[ℝ] V}
    {ψ φ : N → W} {K : ℝ}
    (he : MDifferentiableAt I 𝓘(ℝ, V) e z) (hψ : MDifferentiableAt I 𝓘(ℝ, W) ψ z)
    (hφ : MDifferentiableAt I 𝓘(ℝ, W) φ z) (h : ∀ᶠ z' in 𝓝 z, e z' = L (ψ z') (φ z'))
    (hK : 0 ≤ K) (hL : ∀ᶠ z' in 𝓝 z, ‖L (ψ z') - L (ψ z)‖ ≤ K * ‖ψ z' - ψ z‖) :
    ‖frameDeriv X i e z - L (ψ z) (frameDeriv X i φ z)‖ ≤
      K * (‖φ z‖ + 1) * ‖frameDeriv X i ψ z‖ := by
  have h1 : MDifferentiableAt I 𝓘(ℝ, V) (fun z' => L (ψ z) (φ z')) z :=
    ((L (ψ z)).hasFDerivAt.hasMFDerivAt.comp z hφ.hasMFDerivAt).mdifferentiableAt
  have h2 : frameDeriv X i (fun z' => e z' - L (ψ z) (φ z')) z =
      frameDeriv X i e z - L (ψ z) (frameDeriv X i φ z) := by
    rw [← frameDeriv_clm_apply X i (L (ψ z)) hφ]
    exact congrArg (fun L : E →L[ℝ] V => L (X i z)) (he.hasMFDerivAt.sub h1.hasMFDerivAt).mfderiv
  rw [← h2]
  refine norm_frameDeriv_le_of_norm_sub_le (he.hasMFDerivAt.sub h1.hasMFDerivAt).mdifferentiableAt
    hψ ?_
  filter_upwards [h, hL, hφ.continuousAt.norm.eventually_lt_const (lt_add_one _)] with z' h3 h4 h5
  rw [h3, h.self_of_nhds, sub_self, sub_zero, ← sub_apply]
  refine (ContinuousLinearMap.le_of_opNorm_le _ h4 _).trans ?_
  rw [mul_right_comm]
  gcongr

private theorem frameDeriv_eq_of_sq_eq {v k : N → ℂ} (hv : MDifferentiableAt I 𝓘(ℝ, ℂ) v z)
    (hk : ∀ᶠ z' in 𝓝 z, v z' ^ 2 = k z') :
    frameDeriv X i k z = 2 * v z * frameDeriv X i v z := by
  have h1 : k =ᶠ[𝓝 z] fun z => v z * v z := hk.mono fun z hz => hz.symm.trans (sq _)
  refine (congrArg (fun L : TangentSpace I z →L[ℝ] ℂ => L (X i z)) h1.mfderiv_eq).trans
    ((frameDeriv_fun_mul X i hv hv).trans ?_)
  ring

/-- The derivatives of a square root. -/
private theorem norm_frameDeriv_root_le [IsManifold I ∞ N] {v k : N → ℂ} {C : ℝ}
    (hX : ContMDiffAt I I.tangent ∞ (fun z => (⟨z, X j z⟩ : TangentBundle I N)) z)
    (hv : ∀ᶠ z' in 𝓝 z, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v z') (hk : ∀ᶠ z' in 𝓝 z, v z' ^ 2 = k z')
    (h0 : v z ≠ 0) (hi : ‖frameDeriv X i k z‖ ^ 2 ≤ C * ‖k z‖)
    (hj : ‖frameDeriv X j k z‖ ^ 2 ≤ C * ‖k z‖)
    (hij : ‖frameDeriv X i (frameDeriv X j k) z‖ ≤ C) : ‖frameDeriv X i v z‖ ^ 2 ≤ C ∧
      ‖frameDeriv X j v z‖ ^ 2 ≤ C ∧ ‖v z‖ * ‖frameDeriv X i (frameDeriv X j v) z‖ ≤ C := by
  have h1 : ∀ᶠ z' in 𝓝 z, ∀ m, frameDeriv X m k z' = 2 * v z' * frameDeriv X m v z' := by
    filter_upwards [hk.eventually_nhds, hv] with z' h1 h2 m using
      frameDeriv_eq_of_sq_eq (h2.mdifferentiableAt (by simp)) h1
  have h2 {m} (hm : ‖frameDeriv X m k z‖ ^ 2 ≤ C * ‖k z‖) : 4 * ‖frameDeriv X m v z‖ ^ 2 ≤ C := by
    rw [h1.self_of_nhds, ← hk.self_of_nhds, norm_mul, norm_mul, Complex.norm_ofNat, norm_pow] at hm
    have h3 : 0 < ‖v z‖ ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ h3
    linarith
  have h3 : MDifferentiableAt I 𝓘(ℝ, ℂ) (frameDeriv X j v) z :=
    (InstantonKnot.contMDiffAt_frameDeriv hX hv.self_of_nhds).mdifferentiableAt (by simp)
  have h4 := hv.self_of_nhds.mdifferentiableAt (by simp)
  have h5 := (h4.hasMFDerivAt.mul' h3.hasMFDerivAt).mdifferentiableAt
  have h6 : frameDeriv X i (frameDeriv X j k) z = 2 * (v z * frameDeriv X i (frameDeriv X j v) z +
      frameDeriv X i v z * frameDeriv X j v z) := by
    have h7 : frameDeriv X j k =ᶠ[𝓝 z] fun z =>
        v z * frameDeriv X j v z + v z * frameDeriv X j v z :=
      h1.mono fun z hz => (hz j).trans (by ring)
    refine (congrArg (fun L : TangentSpace I z →L[ℝ] ℂ => L (X i z)) h7.mfderiv_eq).trans
      ((frameDeriv_fun_add X i h5 h5).trans ((two_mul _).symm.trans ?_))
    exact congrArg (2 * ·) (frameDeriv_fun_mul X i h4 h3)
  have h7 := h2 hi
  have h8 := h2 hj
  refine ⟨by nlinarith [sq_nonneg ‖frameDeriv X i v z‖],
    by nlinarith [sq_nonneg ‖frameDeriv X j v z‖], ?_⟩
  rw [h6, norm_mul, Complex.norm_ofNat] at hij
  have h9 := norm_sub_le_norm_add (v z * frameDeriv X i (frameDeriv X j v) z)
    (frameDeriv X i v z * frameDeriv X j v z)
  rw [norm_mul, norm_mul] at h9
  nlinarith [sq_nonneg (‖frameDeriv X i v z‖ - ‖frameDeriv X j v z‖)]

/-- Near a point where `w` is a square root there are smooth square roots near to `w`. -/
private theorem eventually_exists_root {k : N → ℂ}
    (hk : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ k z) {w : ℂ} (hw : w ^ 2 = k y) {O : Set ℂ}
    (hO : O ∈ 𝓝 w) : ∀ᶠ z in 𝓝 y, k z ≠ 0 → ∃ v : N → ℂ, v z ∈ O ∧
      (∀ᶠ z' in 𝓝 z, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ v z') ∧ ∀ᶠ z' in 𝓝 z, v z' ^ 2 = k z' := by
  obtain ⟨ε, hε, hεO⟩ := Metric.mem_nhds_iff.1 hO
  have h1 : Tendsto (fun z => ‖k z - k y‖) (𝓝 y) (𝓝 0) := by
    simpa [ContinuousAt] using (hk.self_of_nhds.continuousAt.sub_const (k y)).norm
  filter_upwards [h1.eventually_lt_const (sq_pos_of_pos hε), hk.eventually_nhds] with z h2 h3 h0
  obtain ⟨b, hb, -, hbk⟩ := exists_sqrt h3 h0
  have h4 : ‖b z - w‖ < ε ∨ ‖-b z - w‖ < ε := by
    by_contra! h4
    refine h2.not_ge ?_
    rw [← hbk.self_of_nhds, ← hw, sq_sub_sq, norm_mul, sq, ← norm_neg (b z + w), neg_add']
    exact mul_le_mul h4.2 h4.1 hε.le (norm_nonneg _)
  obtain h4 | h4 := h4
  · exact ⟨b, hεO (mem_ball_iff_norm.2 h4), hb, hbk⟩
  · exact ⟨fun z => -b z, hεO (mem_ball_iff_norm.2 h4), hb.mono fun z hz => hz.neg,
      hbk.mono fun z hz => (neg_sq _).trans hz⟩

private theorem frameDeriv_triple {f : N → ℝ × ℍ[ℝ]} {g : N → ℂ}
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ × ℍ[ℝ]) f z) (hg : MDifferentiableAt I 𝓘(ℝ, ℂ) g z) :
    MDifferentiableAt I 𝓘(ℝ, ℝ × ℍ[ℝ] × ℂ) (fun z => ((f z).1, (f z).2, g z)) z ∧
      frameDeriv X i (fun z => ((f z).1, (f z).2, g z)) z =
        ((frameDeriv X i f z).1, (frameDeriv X i f z).2, frameDeriv X i g z) := by
  have h1 : HasMFDerivAt I 𝓘(ℝ, (ℝ × ℍ[ℝ]) × ℂ) (fun z => (f z, g z)) z
      ((mfderiv I 𝓘(ℝ, ℝ × ℍ[ℝ]) f z).prod (mfderiv I 𝓘(ℝ, ℂ) g z)) :=
    ⟨hf.hasMFDerivAt.1.prodMk hg.hasMFDerivAt.1, hf.hasMFDerivAt.2.prodMk hg.hasMFDerivAt.2⟩
  have h2 := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℍ[ℝ] ℂ).hasFDerivAt.hasMFDerivAt.comp z h1
  exact ⟨h2.mdifferentiableAt, congrArg (fun L : E →L[ℝ] ℝ × ℍ[ℝ] × ℂ => L (X i z)) h2.mfderiv⟩

variable {p : N → ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {S U' : Set (ℝ × ℍ[ℝ])}
  {ζ' : ℝ → ℍ[ℝ] → ℂ} {w' : N → ℂ} {J : Gram4} [IsManifold I ∞ N] [I.Boundaryless]

omit [IsManifold I ∞ N] [I.Boundaryless] in
private theorem two_mul_frameDeriv_eq {ζ : ℝ → ℍ[ℝ] → ℂ} {U : Set (ℝ × ℍ[ℝ])} {v : N → ℂ}
    (hζ : IsSurfaceFunctionOn S U ζ) (hU : cylinderPoint (p z) ∈ U)
    (hp : MDifferentiableAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p z) (hv : MDifferentiableAt I 𝓘(ℝ, ℂ) v z)
    (hvk : ∀ᶠ z' in 𝓝 z, v z' ^ 2 = onCylinder ζ (p z')) {c : Fin 4 → ℝ}
    (hc : frameDeriv X j (cylinderPoint ∘ p) z =
      (c 0, ∑ a : Fin 3, c a.succ • (toQuaternion (p z).2 * imUnit a))) :
    2 * v z * frameDeriv X j v z = surfaceDeriv ζ (cylinderPoint (p z)) c := by
  rw [← frameDeriv_eq_of_sq_eq hv hvk]
  rw [frameDeriv, mfderiv_comp z (contMDiff_cylinderPoint.mdifferentiable (by simp) _) hp] at hc
  refine (congrArg (fun L : E →L[ℝ] ℂ => L (X j z)) (mfderiv_comp z
    ((contMDiffAt_onCylinder hζ hU).mdifferentiableAt (by simp)) hp)).trans ?_
  exact mfderiv_onCylinder hζ hU hc

/-- **The images of vector fields** under a locally Lipschitz field of endomorphisms have bounded
derivatives. -/
theorem exists_norm_frameDeriv_le (hJ : IsOrbifoldLipschitz S J)
    (hζ' : IsSurfaceFunctionOn S U' ζ') (hU' : cylinderPoint (p y) ∈ U')
    (hw : IsRootAt I (𝓘(ℝ, ℝ).prod (𝓡 3)) p (onCylinder ζ') w' y)
    (hX : ∀ᶠ z in 𝓝 y, ∀ i,
      ContMDiffAt I I.tangent ∞ (fun z => (⟨z, X i z⟩ : TangentBundle I N)) z)
    (l : ℝ × ℍ[ℝ] →L[ℝ] V) (i j : ι) : ∃ C : ℝ, ∀ᶠ z in 𝓝 y, cylinderPoint (p z) ∉ S →
      ∀ e : N → V, MDifferentiableAt I 𝓘(ℝ, V) e z → (∀ᶠ z' in 𝓝 z, ∃ c : Fin 4 → ℝ,
        frameDeriv X j (cylinderPoint ∘ p) z' =
          (c 0, ∑ a : Fin 3, c a.succ • (toQuaternion (p z').2 * imUnit a)) ∧
        e z' = l (structureVector J (cylinderPoint (p z')) c)) → ‖frameDeriv X i e z‖ ≤ C := by
  obtain ⟨U, ζ, L, K, w, hU, hζ, hwζ, hLJ, hL⟩ := exists_isLiftBound hJ (p y)
  have hp := hw.eventually_contMDiffAt_proj
  have hpc := hp.self_of_nhds.continuousAt
  have hUp := eventually_cylinderPoint_mem hζ.1 hU
  have hg : ∀ᶠ x in 𝓝 (p y), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (onCylinder ζ) x :=
    hUp.mono fun x hx => contMDiffAt_onCylinder hζ hx
  have hUp' := eventually_cylinderPoint_mem hζ'.1 hU'
  have hf : ∀ᶠ x in 𝓝 (p y), ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (onCylinder ζ') x :=
    hUp'.mono fun x hx => contMDiffAt_onCylinder hζ' hx
  have h0 {x} (hx : cylinderPoint x ∈ U) : onCylinder ζ x = 0 ↔ cylinderPoint x ∈ S :=
    hζ.2.2.1 _ _ (norm_toQuaternion_coe x.2) hx
  have h0' {x} (hx : cylinderPoint x ∈ U') : onCylinder ζ' x = 0 ↔ cylinderPoint x ∈ S :=
    hζ'.2.2.1 _ _ (norm_toQuaternion_coe x.2) hx
  have hQ (i : ι) := hw.exists_norm_frameDeriv_sq_le (hX.self_of_nhds i) hf
    (fun h => surjective_mfderiv_onCylinder hζ' hU' ((h0' hU').1 h)) hg
    (fun h => surjective_mfderiv_onCylinder hζ hU ((h0 hU).1 h))
    ((hUp.and hUp').mono fun x hx => (h0' hx.2).trans (h0 hx.1).symm)
  set k : N → ℂ := onCylinder ζ ∘ p
  have hk : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℂ) ∞ k z := by
    filter_upwards [hp, hpc.eventually hg] with z h1 h2 using h2.comp z h1
  obtain ⟨C₁, hC₁⟩ := hQ i
  obtain ⟨C₂, hC₂⟩ := hQ j
  set r : N → ℝ × ℍ[ℝ] := cylinderPoint ∘ p
  have hr : ∀ᶠ z in 𝓝 y, ContMDiffAt I 𝓘(ℝ, ℝ × ℍ[ℝ]) ∞ r z :=
    hp.mono fun z hz => contMDiff_cylinderPoint.contMDiffAt.comp z hz
  have hXf {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : N → V} (i : ι)
      (hf : ContMDiffAt I 𝓘(ℝ, V) ∞ f y) : ContMDiffAt I 𝓘(ℝ, V) ∞ (frameDeriv X i f) y :=
    InstantonKnot.contMDiffAt_frameDeriv (hX.self_of_nhds i) hf
  set m : N → ℝ := fun z => ‖frameDeriv X i r z‖ + ‖frameDeriv X j r z‖ +
    (‖frameDeriv X i (frameDeriv X j r) z‖ + ‖frameDeriv X i (frameDeriv X j k) z‖) with hmdef
  have hm : ContinuousAt m y := ((hXf i hr.self_of_nhds).continuousAt.norm.add
    (hXf j hr.self_of_nhds).continuousAt.norm).add
      ((hXf i (hXf j hr.self_of_nhds)).continuousAt.norm.add
        (hXf i (hXf j hk.self_of_nhds)).continuousAt.norm)
  set C := max (m y + 1) (max C₁ C₂)
  refine ⟨‖l‖ * K * (C + C) + ‖l‖ * K * (C + 1 + 1) * (C + 1), ?_⟩
  have hO : ∀ᶠ u in 𝓝 (p y, w), u.2 ^ 2 = onCylinder ζ u.1 →
      IsLiftBound (doubleCover U ζ) L K (rootPoint Prod.fst Prod.snd u) := hL
  rw [nhds_prod_eq, eventually_prod_iff] at hO
  obtain ⟨P, hP, O, hO, hPO⟩ := hO
  filter_upwards [hr.eventually_nhds, hk.eventually_nhds, hm.eventually_lt_const (lt_add_one _),
    hC₁, hC₂, hpc.eventually hUp.eventually_nhds, hpc.eventually hP, hp.eventually_nhds,
    eventually_exists_root hk hwζ hO, hX]
    with z h1 h2 h3 h4 h5 h6 h7 h8 h9 hXz hS e he hec
  obtain ⟨v, hvO, hv, hvk⟩ := h9 fun h9 => hS ((h0 h6.self_of_nhds).1 h9)
  have h10 : IsLiftBound (doubleCover U ζ) L K (rootPoint p v z) := hPO h7 hvO hvk.self_of_nhds
  have h11 : ∀ᶠ z' in 𝓝 z, rootPoint p v z' ∈ doubleCover U ζ := by
    filter_upwards [h8.self_of_nhds.continuousAt.eventually h6, hvk] with z' h12 h13
    exact ⟨norm_toQuaternion_coe _, h12, h13⟩
  set φ : N → ℝ × ℍ[ℝ] × ℂ := fun z =>
    ((frameDeriv X j r z).1, (frameDeriv X j r z).2, frameDeriv X j v z)
  have h12 : ∀ᶠ z' in 𝓝 z, e z' = (l ∘L L (rootPoint p v z')) (φ z') := by
    filter_upwards [hec, h11, h8, hv, hvk.eventually_nhds] with z' ⟨c, hc, hec⟩ h12 h13 h14 h15
    have h16 := two_mul_frameDeriv_eq hζ h12.2.1 (h13.mdifferentiableAt (by simp))
      (h14.mdifferentiableAt (by simp)) h15 hc
    rw [hec]
    exact congrArg l ((hLJ _ h12 c _ h16).symm.trans (congrArg (L _)
      (Prod.ext (congrArg Prod.fst hc).symm (Prod.ext (congrArg Prod.snd hc).symm rfl))))
  have hv' := hv.self_of_nhds.mdifferentiableAt (by simp)
  have hXv : MDifferentiableAt I 𝓘(ℝ, ℂ) (frameDeriv X j v) z :=
    (InstantonKnot.contMDiffAt_frameDeriv (hXz j) hv.self_of_nhds).mdifferentiableAt (by simp)
  have hr' := h1.self_of_nhds.mdifferentiableAt (by simp)
  have hXr : MDifferentiableAt I 𝓘(ℝ, ℝ × ℍ[ℝ]) (frameDeriv X j r) z :=
    (InstantonKnot.contMDiffAt_frameDeriv (hXz j) h1.self_of_nhds).mdifferentiableAt (by simp)
  obtain ⟨hφ, hφX⟩ := frameDeriv_triple (X := X) (i := i) hXr hXv
  obtain ⟨-, hψX⟩ := frameDeriv_triple (X := X) (i := i) hr' hv'
  have hψ := contMDiffAt_rootPoint h8.self_of_nhds hv.self_of_nhds
  have h13 : ∀ᶠ z' in 𝓝 z, ‖l ∘L L (rootPoint p v z') - l ∘L L (rootPoint p v z)‖ ≤
      ‖l‖ * K * ‖rootPoint p v z' - rootPoint p v z‖ := by
    filter_upwards [hψ.continuousAt.eventually (eventually_nhdsWithin_iff.1 h10.norm_sub_le), h11]
      with z' h14 h15
    rw [← ContinuousLinearMap.comp_sub, mul_assoc]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact h14 h15)
  have hK : 0 ≤ K := (norm_nonneg (L (rootPoint p v z))).trans h10.norm_le
  have h14 := norm_frameDeriv_sub_le (X := X) (i := i) (L := fun w => l ∘L L w) (K := ‖l‖ * K) he
    (hψ.mdifferentiableAt (by simp)) hφ h12 (by positivity) h13
  have hn (a : ℝ × ℍ[ℝ]) (b : ℂ) : ‖((a.1, a.2, b) : ℝ × ℍ[ℝ] × ℂ)‖ = max ‖a‖ ‖b‖ := by
    simp [Prod.norm_def, max_assoc]
  have hmC : m z ≤ C := h3.le.trans (le_max_left _ _)
  have h15 : ‖frameDeriv X i r z‖ ≤ C ∧ ‖frameDeriv X j r z‖ ≤ C ∧
      ‖frameDeriv X i (frameDeriv X j r) z‖ ≤ C ∧ ‖frameDeriv X i (frameDeriv X j k) z‖ ≤ C := by
    have h16 := norm_nonneg (frameDeriv X i r z)
    have h17 := norm_nonneg (frameDeriv X j r z)
    have h18 := norm_nonneg (frameDeriv X i (frameDeriv X j r) z)
    have h19 := norm_nonneg (frameDeriv X i (frameDeriv X j k) z)
    simp only [m] at hmC
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨h16, h17, h18⟩ := norm_frameDeriv_root_le (i := i) (C := C) (hXz j) hv hvk
    (fun h => hS ((h0 h6.self_of_nhds).1 (hvk.self_of_nhds.symm.trans (by simp [h]))))
    (h4.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _))
      (norm_nonneg _)))
    (h5.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
      (norm_nonneg _))) h15.2.2.2
  have hC {x : ℝ} (hx : x ^ 2 ≤ C) : x ≤ C + 1 := by nlinarith [sq_nonneg (x - 1)]
  have h19 : ‖L (rootPoint p v z) (frameDeriv X i φ z)‖ ≤ K * (C + C) := by
    have h20 : frameDeriv X i φ z = ((frameDeriv X i (frameDeriv X j r) z).1,
        (frameDeriv X i (frameDeriv X j r) z).2, 0) +
          (0, 0, frameDeriv X i (frameDeriv X j v) z) := hφX.trans (by simp)
    rw [h20, map_add, mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ((h10.norm_apply_le _).trans ?_))
    · refine ContinuousLinearMap.le_of_opNorm_le_of_le _ h10.norm_le ?_
      rw [hn, norm_zero]
      exact max_le h15.2.2.1 ((norm_nonneg _).trans h15.1)
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h18 hK
  have h20 : ‖φ z‖ ≤ C + 1 := (hn _ _).trans_le (max_le (h15.2.1.trans (by linarith)) (hC h17))
  have h21 : ‖frameDeriv X i (rootPoint p v) z‖ ≤ C + 1 :=
    (congrArg norm hψX).trans_le ((hn _ _).trans_le (max_le (h15.1.trans (by linarith)) (hC h16)))
  refine (norm_le_norm_add_norm_sub' _ ((l ∘L L (rootPoint p v z)) (frameDeriv X i φ z))).trans
    (add_le_add ?_ (h14.trans ?_))
  · rw [mul_assoc]
    exact l.le_opNorm_of_le h19
  · gcongr

end FurtherProofs.Orbifold
