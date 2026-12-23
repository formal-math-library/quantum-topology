/-
Maps into an embedded torus or solid torus have velocities tangent to it.
-/
import Canon.Lemmas.Geometry.Conifold.SolidTorusTopology

/-!
# Velocities in a torus

A map into the image of an immersion that is open onto its image has velocities tangent to it:
near each point the image is fixed by a differentiable retraction.

## Main results

* `FurtherProofs.ConeRate.fderiv_mem_range_of_solidTorus`: a map into a proper solid torus.
* `FurtherProofs.ConeRate.fderiv_mem_range_of_torus`: a map into an embedded torus.
-/

open ConifoldTransition Real Set Filter
open scoped ContDiff Topology

namespace FurtherProofs.ConeRate

variable {V X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → V} {x : X}

/-- A map whose values lie in the image of an immersion, open onto its image, has velocities
tangent to it. -/
theorem fderiv_mem_range_of_map_nhds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {i : E → V} {z : E} (hi : HasStrictFDerivAt i (fderiv ℝ i z) z)
    (hinj : Function.Injective (fderiv ℝ i z)) (hopen : 𝓝[range i] (i z) ≤ map i (𝓝 z))
    (hf : DifferentiableAt ℝ f x) (h : ∀ᶠ y in 𝓝 x, f y ∈ range i) (hz : i z = f x)
    (v : X) : fderiv ℝ f x v ∈ range (fderiv ℝ i z) := by
  obtain ⟨A, hA⟩ := (fderiv ℝ i z : E →ₗ[ℝ] V).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  set A' : V →L[ℝ] E := LinearMap.toContinuousLinearMap A with hA'
  have hg : HasStrictFDerivAt (fun r => A' (i r))
      ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E) z := by
    refine (A'.hasStrictFDerivAt.comp z hi).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    exact LinearMap.congr_fun hA w
  have hz' : hg.localInverse _ _ _ (A' (f x)) = z := by
    rw [← hz]
    exact hg.localInverse_apply_image
  have hid : ∀ᶠ y in 𝓝 x, i (hg.localInverse _ _ _ (A' (f y))) = f y := by
    have h1 : ∀ᶠ w in 𝓝[range i] (i z), i (hg.localInverse _ _ _ (A' w)) = w :=
      hopen (hg.eventually_left_inverse.mono fun r hr => congrArg i hr)
    rw [hz] at h1
    exact (tendsto_nhdsWithin_iff.2 ⟨hf.continuousAt, h⟩).eventually h1
  have h1 : HasFDerivAt (hg.localInverse _ _ _)
      ((ContinuousLinearEquiv.refl ℝ E).symm : E →L[ℝ] E) (A' (f x)) := by
    rw [← hz]
    exact hg.to_localInverse.hasFDerivAt
  have h2 : HasFDerivAt i (fderiv ℝ i z) (hg.localInverse _ _ _ (A' (f x))) := by
    rw [hz']
    exact hi.hasFDerivAt
  have h3 := (h2.comp (A' (f x)) h1).comp x (A'.hasFDerivAt.comp x hf.hasFDerivAt)
  rw [(h3.congr_of_eventuallyEq (hid.mono fun y hy => hy.symm)).fderiv]
  exact ⟨_, rfl⟩

/-- A map that factors as an open map and an embedding is open onto its image. -/
theorem nhdsWithin_range_le_map {E Q W : Type*} [TopologicalSpace E] [TopologicalSpace Q]
    [TopologicalSpace W] {i : E → W} {p : E → Q} {j : Q → W} (hp : IsOpenMap p)
    (hs : Function.Surjective p) (hj : Topology.IsEmbedding j) (h : ∀ e, j (p e) = i e) (z : E) :
    𝓝[range i] (i z) ≤ map i (𝓝 z) := by
  obtain rfl : j ∘ p = i := funext h
  rw [hs.range_comp, Function.comp_apply, ← hj.map_nhds_eq, ← map_map]
  exact map_mono (hp.nhds_le z)

/-- A map whose values lie in a proper solid torus has velocities tangent to it. -/
theorem fderiv_mem_range_of_solidTorus {i : ℝ × ℂ → V} (hi : IsProperSolidTorus i)
    (hf : DifferentiableAt ℝ f x) (h : ∀ᶠ y in 𝓝 x, f y ∈ range i) {z : ℝ × ℂ} (hz : i z = f x)
    (v : X) : fderiv ℝ f x v ∈ range (fderiv ℝ i z) := by
  obtain ⟨j, hj, hji⟩ := hi.exists_isEmbedding
  refine fderiv_mem_range_of_map_nhds (hi.1.contDiffAt.hasStrictFDerivAt (by simp)) (hi.2.2.1 z)
    (nhdsWithin_range_le_map (p := Prod.map Circle.exp id)
      (Circle.isCoveringMap_exp.isOpenMap.prodMap IsOpenMap.id)
      (Circle.exp_surjective.prodMap Function.surjective_id) hj (fun e => hji e.1 e.2) z) hf h hz v

/-- A map whose values lie in an embedded torus has velocities tangent to it. -/
theorem fderiv_mem_range_of_torus {Z : ℝ × ℝ → V} (hZ : ContDiff ℝ ∞ Z)
    (hper : ∀ a b, Z (a + 2 * π, b) = Z (a, b) ∧ Z (a, b + 2 * π) = Z (a, b))
    (himm : ∀ x, Function.Injective (fderiv ℝ Z x))
    (hinj : ∀ x y, Z x = Z y →
      ∃ k l : ℤ, x.1 - y.1 = k * (2 * π) ∧ x.2 - y.2 = l * (2 * π))
    (hf : DifferentiableAt ℝ f x) (h : ∀ᶠ y in 𝓝 x, f y ∈ range Z) {z : ℝ × ℝ} (hz : Z z = f x)
    (v : X) : fderiv ℝ f x v ∈ range (fderiv ℝ Z z) := by
  let j : Circle × Circle → V := fun p => Z (Complex.arg p.1, Complex.arg p.2)
  have hj : ∀ e : ℝ × ℝ, j (Prod.map Circle.exp Circle.exp e) = Z e := fun e => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp e.1))
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp e.2))
    change Z (Complex.arg (Circle.exp e.1 : Circle), Complex.arg (Circle.exp e.2 : Circle)) = _
    rw [hm, hn]
    exact ((Function.Periodic.int_mul (f := fun s => Z (s, _)) (fun s => (hper s _).1) m) e.1).trans
      ((Function.Periodic.int_mul (f := fun s => Z (_, s)) (fun s => (hper _ s).2) n) e.2)
  have hπ : IsOpenQuotientMap (Prod.map Circle.exp Circle.exp) :=
    ⟨Circle.exp_surjective.prodMap Circle.exp_surjective,
      Circle.exp.continuous.prodMap Circle.exp.continuous,
      Circle.isCoveringMap_exp.isOpenMap.prodMap Circle.isCoveringMap_exp.isOpenMap⟩
  have hc : Continuous j := by
    rw [hπ.isQuotientMap.continuous_iff]
    exact hZ.continuous.congr fun e => (hj e).symm
  have hij : Function.Injective j := fun p q hpq => by
    obtain ⟨k, l, hk, hl⟩ := hinj _ _ hpq
    have h1 : Circle.exp (Complex.arg p.1) = Circle.exp (Complex.arg q.1) :=
      Circle.exp_eq_exp.2 ⟨k, by dsimp only at hk; linarith⟩
    have h2 : Circle.exp (Complex.arg p.2) = Circle.exp (Complex.arg q.2) :=
      Circle.exp_eq_exp.2 ⟨l, by dsimp only at hl; linarith⟩
    rw [Circle.exp_arg, Circle.exp_arg] at h1 h2
    exact Prod.ext h1 h2
  exact fderiv_mem_range_of_map_nhds (hZ.contDiffAt.hasStrictFDerivAt (by simp)) (himm z)
    (nhdsWithin_range_le_map hπ.isOpenMap hπ.surjective (hc.isClosedEmbedding hij).isEmbedding hj z)
    hf h hz v

end FurtherProofs.ConeRate

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
