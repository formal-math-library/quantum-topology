/-
A closed curve that crosses a fibre of a map to the circle transversely crosses a regular one alike.
-/
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.RegularValue
import Mathlib.Geometry.Manifold.ContMDiffMap
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Covering.Basic

/-!
# Regular fibres near a fibre that is crossed transversely

Let finitely many disjoint embedded circles in a closed manifold cross a fibre of a smooth map to the
circle transversely.  The fibre itself may be singular elsewhere.  By Sard's theorem some fibre close
to it is regular, and the circles cross it transversely in as many points.

## Main results

* `InstantonFloer.Admissible.eventually_nonempty_fibre_equiv`: fibres near a fibre at whose points a
  map is a local homeomorphism.
* `InstantonFloer.Admissible.exists_regular_fibre`: the regular fibre with the same crossings.
-/

open scoped Manifold ContDiff Topology
open Set Filter MeasureTheory

namespace InstantonFloer.Admissible

/-- If a map from a compact space is a local homeomorphism at the points of a fibre, then the fibres
near it are copies of it. -/
theorem eventually_nonempty_fibre_equiv {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [T2Space E] [T2Space X] [CompactSpace E] {f : E → X} (hf : Continuous f) {a : X}
    (h : IsLocalHomeomorphOn f (f ⁻¹' {a})) :
    ∀ᶠ b in 𝓝 a, Nonempty (f ⁻¹' {b} ≃ f ⁻¹' {a}) := by
  obtain ⟨-, U, haU, hU, -, H, hH⟩ := IsCoveringMapOn.of_isLocalHomeomorphOn hf h a rfl
  filter_upwards [hU.mem_nhds haU] with b hb
  have hm (e : f ⁻¹' {b}) : (e : E) ∈ f ⁻¹' U := by
    rw [mem_preimage, show f e = b from e.2]
    exact hb
  refine ⟨⟨fun e => (H ⟨e, hm e⟩).2, fun i => ⟨H.symm (⟨b, hb⟩, i), ?_⟩, fun e => ?_, fun i => ?_⟩⟩
  · have := hH (H.symm (⟨b, hb⟩, i))
    rw [H.apply_symm_apply] at this
    exact this.symm
  · refine Subtype.ext ?_
    have : (⟨b, hb⟩, (H ⟨e, hm e⟩).2) = H ⟨e, hm e⟩ :=
      Prod.ext (Subtype.ext ((hH ⟨e, hm e⟩).trans e.2).symm) rfl
    simp only [this, H.symm_apply_apply]
  · simp only [Subtype.coe_eta, H.apply_symm_apply]

section Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

/-- Where a turned map to the circle is stationary, so is the imaginary part of the map. -/
theorem mfderiv_im_eq_zero_of_turn {φ : N → Circle} {b : Circle} {x : N}
    (hφ : MDifferentiableAt J (𝓡 1) (fun y => b⁻¹ * φ y) x)
    (h0 : mfderiv J (𝓡 1) (fun y => b⁻¹ * φ y) x = 0) :
    mfderiv J 𝓘(ℝ, ℝ) (fun y => (φ y : ℂ).im) x = 0 := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have hg : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun z : Circle => ((b * z : Circle) : ℂ).im :=
    Complex.imCLM.contDiff.contMDiff.comp (hcoe.comp (contMDiff_const.mul contMDiff_id))
  have h : (fun y => (φ y : ℂ).im) =
      (fun z : Circle => ((b * z : Circle) : ℂ).im) ∘ fun y => b⁻¹ * φ y := by
    funext y
    simp only [Function.comp_apply, mul_inv_cancel_left]
  rw [h, mfderiv_comp x (hg.mdifferentiableAt (by simp)) hφ, h0]
  exact ContinuousLinearMap.comp_zero _

end Turn

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M]

/-- **Regular fibres.**  If disjoint circles cross the fibre over `1` of a map to the circle
transversely, then on an open and closed part `s` they cross a regular fibre of a turned map
transversely in as many points. -/
theorem exists_regular_fibre {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; I, M⟯}
    (hc : ∀ k, Function.Injective (c k))
    (hd : Pairwise fun k l => Disjoint (range (c k)) (range (c l))) {s : Set M} (hs : IsClopen s)
    (θ : C^∞⟮I, M; 𝓡 1, Circle⟯)
    (hθ : ∀ k z, θ (c k z) = 1 → mfderiv (𝓡 1) (𝓡 1) (θ ∘ c k) z ≠ 0) :
    ∃ θ' : C^∞⟮I, M; 𝓡 1, Circle⟯, (∀ x, θ' x = 1 → mfderiv I (𝓡 1) θ' x ≠ 0) ∧
      (∀ k z, θ' (c k z) = 1 → mfderiv (𝓡 1) (𝓡 1) (θ' ∘ c k) z ≠ 0) ∧
      {x ∈ ⋃ k, range (c k) | θ' x = 1 ∧ x ∈ s}.ncard =
        {x ∈ ⋃ k, range (c k) | θ x = 1 ∧ x ∈ s}.ncard := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  -- the fibres of the map on the circles, on the part `s`
  let F (k : Fin n) : c k ⁻¹' s → Circle := fun z => θ (c k z)
  have hfib (k : Fin n) : ∀ᶠ b in 𝓝 1, Nonempty (F k ⁻¹' {b} ≃ F k ⁻¹' {1}) := by
    have hk : IsClopen (c k ⁻¹' s) := hs.preimage (c k).contMDiff.continuous
    have : CompactSpace (c k ⁻¹' s) := isCompact_iff_compactSpace.1 hk.isClosed.isCompact
    refine eventually_nonempty_fibre_equiv
      (θ.contMDiff.continuous.comp ((c k).contMDiff.continuous.comp continuous_subtype_val)) ?_
    have h1 : IsLocalHomeomorphOn (θ ∘ c k) {z | θ (c k z) = 1} := .mk _ _ fun z hz => by
      have hu : ContMDiff (𝓡 1) (𝓡 1) ∞ (θ ∘ c k) := θ.contMDiff.comp (c k).contMDiff
      let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
        mfderiv (𝓡 1) (𝓡 1) (θ ∘ c k) z
      have hi := Manifold.injective_of_ne_zero_of_finrank_eq_one (A := A) (by simp) (hθ k z hz)
      obtain ⟨Φ, hΦ, he⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall fun y => hu y)
        ⟨hi, LinearMap.surjective_of_injective (f := A.toLinearMap) hi⟩
      exact ⟨Φ.toOpenPartialHomeomorph, hΦ, he⟩
    exact h1.comp hk.isOpen.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun z hz => hz
  have hcard (b : Circle) : {x ∈ ⋃ k, range (c k) | θ x = b ∧ x ∈ s}.ncard =
      Nat.card (Σ k, F k ⁻¹' {b}) := by
    refine (Nat.card_congr (.ofBijective (fun p : Σ k, F k ⁻¹' {b} =>
      ⟨c p.1 p.2.1.1, mem_iUnion.2 ⟨p.1, mem_range_self _⟩, p.2.2, p.2.1.2⟩) ⟨?_, ?_⟩)).symm
    · rintro ⟨k, ⟨z, hz⟩, hzb⟩ ⟨l, ⟨z', hz'⟩, hzb'⟩ h
      have h1 : c k z = c l z' := congrArg Subtype.val h
      obtain rfl : k = l := by
        by_contra hkl
        exact disjoint_left.1 (hd hkl) ⟨z, rfl⟩ ⟨z', h1.symm⟩
      obtain rfl := hc k h1
      rfl
    · rintro ⟨x, hx, hb, hxs⟩
      obtain ⟨k, z, rfl⟩ := mem_iUnion.1 hx
      exact ⟨⟨k, ⟨z, hxs⟩, hb⟩, rfl⟩
  -- a regular value near `1`, by its imaginary part
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) := contMDiff_coe_sphere
  have hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => (θ x : ℂ).im :=
    Complex.imCLM.contDiff.contMDiff.comp (hcoe.comp θ.contMDiff)
  have h0 := measure_eq_zero_iff_ae_notMem.1 (Manifold.volume_image_setOf_mfderiv_eq_zero
    (fun _ => BoundarylessManifold.isInteriorPoint) hh)
  have h1 := ae_all_iff.2 fun k => measure_eq_zero_iff_ae_notMem.1
    (Manifold.volume_image_setOf_mfderiv_eq_zero (I := 𝓡 1)
      (fun _ => BoundarylessManifold.isInteriorPoint) (hh.comp (c k).contMDiff))
  have ht : Tendsto (fun r : ℝ => Circle.exp (Real.arcsin r)) (𝓝 0) (𝓝 1) :=
    (Circle.exp.continuous.comp Real.continuous_arcsin).tendsto' 0 1 (by simp)
  obtain ⟨r, ⟨hr0, hr1⟩, hre, hr⟩ := (Measure.dense_of_ae (h0.and h1)).inter_nhds_nonempty
    ((ht.eventually (eventually_all.2 hfib)).and (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos))
  set b := Circle.exp (Real.arcsin r) with hb
  have hbr : (b : ℂ).im = r := by
    rw [hb, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, Real.sin_arcsin hr.1.le hr.2.le]
  have h1b {z : Circle} : b⁻¹ * z = 1 ↔ z = b := by rw [inv_mul_eq_one, eq_comm]
  have hθ' : ContMDiff I (𝓡 1) ∞ fun x => b⁻¹ * θ x := contMDiff_const.mul θ.contMDiff
  refine ⟨⟨_, hθ'⟩, fun x hx h => hr0 ⟨x, mfderiv_im_eq_zero_of_turn
    (hθ'.mdifferentiableAt (by simp)) h, ?_⟩, fun k z hz h => hr1 k ⟨z, mfderiv_im_eq_zero_of_turn
      ((hθ'.comp (c k).contMDiff).mdifferentiableAt (by simp)) h, ?_⟩, ?_⟩
  · exact (congrArg (fun z : Circle => (z : ℂ).im) (h1b.1 hx)).trans hbr
  · exact (congrArg (fun z : Circle => (z : ℂ).im) (h1b.1 hz)).trans hbr
  · rw [hcard 1, ← Nat.card_congr (Equiv.sigmaCongrRight fun k => (hre k).some), ← hcard b]
    exact congrArg ncard (Set.ext fun x => and_congr_right fun _ => and_congr_left fun _ => h1b)

end InstantonFloer.Admissible
