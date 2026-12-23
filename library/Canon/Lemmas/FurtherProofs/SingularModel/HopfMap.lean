/-
Model connections of links which are described by maps to the Hopf link.
-/
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.FurtherProofs.SingularDetection.HopfMap
import Canon.Lemmas.FurtherProofs.SingularForms.Conical
import Canon.Lemmas.FurtherProofs.SingularForms.SphereMap
import Canon.Lemmas.FurtherProofs.SingularModel.ModelMap

/-!
# Model connections from Hopf maps

A map of the 3-sphere to the pairs of complex numbers which describes a link with an arc extends to
a smooth map of the quaternions, and the pullback of the flat connection of the Hopf link is a model
connection.

## Main results

* `FarTopology.Excision.TwistedLink.IsHopfMap.exists_isModelMap`: the smooth map.
* `FarTopology.Excision.TwistedLink.IsHopfMap.isDefiningFunction`: the product of the two numbers
  defines the link.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace ComplexOrder
open scoped ComplexConjugate
open Set Metric Filter Function Module SingularInstanton FurtherProofs FurtherProofs.Orbifold

noncomputable section

namespace FurtherProofs.SingularModel

attribute [local instance] fact_finrank_four

/-- The derivative on the sphere of a function on the quaternions. -/
private theorem mfderiv_comp_toQuaternion {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : ℍ[ℝ] → W} (hg : ContDiff ℝ ∞ g) (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) 𝓘(ℝ, W) (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      g (toQuaternion x)) x : EuclideanSpace ℝ (Fin 3) →L[ℝ] W) u =
      fderiv ℝ g (toQuaternion x)
        (toQuaternion (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val x u)) := by
  have h1 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → _) x :=
    (contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)
  have h2 := (hg.differentiable (by simp) (toQuaternion x)).hasFDerivAt.comp
    (x : EuclideanSpace ℝ (Fin 4))
    Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.hasFDerivAt
  exact congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] W => D u)
    (h2.hasMFDerivAt.comp x h1.hasMFDerivAt).mfderiv

/-- If a function with values in a plane is a submersion on the sphere and vanishes along a curve,
then the curve spans the kernel of its derivative on the sphere. -/
private theorem exists_eq_smul_deriv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hW : finrank ℝ W = 2) {g : ℍ[ℝ] → W} (hg : ContDiff ℝ ∞ g)
    {c : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hc : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ c) {t : ℝ}
    (hc0 : mfderiv 𝓘(ℝ) (𝓡 3) c t ≠ 0) (h0 : ∀ᶠ s in 𝓝 t, g (toQuaternion (c s)) = 0)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g (toQuaternion x)) (c t))) {v : ℍ[ℝ]}
    (hv : ⟪toQuaternion (c t), v⟫ = 0) (h : fderiv ℝ g (toQuaternion (c t)) v = 0) :
    ∃ l : ℝ, v = l • toQuaternion (deriv (fun s => (c s : EuclideanSpace ℝ (Fin 4))) t) := by
  obtain ⟨L, hL⟩ : ∃ L : EuclideanSpace ℝ (Fin 3) →L[ℝ] W, L = mfderiv (𝓡 3) 𝓘(ℝ, W)
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => g (toQuaternion x)) (c t) := ⟨_, rfl⟩
  have hLu (u : EuclideanSpace ℝ (Fin 3)) : L u = fderiv ℝ g (toQuaternion (c t)) (toQuaternion
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (c t) u)) :=
    hL ▸ mfderiv_comp_toQuaternion hg (c t) u
  obtain ⟨u, hu⟩ := exists_toQuaternion_mfderiv_eq (c t) hv
  let u₀ : EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ) (𝓡 3) c t (1 : ℝ)
  have h4 : L u₀ = 0 := by
    have h5 := InstantonKnot.hasDerivAt_toQuaternion (hc.mdifferentiableAt (x := t) (by simp))
    rw [hLu]
    exact ((hg.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h5).unique
      ((hasDerivAt_const t 0).congr_of_eventuallyEq h0)
  have h5 : u₀ ≠ 0 := fun h5 => hc0 (ContinuousLinearMap.ext_ring h5)
  have h6 : finrank ℝ L.toLinearMap.ker = 1 := by
    have h7 := L.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 (hL ▸ hs), finrank_top, hW, finrank_euclideanSpace_fin] at h7
    exact Nat.add_left_cancel (n := 2) h7
  obtain ⟨l, hl⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u₀, h4⟩ : L.toLinearMap.ker)
    fun h7 => h5 (congrArg Subtype.val h7)).1 h6 ⟨u, (hLu u).trans (hu.symm ▸ h)⟩
  let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
    (Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →L[ℝ] ℍ[ℝ]) ∘L
        (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) Subtype.val (c t))
  refine ⟨l, hu.symm.trans ?_⟩
  rw [ArcLink.deriv_coe_eq_mfderiv hc]
  exact (congrArg D (congrArg Subtype.val hl).symm).trans (map_smul D l u₀)

/-- A real linear map to the complex numbers which takes all values on the vectors orthogonal to a
unit quaternion has two independent values on the frame there. -/
private theorem exists_im_ne_zero {D : ℍ[ℝ] →L[ℝ] ℂ} {q : ℍ[ℝ]} (hq : ‖q‖ = 1)
    (h : ∀ z, ∃ w, ⟪q, w⟫ = 0 ∧ D w = z) :
    ∃ a b, (D (q * imUnit a) * conj (D (q * imUnit b))).im ≠ 0 := by
  by_contra! h0
  have h1 {w : ℍ[ℝ]} (hw : ⟪q, w⟫ = 0) (b : Fin 3) : (D w * conj (D (q * imUnit b))).im = 0 := by
    rw [← sum_inner_smul_mul_imUnit hq hw, map_sum, Finset.sum_mul, Complex.im_sum]
    exact Finset.sum_eq_zero fun a _ => by
      rw [map_smul, smul_mul_assoc, Complex.smul_im, h0, smul_zero]
  obtain ⟨w, hw, hw1⟩ := h 1
  obtain ⟨v, hv, hv1⟩ := h Complex.I
  have h2 (b : Fin 3) : D (q * imUnit b) = 0 := by
    have h3 := h1 hw b
    have h4 := h1 hv b
    rw [hw1] at h3
    rw [hv1] at h4
    exact Complex.ext (by simpa using h4) (by simpa using h3)
  rw [← sum_inner_smul_mul_imUnit hq hw, map_sum] at hw1
  simp [h2] at hw1

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ × ℂ}

/-- At a point of the link one of the two numbers vanishes, in the simplest way. -/
private theorem exists_clm (hψ : Γ.toTwistedLink.IsHopfMap ψ) (i : Fin n) (t : ℝ) :
    ∃ T T' : ℂ × ℂ →L[ℝ] ℂ,
      (T = .snd ℝ ℂ ℂ ∧ T' = .fst ℝ ℂ ℂ ∨ T = .fst ℝ ℂ ℂ ∧ T' = .snd ℝ ℂ ℂ) ∧
        T (ψ (Γ.link i t)) = 0 ∧ T' (ψ (Γ.link i t)) ≠ 0 ∧
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (fun x => T (ψ x)) (Γ.link i t)) := by
  obtain h2 | h2 := (hψ.mem_link_iff _).1 (mem_iUnion.2 ⟨i, t, rfl⟩ : Γ.link i t ∈ Γ.link.carrier)
  · exact ⟨_, _, .inr ⟨rfl, rfl⟩, h2, fun h3 => hψ.ne_zero _ (Prod.ext h2 h3),
      hψ.surjective_fst _ h2⟩
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, h2, fun h3 => hψ.ne_zero _ (Prod.ext h3 h2),
      hψ.surjective_snd _ h2⟩

end FurtherProofs.SingularModel

open FurtherProofs.SingularModel

namespace FarTopology.Excision.TwistedLink.IsHopfMap

variable {n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ × ℂ} (hψ : Γ.toTwistedLink.IsHopfMap ψ)
include hψ

/-- **A model map** from a map which describes the link with the arc. -/
theorem exists_isModelMap :
    ∃ Ψ, IsModelMap Γ Ψ ∧ (∀ x ∈ Γ.complement, Ψ x ∈ twoCone) ∧
      ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (toQuaternion x) = ψ x := by
  obtain ⟨Ψ, hΨ, hΨψ⟩ := InstantonKnot.exists_contDiff_eq hψ.contMDiff
  have hmem : ∀ x ∈ Γ.complement, Ψ x ∈ twoCone := fun x hx => by
    obtain ⟨y, rfl⟩ := exists_toQuaternion_eq hx.1
    rw [hΨψ]
    have h1 : y ∉ Γ.toTwistedLink.link := fun h1 => by
      obtain ⟨i, t, h2⟩ := mem_iUnion.1 h1
      exact hx.2 (.inl ⟨i, t, congrArg (fun z => toQuaternion (Subtype.val z)) h2.symm⟩)
    have h2 : y ∉ Γ.toTwistedLink.curve := fun h2 => by
      obtain ⟨s, hs, rfl⟩ := h2
      exact hx.2 (.inr ⟨s, hs, rfl⟩)
    replace h1 := not_or.1 ((hψ.mem_link_iff y).not.1 h1)
    replace h2 := (hψ.mem_curve_iff y).not.1 h2
    rw [Complex.nonneg_iff, Complex.nonneg_iff] at h2
    refine ⟨h1.1, h1.2, ?_⟩
    by_contra! h3
    exact h2 ⟨⟨h3.2.1, h3.1.symm⟩, h3.2.2.2, h3.2.2.1.symm⟩
  refine ⟨Ψ, ⟨hΨ, ?_, fun x _ => .of_forall hmem, fun i t => ?_, fun s hs => ?_⟩, hmem, hΨψ⟩
  · rintro _ (⟨i, t, rfl⟩ | ⟨s, -, rfl⟩)
    · exact (hΨψ _).trans_ne (hψ.ne_zero _)
    · exact (hΨψ _).trans_ne (hψ.ne_zero _)
  · obtain ⟨T, T', hT, h2, h3, h4⟩ := exists_clm hψ i t
    refine ⟨T, hT.imp And.left And.left, by rwa [hΨψ], fun v hv hv' => ?_⟩
    refine exists_eq_smul_deriv (g := fun x => T (Ψ x)) (by simp) (T.contDiff.comp hΨ)
      (Γ.link.contMDiff i) (Γ.link.mfderiv_ne_zero i t) ?_ ?_ hv ?_
    · have h5 : Continuous fun s => T' (ψ (Γ.link i s)) :=
        T'.continuous.comp (hψ.contMDiff.continuous.comp (Γ.link.contMDiff i).continuous)
      filter_upwards [h5.continuousAt.eventually_ne h3] with s hs
      rw [hΨψ]
      have h6 := (hψ.mem_link_iff _).1 (mem_iUnion.2 ⟨i, s, rfl⟩ : Γ.link i s ∈ Γ.link.carrier)
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hT
      exacts [h6.resolve_left hs, h6.resolve_right hs]
    · exact (funext fun x => congrArg T (hΨψ x) :
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => T (Ψ (toQuaternion x))) =
          fun x => T (ψ x)) ▸ h4
    · exact (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℂ => L v) (T.hasFDerivAt.comp _
        (hΨ.differentiable (by simp) _).hasFDerivAt).fderiv).trans hv'
  · have h1 : Γ.arc s ∈ Γ.toTwistedLink.curve := ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    have h2 : Γ.arc s ∉ Γ.toTwistedLink.link := fun h2 => by
      obtain ⟨i, t, h2⟩ := mem_iUnion.1 h2
      exact Γ.arc_ne_link s hs i t h2.symm
    have h3 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : 0 ≤ (ψ (Γ.arc r)).1 ∧ 0 ≤ (ψ (Γ.arc r)).2 :=
      (hψ.mem_curve_iff _).1 ⟨r, hr, rfl⟩
    have h4 := not_or.1 ((hψ.mem_link_iff _).not.1 h2)
    have h5 {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : imPair (Ψ (toQuaternion (Γ.arcCoe r))) = 0 := by
      refine (congrArg imPair (hΨψ (Γ.arc r))).trans (Prod.ext ?_ ?_)
      exacts [(Complex.nonneg_iff.1 (h3 hr).1).2.symm, (Complex.nonneg_iff.1 (h3 hr).2).2.symm]
    have hs' := Ioo_subset_Icc_self hs
    refine ⟨?_, h5 hs', fun v hv hv' => ?_⟩
    · rw [ArcLink.arcCoe, hΨψ]
      exact ⟨(Complex.pos_iff.1 ((h3 hs').1.lt_of_ne' h4.1)).1,
        (Complex.pos_iff.1 ((h3 hs').2.lt_of_ne' h4.2)).1⟩
    · refine exists_eq_smul_deriv (g := fun x => imPair (Ψ x)) (by simp) (imPair.contDiff.comp hΨ)
        Γ.contMDiff_arc (Γ.mfderiv_arc_ne_zero s hs')
        (eventually_of_mem (Icc_mem_nhds hs.1 hs.2) fun r hr => h5 hr) ?_ hv ?_
      · exact (funext fun x => congrArg imPair (hΨψ x) :
          (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => imPair (Ψ (toQuaternion x))) =
            fun x => imPair (ψ x)) ▸ hψ.surjective_im _ h1 h2
      · exact (congrArg (fun L : ℍ[ℝ] →L[ℝ] ℝ × ℝ => L v) (imPair.hasFDerivAt.comp _
          (hΨ.differentiable (by simp) _).hasFDerivAt).fderiv).trans hv'

/-- The product of the two numbers is a defining function of the link. -/
theorem isDefiningFunction {Ψ : ℍ[ℝ] → ℂ × ℂ} (hΨ : ContDiff ℝ ∞ Ψ)
    (hΨψ : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, Ψ (toQuaternion x) = ψ x) :
    IsDefiningFunction Γ fun x => (Ψ x).1 * (Ψ x).2 := by
  have hc : ContDiff ℝ ∞ fun x => (Ψ x).1 * (Ψ x).2 := hΨ.fst.mul hΨ.snd
  refine ⟨SmoothOn.of_contDiffOn hc.contDiffOn (subset_univ _) subset_rfl, fun x hx => ?_,
    fun i t => ?_⟩
  · obtain ⟨y, rfl⟩ := exists_toQuaternion_eq hx
    simp only [hΨψ, mul_eq_zero]
    refine (hψ.mem_link_iff y).symm.trans (mem_iUnion.trans (exists_congr fun i =>
      exists_congr fun t => ⟨fun h => congrArg (fun z => toQuaternion (Subtype.val z)) h.symm,
        fun h => (Subtype.ext (Quaternion.linearIsometryEquivTuple.symm.injective h)).symm⟩))
  · obtain ⟨T, T', hT, h2, h3, h4⟩ := exists_clm hψ i t
    have hD (S : ℂ × ℂ →L[ℝ] ℂ) := ((S.contDiff.comp hΨ).differentiable (by simp)
      (toQuaternion (Γ.link i t))).hasFDerivAt
    obtain ⟨a, b, hab⟩ := exists_im_ne_zero (D := fderiv ℝ (T ∘ Ψ) (toQuaternion (Γ.link i t)))
      (q := toQuaternion (Γ.link i t)) ((norm_toQuaternion _).trans
        (mem_sphere_zero_iff_norm.1 (Γ.link i t).2)) fun z => by
      obtain ⟨u, rfl⟩ := h4 z
      refine ⟨_, inner_toQuaternion_mfderiv _ u,
        (mfderiv_comp_toQuaternion (T.contDiff.comp hΨ) _ u).symm.trans ?_⟩
      rw [(funext fun x => congrArg T (hΨψ x) :
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (T ∘ Ψ) (toQuaternion x)) =
          fun x => T (ψ x))]
      rfl
    have h5 (a : Fin 3) : frameDeriv a (fun x => (Ψ x).1 * (Ψ x).2) (toQuaternion (Γ.link i t)) =
        T' (ψ (Γ.link i t)) *
          fderiv ℝ (T ∘ Ψ) (toQuaternion (Γ.link i t)) (toQuaternion (Γ.link i t) * imUnit a) := by
      have h6 : (fun x => (Ψ x).1 * (Ψ x).2) = T' ∘ Ψ * T ∘ Ψ := by
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := hT
        exacts [rfl, funext fun x => mul_comm _ _]
      rw [h6, frameDeriv_eq_of_hasFDerivAt a ((hD T').mul (hD T))]
      simp [hΨψ, h2]
    refine ⟨a, b, ?_⟩
    rw [h5, h5, map_mul (starRingEnd ℂ), mul_mul_mul_comm, Complex.mul_conj, Complex.im_ofReal_mul]
    exact mul_ne_zero (Complex.normSq_pos.2 h3).ne' hab

end FarTopology.Excision.TwistedLink.IsHopfMap
