/-
Diffeomorphisms of the three-sphere carry model connections to model connections.
-/
import Canon.Lemmas.FurtherProofs.SingularForms.SphereMap
import Canon.Lemmas.FurtherProofs.SingularModel.ModelMap

/-!
# Transport of model connections

A diffeomorphism of the 3-sphere which carries one link with an arc to another one carries the model
connections of the first one to model connections of the second one.

## Main definition

* `FurtherProofs.InstantonKnot.IsArcLinkEquiv`: maps which carry links with arcs to each other.

## Main result

* `FurtherProofs.InstantonKnot.IsArcLinkEquiv.isSingularModel_pullForm`.
-/

open scoped Quaternion ContDiff Topology RealInnerProductSpace Manifold
open Set Filter Metric SingularInstanton SingularInstanton.ArcLink FurtherProofs.SingularModel

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Tangent lines of embedded arcs**: the velocity of a curve which runs in an embedded arc is a
multiple of that of the arc. -/
theorem exists_eq_smul_of_mem_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ c : ℝ → E} {K : Set ℝ} (hK : IsCompact K) (hγ : Continuous γ) (hinj : InjOn γ K) {s u : ℝ}
    (hs : s ∈ K) {v w : E} (hv : HasStrictDerivAt γ v s) (hv0 : v ≠ 0) (hw : HasDerivAt c w u)
    (h0 : c u = γ s) (h : ∀ᶠ r in 𝓝 u, c r ∈ γ '' K) : ∃ l : ℝ, w = l • v := by
  classical
  have hσ (r : ℝ) : ∃ t, c r ∈ γ '' K → t ∈ K ∧ γ t = c r := by
    by_cases hr : c r ∈ γ '' K
    · obtain ⟨t, ht⟩ := hr
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose σ hσ using hσ
  have h1 : Tendsto σ (𝓝 u) (𝓝 s) := by
    refine tendsto_nhds.2 fun N hN hsN => ?_
    have h2 : IsClosed (γ '' (K \ N)) := ((hK.diff hN).image hγ).isClosed
    have h3 : c u ∉ γ '' (K \ N) := by
      rintro ⟨t, ht, hts⟩
      exact ht.2 (hinj ht.1 hs (hts.trans h0) ▸ hsN)
    filter_upwards [h, hw.continuousAt.eventually (h2.isOpen_compl.mem_nhds h3)] with r hr hr'
    by_contra hN'
    exact hr' ⟨σ r, ⟨(hσ r hr).1, hN'⟩, (hσ r hr).2⟩
  have h2 : HasStrictDerivAt (fun t => ⟪v, γ t⟫) ⟪v, v⟫ s :=
    (innerSL ℝ v).hasStrictFDerivAt.comp_hasStrictDerivAt s hv
  have hvv : ⟪v, v⟫ ≠ 0 := (real_inner_self_pos.2 hv0).ne'
  set g := h2.localInverse _ _ _ hvv
  have h3 : (fun r => γ (g ⟪v, c r⟫)) =ᶠ[𝓝 u] c := by
    filter_upwards [h, h1.eventually (h2.eventually_left_inverse hvv)] with r hr hr'
    rw [← (hσ r hr).2]
    exact congrArg γ hr'
  have h4 : HasDerivAt (fun r => ⟪v, c r⟫) ⟪v, w⟫ u :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt u hw
  have h5 : HasDerivAt g ⟪v, v⟫⁻¹ ⟪v, c u⟫ := by
    rw [h0]
    exact (h2.to_localInverse hvv).hasDerivAt
  have h6 : g ⟪v, c u⟫ = s := by
    rw [h0]
    exact (h2.eventually_left_inverse hvv).self_of_nhds
  have h7 : HasDerivAt γ v (g ⟪v, c u⟫) := h6 ▸ hv.hasDerivAt
  exact ⟨_, hw.unique ((h7.scomp u (h5.comp u h4)).congr_of_eventuallyEq h3.symm)⟩

/-- The part of an open set on the sphere has an open cone. -/
theorem isOpen_cone_of_forall {U V : Set ℍ[ℝ]} (hU : IsOpen U)
    (h : ∀ x, x ∈ V ↔ ‖x‖ = 1 ∧ x ∈ U) : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ V} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨h1, h2⟩ := (h _).1 hx
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at h1
  filter_upwards [(contDiffAt_inv_norm_smul hx0).continuousAt.preimage_mem_nhds (hU.mem_nhds h2),
    isOpen_ne.mem_nhds hx0] with y hy hy0
  exact (h _).2 ⟨norm_inv_norm_smul hy0, hy⟩

variable {m n : ℕ} {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Ψ Θ : ℍ[ℝ] → ℍ[ℝ]} {x : ℍ[ℝ]}

/-- The map `Ψ` of the unit sphere carries the link of `Γ` into that of `Γ'` and the arc into the
arc. -/
structure MapsArcLink (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Ψ : ℍ[ℝ] → ℍ[ℝ]) : Prop where
  link : ∀ i t, ∃ j s, Ψ (toQuaternion (Γ.link i t)) = toQuaternion (Γ'.link j s)
  arc : ∀ t ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
    Ψ (toQuaternion (Γ.arcCoe t)) = toQuaternion (Γ'.arcCoe s)

/-- The maps `Ψ` and `Θ` of the unit sphere are inverse to each other and carry the link with an arc
`Γ` to `Γ'` and back. -/
structure IsArcLinkEquiv (Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (Γ' : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) (Ψ Θ : ℍ[ℝ] → ℍ[ℝ]) : Prop extends
    IsSphereEquiv Ψ Θ where
  maps : MapsArcLink Γ Γ' Ψ
  maps_symm : MapsArcLink Γ' Γ Θ

namespace IsArcLinkEquiv

variable (h : IsArcLinkEquiv Γ Γ' Ψ Θ)
include h

theorem symm : IsArcLinkEquiv Γ' Γ Θ Ψ := ⟨h.toIsSphereEquiv.symm, h.maps_symm, h.maps⟩

theorem apply_mem_singularSet (hx : x ∈ Γ.singularSet) : Ψ x ∈ Γ'.singularSet := by
  rcases hx with ⟨i, t, rfl⟩ | ⟨s, hs, rfl⟩
  · obtain ⟨j, s, hj⟩ := h.maps.link i t
    exact Or.inl ⟨j, s, hj⟩
  · exact Or.inr (h.maps.arc s hs)

theorem apply_mem_complement (hx : x ∈ Γ.complement) : Ψ x ∈ Γ'.complement :=
  ⟨h.norm_apply hx.1, fun h1 => hx.2 (h.left_inv hx.1 ▸ h.symm.apply_mem_singularSet h1)⟩

/-- The derivative carries the velocities of the link to multiples of those of the other link. -/
theorem exists_fderiv_link {i : Fin m} {j : Fin n} {t s : ℝ}
    (hts : Ψ (toQuaternion (Γ.link i t)) = toQuaternion (Γ'.link j s)) : ∃ k : ℝ, k ≠ 0 ∧
      fderiv ℝ Ψ (toQuaternion (Γ.link i t))
        (toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)) =
      k • toQuaternion (deriv (fun u => (Γ'.link j u : EuclideanSpace ℝ (Fin 4))) s) := by
  obtain ⟨ζ, hζ, h0⟩ := exists_isSubmersive Γ'
  have h1 := hasDerivAt_link (Γ := Γ) i t
  have h2 := hasDerivAt_link (Γ := Γ') j s
  have h3 : ⟪toQuaternion (Γ.link i t),
      toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t)⟫ = 0 :=
    inner_deriv_eq_zero_of_norm_eq_one (norm_link i) h1
  have h4 := (h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1
  have h5 : fderiv ℝ ζ (toQuaternion (Γ'.link j s)) (fderiv ℝ Ψ (toQuaternion (Γ.link i t))
      (toQuaternion (deriv (fun u => (Γ.link i u : EuclideanSpace ℝ (Fin 4))) t))) = 0 := by
    rw [← hts]
    refine ((hζ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h4).unique
      ((hasDerivAt_const t (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun r => ?_))
    obtain ⟨j', s', h5⟩ := h.maps.link i r
    exact (congrArg ζ h5).trans (h0 j' s').1
  obtain ⟨k, hk⟩ := (h0 j s).2.exists_eq_smul (norm_link j s)
    (h2.deriv ▸ deriv_link_ne_zero (Γ := Γ') j s)
    (inner_deriv_eq_zero_of_norm_eq_one (norm_link j) h2)
    ((hζ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h2 |>.unique
      ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq (.of_forall fun r => (h0 j r).1)))
    (hts ▸ h.inner_fderiv (norm_link i t) h3) h5
  refine ⟨k, fun hk0 => (h1.deriv ▸ deriv_link_ne_zero (Γ := Γ) i t) ?_, hk⟩
  rw [← h.fderiv_fderiv (norm_link i t) h3, hk, hk0, zero_smul, map_zero]

omit h in
private theorem hasStrictDerivAt_arc (s : ℝ) :
    HasStrictDerivAt (fun u => toQuaternion (Γ.arcCoe u)) (toQuaternion (deriv Γ.arcCoe s)) s := by
  have h1 := hasDerivAt_toQuaternion (Γ.contDiff_arcCoe.differentiable (by simp) s).hasDerivAt
  exact h1.deriv ▸ (contDiff_toQuaternion.comp Γ.contDiff_arcCoe).contDiffAt.hasStrictDerivAt
    (by simp)

omit h in
private theorem norm_arc (s : ℝ) : ‖toQuaternion (Γ.arcCoe s)‖ = 1 :=
  (norm_toQuaternion _).trans (mem_sphere_zero_iff_norm.1 (Γ.arcCoe_mem_sphere s))

omit h in
private theorem deriv_arc_ne_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    toQuaternion (deriv Γ.arcCoe s) ≠ 0 := fun h => Γ.deriv_arcCoe_ne_zero hs
  (Quaternion.linearIsometryEquivTuple.symm.injective (h.trans (map_zero _).symm))

/-- The derivative carries the velocities of the arc to multiples of those of the other arc. -/
theorem exists_fderiv_arc {t s : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
    (hts : Ψ (toQuaternion (Γ.arcCoe t)) = toQuaternion (Γ'.arcCoe s)) : ∃ k : ℝ, k ≠ 0 ∧
      fderiv ℝ Ψ (toQuaternion (Γ.arcCoe t)) (toQuaternion (deriv Γ.arcCoe t)) =
        k • toQuaternion (deriv Γ'.arcCoe s) := by
  have h1 := (hasStrictDerivAt_arc (Γ := Γ) t).hasDerivAt
  obtain ⟨k, hk⟩ := exists_eq_smul_of_mem_image isCompact_Icc
    (contDiff_toQuaternion.comp Γ'.contDiff_arcCoe).continuous
    (fun a ha b hb hab => Γ'.injOn_arcCoe ha hb
      (Quaternion.linearIsometryEquivTuple.symm.injective hab)) hs (hasStrictDerivAt_arc s)
    (deriv_arc_ne_zero hs)
    ((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h1) hts (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      obtain ⟨u, hu, hru⟩ := h.maps.arc r hr
      exact ⟨u, hu, hru.symm⟩)
  refine ⟨k, fun hk0 => deriv_arc_ne_zero (Γ := Γ) (Ioo_subset_Icc_self ht) ?_, hk⟩
  rw [← h.fderiv_fderiv (norm_arc t) (inner_deriv_eq_zero_of_norm_eq_one norm_arc h1), hk, hk0,
    zero_smul, map_zero]

/-- The inner points of the arc are carried to inner points. -/
theorem exists_arc {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : ∃ s ∈ Ioo (0 : ℝ) 1,
    Ψ (toQuaternion (Γ.arcCoe t)) = toQuaternion (Γ'.arcCoe s) := by
  obtain ⟨s, hs, hts⟩ := h.maps.arc t (Ioo_subset_Icc_self ht)
  obtain ⟨i, j, a, b, -, h0, h1, -⟩ := Γ'.exists_ends
  have h2 (k : Fin n) (c : ℝ) (hs : Γ'.arc s = Γ'.link k c) : False := by
    obtain ⟨i', r, h3⟩ := h.maps_symm.link k c
    refine Γ.arcCoe_ne_link ht i' r (Quaternion.linearIsometryEquivTuple.symm.injective ?_)
    refine (h.left_inv (norm_arc t)).symm.trans (Eq.trans ?_ h3)
    rw [hts, arcCoe, hs]
  refine ⟨s, ⟨hs.1.lt_of_ne ?_, hs.2.lt_of_ne ?_⟩, hts⟩
  · rintro rfl
    exact h2 i a h0
  · rintro rfl
    exact h2 j b h1

/-- The derivatives keep the transversality of discs to curves. -/
theorem linearIndependent_fderiv {δ : EuclideanSpace ℝ (Fin 2) → ℍ[ℝ]}
    (hδ : DifferentiableAt ℝ δ 0) (hn : ∀ᶠ y in 𝓝 0, ‖δ y‖ = 1) {v w : ℍ[ℝ]} {k : ℝ} (hk : k ≠ 0)
    (hw : fderiv ℝ Θ (Ψ (δ 0)) v = k • w)
    (hi : LinearIndependent ℝ ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
      fderiv ℝ δ 0 (EuclideanSpace.single 1 1), w]) :
    LinearIndependent ℝ ![fderiv ℝ (fun y => Ψ (δ y)) 0 (EuclideanSpace.single 0 1),
      fderiv ℝ (fun y => Ψ (δ y)) 0 (EuclideanSpace.single 1 1), v] := by
  have h1 (y) : fderiv ℝ (fun y => Ψ (δ y)) 0 y = fderiv ℝ Ψ (δ 0) (fderiv ℝ δ 0 y) :=
    DFunLike.congr_fun ((h.contDiff.differentiable (by simp) _).hasFDerivAt.comp 0
      hδ.hasFDerivAt).fderiv y
  have h2 (y) : fderiv ℝ Θ (Ψ (δ 0)) (fderiv ℝ Ψ (δ 0) (fderiv ℝ δ 0 y)) = fderiv ℝ δ 0 y :=
    h.fderiv_fderiv hn.self_of_nhds (inner_fderiv_eq_zero hδ hn y)
  refine LinearIndependent.of_comp (fderiv ℝ Θ (Ψ (δ 0))).toLinearMap ?_
  have h3 : (fderiv ℝ Θ (Ψ (δ 0))).toLinearMap ∘
      ![fderiv ℝ (fun y => Ψ (δ y)) 0 (EuclideanSpace.single 0 1),
        fderiv ℝ (fun y => Ψ (δ y)) 0 (EuclideanSpace.single 1 1), v] =
      ![1, 1, Units.mk0 k hk] • ![fderiv ℝ δ 0 (EuclideanSpace.single 0 1),
        fderiv ℝ δ 0 (EuclideanSpace.single 1 1), w] := by
    ext1 i
    fin_cases i
    · simp [h1, h2]
    · simp [h1, h2]
    · simpa [Units.smul_def] using hw
  rw [h3]
  exact hi.units_smul _

end IsArcLinkEquiv

/-- **Diffeomorphisms of the 3-sphere** which carry a link with an arc to another one. -/
theorem exists_isArcLinkEquiv {Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hl : Φ '' Γ.link.carrier = Γ'.link.carrier)
    (ha : Φ '' (Γ.arc '' Icc 0 1) = Γ'.arc '' Icc 0 1) :
    ∃ Ψ Θ, IsArcLinkEquiv Γ Γ' Ψ Θ ∧ (∀ x, Ψ (toQuaternion x.1) = toQuaternion (Φ x)) ∧
      ∀ x, Θ (toQuaternion x.1) = toQuaternion (Φ.symm x) := by
  obtain ⟨Ψ, Θ, h, h1, h2⟩ := exists_isSphereEquiv Φ
  refine ⟨Ψ, Θ, ⟨h, ⟨fun i t => ?_, fun t ht => ?_⟩, fun i t => ?_, fun t ht => ?_⟩, h1, h2⟩
  · obtain ⟨j, s, hs⟩ := mem_iUnion.1 (hl.subset (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩)))
    exact ⟨j, s, by rw [h1, ← hs]⟩
  · obtain ⟨s, hs, hts⟩ := ha.subset (mem_image_of_mem _ (mem_image_of_mem _ ht))
    exact ⟨s, hs, by rw [arcCoe, h1, ← hts, arcCoe]⟩
  · obtain ⟨x, hx, hxt⟩ := hl.superset (mem_iUnion.2 ⟨i, t, rfl⟩)
    obtain ⟨j, s, hs⟩ := mem_iUnion.1 hx
    exact ⟨j, s, by rw [h2, ← hxt, Φ.symm_apply_apply, hs]⟩
  · obtain ⟨x, ⟨s, hs, rfl⟩, hxt⟩ := ha.superset (mem_image_of_mem _ ht)
    exact ⟨s, hs, by rw [arcCoe, h2, ← hxt, Φ.symm_apply_apply, arcCoe]⟩

/-- **Transport of model connections** along maps which carry a link with an arc to another one. -/
theorem IsArcLinkEquiv.isSingularModel_pullForm {A : Form} (h : IsArcLinkEquiv Γ Γ' Ψ Θ)
    (hA : IsSingularModel Γ' A) : IsSingularModel Γ (pullForm Ψ A) := by
  obtain ⟨hs, hre, ε, hε, hflat, hhol⟩ := hA
  have hV : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ Γ'.complement} :=
    isOpen_cone_of_forall Γ'.isClosed_singularSet.isOpen_compl fun _ => Iff.rfl
  have hW : IsOpen {y : ℍ[ℝ] | ‖y‖⁻¹ • y ∈ Γ'.complement ∩ thickening ε Γ'.singularSet} :=
    isOpen_cone_of_forall (Γ'.isClosed_singularSet.isOpen_compl.inter isOpen_thickening)
      fun _ => and_assoc
  obtain ⟨r, hr, hsub⟩ := (isCompact_singularSet Γ).exists_thickening_subset_open
    (isOpen_thickening.preimage h.contDiff.continuous) fun x hx =>
      mem_preimage.2 (self_subset_thickening hε _ (h.apply_mem_singularSet hx))
  have h1 (a) : SmoothOn (pullForm Ψ A a) Γ.complement := smoothOn_pullForm hV hs h.contDiff
    (fun x hx => ⟨hx.1, h.norm_apply hx.1, h.apply_mem_complement hx⟩) a
  have h2 (a) : ∀ x ∈ Γ.complement, (pullForm Ψ A a x).re = 0 := fun x hx =>
    re_pullForm hre (h.norm_apply hx.1) (h.apply_mem_complement hx) a
  have h3 (a) : ∀ x ∈ Γ.complement ∩ thickening r Γ.singularSet,
      curvatureForm (pullForm Ψ A) a x = 0 := fun x hx => curvatureForm_pullForm hW
    (fun a => (hs a).mono fun y hy => hy.1) (fun a y hy => hre a y hy.1) hflat h.contDiff
      (h.norm_apply hx.1.1) ⟨h.apply_mem_complement hx.1, mem_preimage.1 (hsub hx.2)⟩ a
  refine ⟨h1, h2, r, hr, h3, fun δ hδ hball => ?_⟩
  have hc (τ : ℝ) : !₂[Real.cos τ, Real.sin τ] ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    mem_closedBall_zero_iff.2 (norm_circlePoint τ).le
  have hc' : ContDiff ℝ ∞ fun τ : ℝ => !₂[Real.cos τ, Real.sin τ] := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
  have hd := hhol (fun y => Ψ (δ y)) (h.contDiff.comp hδ) fun y hy =>
    ⟨h.norm_apply (hball y hy).1, mem_preimage.1 (hsub (hball y hy).2.1), fun h0 h1 =>
      (hball y hy).2.2 h0 (h.left_inv (hball y hy).1 ▸ h.symm.apply_mem_singularSet h1)⟩
  have hhol : holonomyAround (pullForm Ψ A) (fun τ => δ !₂[Real.cos τ, Real.sin τ]) =
      holonomyAround A fun τ => Ψ (δ !₂[Real.cos τ, Real.sin τ]) :=
    holonomyAround_eq_of_alongCurve fun τ => alongCurve_pullForm
      (h.contDiff.differentiable (by simp) _) ((hδ.comp hc').differentiable (by simp) τ)
      (.of_forall fun t => (hball _ (hc t)).1) (h.norm_apply (hball _ (hc τ)).1)
  have hn : ∀ᶠ y in 𝓝 0, ‖δ y‖ = 1 := by
    filter_upwards [closedBall_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) one_pos] with y hy
    exact (hball y hy).1
  rw [hhol]
  refine ⟨fun i t h0 hi => ?_, fun s hs h0 hi => ?_⟩
  · obtain ⟨j, u, hj⟩ := h.maps.link i t
    obtain ⟨k, hk, hk'⟩ := h.symm.exists_fderiv_link (i := j) (j := i) (t := u) (s := t)
      (hj ▸ h.left_inv (norm_link i t))
    refine hd.1 j u (h0 ▸ hj) (h.linearIndependent_fderiv (hδ.differentiable (by simp) 0) hn hk
      ?_ hi)
    rw [h0, hj, hk']
  · obtain ⟨u, hu, hj⟩ := h.exists_arc hs
    obtain ⟨k, hk, hk'⟩ := h.symm.exists_fderiv_arc hu (Ioo_subset_Icc_self hs)
      (hj ▸ h.left_inv (norm_toQuaternion _ |>.trans
        (mem_sphere_zero_iff_norm.1 (Γ.arcCoe_mem_sphere s))))
    refine hd.2 u hu (h0 ▸ hj) (h.linearIndependent_fderiv (hδ.differentiable (by simp) 0) hn hk
      ?_ hi)
    rw [h0, hj, hk']

end FurtherProofs.InstantonKnot
