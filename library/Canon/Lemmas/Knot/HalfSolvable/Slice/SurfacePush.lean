/-
Pushing a surface of Euclidean 3-space along a smooth transverse family.
-/
import Canon.Lemmas.Knot.SeifertCollar
import Mathlib.Topology.Separation.Hausdorff

/-!
# Thickening a surface along a transverse family

Let `A ⊆ ℝ³` be flattened by charts and let `H : ℝ³ × ℝ → ℝ³` be smooth with `H (x, 0) = x`, its
velocity `∂ₛ H (p, 0)` transverse to `A`.  Then `(p, s) ↦ H (p, s)` is a local homeomorphism of
`A × ℝ` with `ℝ³` near the zero section, and so an open embedding on a thin slab over every open
part of `A` with compact closure in `A`.

## Main results

* `Knot.exists_openPartialHomeomorph_push`: the local statement.
* `Knot.exists_isOpenEmbedding_push`: the slab, reparametrised by `x ↦ δ x / (1 + |x|)`.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Knot

/-- A continuous strictly increasing squeeze of the line onto a bounded interval is an open
embedding of the line. -/
theorem isOpenEmbedding_mul_div_one_add_abs {δ : ℝ} (hδ : 0 < δ) :
    Topology.IsOpenEmbedding fun x : ℝ => δ * (x / (1 + |x|)) := by
  have hpos : ∀ x : ℝ, 0 < 1 + |x| := fun x => by positivity
  have hc : Continuous fun x : ℝ => δ * (x / (1 + |x|)) :=
    continuous_const.mul (continuous_id.div (continuous_const.add continuous_abs)
      fun x => (hpos x).ne')
  have hm : StrictMono fun x : ℝ => δ * (x / (1 + |x|)) := by
    intro x y hxy
    refine mul_lt_mul_of_pos_left ?_ hδ
    rw [div_lt_div_iff₀ (hpos x) (hpos y)]
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
      simp only [abs_of_nonneg, abs_of_nonpos, hx, hy] <;> nlinarith
  have hr : range (fun x : ℝ => δ * (x / (1 + |x|))) = Ioo (-δ) δ := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      have h1 : |x / (1 + |x|)| < 1 := by
        rw [abs_div, abs_of_pos (hpos x), div_lt_one (hpos x)]
        linarith [abs_nonneg x]
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      have hy : |y| < δ := abs_lt.2 ⟨h1, h2⟩
      have hd : 0 < δ - |y| := by linarith
      refine ⟨y / (δ - |y|), ?_⟩
      simp only [abs_div, abs_of_pos hd]
      field_simp
      ring
  refine ⟨hm.isEmbedding_of_ordConnected (hr ▸ ordConnected_Ioo), ?_⟩
  rw [hr]
  exact isOpen_Ioo

/-- A smooth family starting at the identity, transverse to a surface at a point, gives a local
homeomorphism of the product of the surface and the line with space around that point. -/
theorem exists_openPartialHomeomorph_push {A : Set (EuclideanSpace ℝ (Fin 3))}
    {H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} (hH : ContDiff ℝ ∞ H)
    (hH0 : ∀ x, H (x, 0) = x)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3)))
    {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ φ.source) (hpA : p ∈ A)
    (hA : φ '' (φ.source ∩ A) = φ.target ∩ {y | y 0 = 0})
    (hV : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 = 0 →
      fderiv ℝ φ.symm (φ p) v ≠ fderiv ℝ H (p, 0) (0, 1)) :
    ∃ E : OpenPartialHomeomorph (↥A × ℝ) (EuclideanSpace ℝ (Fin 3)),
      ((⟨p, hpA⟩, 0) : ↥A × ℝ) ∈ E.source ∧
        ∀ z ∈ E.source, E z = H ((z.1 : EuclideanSpace ℝ (Fin 3)), z.2) := by
  classical
  have f1 : ∀ q ∈ φ.source, q ∈ A → φ q 0 = 0 := fun q hq hqA => chart_mem_of_mem hA hq hqA
  have f2 : ∀ y ∈ φ.target, y 0 = 0 → φ.symm y ∈ φ.source ∩ A := by
    intro y hy hy0
    have : y ∈ φ '' (φ.source ∩ A) := by
      rw [hA]
      exact ⟨hy, hy0⟩
    obtain ⟨q, hq, rfl⟩ := this
    rw [φ.left_inv hq.1]
    exact hq
  set y₀ := φ p with hy₀
  have hy00 : y₀ 0 = 0 := f1 p hp hpA
  have hPy : flatProj y₀ = y₀ := flatProj_of_apply_zero hy00
  -- the chart composed with the family
  set K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun y => H (φ.symm (flatProj y), y 0) with hK
  have hsymm : ContDiffAt ℝ ∞ φ.symm (flatProj y₀) := by
    rw [hPy]
    exact (contMDiffOn_symm_of_mem_maximalAtlas hφ).contDiffOn.contDiffAt
      (φ.open_target.mem_nhds (φ.map_source hp))
  have h2 : ContDiffAt ℝ ∞ (fun z => φ.symm (flatProj z)) y₀ :=
    hsymm.comp y₀ flatProj.contDiff.contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => z 0) y₀ :=
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt
  have hKs : ContDiffAt ℝ ∞ K y₀ := hH.contDiffAt.comp y₀ (h2.prodMk h3)
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) × ℝ :=
    ((fderiv ℝ φ.symm y₀).comp flatProj).prod
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) with hL
  have hinner : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => (φ.symm (flatProj z), z 0)) L y₀ := by
    have hA' : HasFDerivAt (fun z => φ.symm (flatProj z))
        ((fderiv ℝ φ.symm y₀).comp flatProj) y₀ := by
      have h := (hsymm.differentiableAt (by simp)).hasFDerivAt.comp y₀ flatProj.hasFDerivAt
      rw [hPy] at h
      exact h
    exact hA'.prodMk
      (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hp0 : φ.symm (flatProj y₀) = p := by rw [hPy, hy₀, φ.left_inv hp]
  set D := fderiv ℝ H (p, 0) with hD
  have hKd : HasFDerivAt K (D.comp L) y₀ := by
    have hHd : HasFDerivAt H D (φ.symm (flatProj y₀), y₀ 0) := by
      rw [hp0, hy00]
      exact (hH.differentiable (by simp) _).hasFDerivAt
    exact hHd.comp y₀ hinner
  have hKstr : HasStrictFDerivAt K (D.comp L) y₀ := by
    have h := hKs.hasStrictFDerivAt (by simp)
    rwa [hKd.fderiv] at h
  -- the differential is injective
  have hDfst : ∀ u : EuclideanSpace ℝ (Fin 3), D (u, 0) = u := by
    intro u
    have h1 : HasFDerivAt (fun x => H (x, (0 : ℝ)))
        (D.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 3)) ℝ)) p :=
      (hH.differentiable (by simp) (p, 0)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p (0 : ℝ))
    have h2 : HasFDerivAt (fun x => H (x, (0 : ℝ)))
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) p := by
      rw [show (fun x => H (x, (0 : ℝ))) = id from funext hH0]
      exact hasFDerivAt_id p
    have := congrArg (fun A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) => A u)
      (h1.unique h2)
    simpa using this
  have hinj : Function.Injective (D.comp L) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    set w := flatProj v with hw
    have hsum : fderiv ℝ φ.symm y₀ w + v 0 • D (0, 1) = 0 := by
      have h1 : L v = (fderiv ℝ φ.symm y₀ w, 0) + v 0 • ((0 : EuclideanSpace ℝ (Fin 3)), (1 : ℝ)) := by
        ext1 <;> simp [hL, hw]
      have h2 := hv
      rw [ContinuousLinearMap.comp_apply, h1, map_add, map_smul, hDfst] at h2
      exact h2
    have hv0 : v 0 = 0 := by
      by_contra hne
      refine hV ((-(v 0)⁻¹) • w) (by simp [hw, flatProj_apply_zero]) ?_
      rw [map_smul, eq_neg_of_add_eq_zero_left hsum, smul_neg, neg_smul, neg_neg, smul_smul,
        inv_mul_cancel₀ hne, one_smul]
    rw [hv0, zero_smul, add_zero] at hsum
    have h4 := fderiv_chart_comp_symm hφ hp w
    rw [← hy₀, hsum, map_zero] at h4
    rw [hw, flatProj_of_apply_zero hv0] at h4
    exact h4.symm
  let A' : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofInjectiveEndo (D.comp L).toLinearMap hinj).toContinuousLinearEquiv
  have hAA' : (A' : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) = D.comp L := by
    ext v : 1
    rfl
  rw [← hAA'] at hKstr
  set e := hKstr.toOpenPartialHomeomorph K with he
  -- the surface times the line in the chart
  set inv : EuclideanSpace ℝ (Fin 3) → ↥A × ℝ := fun y =>
    if h : φ.symm (flatProj y) ∈ A then (⟨φ.symm (flatProj y), h⟩, y 0) else (⟨p, hpA⟩, 0)
    with hinv
  have hinv_mem : ∀ y, flatProj y ∈ φ.target → φ.symm (flatProj y) ∈ φ.source ∩ A := fun y hy =>
    f2 _ hy (flatProj_apply_zero y)
  let κ : OpenPartialHomeomorph (↥A × ℝ) (EuclideanSpace ℝ (Fin 3)) :=
    { toFun := fun z => φ z.1 + z.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
      invFun := inv
      source := {z | (z.1 : EuclideanSpace ℝ (Fin 3)) ∈ φ.source}
      target := flatProj ⁻¹' φ.target
      map_source' := fun z hz => by
        show flatProj _ ∈ φ.target
        rw [flatProj_add_smul (f1 _ hz z.1.2)]
        exact φ.map_source hz
      map_target' := fun y hy => by
        have h := hinv_mem y hy
        simp only [hinv, dif_pos h.2, mem_ofPred_eq]
        exact h.1
      left_inv' := fun z hz => by
        have h0 : φ z.1 0 = 0 := f1 _ hz z.1.2
        have h1 : φ.symm (flatProj (φ z.1 + z.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) =
            z.1 := by
          rw [flatProj_add_smul h0, φ.left_inv hz]
        have hm : φ.symm (flatProj (φ z.1 + z.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) ∈ A := by
          rw [h1]
          exact z.1.2
        show inv (φ z.1 + z.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = z
        simp only [hinv]
        rw [dif_pos hm]
        refine Prod.ext (Subtype.ext h1) ?_
        simp [h0]
      right_inv' := fun y hy => by
        have h := hinv_mem y hy
        simp only [hinv, dif_pos h.2]
        rw [φ.right_inv hy, flatProj_apply]
        abel
      open_source := φ.open_source.preimage (continuous_subtype_val.comp continuous_fst)
      open_target := φ.open_target.preimage flatProj.continuous
      continuousOn_toFun := by
        refine ContinuousOn.add ?_ (by fun_prop)
        exact φ.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
          fun z hz => hz
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have h1 : Continuous fun y : ↥(flatProj ⁻¹' φ.target) => φ.symm (flatProj (y : _)) :=
          φ.continuousOn_symm.comp_continuous
            (flatProj.continuous.comp continuous_subtype_val) fun y => y.2
        have h2 : Continuous fun y : ↥(flatProj ⁻¹' φ.target) =>
            (y : EuclideanSpace ℝ (Fin 3)) 0 := by fun_prop
        refine ((h1.subtype_mk fun y => (hinv_mem _ y.2).2).prodMk h2).congr fun y => ?_
        simp only [domRestrict_apply, hinv, dif_pos (hinv_mem _ y.2).2] }
  refine ⟨κ.trans e, ⟨hp, ?_⟩, fun z hz => ?_⟩
  · show φ p + (0 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ e.source
    rw [zero_smul, add_zero]
    exact hKstr.mem_toOpenPartialHomeomorph_source
  · show K (φ z.1 + z.2 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) = _
    have h0 : φ z.1 0 = 0 := f1 _ hz.1 z.1.2
    simp only [hK, flatProj_add_smul h0, φ.left_inv hz.1]
    congr 2
    simp [h0]

/-- A family that is a local homeomorphism around the compact part `Q` of the zero section gives
open embeddings of thin slabs over the open parts of the surface inside `Q`, missing a closed set
that `Q` misses. -/
theorem exists_isOpenEmbedding_push {A A' Q C : Set (EuclideanSpace ℝ (Fin 3))}
    {H : EuclideanSpace ℝ (Fin 3) × ℝ → EuclideanSpace ℝ (Fin 3)} (hH : Continuous H)
    (hH0 : ∀ x, H (x, 0) = x) (hQ : IsCompact Q) (hQA : Q ⊆ A) (hA'Q : A' ⊆ Q)
    (hA' : IsOpen (Subtype.val ⁻¹' A' : Set ↥A)) (hC : IsClosed C) (hQC : Disjoint Q C)
    (hloc : ∀ (p) (hp : p ∈ A), p ∈ Q →
      ∃ E : OpenPartialHomeomorph (↥A × ℝ) (EuclideanSpace ℝ (Fin 3)),
        ((⟨p, hp⟩, 0) : ↥A × ℝ) ∈ E.source ∧
          ∀ z ∈ E.source, E z = H ((z.1 : EuclideanSpace ℝ (Fin 3)), z.2)) :
    ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ →
      Topology.IsOpenEmbedding (fun z : ↥A' × ℝ =>
          H ((z.1 : EuclideanSpace ℝ (Fin 3)), δ * (z.2 / (1 + |z.2|)))) ∧
        ∀ z : ↥A' × ℝ, H ((z.1 : EuclideanSpace ℝ (Fin 3)), δ * (z.2 / (1 + |z.2|))) ∉ C := by
  set f : ↥A × ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun z => H ((z.1 : EuclideanSpace ℝ (Fin 3)), z.2) with hf
  have hfc : Continuous f := hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  set Q₀ : Set ↥A := Subtype.val ⁻¹' Q with hQ₀
  have hQ₀c : IsCompact Q₀ := by
    refine Subtype.isCompact_iff.2 ?_
    rwa [hQ₀, Subtype.image_preimage_coe, inter_eq_right.2 hQA]
  set s : Set (↥A × ℝ) := Q₀ ×ˢ {0} with hs
  have hsc : IsCompact s := hQ₀c.prod isCompact_singleton
  choose E hEs hE using fun q : ↥Q₀ => hloc q.1 q.1.2 q.2
  have hmem : ∀ z (hz : z ∈ s), z ∈ (E ⟨z.1, hz.1⟩).source := by
    rintro ⟨q, t⟩ ⟨hq, ht⟩
    obtain rfl : t = 0 := ht
    exact hEs ⟨q, hq⟩
  have hinj : InjOn f s := by
    rintro ⟨q, t⟩ ⟨-, ht⟩ ⟨q', t'⟩ ⟨-, ht'⟩ h
    obtain rfl : t = 0 := ht
    obtain rfl : t' = 0 := ht'
    simp only [hf, hH0] at h
    rw [Subtype.ext h]
  obtain ⟨W₀, hW₀, hsW₀, hW₀inj⟩ := hinj.exists_isOpen_superset hsc
    (fun z _ => hfc.continuousAt) fun z hz =>
    ⟨(E ⟨z.1, hz.1⟩).source, (E ⟨z.1, hz.1⟩).open_source.mem_nhds (hmem z hz), fun a ha b hb h =>
      (E ⟨z.1, hz.1⟩).injOn ha hb (by rw [hE _ a ha, hE _ b hb]; exact h)⟩
  set W : Set (↥A × ℝ) := (W₀ ∩ f ⁻¹' Cᶜ) ∩ ⋃ q, (E q).source with hW
  have hWo : IsOpen W := (hW₀.inter (hC.isOpen_compl.preimage hfc)).inter
    (isOpen_iUnion fun q => (E q).open_source)
  have hsW : s ⊆ W := by
    rintro ⟨q, t⟩ hz
    refine ⟨⟨hsW₀ hz, ?_⟩, mem_iUnion.2 ⟨⟨q, hz.1⟩, hmem _ hz⟩⟩
    obtain rfl : t = 0 := hz.2
    show f (q, 0) ∉ C
    simp only [hf, hH0]
    exact disjoint_left.1 hQC hz.1
  obtain ⟨u, v, -, hv, hQu, h0v, huv⟩ := generalized_tube_lemma hQ₀c isCompact_singleton hWo hsW
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨δ₀, hδ₀, fun δ hδ hδle => ?_⟩
  set j : ↥A' × ℝ → ↥A × ℝ :=
    Prod.map (inclusion (hA'Q.trans hQA)) (fun x => δ * (x / (1 + |x|))) with hj
  have hjW : ∀ z, j z ∈ W := by
    intro z
    refine huv ⟨hQu (hA'Q z.1.2), hball ?_⟩
    rw [mem_ball_zero_iff, Real.norm_eq_abs]
    show |δ * (z.2 / (1 + |z.2|))| < δ₀
    have hpos : 0 < 1 + |z.2| := by positivity
    have h1 : |z.2 / (1 + |z.2|)| < 1 := by
      rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
      linarith
    rw [abs_mul, abs_of_pos hδ]
    calc δ * |z.2 / (1 + |z.2|)| < δ * 1 := mul_lt_mul_of_pos_left h1 hδ
      _ ≤ δ₀ := by rwa [mul_one]
  have hje : Topology.IsOpenEmbedding j := by
    refine Topology.IsOpenEmbedding.prodMap ⟨Topology.IsEmbedding.inclusion _, ?_⟩
      (isOpenEmbedding_mul_div_one_add_abs hδ)
    rwa [range_inclusion]
  refine ⟨Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (hfc.comp hje.continuous)
    (fun a b h => hje.injective (hW₀inj (hjW a).1.1 (hjW b).1.1 h)) ?_, fun z => (hjW z).1.2⟩
  intro O hO
  show IsOpen ((f ∘ j) '' O)
  rw [image_comp, isOpen_iff_forall_mem_open]
  rintro _ ⟨z, hz, rfl⟩
  have hzW : z ∈ W := by
    obtain ⟨z', -, rfl⟩ := hz
    exact hjW z'
  obtain ⟨q, hzq⟩ := mem_iUnion.1 hzW.2
  refine ⟨E q '' ((j '' O) ∩ (E q).source), ?_, ?_, ⟨z, ⟨hz, hzq⟩, hE q z hzq⟩⟩
  · rintro _ ⟨y, ⟨hy, hys⟩, rfl⟩
    exact ⟨y, hy, (hE q y hys).symm⟩
  · exact (E q).isOpen_image_of_subset_source ((hje.isOpenMap _ hO).inter (E q).open_source)
      inter_subset_right

end Knot
