/-
The truncation of an oriented cusped hyperbolic 3-manifold is a smooth manifold with boundary.
-/
import Canon.Lemmas.Checks.CuspTruncation
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.OrientedQuotient
import Canon.Lemmas.Hyperbolic.PicardCuspBasis
import Canon.Lemmas.Manifold.Subdomain
import Canon.Manifold.Orientation.Pullback
import Canon.Manifold3.BoundaryTori

/-!
# The truncation as a smooth manifold with boundary

## Main results

* `Published2.Cusp.exists_manifold_truncation`: the truncation of an oriented cusped hyperbolic
  3-manifold is an orientable smooth manifold bounded by the horospherical tori.
* `Published2.Cusp.exists_boundaryTori_truncation`: it is compact, the horospherical tori are
  boundary tori, and its interior carries a complete hyperbolic structure of finite volume.
-/

open Set Topology Hyperbolic Hyperbolic.CoordinateModels Hyperbolic.UpperHalfSpace
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace Published2.Cusp

/-- The change from the coordinates `(-log t, x, y)`, in which minus the logarithm of the height `t`
comes first, to the coordinates `(x, y, log t)`. -/
def heightFirst : EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun u := WithLp.toLp 2 ![u 1, u 2, -u 0]
  invFun u := WithLp.toLp 2 ![-u 2, u 0, u 1]
  left_inv u := by
    ext i
    fin_cases i <;> simp
  right_inv u := by
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := by
    refine ContDiff.contMDiff (contDiff_piLp 2 |>.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  contMDiff_invFun := by
    refine ContDiff.contMDiff (contDiff_piLp 2 |>.2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The coordinates after the exchange. -/
theorem heightFirst_apply (u : EuclideanSpace ℝ (Fin 3)) :
    heightFirst u = WithLp.toLp 2 ![u 1, u 2, -u 0] := rfl

/-- An isometry of hyperbolic space in the coordinates `(x, y, log t)`. -/
def logConj (γ : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    EuclideanSpace ℝ (Fin 3) ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) where
  toFun u := logChartHomeomorph.symm (γ (logChart u))
  invFun u := logChartHomeomorph.symm (γ.symm (logChart u))
  left_inv u := by
    show logChartHomeomorph.symm (γ.symm (logChartHomeomorph (logChartHomeomorph.symm _))) = u
    rw [Homeomorph.apply_symm_apply, γ.symm_apply_apply]
    exact logChartHomeomorph.symm_apply_apply u
  right_inv u := by
    show logChartHomeomorph.symm (γ (logChartHomeomorph (logChartHomeomorph.symm _))) = u
    rw [Homeomorph.apply_symm_apply, γ.apply_symm_apply]
    exact logChartHomeomorph.symm_apply_apply u
  contMDiff_toFun := (contDiff_logChart_conj γ).contMDiff
  contMDiff_invFun := (contDiff_logChart_conj γ.symm).contMDiff

variable {X : Type*} [TopologicalSpace X]

/-- An oriented hyperbolic manifold has an oriented smooth structure for which the projection from
hyperbolic space is a local diffeomorphism. -/
theorem exists_isLocalDiffeomorph (S : CompleteStructure X) (hS : S.IsOriented) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X) (_ : IsManifold (𝓡 3) ∞ X),
      Nonempty (Manifold.Orientation (𝓡 3) X) ∧
        IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x => S.proj (logChart x) := by
  let f : EuclideanSpace ℝ (Fin 3) → X := fun x => S.proj (logChart x)
  have hf : IsLocalHomeomorph f :=
    S.proj_isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph.comp
      logChartHomeomorph.isLocalHomeomorph
  have hsurj : Function.Surjective f :=
    S.proj_isQuotientCoveringMap.surjective.comp logChartHomeomorph.surjective
  have hg := Function.rightInverse_surjInv hsurj
  have hdeck (x y) (h : f x = f y) : ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ φ x = y ∧ (∀ᶠ z in 𝓝 x, f (φ z) = f z) ∧
        (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3) φ x := by
    obtain ⟨γ, hγ, e⟩ := S.proj_eq_iff_exists_mem.1 h
    obtain ⟨A, rfl⟩ := hS hγ
    refine ⟨logConj (moebius A), (logConj _).contMDiff.contMDiffAt, ?_,
      Filter.Eventually.of_forall fun z => ?_, preservesAt_moebius_logChart A x⟩
    · exact (congrArg logChartHomeomorph.symm e).trans (logChartHomeomorph.symm_apply_apply y)
    · exact (congrArg S.proj (logChartHomeomorph.apply_symm_apply _)).trans
        (S.proj_apply_of_mem hγ _)
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 3)) X := hf.chartedSpaceOfRightInverse hg
  have hdeck' (x y) (h : f x = f y) : ∃ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ φ x ∧ φ x = y ∧ ∀ᶠ z in 𝓝 x, f (φ z) = f z :=
    (hdeck x y h).imp fun φ hφ => ⟨hφ.1, hφ.2.1, hφ.2.2.1⟩
  have hm : IsManifold (𝓡 3) ∞ X := hf.isManifold_of_chartedSpaceOfRightInverse hg rfl hdeck'
  have hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f :=
    hf.isLocalDiffeomorph_of_chartedSpaceOfRightInverse hg rfl hdeck'
  obtain ⟨o, -⟩ :=
    (Manifold.Orientation.euclidean 3).existsUnique_preserves_of_isLocalDiffeomorph
      (by exact_mod_cast le_top) hl hsurj fun x y h => (hdeck x y h).imp fun φ hφ =>
        ⟨hφ.2.1, hφ.2.2.1, hφ.1.mdifferentiableAt (by simp), hφ.2.2.2⟩
  exact ⟨cs, hm, ⟨o⟩, hl⟩

variable {S : CompleteStructure X} {k : ℕ} {B : S.CuspBasis k}
  {g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ}

/-- Near the tori that bound it, the truncation consists of the points of height at most one. -/
theorem exists_forall_proj_mem_truncation_iff (hg : B.IsHoroballSystem g) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ ∀ (i : Fin k) (q : UpperHalfSpace), c < q.t →
      (S.proj (g i • q) ∈ S.truncation hg ↔ q.t ≤ 1) := by
  obtain ⟨c, hc, hc1, hg'⟩ := Checks.exists_lt_one_isHoroballSystem hg
  refine ⟨c, hc, hc1, fun i q hq => ⟨fun h => le_of_not_gt fun h1 => h ?_, fun h1 h => ?_⟩⟩
  · exact mem_iUnion.2 ⟨i, _, ⟨q, h1, rfl⟩, rfl⟩
  · obtain ⟨j, _, ⟨r, hr, rfl⟩, hrq⟩ := mem_iUnion.1 h
    obtain ⟨γ, hγ, hγq⟩ := S.proj_eq_iff_exists_mem.1 hrq.symm
    have hqc : g i • q ∈ closedHoroball (g i * dilationMatrix c hc) := by
      rw [closedHoroball_mul_dilationMatrix]
      exact ⟨q, hq.le, rfl⟩
    have hrc : g j • r ∈ closedHoroball (g j * dilationMatrix c hc) := by
      rw [closedHoroball_mul_dilationMatrix]
      exact ⟨r, (hc1.trans hr).le, rfl⟩
    obtain ⟨rfl, hγ'⟩ := hg'.2.1 i j γ hγ ⟨g j • r, ⟨_, hqc, hγq⟩, hrc⟩
    obtain ⟨a, b, -, ha, hb⟩ := hg.1 i
    have ht := inv_smul_apply_t_of_mem_closure ha hb hγ' q
    rw [hγq, inv_smul_smul] at ht
    exact absurd (ht.symm ▸ h1) (not_le.2 hr)

/-- The horospherical tori lie in the truncation. -/
theorem horotorus_subset_truncation (hg : B.IsHoroballSystem g) (i : Fin k) :
    S.horotorus hg i ⊆ S.truncation hg := by
  obtain ⟨c, -, hc1, hK⟩ := exists_forall_proj_mem_truncation_iff hg
  rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
  have hp' : p.t = 1 := hp
  exact (hK i p (hp'.symm ▸ hc1)).2 hp'.le

/-- A chart that flattens the truncation at a point of a torus that bounds it. -/
theorem exists_subdomainChart [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
    (hl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x => S.proj (logChart x))
    (hg : B.IsHoroballSystem g) (i : Fin k) {p : UpperHalfSpace} (hp : p.t = 1) :
    ∃ c : Manifold.SubdomainChart 3 (S.truncation hg), S.proj (g i • p) ∈ c.toFlat.source ∧
      c.toFlat (S.proj (g i • p)) 0 = 0 := by
  obtain ⟨c, hc, hc1, hK⟩ := exists_forall_proj_mem_truncation_iff hg
  let q (u : EuclideanSpace ℝ (Fin 3)) : UpperHalfSpace := logChart (heightFirst u)
  have hqt (u) : (q u).t = Real.exp (-u 0) := by simp [q, logChart, heightFirst_apply]
  let Ψ := heightFirst.trans (logConj (moebius (g i)))
  have hF (u) : S.proj (logChart (Ψ u)) = S.proj (g i • q u) :=
    congrArg S.proj (logChartHomeomorph.apply_symm_apply _)
  set u₀ := heightFirst.symm (logChartHomeomorph.symm p) with hu₀
  have hq₀ : q u₀ = p :=
    (congrArg logChart (heightFirst.apply_symm_apply _)).trans
      (logChartHomeomorph.apply_symm_apply p)
  have h₀ : u₀ 0 = 0 := by
    have := hqt u₀
    rw [hq₀, hp] at this
    simpa using (Real.exp_eq_one_iff _).1 this.symm
  obtain ⟨Φ, hu, hΦ⟩ := (Ψ.isLocalDiffeomorph u₀).comp (𝓡 3) X (hl (Ψ u₀))
  let O : Set (EuclideanSpace ℝ (Fin 3)) := {u | u 0 < -Real.log c}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hu₀O : u₀ ∈ O := by
    show u₀ 0 < -Real.log c
    rw [h₀, neg_pos]
    exact Real.log_neg hc hc1
  let e := Φ.toOpenPartialHomeomorph.restrOpen O hO
  have he (u) (hu : u ∈ e.source) : e u = S.proj (g i • q u) := by
    rw [← hF]
    exact (hΦ hu.1).symm
  have hmem : S.proj (g i • p) = e u₀ := by rw [he u₀ ⟨hu, hu₀O⟩, hq₀]
  refine ⟨⟨e.symm, Φ.contMDiffOn_invFun.mono inter_subset_left,
    Φ.contMDiffOn_toFun.mono inter_subset_left, fun x hx => ?_⟩, ?_, ?_⟩
  · have hs : e.symm x ∈ e.source := e.map_target hx
    have hx' : x = S.proj (g i • q (e.symm x)) := by rw [← he _ hs, e.right_inv hx]
    have ht : c < (q (e.symm x)).t := by
      rw [hqt, ← Real.log_lt_iff_lt_exp hc]
      exact lt_neg.1 hs.2
    conv_lhs => rw [hx']
    rw [hK i _ ht, hqt, Real.exp_le_one_iff, neg_nonpos]
  · rw [hmem]
    exact e.map_source ⟨hu, hu₀O⟩
  · rw [hmem]
    exact (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => u 0) (e.left_inv ⟨hu, hu₀O⟩)).trans h₀

/-- The closed horoballs of a horoball system have closed images. -/
theorem isClosed_image_closedHoroball (hg : B.IsHoroballSystem g) (i : Fin k) :
    IsClosed (S.proj '' closedHoroball (g i)) := by
  obtain ⟨chart, -, hchart⟩ := hg.exists_charts_forall
  have h := hchart i univ
  simp only [mem_univ, ofPred_true, image_univ, and_true] at h
  exact h ▸ (chart i).isClosedEmbedding.isClosed_range

/-- A point of the truncation that is on none of the tori is an interior point. -/
theorem mem_interior_truncation (hg : B.IsHoroballSystem g) {x : X} (hx : x ∈ S.truncation hg)
    (h : ∀ i, x ∉ S.horotorus hg i) : x ∈ interior (S.truncation hg) := by
  refine mem_interior.2 ⟨(⋃ i, S.proj '' closedHoroball (g i))ᶜ, compl_subset_compl.2
    (iUnion_mono fun i => image_mono (image_mono fun p (hp : 1 < p.t) => hp.le)),
    (isClosed_iUnion_of_finite fun i => isClosed_image_closedHoroball hg i).isOpen_compl,
    fun hx' => ?_⟩
  obtain ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩ := mem_iUnion.1 hx'
  rcases le_iff_eq_or_lt.1 (mem_ofPred_eq ▸ hp) with hp | hp
  · exact h i ⟨_, ⟨p, hp.symm, rfl⟩, rfl⟩
  · exact hx (mem_iUnion.2 ⟨i, _, ⟨p, hp, rfl⟩, rfl⟩)

/-- **The smooth truncation.** The truncation of an oriented cusped hyperbolic 3-manifold is an
orientable smooth manifold with boundary. Its boundary consists of the horospherical tori, and its
interior is the topological one. -/
theorem exists_manifold_truncation (hS : S.IsOriented) (hg : B.IsHoroballSystem g) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (S.truncation hg))
      (_ : IsManifold (𝓡∂ 3) ∞ (S.truncation hg)),
      Manifold.IsOrientableB (𝓡∂ 3) (S.truncation hg) ∧
        (𝓡∂ 3).boundary (S.truncation hg) =
          {x : S.truncation hg | ∃ i, (x : X) ∈ S.horotorus hg i} ∧
        (𝓡∂ 3).interior (S.truncation hg) =
          {x : S.truncation hg | (x : X) ∈ interior (S.truncation hg)} := by
  obtain ⟨_, _, ⟨o⟩, hl⟩ := exists_isLocalDiffeomorph S hS
  have hc (x : S.truncation hg) :
      ∃ c : Manifold.SubdomainChart 3 (S.truncation hg), (x : X) ∈ c.toFlat.source := by
    by_cases h : ∃ i, (x : X) ∈ S.horotorus hg i
    · obtain ⟨i, _, ⟨p, hp, rfl⟩, hx⟩ := h
      obtain ⟨c, hc, -⟩ := exists_subdomainChart hl hg i hp
      exact ⟨c, hx ▸ hc⟩
    · exact Manifold.SubdomainChart.exists_of_mem_interior
        (mem_interior_truncation hg x.2 (not_exists.1 h))
  let _ := Manifold.SubdomainChart.chartedSpace hc
  have := Manifold.SubdomainChart.isManifold hc
  refine ⟨inferInstance, this, ⟨o.comap Subtype.val
    ((Manifold.SubdomainChart.contMDiff_val hc).of_le (by simp))
    (Manifold.SubdomainChart.bijective_mfderiv_val hc)⟩, ?_⟩
  have hb : (𝓡∂ 3).boundary (S.truncation hg) =
      {x : S.truncation hg | ∃ i, (x : X) ∈ S.horotorus hg i} := by
    refine Set.ext fun x => ⟨fun hx => ?_, ?_⟩
    · by_contra h
      exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1
        (Manifold.SubdomainChart.isInteriorPoint_of_mem_interior hc
          (mem_interior_truncation hg x.2 (not_exists.1 h))) hx
    · rintro ⟨i, _, ⟨p, hp, rfl⟩, hx⟩
      obtain ⟨c, hc', h0⟩ := exists_subdomainChart hl hg i hp
      exact (Manifold.SubdomainChart.isBoundaryPoint_iff hc c x (hx ▸ hc')).2 (hx ▸ h0)
  refine ⟨hb, Set.ext fun x => ⟨fun hx => mem_interior_truncation hg x.2 (not_exists.1 fun h =>
    ?_), fun hx => Manifold.SubdomainChart.isInteriorPoint_of_mem_interior hc hx⟩⟩
  exact ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint x).1 hx (hb.ge h)

/-- The truncation of an oriented cusped hyperbolic 3-manifold is compact and bounded by the
horospherical tori, and its interior carries a complete hyperbolic structure of finite volume. -/
theorem exists_boundaryTori_truncation (hS : S.IsOriented) (hg : B.IsHoroballSystem g) :
    ∃ (_ : ChartedSpace (EuclideanHalfSpace 3) (S.truncation hg))
      (_ : IsManifold (𝓡∂ 3) ∞ (S.truncation hg))
      (T : Manifold3.BoundaryTori (S.truncation hg) k),
      Manifold.IsOrientableB (𝓡∂ 3) (S.truncation hg) ∧
        (∀ i, Subtype.val '' range (T.torus i) = S.horotorus hg i) ∧
        T2Space (S.truncation hg) ∧ CompactSpace (S.truncation hg) ∧
        ∃ R : CompleteStructure ((𝓡∂ 3).interior (S.truncation hg)), R.volume < ⊤ := by
  obtain ⟨_, hm, hor, hb, hi⟩ := exists_manifold_truncation hS hg
  obtain ⟨chart, hdisj, hlevel⟩ := hg.exists_charts_forall
  have htor (i) : S.horotorus hg i = (chart i).E '' {q | (q.2.2 : ℝ) = 1} :=
    S.proj_image_horosphere hlevel i
  have hc (i) : IsClosedEmbedding fun p : Circle × Circle =>
      (chart i).E (p.1, p.2, ⟨1, self_mem_Ici⟩) := by
    refine (chart i).isClosedEmbedding.comp (Continuous.isClosedEmbedding (by fun_prop) ?_)
    intro p q h
    simpa [Prod.ext_iff] using h
  have hr (i) : range (fun p : Circle × Circle => (chart i).E (p.1, p.2, ⟨1, self_mem_Ici⟩)) =
      S.horotorus hg i := by
    rw [htor]
    refine Subset.antisymm (range_subset_iff.2 fun p => ⟨_, rfl, rfl⟩) ?_
    rintro _ ⟨⟨u, v, t⟩, ht, rfl⟩
    exact ⟨(u, v), congrArg (fun s => (chart i).E (u, v, s)) (Subtype.ext ht.symm)⟩
  let t (i : Fin k) (p : Circle × Circle) : S.truncation hg :=
    ⟨(chart i).E (p.1, p.2, ⟨1, self_mem_Ici⟩),
      horotorus_subset_truncation hg i ((hr i).subset (mem_range_self p))⟩
  have ht (i) : Subtype.val '' range (t i) = S.horotorus hg i := by
    rw [← range_comp, ← hr]
    rfl
  have := S.t2Space_and_secondCountableTopology.1
  obtain ⟨e⟩ := Checks.nonempty_homeomorph_interior_truncation hg
  refine ⟨inferInstance, hm, ⟨t, fun i => ?_, fun i j hij => ?_, ?_⟩, hor, ht, inferInstance, ?_,
    ?_⟩
  · exact .of_comp ((hc i).continuous.subtype_mk _) continuous_subtype_val (hc i).isEmbedding
  · refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact disjoint_left.1 (hdisj hij) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hq⟩
  · rw [hb]
    refine Set.ext fun x => mem_iUnion.trans (exists_congr fun i => ?_)
    rw [← ht i]
    exact (Subtype.val_injective.mem_set_image).symm
  · exact isCompact_iff_compactSpace.1 (S.isCompact_compl_iUnion_proj_image
      (fun i => isOpen_horoball (g i)) hg.2.2.choose_spec.1 hg.2.2.choose_spec.2)
  · let f : (𝓡∂ 3).interior (S.truncation hg) ≃ₜ interior (S.truncation hg) :=
      { toFun := fun x => ⟨x.1.1, hi.subset x.2⟩
        invFun := fun y => ⟨⟨y.1, interior_subset y.2⟩, hi.superset y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    obtain ⟨g', a, b, hab, hm', hl, -, K, hK, hcov⟩ := B.isCuspBasis
    exact ⟨S.transport (f.trans e.symm),
      S.volume_lt_top_of_cusps g' a b B.meridian B.longitude hab hm' hl hK hcov⟩

/-- The orbit space of a congruence subgroup of the Picard group is an oriented hyperbolic
3-manifold with disjoint horoball neighbourhoods of its six cusps. -/
theorem exists_isHoroballSystem_picardModel :
    picardModel.IsOriented ∧ ∃ (B : picardModel.CuspBasis 6)
      (g : Fin 6 → Matrix.SpecialLinearGroup (Fin 2) ℂ), B.IsHoroballSystem g := by
  refine ⟨fun γ hγ => ?_, ⟨Picard.isomMeridian, Picard.isomLongitude, Picard.exists_cusp_data⟩, ?_⟩
  · obtain ⟨A, -, rfl⟩ := (Picard.mem_isomGamma_iff γ).1 hγ
    exact ⟨_, rfl⟩
  · obtain ⟨g, a, b, hab, hm, hl, hsep, K, hK, hcov⟩ := Picard.exists_cusp_data
    exact ⟨_, picardModel.closed_cusps_mul_dilationMatrix hab hm hl hsep hK hcov (fun _ => 2)
      fun _ => one_lt_two⟩

end Published2.Cusp
