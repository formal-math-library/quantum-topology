import Canon.Lemmas.Links.Proofs.Hyperbolic.SlopeLength
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Surgery.Truncation

/-!
# The maximal cusp of the figure-eight knot

`Canon.IsSlopeLength` and `Hyperbolic.CompleteStructure.IsSlopeLength` give the slopes of a boundary
torus the same lengths as long as the translates of the closed horoball do not touch. This file has
an example in which they touch: the horoball of height one for the group of the figure-eight knot.
There every slope has a length in the sense of the first notion, and no circle that represents it
has one in the sense of the second.

The knot exterior is the orbit space of the group without the points above height two. Its interior
is identified with the whole orbit space by stretching the part of the cusp below this height.

## Main results

* `Published.Links.SlopeLength.exists_isEmbeddedCuspNeighborhoods`: cusp neighbourhoods of a
  manifold that is cut off along horospheres.
* `Published.Links.SlopeLength.exists_isSlopeLength_forall_not`: the two notions of length differ on
  the maximal cusp of the figure-eight knot.
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Published.Links.SlopeLength

open Canon Canon.UpperHalfSpace3 Canon.IsHoroballTruncationBy

section Truncation

variable {ι M : Type*} [Finite ι] [TopologicalSpace M]
  {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)} {g : ι → SL(2, ℂ)} {h : ι → ℝ}
  {a b : ι → ℂ} {j : M → MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3} {e : ι → Torus → M}
  {η : ι → ℝ} {E : ι → Torus × ℝ → MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3}

/-- The part of the quotient below the heights of truncation is homeomorphic to the quotient by a
map that moves the points of the cusps above the heights `c` along the cusps. -/
theorem exists_openCore_homeomorph_above (hE : IsCuspEnds g h a b j e η E) {c : ι → ℝ}
    (hc1 : ∀ i, η i < c i) (hc2 : ∀ i, c i < h i) :
    ∃ Φ : openCore h E ≃ₜ MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3,
      ∀ (x : openCore h E) (i : ι) (p : Torus × ℝ), c i < p.2 → x = E i p →
        ∃ t, c i ≤ t ∧ Φ x = E i (p.1, t) := by
  set lo : ι → ℝ → ℝ := fun i => lowerHeight (c i) (h i)
  set up : ι → ℝ → ℝ := fun i => raiseHeight (c i) (h i)
  have hlo : ∀ i t, η i < t → η i < lo i t := fun i t ht => by
    rcases le_total t (c i) with h1 | h1
    · simp only [lo, lowerHeight_of_le (hc2 i) h1]; exact ht
    · exact (hc1 i).trans_le ((lowerHeight_mem (hc2 i) t).2 h1)
  have hup : ∀ i t, η i < t → t < h i → η i < up i t := fun i t ht hth => by
    rcases le_total t (c i) with h1 | h1
    · simp only [up, raiseHeight_of_le (hc2 i) h1]; exact ht
    · exact (hc1 i).trans_le (le_raiseHeight (hc2 i) h1 hth)
  have hinj := hE.isOpenEmbedding.injective
  have hcl : ∀ i, IsClosed (E i '' {p | c i ≤ p.2}) := fun i => hE.isClosed_image i _ (hc1 i)
  have hmaps : ∀ y, changeHeight η E lo y ∈ openCore h E := fun y => by
    by_cases hy : ∃ i p, η i < p.2 ∧ E i p = y
    · obtain ⟨i, p, hp, rfl⟩ := hy
      rw [changeHeight_apply lo hinj hp]
      exact (cuspEnd_mem_openCore_iff hE (p := (p.1, lo i p.2)) (hlo i _ hp)).2
        (lowerHeight_mem (hc2 i) _).1
    · simp only [not_exists, not_and] at hy
      rw [changeHeight_of_notMem lo hy]
      simp only [openCore, mem_compl_iff, mem_iUnion, mem_image, not_exists, not_and]
      exact fun i p hp => hy i p ((hE.eta_lt i).trans_le hp)
  refine ⟨{
    toFun := fun y => changeHeight η E up y
    invFun := fun y => ⟨changeHeight η E lo y, hmaps y⟩
    left_inv := fun ⟨y, hy⟩ => Subtype.ext (changeHeight_comp hinj
      (fun i p hp hpy => hup i _ hp ((cuspEnd_mem_openCore_iff hE hp).1 (hpy.symm ▸ hy)))
      fun i p hp hpy => lowerHeight_raiseHeight (hc2 i)
        ((cuspEnd_mem_openCore_iff hE hp).1 (hpy.symm ▸ hy)))
    right_inv := fun y => changeHeight_comp hinj (fun i p hp _ => hlo i _ hp)
      fun i p _ _ => raiseHeight_lowerHeight (hc2 i) _
    continuous_toFun := (continuousOn_changeHeight hE.isOpenEmbedding hc1 hcl
      (fun i t _ ht => raiseHeight_of_le (hc2 i) ht) (S := openCore h E)
      (fun i p hp hS => continuousAt_raiseHeight (hc2 i) ((cuspEnd_mem_openCore_iff hE hp).1 hS))
      fun i p hp hS => hup i _ hp ((cuspEnd_mem_openCore_iff hE hp).1 hS)).domRestrict
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      rw [← continuousOn_univ]
      exact continuousOn_changeHeight hE.isOpenEmbedding hc1 hcl
        (fun i t _ ht => lowerHeight_of_le (hc2 i) ht)
        (fun i p _ _ => (continuous_lowerHeight (hc2 i)).continuousAt) fun i p hp _ => hlo i _ hp },
    fun x i p hp hx => ⟨up i p.2, le_raiseHeight (hc2 i) hp.le
      ((cuspEnd_mem_openCore_iff hE ((hc1 i).trans hp)).1 (hx ▸ x.2)), ?_⟩⟩
  show changeHeight η E up x = _
  rw [hx, changeHeight_apply up hinj ((hc1 i).trans hp)]

/-- The interior of a truncation is homeomorphic to the quotient by a map that moves the points of
the cusps above the heights `c` along the cusps. -/
theorem exists_interior_homeomorph_above (H : IsHoroballTruncationBy Γ g h a b j e)
    (hE : IsCuspEnds g h a b j e η E) {c : ι → ℝ} (hc1 : ∀ i, η i < c i) (hc2 : ∀ i, c i < h i) :
    ∃ φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3,
      ∀ (x : manifoldInterior 3 M) (i : ι) (p : Torus × ℝ), c i < p.2 → j x = E i p →
        ∃ t, c i ≤ t ∧ φ x = E i (p.1, t) := by
  obtain ⟨d, hds, hdt, hdj⟩ := H.exists_coreInclusion hE
  obtain ⟨-, hint, -⟩ := H.isManifold_and_manifoldInterior_eq hE
  obtain ⟨Φ, hΦ⟩ := exists_openCore_homeomorph_above hE hc1 hc2
  refine ⟨((Homeomorph.setCongr (hint.trans hds.symm)).trans
    (d.toHomeomorphSourceTarget.trans (Homeomorph.setCongr hdt))).trans Φ,
    fun x i p hp hx => hΦ _ i p hp ?_⟩
  show d x = E i p
  rw [hdj, hx]

/-- An element of the group of a truncation without fixed points and of arbitrarily small
displacement keeps a translate of a horoball, if the translates of the horoballs are equal or
disjoint and the horoballs contain those of the truncation in their interiors. -/
theorem exists_image_horoball_eq_of_parabolic (H : IsHoroballTruncationBy Γ g h a b j e)
    {c : ι → ℝ} (hc : ∀ i, c i < h i)
    (hsep : ∀ i k (γ : Γ),
      (((fun p => γ • p) '' Canon.horoball g c i) ∩ Canon.horoball g c k).Nonempty →
        i = k ∧ (fun p => γ • p) '' Canon.horoball g c i = Canon.horoball g c k)
    {γ : Γ} (hγ : ∀ p : Canon.UpperHalfSpace3, γ • p ≠ p)
    (hd : ∀ ε > (0 : ℝ), ∃ p : Canon.UpperHalfSpace3, dist (γ • p) p < ε) :
    ∃ (i : ι) (δ : Γ),
      (fun p => (δ * γ * δ⁻¹) • p) '' Canon.horoball g c i = Canon.horoball g c i := by
  have := H.isUniformizingGroup.properlyDiscontinuous
  have : IsCancelSMul Γ Canon.UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 H.isUniformizingGroup.eq_one_of_smul_eq
  have hcov : IsQuotientCoveringMap H.proj Γ :=
    isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
  obtain ⟨K, hK, hKp⟩ := H.exists_isCompact_forall_exists_smul_mem
  choose U hU hUd using hcov.disjoint
  obtain ⟨r, hr, hrU⟩ := lebesgue_number_lemma_of_metric hK (c := fun p => interior (U p))
    (fun p => isOpen_interior) fun p _ => mem_iUnion.2 ⟨p, mem_interior_iff_mem_nhds.2 (hU p)⟩
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ i, Real.exp ε * c i < h i := Filter.eventually_all.2 fun i =>
    (ContinuousAt.eventually_lt (f := fun ε => Real.exp ε * c i) (by fun_prop) continuousAt_const
      (by simpa using hc i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0, hεr⟩ := (hev.and (Ioo_mem_nhdsGT hr)).exists
  obtain ⟨p, hp⟩ := hd ε hε0
  have hconj : ∀ δ : Γ, dist ((δ * γ * δ⁻¹) • δ • p) (δ • p) < ε := fun δ => by
    rw [mul_smul, inv_smul_smul, mul_smul]
    exact (dist_isometry_smul _ _ _).trans_lt hp
  by_cases hpj : H.proj p ∈ range j
  · obtain ⟨δ, hδ⟩ := hKp p hpj
    obtain ⟨q, hq⟩ := hrU _ hδ
    have h1 := hUd q (δ * γ * δ⁻¹) ⟨(δ * γ * δ⁻¹) • δ • p,
      ⟨_, interior_subset (hq (Metric.mem_ball_self hr)), rfl⟩,
      interior_subset (hq ((hconj δ).trans hεr))⟩
    rw [mul_inv_eq_one, mul_eq_left] at h1
    exact absurd (by rw [h1, one_smul]) (hγ p)
  · rw [H.proj_mem_range_iff] at hpj
    push Not at hpj
    obtain ⟨i, δ, hδ⟩ := hpj
    refine ⟨i, δ, (hsep i i (δ * γ * δ⁻¹) ⟨(δ * γ * δ⁻¹) • δ • p, ⟨_, ?_, rfl⟩, ?_⟩).2⟩
    · rw [mem_horoball] at hδ ⊢
      exact (hc i).trans hδ
    · rw [mem_horoball] at hδ ⊢
      have h1 := height_le_exp_dist ((g i)⁻¹ • (δ * γ * δ⁻¹) • δ • p) ((g i)⁻¹ • δ • p)
      rw [dist_smul] at h1
      have h2 := h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hconj δ).le)
        (UpperHalfSpace3.height_pos _).le)
      exact lt_of_mul_lt_mul_left ((hε i).trans (hδ.trans_le h2)) (Real.exp_pos ε).le

/-- **A truncation has embedded cusp neighbourhoods**: all horoballs with equal or disjoint
translates that contain the horoballs of the truncation in their interiors. -/
theorem exists_isEmbeddedCuspNeighborhoods (H : IsHoroballTruncationBy Γ g h a b j e)
    {c : ι → ℝ} (hc0 : ∀ i, 0 < c i) (hc : ∀ i, c i < h i)
    (hsep : ∀ i k (γ : Γ),
      (((fun p => γ • p) '' Canon.horoball g c i) ∩ Canon.horoball g c k).Nonempty →
        i = k ∧ (fun p => γ • p) '' Canon.horoball g c i = Canon.horoball g c k) :
    ∃ φ : manifoldInterior 3 M ≃ₜ MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3,
      IsEmbeddedCuspNeighborhoods e φ (Canon.horoball g c) := by
  obtain ⟨η, E, hE⟩ := H.exists_cuspEnds
  obtain ⟨hM, hint, hbd⟩ := H.isManifold_and_manifoldInterior_eq hE
  set t : ι → ℝ := fun i => (max (η i) (c i) + h i) / 2 with ht
  have ht1 : ∀ i, η i < t i := fun i => by
    have := le_max_left (η i) (c i)
    have := max_lt (hE.eta_lt i) (hc i)
    simp only [ht]
    linarith
  have ht2 : ∀ i, t i < h i := fun i => by
    have := max_lt (hE.eta_lt i) (hc i)
    simp only [ht]
    linarith
  have ht3 : ∀ i, c i < t i := fun i => by
    have := le_max_right (η i) (c i)
    have := max_lt (hE.eta_lt i) (hc i)
    simp only [ht]
    linarith
  obtain ⟨φ, hφ⟩ := exists_interior_homeomorph_above H hE ht1 ht2
  refine ⟨φ, hM, rfl, ⟨H.isUniformizingGroup.properlyDiscontinuous,
    H.isUniformizingGroup.eq_one_of_smul_eq, ⟨φ⟩⟩, H.isEmbedding_torus, hbd,
    fun i => ⟨g i, c i, hc0 i, rfl⟩, hsep, fun i => ?_, fun γ hγ hd =>
      exists_image_horoball_eq_of_parabolic H hc hsep hγ hd⟩
  have hopen : IsOpen (E i '' {p | t i < p.2}) := by
    have h1 := (hE.isOpenEmbedding.isOpenMap.comp isOpenMap_sigmaMk)
      {p : {p : Torus × ℝ // η i < p.2} | t i < p.1.2} (isOpen_lt continuous_const (by fun_prop))
    convert h1 using 1
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, (ht1 i).trans hp⟩, hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp, rfl⟩
  refine Filter.mem_of_superset ((hopen.preimage H.isEmbedding.continuous).mem_nhdsSet.2 ?_) ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨(z, h i), ht2 i, (hE.apply_torus i z).symm⟩
  · rintro x ⟨⟨z, s⟩, hs, hx⟩
    have hsh : s ≤ h i := by
      have h1 : j x ∈ range j := ⟨x, rfl⟩
      rw [hE.range_eq, mem_compl_iff, mem_iUnion, not_exists] at h1
      exact not_lt.1 fun hlt => h1 i ⟨_, hlt, hx⟩
    rcases hsh.eq_or_lt with rfl | hlt
    · exact .inl ⟨z, H.isEmbedding.injective ((hE.apply_torus i z).trans hx)⟩
    · have hxi : x ∈ manifoldInterior 3 M := by
        rw [hint, mem_preimage, ← hx]
        exact (cuspEnd_mem_openCore_iff hE ((ht1 i).trans hs)).2 hlt
      obtain ⟨u, hu, hφu⟩ := hφ ⟨x, hxi⟩ i (z, s) hs hx.symm
      obtain ⟨v, rfl⟩ := Gaussian.isOpenQuotientMap_torusExp.surjective z
      refine .inr ⟨⟨x, hxi⟩, ?_, rfl⟩
      rw [mem_preimage, hφu]
      have hu0 : 0 < u := (hc0 i).trans ((ht3 i).trans_le hu)
      exact ⟨g i • ⟨v.1 * a i + v.2 * b i, u, hu0⟩, ⟨_, (ht3 i).trans_le hu, rfl⟩,
        (hE.apply_eq i v.1 v.2 ⟨v.1 * a i + v.2 * b i, u, hu0⟩ ((ht1 i).trans_le hu) rfl).symm⟩

end Truncation

section FigureEight

open FigureEight FigureEight.Surgery

/-- The horoball of height one about infinity, for the one cusp of the figure-eight knot. -/
def maximalHoroball : Unit → Set Canon.UpperHalfSpace3 :=
  Canon.horoball (fun _ => 1) fun _ => 1

/-- The points of the horoball of height one. -/
theorem mem_maximalHoroball {p : Canon.UpperHalfSpace3} :
    p ∈ maximalHoroball () ↔ 1 < p.height := by
  rw [maximalHoroball, mem_horoball, inv_one, one_smul]

/-- The closure of the horoball of height one. -/
theorem mem_closure_maximalHoroball {p : Canon.UpperHalfSpace3} :
    p ∈ closure (maximalHoroball ()) ↔ 1 ≤ p.height := by
  constructor
  · intro h
    exact closure_minimal (fun q hq => (mem_maximalHoroball.1 hq).le)
      (isClosed_le continuous_const continuous_height) h
  · intro h
    let q : ℝ → Canon.UpperHalfSpace3 := fun s =>
      ⟨p.base, p.height * Real.exp s, mul_pos p.height_pos (Real.exp_pos s)⟩
    have hq : Filter.Tendsto q (𝓝[>] 0) (𝓝 p) := by
      have h1 : Continuous q := continuous_mk continuous_const (by fun_prop) _
      have h2 : q 0 = p := UpperHalfSpace3.ext rfl (by simp [q])
      exact h2 ▸ (h1.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hq (eventually_mem_nhdsWithin.mono fun s hs =>
      mem_maximalHoroball.2 ?_)
    exact h.trans_lt (lt_mul_of_one_lt_right p.height_pos (Real.one_lt_exp_iff.2 hs))

/-- The figure-eight knot complement has embedded cusp neighbourhoods given by the horoball of
height one. -/
theorem exists_isEmbeddedCuspNeighborhoods_maximalHoroball :
    ∃ φ : manifoldInterior 3 truncatedCore ≃ₜ
      MulAction.orbitRel.Quotient figureEightGroup Canon.UpperHalfSpace3,
      IsEmbeddedCuspNeighborhoods (fun _ : Unit => cuspTorus) φ maximalHoroball :=
  exists_isEmbeddedCuspNeighborhoods isHoroballTruncationBy_truncatedCore (fun _ => one_pos)
    (fun _ => one_lt_two) fun _ _ γ => by
      rintro ⟨_, ⟨p, hp, rfl⟩, hγp⟩
      have hh := height_smul_of_high (mem_maximalHoroball.1 hp) (mem_maximalHoroball.1 hγp)
      refine ⟨rfl, Subset.antisymm ?_ fun q hq => ⟨γ⁻¹ • q, ?_, smul_inv_smul _ _⟩⟩
      · rintro _ ⟨q, hq, rfl⟩
        exact mem_maximalHoroball.2 ((mem_maximalHoroball.1 hq).trans_eq (hh q).symm)
      · refine mem_maximalHoroball.2 ((mem_maximalHoroball.1 hq).trans_eq ?_)
        rw [← hh (γ⁻¹ • q), smul_inv_smul]

/-- Two translates of the closed horoball of height one touch. -/
theorem not_translatesApart_maximalHoroball :
    ¬ TranslatesApart figureEightGroup (maximalHoroball ()) := by
  intro h
  let γ : figureEightGroup :=
    ⟨toIsometry secondMeridian, Subgroup.subset_closure (mem_insert_of_mem _ rfl)⟩
  -- the translation inverts the heights over the point `z`
  obtain ⟨z, hz⟩ : ∃ z : ℂ, ∀ t ht, (γ • (⟨z, t, ht⟩ : Canon.UpperHalfSpace3)).height = t⁻¹ := by
    have hc : Complex.normSq (EisensteinInt.toComplex ⟨0, -1⟩) = 1 := by
      rw [EisensteinInt.normSq_toComplex]
      simp [EisensteinInt.norm]
    have hc0 : EisensteinInt.toComplex ⟨0, -1⟩ ≠ 0 := fun h0 => by simp [h0] at hc
    refine ⟨-(EisensteinInt.toComplex ⟨0, -1⟩)⁻¹, fun t ht => ?_⟩
    show t / heightFactor _ (EisensteinInt.toSL secondMeridian) = t⁻¹
    rw [heightFactor, EisensteinInt.toSL_apply, EisensteinInt.toSL_apply]
    have ht2 : t / t ^ 2 = t⁻¹ := by field_simp
    simpa [secondMeridian, hc, hc0] using ht2
  rcases h γ with h | h
  · have h1 : γ • (⟨z, 2, two_pos⟩ : Canon.UpperHalfSpace3) ∈ closure (maximalHoroball ()) :=
      h ▸ mem_image_of_mem _ (mem_closure_maximalHoroball.2 one_le_two)
    rw [mem_closure_maximalHoroball, hz] at h1
    norm_num at h1
  · refine disjoint_left.1 h (mem_image_of_mem (γ • ·)
      (mem_closure_maximalHoroball.2 (le_refl (⟨z, 1, one_pos⟩ : Canon.UpperHalfSpace3).height))) ?_
    rw [mem_closure_maximalHoroball, hz, inv_one]

/-- **The notions differ on the maximal cusp of the figure-eight knot.** Every slope of the boundary
torus has a length in the sense of `Canon.IsSlopeLength`, and no circle that represents it has a
length in the sense of `Hyperbolic.CompleteStructure.IsSlopeLength`. -/
theorem exists_isSlopeLength_forall_not :
    ∃ (φ : manifoldInterior 3 truncatedCore ≃ₜ
        MulAction.orbitRel.Quotient figureEightGroup Canon.UpperHalfSpace3)
      (h : IsEmbeddedCuspNeighborhoods (fun _ : Unit => cuspTorus) φ maximalHoroball),
      ∀ [ChartedSpace (EuclideanHalfSpace 3) truncatedCore] {s : Slope} {c : C(Circle, Torus)},
        IsEmbedding c → s.IsRepresentedBy (range c) →
          (∃ ℓ, Canon.IsSlopeLength (fun _ : Unit => cuspTorus) φ maximalHoroball () s ℓ) ∧
            ∀ ℓ, ¬ (completeStructure h.isUniformizingGroup φ).IsSlopeLength
              (closedCusp φ (maximalHoroball ())) Subtype.val (fun u => cuspTorus (c u)) ℓ := by
  obtain ⟨φ, h⟩ := exists_isEmbeddedCuspNeighborhoods_maximalHoroball
  exact ⟨φ, h, fun hc hs => ⟨(exists_isSlopeLength h () hc hs).imp fun ℓ hℓ => hℓ.1, fun ℓ hℓ =>
    not_translatesApart_maximalHoroball ((isSlopeLength_iff h () hc hs ℓ).1 hℓ).2⟩⟩

end FigureEight

end Published.Links.SlopeLength
