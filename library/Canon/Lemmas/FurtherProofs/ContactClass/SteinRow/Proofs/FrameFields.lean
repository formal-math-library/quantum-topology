/-
The fields of a generator of the wound family and of the one of the cores below it.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Generators
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Fields.Proofs.FillingTunnels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.FrameTunnels
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.FrameBands
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.RadiusArc

/-!
# The fields of two generators of a frame

The manifold of a surgery on a binding and that of the binding share the exterior of the reversed
wide tube with tunnels, and the tunnels.  A generator of the wound family in the one lies over a
generator of the cores in the other.  Fields of the two generators are homotopic on the shared part,
without zeros off finitely many instants.

## Main definitions

* `FurtherProofs.ContactClass.BookFrame.shared`: the shared part.

## Main results

* `FurtherProofs.ContactClass.BookFrame.exists_filling`: the manifold of the surgery as a filling.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.exists_homotopy`: the homotopy.
-/

open Set Function Topology Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.SpinClass HeegaardFloer FloerTheory.NegativeDefinite
open HeegaardFloer.IsGeneratorSpinClass
open Bridge (tunnelCylinder isCompact_tunnelCylinder)
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass.BookFrame

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} (B : BookFrame S)

/-- The exterior with the closed cylinders of the tunnels. -/
abbrev shared : Set X.carrier :=
  tunnelExterior (backTube B.tube) B.tunnel ∪ ⋃ j, B.tunnel j '' tunnelCylinder

/-- **The manifold of the surgery as a filling.** -/
theorem exists_filling :
    ∃ Fl : Filling (-X.orientation) (backTube B.tube) 0 1 (-1) 1 S.result.carrier
        (-S.result.orientation),
      (∀ y ∈ K.complement, Fl.extend y = B.dual.toBase.symm y) ∧
        Fl.lowerBody B.tunnel = B.lowerBody ∧ Fl.upperBody B.tunnel = B.upperBody := by
  obtain ⟨Fl, hFl⟩ := exists_dualFilling B.dual (v := -2) (by simp) B.backTube_tube_apply
  refine ⟨Fl, hFl, (image_congr fun y hy => hFl y (tunnelExterior_subset_complement hy)).trans
    (B.dual.toBase.image_symm_eq_preimage _), ?_⟩
  rw [← compl_inj_iff, Fl.compl_upperBody B.isTunnelCharts, ← preimage_compl,
    ← B.dual.toBase.image_symm_eq_preimage]
  exact image_congr fun y hy => hFl y (tunnelExterior_subset_complement (subset_closure hy))

variable {B} {F : WindingFrame B.Surface (B.number + 1)}

/-- **The fields of the generators.** -/
theorem IsFrame.exists_homotopy (hF : B.IsFrame F)
    {e : Fin 3 → (x : X.carrier) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (-X.orientation).toFun x)
    {e' : Fin 3 → (x : S.result.carrier) → TangentSpace (𝓡 3) x}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = (-S.result.orientation).toFun x)
    {n k : ℕ} {σ τ : Fin (B.number + 1) → Circle}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    (hτ : τ = F.fallTuple n σ k ∨ τ = F.returnTuple n σ k) {z : B.Surface}
    (hz : z ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core)
    (hzF : ∀ (i : Fin B.number) (p : ℝ × ℝ), |p.2| < 1 → z ≠ F.band i.castSucc p)
    {s : Manifold.VectorFieldClass (𝓡 3) S.result.carrier}
    (hs : IsGeneratorSpinClass B.lowerBody B.upperBody (fun i => B.placed ∘ F.lower i)
      (fun i => B.placed ∘ F.wound (bumpShift n) i) (B.placed z)
      (fun j => B.placed (F.wound (bumpShift n) j (τ j))) s)
    {s' : Manifold.VectorFieldClass (𝓡 3) X.carrier}
    (hs' : IsGeneratorSpinClass (tunnelExterior (backTube B.tube) B.tunnel)
      (tunnelBody (backTube B.tube) B.tunnel) (fun i => B.inclusion ∘ F.lower i)
      (fun i => B.inclusion ∘ F.core i) (B.inclusion z)
      (fun j => B.inclusion (F.core j (σ j))) s') :
    ∃ (u : ∀ q : S.result.carrier, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
      (u' : ∀ q : X.carrier, TangentSpace (𝓡 3) q)
      (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u'),
      Manifold.VectorFieldClass.mk u hu = s ∧ Manifold.VectorFieldClass.mk u' hu' = s' ∧
      ∀ S₀ : Set S.result.carrier, interior S₀ = ∅ →
        ∃ (Z : Set (ℝ × S.result.carrier)) (H : ℝ → S.result.carrier → ℝ × ℂ), Z.Finite ∧
          (∀ p ∈ Z, p.2 ∉ S₀) ∧
          ContinuousOn (fun p : ℝ × S.result.carrier => H p.1 p.2)
            (Icc 0 1 ×ˢ (B.dual.toBase.symm '' B.shared)) ∧
          (∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ B.dual.toBase.symm '' B.shared, (r, q) ∉ Z → H r q ≠ 0) ∧
          ∀ q ∈ B.shared, H 0 (B.dual.toBase.symm q) =
              frameMap he' (B.dual.toBase.symm q) (u (B.dual.toBase.symm q)) ∧
            H 1 (B.dual.toBase.symm q) =
              frameChange he' e B.dual.toBase.symm q (frameMap he q (u' q)) := by
  classical
  have : Nonempty B.Surface := ⟨z⟩
  have hμ : F.μ = Fin.last B.number := by
    obtain ⟨δ, σ₀, hT⟩ := hF.exists_isTubeFrame
    exact hT.index_eq
  have hne : ∀ i : Fin B.number, i.castSucc ≠ F.μ := fun i => hμ ▸ (Fin.castSucc_lt_last i).ne
  obtain ⟨δ, σ₀, hT⟩ := hF.exists_isTubeFrame
  obtain ⟨a₀, θ₀, R, A, H⟩ := hF.exists_triangleCoordinates
  obtain ⟨F₀, hF₀, hlow, hup⟩ := B.exists_filling
  have hφ := B.isTunnelCharts
  have hmem : ∀ p, B.inclusion p ∈ K.complement := fun p => B.isCollar.mem_complement _
  obtain ⟨F₁, hF₁, hlow₁, hup₁⟩ : ∃ F₁ : Filling (-X.orientation) (backTube B.tube) 1 0 0 1
      X.carrier (-X.orientation), (∀ y ∈ K.complement, F₁.extend y = y) ∧
      F₁.lowerBody B.tunnel = tunnelExterior (backTube B.tube) B.tunnel ∧
      F₁.upperBody B.tunnel = tunnelBody (backTube B.tube) B.tunnel := by
    have h1 := fun y hy => Filling.extend_meridian B.preservesOrientation_backTube (y := y) hy
    refine ⟨_, h1, Filling.lowerBody_meridian _, ?_⟩
    rw [← compl_inj_iff, Filling.compl_upperBody _ hφ]
    refine (image_congr fun y hy => h1 y ?_).trans (image_id _)
    exact tunnelExterior_subset_complement (subset_closure hy)
  set Ψ := fillingChange F₁ F₀
  set ι₁ := F₁.extend ∘ B.inclusion with hι₁d
  have hι₁ : ι₁ = B.inclusion := funext fun p => hF₁ _ (hmem p)
  have hΨι : Ψ ∘ ι₁ = F₀.extend ∘ B.inclusion := fillingChange_comp F₁ F₀ hmem
  have hι₀ : Ψ ∘ ι₁ = B.placed := hΨι.trans (funext fun p => hF₀ _ (hmem p))
  -- the arcs of the lower circles between the generators
  choose r v hv hvt hrc hrw using WindingFrame.exists_wound_eq hσ hk hτ
  obtain ⟨p, hp⟩ := hσ
  have hr : ∀ j, r j ∈ F.level j (p j) := fun j =>
    ((F.isRadial j).mem_iff (p j) (r j, 0) (by simp)).1 (hrc j ▸ hp j)
  choose a b ha hb hab harc using fun j =>
    (F.isRadial j).exists_arc (F.isBand j) (hr j) (hv j) (show |(0 : ℝ)| < 1 by simp)
  have hquart : ∀ j, j ≠ F.μ → |v j| ≤ 1 / 4 := fun j hj =>
    hvt j hj ▸ translateHeight_spec.2.2 _
  -- the bands
  have : CompactSpace B.Surface := B.toLevel.symm.toHomeomorph.compactSpace
  have : ConnectedSpace B.Surface := B.isOfType.connectedSpace
  have hf := isShift_bumpShift n
  simp only [mem_union, not_or, circleSet, mem_iUnion, not_exists] at hz
  obtain ⟨⟨hza, hzc⟩, hzc'⟩ := hz
  obtain ⟨Γc, hΓc, hΓc0, hΓce, hΓcn⟩ := exists_bands_of_graphs (F.isSmoothEmbedding_wound hf)
    (F.isCurveFamily_wound hf).disjoint hzc (fun i => F.isBand (Fin.castSucc i))
    translateHeight_spec.1 translateHeight_spec.2.1 (b := 1 / 4) (by norm_num)
    (fun s => by linarith [translateHeight_spec.2.2 s]) fun j s => F.wound_exp _ (hne j) s
  obtain ⟨Γc', hΓc', hΓc0', hΓce', hΓcn'⟩ := exists_bands_of_graphs
    F.isSmoothEmbedding_core F.isCurveFamily_core.disjoint hzc'
    (fun i => F.isBand (Fin.castSucc i)) (f := fun _ => 0) contDiff_const (fun _ => rfl)
    (b := 1 / 4) (by norm_num) (fun s => by norm_num) fun j s => F.core_exp _ s
  obtain ⟨Γa, hΓa, hΓaz⟩ := FloerNaturality.exists_isBandFamily F.lower_isSmoothEmbedding
    F.lower_disjoint (isClosed_singleton (x := z)).isOpen_compl fun k => by
      rintro _ hx rfl
      exact hza k hx
  -- the diagrams in the fillings
  set x : Fin (B.number + 1) → B.Surface := fun j => F.wound (bumpShift n) j (τ j)
  set y : Fin (B.number + 1) → B.Surface := fun j => F.core j (σ j)
  have hs₁ : IsGeneratorSpinClass (F₀.lowerBody B.tunnel) (F₀.upperBody B.tunnel)
      (fun i => (Ψ ∘ ι₁) ∘ F.lower i) (fun i => (Ψ ∘ ι₁) ∘ F.wound (bumpShift n) i) (Ψ (ι₁ z))
      (Ψ ∘ ι₁ ∘ x ∘ p.symm) s := by
    have h := isGeneratorSpinClass_comp_perm p.symm hs
    rw [← hlow, ← hup, ← hι₀] at h
    exact h
  have hs₁' : IsGeneratorSpinClass (F₁.lowerBody B.tunnel) (F₁.upperBody B.tunnel)
      (fun i => ι₁ ∘ F.lower i) (fun i => ι₁ ∘ F.core i) (ι₁ z) (ι₁ ∘ y ∘ p.symm) s' := by
    have h := isGeneratorSpinClass_comp_perm p.symm hs'
    rw [← hlow₁, ← hup₁, ← hι₁] at h
    exact h
  obtain ⟨w, hw, v₁, hv₁, hball, rfl⟩ := FloerAnalysis.SpinBalls.isGeneratorSpinClass_iff.1 hs₁
  obtain ⟨w', hw', v₁', hv₁', hball', rfl⟩ :=
    FloerAnalysis.SpinBalls.isGeneratorSpinClass_iff.1 hs₁'
  obtain ⟨hι, hemb, hdι, hra⟩ := fillingSurface_spec F₁ hφ B.isCollar B.toLevel
  obtain ⟨hι', hemb', hdι', hra'⟩ := fillingSurface_spec F₀ hφ B.isCollar B.toLevel
  rw [← hΨι] at hι' hemb' hdι' hra'
  have hΨH : Ψ '' F₁.lowerBody B.tunnel = F₀.lowerBody B.tunnel :=
    image_fillingChange F₁ F₀ tunnelExterior_subset_complement
  have hlev : Topology.IsEmbedding B.inclusion :=
    (isSmoothEmbedding_level_comp B.isCollar.isLocalDiffeomorph B.isCollar.injective
      B.toLevel).isEmbedding
  -- the arcs below the lines at one half
  have hband : ∀ {j : Fin (B.number + 1)} {i : Fin B.number} {q q' : ℝ × ℝ}, |q.2| < 1 →
      |q'.2| ≤ 1 / 2 → F.band j q = F.band i.castSucc q' →
        j ≠ F.μ ∧ q.2 = q'.2 ∧ ∃ m : ℤ, q.1 - q'.1 = m * (2 * π) := fun {j i q q'} hq hq' e => by
    have hq1 : |q'.2| < 1 := hq'.trans_lt (by norm_num)
    obtain rfl := F.band_disjoint j i.castSucc q q' hq hq1 e
    exact ⟨hne i, (F.isBand _).injective q q' hq hq1 e⟩
  have hxΓ : ∀ k j r' u, |u| ≤ 1 / 2 → (x ∘ p.symm) k = F.band (Fin.castSucc j) (r', u) →
      u = translateHeight r' := fun k j r' u hu e => by
    obtain ⟨h1, h2, m, hm⟩ := hband (hv _) (q' := (r', u)) hu ((hrw (p.symm k)).symm.trans e)
    simp only at h2 hm
    rw [← h2, hvt _ h1, show r (p.symm k) = r' + m * (2 * π) by linarith,
      translateHeight_spec.2.1.int_mul m r']
  have hyΓ : ∀ k j r' u, |u| ≤ 1 / 2 → (y ∘ p.symm) k = F.band (Fin.castSucc j) (r', u) →
      u = 0 := fun k j r' u hu e =>
    (hband (q := (r (p.symm k), 0)) (by simp) (q' := (r', u)) hu
      ((hrc (p.symm k)).symm.trans e)).2.1.symm
  have hline : ∀ k, ∀ θ ∈ uIcc (a (p.symm k)) (b (p.symm k)), ∀ (j : Fin B.number) r',
      F.lower k (Circle.exp θ) ≠ F.band j.castSucc (r', 1 / 2) := fun k θ hθ j r' e => by
    obtain ⟨u, hu, hue⟩ := harc (p.symm k) θ hθ
    rw [p.apply_symm_apply] at hue
    have hu1 : |u| ≤ |v (p.symm k)| := by
      rcases le_total (v (p.symm k)) 0 with h | h
      · rw [uIcc_of_le h] at hu
        rw [abs_of_nonpos hu.2, abs_of_nonpos h]
        linarith [hu.1]
      · rw [uIcc_of_ge h] at hu
        rw [abs_of_nonneg hu.1, abs_of_nonneg h]
        exact hu.2
    obtain ⟨h1, h2, -⟩ := hband (q := (r (p.symm k), u)) (hu1.trans_lt (hv _))
      (q' := (r', 1 / 2)) (by norm_num) (hue.symm.trans e)
    have h3 := hu1.trans (hquart _ h1)
    rw [show u = 1 / 2 from h2] at h3
    norm_num at h3
  obtain ⟨u, hu, u', hu', hmu, hmu', -, -, -, -, hH⟩ := exists_homotopy_generators
    he he' (U := range F₁.e) F₁.isOpenEmbedding.isOpen_range (contMDiffOn_fillingChange F₁ F₀)
    (injOn_fillingChange F₁ F₀) (det_frameChange_fillingChange F₁ F₀ he he' ho ho')
    hι hemb hdι hι' hemb' hdι' (lowerBody_union_upperBody F₀ hφ)
    (lowerBody_union_upperBody F₁ hφ) hra' hra (lowerBody_subset_range F₁) hΨH
    F.isCurveFamily_lower (F.isCurveFamily_wound hf) F.isCurveFamily_core hw hw'
    hza hzc hzc'
    (fun i => exists_disc_lower F₁ hlev (F.lower_isSmoothEmbedding i).isEmbedding
      (hT.lower_disc i)) (idx := Fin.castSucc) (idx' := Fin.castSucc) H.isBand
    (f := fun _ => translateHeight) (f' := fun _ _ => 0) (fun _ => translateHeight_spec.1)
    (fun _ => contDiff_const) (fun _ => translateHeight_spec.2.1) (fun _ _ => rfl)
    (b := fun _ => 1 / 4) (h := fun _ => 1 / 2) (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ θ => by linarith [translateHeight_spec.2.2 θ]) (fun _ _ => by norm_num)
    hΓc hΓc' hΓc0 hΓc0' hΓce hΓce' hΓcn hΓcn' isCompact_tunnelCylinder (p₀ := 0)
    (by simp [tunnelCylinder]) starConvex_tunnelCylinder
    (fun j => continuousOn_extend_chart F₁ hφ j) (fun j => injOn_extend_chart F₁ hφ j)
    (fun j => image_extend_chart_subset F₁ hφ j) (pairwise_disjoint_extend_chart F₁ hφ)
    (fun j => exists_disc_line F₁ hφ B.isCollar B.toLevel H F₀ j (by norm_num))
    (fun j ρ hρ hρ0 hw => exists_log_line F₁ hφ B.isCollar B.toLevel H j (by norm_num) hρ hρ0 hw)
    p p (s := fun k => a (p.symm k)) (t := fun k => b (p.symm k))
    (x := x ∘ p.symm) (y := y ∘ p.symm)
    (fun k => by
      have h := (ha (p.symm k)).trans (hrw (p.symm k)).symm
      rwa [p.apply_symm_apply] at h)
    (fun k => by
      have h := (hb (p.symm k)).trans (hrc (p.symm k)).symm
      rwa [p.apply_symm_apply] at h)
    (fun k => by
      rw [comp_apply, p.symm_apply_apply]
      exact ⟨_, rfl⟩)
    (fun k => by
      rw [comp_apply, p.symm_apply_apply]
      exact ⟨_, rfl⟩)
    (fun k => hab _) hline hxΓ hyΓ (fun j r' u hu => hzF j (r', u) (hu.trans_lt (by norm_num)))
    hΓa.isBand (fun i θ => (hΓa.core i θ).symm) (fun i q hq => hΓaz i q hq) hΓa.eq_of_apply_eq
    isOpen_univ (mem_univ _) (fun _ _ _ => mem_univ _) isOpen_univ isOpen_univ (mem_univ _)
    (mem_univ _) (fun _ => mem_univ _) (fun _ => mem_univ _) one_pos hv₁ hv₁' hball hball'
  -- on the shared part the change of filling is the identification
  have hΨ : ∀ y ∈ K.complement, Ψ y = B.dual.toBase.symm y := fun y hy => by
    have h := fillingChange_extend F₁ F₀ hy
    rwa [hF₁ y hy, hF₀ y hy] at h
  have hcyl := fun j => mapsTo_tunnelCylinder hφ j
  have hsh : F₁.lowerBody B.tunnel ∪ ⋃ j, (F₁.extend ∘ B.tunnel j) '' tunnelCylinder =
      B.shared := by
    rw [hlow₁, shared]
    exact congrArg _ (iUnion_congr fun j => image_congr fun q hq => hF₁ _ (hcyl j hq))
  have hsc : B.shared ⊆ K.complement := union_subset tunnelExterior_subset_complement
    (iUnion_subset fun j => (hcyl j).image_subset)
  have himg : Ψ '' B.shared = B.dual.toBase.symm '' B.shared :=
    image_congr fun q hq => hΨ q (hsc hq)
  rw [hsh, himg] at hH
  refine ⟨u, hu, u', hu', hmu, hmu', fun S₀ hS₀ => ?_⟩
  obtain ⟨Z, H, hZ, hZS, hHc, hH0, hH01, -⟩ := hH S₀ hS₀
  refine ⟨Z, H, hZ, fun q hq => (hZS q hq).2, hHc, hH0, fun q hq => ?_⟩
  have h := hH01 q hq
  have hn : Ψ =ᶠ[𝓝 q] B.dual.toBase.symm :=
    Filter.eventually_of_mem (K.complement.isOpen.mem_nhds (hsc hq)) hΨ
  have hc : ∀ v, frameChange he' e Ψ q v = frameChange he' e B.dual.toBase.symm q v := fun v => by
    show frameMap he' (Ψ q) (mfderiv (𝓡 3) (𝓡 3) Ψ q _) =
      frameMap he' (B.dual.toBase.symm q) (mfderiv (𝓡 3) (𝓡 3) B.dual.toBase.symm q _)
    rw [hn.mfderiv_eq, hn.eq_of_nhds]
  rw [hc, show fillingChange F₁ F₀ q = _ from hΨ q (hsc hq)] at h
  exact h

end FurtherProofs.ContactClass.BookFrame

end
