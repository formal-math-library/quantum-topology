/-
Circles are put in general position by an isotopy that fixes a closed set.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.IND.RegionCount
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FloerAnalysis.ISO.Fingers
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LevelBicollar.Fields
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Subpage.ParameterTransverse

/-!
# General position off a closed set

Circles on a closed surface that are transverse to given curves near a closed set are moved by an
isotopy that fixes this set to circles which are transverse to them everywhere: the isotopy is the
flow of a field across the circles that vanishes on the set, for almost any time.

## Main results

* `FurtherProofs.ContactClass.exists_transverse_fixing`: the isotopy.
-/

open Set Function Filter Topology FloerAnalysis
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A smooth map that is the identity on an open set has the identity as its differential at the
points of the closure. -/
theorem mfderiv_eq_id_of_mem_closure {f : S → S} (hf : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) {W : Set S}
    (hW : IsOpen W) (hfW : ∀ x ∈ W, f x = x) [T2Space S] {x : S} (hx : x ∈ closure W) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x = ContinuousLinearMap.id ℝ ℂ := by
  have hfx : f x = x := (show EqOn f id W from hfW).closure hf.continuous continuous_id hx
  set φ := chartAt ℂ x
  let g : ℂ → ℂ := φ ∘ f ∘ φ.symm
  have hφx : φ x ∈ φ.target := φ.map_source (mem_chart_source ℂ x)
  have hg : ContDiffAt ℝ ∞ g (φ x) := by
    have h := (contMDiffAt_iff.1 (hf x)).2
    rw [hfx] at h
    simpa [contDiffWithinAt_univ] using h
  have hd : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x = fderiv ℝ g (φ x) := by
    rw [((hf x).mdifferentiableAt (by simp)).mfderiv]
    simp only [writtenInExtChartAt, hfx]
    simp
    rfl
  have hc : ContinuousAt (fderiv ℝ g) (φ x) := (hg.fderiv_right (m := 0) (by simp)).continuousAt
  suffices h : fderiv ℝ g (φ x) ∈ ({ContinuousLinearMap.id ℝ ℂ} : Set (ℂ →L[ℝ] ℂ)) from hd.trans h
  refine isClosed_singleton.mem_of_frequently_of_tendsto ?_ hc
  rw [← φ.map_nhds_eq (mem_chart_source ℂ x), frequently_map]
  refine ((mem_closure_iff_frequently.1 hx).and_eventually
    (φ.open_source.mem_nhds (mem_chart_source ℂ x))).mono fun y hy => ?_
  have he : g =ᶠ[𝓝 (φ y)] id := by
    filter_upwards [φ.open_target.mem_nhds (φ.map_source hy.2),
      (φ.continuousAt_symm (φ.map_source hy.2)).preimage_mem_nhds
        (hW.mem_nhds ((φ.left_inv hy.2).symm ▸ hy.1))] with z hz hzW
    exact (congrArg φ (hfW _ hzW)).trans (φ.right_inv hz)
  rw [mem_singleton_iff, he.fderiv_eq, fderiv_id]

variable [IsManifold 𝓘(ℝ, ℂ) ∞ S] {Θ : ℝ → S → S} {v : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x} {γ : ℝ → S}

/-- **Curves across a flow** sweep out the surface. -/
theorem isLocalDiffeomorphAt_sweep
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × S => Θ p.1 p.2)
    (h0 : ∀ x, Θ 0 x = x) (hv : ∀ x, IsMIntegralCurve (fun t => Θ t x) v)
    (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x)) (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ γ) {θ : ℝ}
    (hi : signedArea (curveVelocity γ θ) (v (γ θ) : ℂ) ≠ 0) (c : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ (fun p : ℝ × ℝ => Θ p.2 (γ p.1)) (θ, c) := by
  have hinv : ∀ s x, Θ s (Θ (-s) x) = x := fun s x => by rw [← hadd, add_neg_cancel, h0]
  let e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S :=
    { toFun := Θ c
      invFun := Θ (-c)
      left_inv := fun x => by simpa using hinv (-c) x
      right_inv := hinv c
      contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
  let Ψ : ℝ × ℝ → S := fun p => Θ (p.2 - c) (γ p.1)
  have hΨ : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ Ψ :=
    hΘ.comp ((contDiff_snd.sub contDiff_const).contMDiff.prodMk (hγ.comp contDiff_fst.contMDiff))
  have he : (fun p : ℝ × ℝ => Θ p.2 (γ p.1)) = e ∘ Ψ := funext fun p => by
    show _ = Θ c (Θ (p.2 - c) (γ p.1))
    rw [← hadd, add_sub_cancel]
  rw [he]
  refine IsLocalDiffeomorphAt.comp 𝓘(ℝ, ℂ) S ?_ (e.isLocalDiffeomorph _)
  set L : ℝ × ℝ →L[ℝ] ℂ := Isotopy.bandDeriv Ψ (θ, c)
  have hm := hΨ.mdifferentiableAt (x := (θ, c)) (by simp)
  have h1 : L (1, 0) = curveVelocity γ θ :=
    (curveVelocity_eq_mfderiv (q := fun u => (u, c)) hm ((hasDerivAt_id θ).prodMk
      (hasDerivAt_const θ c)) (Eventually.of_forall fun u => by simp [Ψ, h0])).symm
  have h2 : L (0, 1) = v (γ θ) := by
    rw [← curveVelocity_eq_mfderiv (α := fun u => Ψ (θ, u)) (q := fun u => (θ, u)) hm
      ((hasDerivAt_const c θ).prodMk (hasDerivAt_id c)) EventuallyEq.rfl]
    have h := ((hv (γ θ)).comp_add (-c)) c
    have h' : curveVelocity (fun u => Ψ (θ, u)) c = (1 : ℝ) • (v (Θ (c + -c) (γ θ)) : ℂ) :=
      congrArg (fun L : ℝ →L[ℝ] ℂ => L 1) h.mfderiv
    rw [h', one_smul, add_neg_cancel, h0]
  rw [← h1, ← h2] at hi
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall hΨ) ?_
  have hL : Injective L := (injective_iff_map_eq_zero L).2 fun w hw => by
    have h := fun u => Isotopy.signedArea_map L w u
    simp only [hw] at h
    have h3 := h (0, 1)
    have h4 := h (1, 0)
    have h5 : ∀ u : ℂ, signedArea 0 u = 0 := fun u => by simp [signedArea]
    rw [h5, eq_comm, mul_eq_zero, or_iff_left hi] at h3 h4
    exact Prod.ext (by simpa using h3) (by simpa using h4)
  have hs : Surjective (L : ℝ × ℝ →ₗ[ℝ] ℂ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hL
  exact ⟨hL, hs⟩

section Circles

variable [RiemannSurface S] [CompactSpace S] {d : ℕ} {c : Fin d → Circle → S}

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- Disjoint circles are regular zeros of a smooth function. -/
theorem exists_height (hc : HeegaardFloer.CurveFamily.IsCurveFamily c)
    (hs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ))
    (hcl : IsClosed (⋃ k, range (c k))) :
    ∃ f : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ f ∧ ∀ k s, f (c k s) = 0 ∧
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (c k s) ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  obtain ⟨U, T, -, hU, hcU, hT, hT0, hTd, -⟩ := RegionIndex.exists_defining hc hs
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) 𝓘(ℝ, ℂ)
    hU.isClosed_compl hcl (disjoint_left.2 fun x hx hxc => hx (hcU hxc))
  refine ⟨fun x => g x * T x, fun x => ?_, fun k s => ?_⟩
  · by_cases hx : x ∈ U
    · exact (g.contMDiff x).mul (hT.contMDiffAt (hU.mem_nhds hx))
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hg0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_mul]
  · have hm : c k s ∈ ⋃ k, range (c k) := mem_iUnion.2 ⟨k, mem_range_self s⟩
    have he : (fun x => g x * T x) =ᶠ[𝓝 (c k s)] T := by
      filter_upwards [hg1.filter_mono (nhds_le_nhdsSet hm)] with y hy
      rw [hy, one_mul]
    refine ⟨he.eq_of_nhds.trans ((hT0 _ (hcU hm)).2 hm), fun h => hTd _ (hcU hm) ?_⟩
    exact (RegionIndex.chartGradient_eq_zero_iff ((hT.contMDiffAt
      (hU.mem_nhds (hcU hm))).mdifferentiableAt (by simp))).2 (he.mfderiv_eq.symm.trans h)

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- **General position off a closed set.** -/
theorem exists_transverse_fixing {ι : Type*} [Finite ι]
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) {b : ι → Circle → S}
    (hb : ∀ j, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (b j)) {K O : Set S} (hK : IsClosed K) (hO : IsOpen O)
    (hKO : K ⊆ O) (hx : ∀ k j s t, c k s = b j t → c k s ∈ O →
      (conj (HeegaardFloer.velocity (c k) s) * HeegaardFloer.velocity (b j) t).im ≠ 0) :
    ∃ A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) K, ∀ k j s t, A.map 1 (c k s) = b j t →
      (conj (HeegaardFloer.velocity (A.map 1 ∘ c k) s) *
        HeegaardFloer.velocity (b j) t).im ≠ 0 := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hfam := Diag.isCurveFamily_of_isSmoothEmbedding hc hdis
  let γ : Fin d → ℝ → S := fun k θ => c k (Circle.exp θ)
  have hγ : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (γ k) := fun k =>
    (hc k).contMDiff.comp contMDiff_circleExp
  have hcl : IsClosed (⋃ k, range (c k)) := isClosed_iUnion_of_finite fun k =>
    (isCompact_range (hc k).isEmbedding.continuous).isClosed
  obtain ⟨f, hf, hfc⟩ := exists_height hfam hγ hcl
  obtain ⟨Y, hY, hY1⟩ := Manifold.exists_field_mfderiv_eq_one hf hcl <| by
    rintro x hx
    obtain ⟨k, s, rfl⟩ := mem_iUnion.1 hx
    exact (hfc k s).2
  obtain ⟨W, hW, hKW, hWO⟩ := normal_exists_closure_subset hK hO hKO
  obtain ⟨χ, hχs, hχ, -⟩ := (isClosed_closure (s := W)).isOpen_compl.exists_contMDiff_support_eq
    (n := ⊤) 𝓘(ℝ, ℂ)
  let v : (x : S) → TangentSpace 𝓘(ℝ, ℂ) x := χ • Y
  have hv : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ)).tangent ∞
      fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, ℂ) S) := hχ.smul_section hY
  obtain ⟨Θ, hΘ, h0, hΘv, hadd, hout, -, -⟩ := Manifold.exists_contMDiff_flow hv
    (isClosed_closure (s := support χ)).isCompact (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => by
      show χ x • Y x = 0
      rw [notMem_support.1 fun h => hx (subset_closure h), zero_smul]
  have hW1 : ∀ t, ∀ x ∈ W, Θ t x = x := fun t x hx => hout t x fun h => by
    obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 h W hW hx
    exact (hχs.le hy : y ∈ (closure W)ᶜ) (subset_closure hyW)
  -- the sweeps
  have hD : ∀ k θ, χ (γ k θ) ≠ 0 → signedArea (curveVelocity (γ k) θ) (v (γ k θ) : ℂ) ≠ 0 := by
    intro k θ hχ0 h
    have hu : curveVelocity (γ k) θ ≠ 0 := by
      rw [RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
      exact hfam.velocity_ne_zero k _
    obtain ⟨r, hr⟩ := exists_smul_of_signedArea_eq_zero hu h
    let L : ℂ →L[ℝ] ℝ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) f (γ k θ)
    have h1 : L (curveVelocity (γ k) θ) = 0 := by
      have h2 : f ∘ γ k = fun _ => 0 := funext fun u => (hfc k _).1
      have h3 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ k) θ (1 : ℝ) = L (curveVelocity (γ k) θ) :=
        mfderiv_comp_apply θ (hf.mdifferentiableAt (by simp))
          ((hγ k).mdifferentiableAt (by simp)) (1 : ℝ)
      rw [← h3, h2, mfderiv_const]
      rfl
    have h4 : L (Y (γ k θ)) = 1 := hY1 _ (mem_iUnion.2 ⟨k, mem_range_self (Circle.exp θ)⟩)
    have h5 : χ (γ k θ) * L (Y (γ k θ)) = r * L (curveVelocity (γ k) θ) :=
      (L.map_smul _ (Y (γ k θ) : ℂ)).symm.trans ((congrArg L hr).trans (L.map_smul r _))
    rw [h1, h4, mul_zero, mul_one] at h5
    exact hχ0 h5
  have hae : ∀ᵐ a : ℝ, ∀ k j θ t, χ (γ k θ) ≠ 0 → Θ a (γ k θ) = b j (Circle.exp t) →
      signedArea (curveVelocity (fun u => Θ a (γ k u)) θ)
        (curveVelocity (fun u => b j (Circle.exp u)) t) ≠ 0 := by
    refine eventually_all.2 fun k => eventually_all.2 fun j => ?_
    filter_upwards [ae_transverse (D := {p : ℝ × ℝ | χ (γ k p.1) ≠ 0})
      (fun p hp => isLocalDiffeomorphAt_sweep hΘ h0 hΘv hadd (hγ k) (hD k p.1 hp) p.2)
      ((hb j).comp contMDiff_circleExp)] with a ha θ t hθ he
    exact ha θ t hθ he
  obtain ⟨a, ha⟩ := hae.exists
  have hinv : ∀ s x, Θ s (Θ (-s) x) = x := fun s x => by rw [← hadd, add_neg_cancel, h0]
  let A : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) K :=
    { map := fun t =>
        { toFun := Θ (a * t)
          invFun := Θ (-(a * t))
          left_inv := fun x => by simpa using hinv (-(a * t)) x
          right_inv := hinv (a * t)
          contMDiff_toFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
          contMDiff_invFun := hΘ.comp (contMDiff_const.prodMk contMDiff_id) }
      contMDiff_map := hΘ.comp (((contDiff_const.mul contDiff_id).contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
      contMDiff_symm := hΘ.comp (((contDiff_const.mul contDiff_id).neg.contMDiff.comp
        contMDiff_fst).prodMk contMDiff_snd)
      map_zero := fun x => by
        show Θ (a * 0) x = x
        rw [mul_zero, h0]
      map_eq_self := fun t x hxK => hW1 _ x (hKW hxK) }
  refine ⟨A, fun k j s t hst => ?_⟩
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  obtain ⟨τ, rfl⟩ := Circle.exp_surjective t
  have hA : (A.map 1 : S → S) = Θ a := congrArg Θ (mul_one a)
  have hsa : ∀ u w : ℂ, (conj u * w).im = signedArea u w := fun u w => by
    simp [signedArea]
    ring
  have hΘa : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Θ a) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hv1 : HeegaardFloer.velocity (A.map 1 ∘ c k) (Circle.exp θ) =
      curveVelocity (fun u => Θ a (γ k u)) θ := by
    rw [hA]
    exact (RegionIndex.curveVelocity_comp_exp (c := Θ a ∘ c k)
      ((hΘa.comp (hγ k)).of_le (by simp)) θ).symm
  have hv2 : HeegaardFloer.velocity (b j) (Circle.exp τ) =
      curveVelocity (fun u => b j (Circle.exp u)) τ :=
    (RegionIndex.curveVelocity_comp_exp (((hb j).comp contMDiff_circleExp).of_le (by simp)) τ).symm
  by_cases hχ0 : χ (γ k θ) = 0
  · have hcl : γ k θ ∈ closure W := by
      by_contra h
      exact (hχs.ge h : γ k θ ∈ support χ) hχ0
    have hfix : Θ a (γ k θ) = γ k θ := (show EqOn (Θ a) id W from hW1 a).closure hΘa.continuous
      continuous_id hcl
    have hv3 : curveVelocity (fun u => Θ a (γ k u)) θ = curveVelocity (γ k) θ := by
      have h := mfderiv_comp_apply θ (hΘa.mdifferentiableAt (by simp))
        ((hγ k).mdifferentiableAt (x := θ) (by simp)) (1 : ℝ)
      rw [mfderiv_eq_id_of_mem_closure hΘa hW (hW1 a) hcl] at h
      exact h
    rw [hv1, hv3, RegionIndex.curveVelocity_comp_exp (hfam.contMDiff k)]
    exact hx k j _ _ (hfix.symm.trans (hA ▸ hst)) (hWO hcl)
  · rw [hsa, hv1, hv2]
    exact ha k j θ τ hχ0 (hA ▸ hst)

end Circles

end FurtherProofs.ContactClass

end
